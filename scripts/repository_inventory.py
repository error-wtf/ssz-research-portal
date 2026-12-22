#!/usr/bin/env python3
"""Audit the complete tracked Lean inventory without promoting lexical counts to proof.

Usage: python3 scripts/repository_inventory.py OUT_DIR

The report separates file occurrences, byte-distinct content, research candidates,
documented external references, and authorship that still requires review. Replay
status is accepted only for the exact path AND source SHA-256 in the receipt.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

PORTAL = Path(__file__).resolve().parent.parent
BEWEISE = Path(os.environ.get("BEWEISE_REPO", PORTAL.parent / "beweise-repo")).resolve()
ATLAS = PORTAL / "data" / "proof-atlas"
SCANNER_VERSION = "repository-inventory-1"
STRONG_STATUSES = {"STRENG_NANODA", "STRENG_DIAGNOSE", "STRENG_FASSUNG"}
LEGACY_DECL_RE = re.compile(
    r"^(?P<priv>private\s+)?(?P<noncomp>noncomputable\s+)?(?P<kind>theorem|lemma|def|structure|instance|inductive|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)",
    re.M,
)
DECL_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?P<modifiers>(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped|meta)\s+)*)"
    r"(?P<kind>theorem|lemma|example|def|abbrev|axiom|structure|inductive|class|instance|opaque|constant)\b"
    r"[ \t]*(?P<name>[^\s:{\[\(]*)",
    re.M,
)
ATTRIBUTE_DECL_RE = re.compile(
    r"^[ \t]*@\[[^\n]+\]\s*(?P<modifiers>(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped|meta)\s+)*)"
    r"(?P<kind>theorem|lemma|example|def|abbrev|axiom|structure|inductive|class|instance|opaque|constant)\b"
    r"[ \t]*(?P<name>[^\s:{\[\(]*)",
    re.M,
)
HEADER_RE = re.compile(r"copyright|urheber|\bauthors?\b|\bautor(?:en|in|innen)?\b", re.I)


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def dump(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo: Path, *args: str, text: bool = True):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=text)


def mask(source: str, with_status: bool = False):
    """Preserve offsets/line breaks while masking nested comments and strings.

    With ``with_status=True``, also return unterminated comment/string state so
    non-compilable historical sources remain visible instead of looking like
    empty but healthy modules.
    """
    out = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        pair = source[i:i + 2]
        if pair == "/-" and not quoted:
            depth += 1
            out[i:i + 2] = "  "
            i += 2
        elif pair == "-/" and depth:
            depth -= 1
            out[i:i + 2] = "  "
            i += 2
        elif depth:
            if source[i] != "\n":
                out[i] = " "
            i += 1
        elif quoted and source[i] == "\\" and i + 1 < len(source):
            out[i:i + 2] = "  "
            i += 2
        elif source[i] == '"':
            quoted = not quoted
            out[i] = " "
            i += 1
        elif quoted:
            if source[i] != "\n":
                out[i] = " "
            i += 1
        elif pair == "--":
            stop = source.find("\n", i)
            if stop < 0:
                stop = len(source)
            out[i:stop] = " " * (stop - i)
            i = stop
        else:
            i += 1
    result = "".join(out)
    if with_status:
        return result, {
            "unclosedBlockComment": depth > 0,
            "blockCommentDepthAtEof": depth,
            "unclosedString": quoted,
        }
    return result


def lexical_declarations(source: str) -> list[dict]:
    """Best-effort lexical inventory, explicitly not a Lean environment query."""
    code = mask(source)
    matches = list(DECL_RE.finditer(code)) + list(ATTRIBUTE_DECL_RE.finditer(code))
    declarations = []
    seen = set()
    for match in sorted(matches, key=lambda m: (m.start(), m.end())):
        # Both passes must identify the declaration keyword, not the beginning
        # of a possibly multiline attribute. Otherwise `@[... ]\ntheorem x`
        # is counted once on the attribute line and once on the theorem line.
        declaration_start = match.start("kind")
        kind = match.group("kind")
        line = source.count("\n", 0, declaration_start) + 1
        key = (line, kind, match.group("name") or "")
        if key in seen:
            continue
        seen.add(key)
        raw_name = match.group("name") or ""
        name = raw_name or f"<anonymous:{kind}:{line}>"
        signature = source.splitlines()[line - 1].strip()[:600]
        prefix = source[match.start():declaration_start]
        modifiers = match.group("modifiers").split()
        declarations.append({
            "name": name,
            "kind": kind,
            "line": line,
            "offset": declaration_start,
            "anonymous": not bool(raw_name),
            "private": "private" in modifiers,
            "modifiers": modifiers,
            "hasAttribute": "@[" in prefix,
            "attributeOnSameLine": "@[" in prefix and "\n" not in prefix,
            "signature": signature,
        })
    return declarations


def classify(rel: str, register_entry: dict | None) -> dict:
    """Separate research role from the stronger claim of individual authorship."""
    evidence = []
    review = False
    if rel.startswith("third-party/"):
        return {
            "researchClass": "external-unchanged",
            "researchCandidate": False,
            "authorshipStatus": "documented-external-unchanged",
            "authorshipReviewRequired": False,
            "evidence": ["docs/LIZENZEN.md", "docs/QUELLEN.md", "third-party/alpoge-sernau-20261125/README.md", "third-party/alpoge-sernau-20261125/LICENSE"],
        }
    if rel.startswith("quellen/ssz-vorlagen/"):
        skeleton = "/skelett/" in rel
        return {
            "researchClass": "own-historical-skeleton" if skeleton else "own-historical-superseded-template",
            "researchCandidate": True,
            "authorshipStatus": "documented-own-historical-material",
            "authorshipReviewRequired": False,
            "evidence": ["quellen/ssz-vorlagen/README.md", "forschung/belege/herkunft-20261210.json"],
            "contentWarning": "Historical template; not the checked version. Skeletons may contain sorry, false or formally refuted statements." if skeleton else "Historical unmodified template; not intended for compilation and not the checked version.",
        }
    if rel.startswith("quellen/zcode-gegenprobe-20261213/"):
        return {
            "researchClass": "own-correction-independent-route" if "/korrektur/" in rel else "own-independent-countercheck",
            "researchCandidate": True,
            "authorshipStatus": "documented-own-independent-route",
            "authorshipReviewRequired": False,
            "evidence": ["quellen/zcode-gegenprobe-20261213/README.md", "quellen/zcode-gegenprobe-20261213/PRUEFUNG/ergebnis.json"],
        }
    if rel.startswith("quellen/"):
        return {
            "researchClass": "own-historical-research",
            "researchCandidate": True,
            "authorshipStatus": "documented-own-historical-material",
            "authorshipReviewRequired": False,
            "evidence": ["docs/QUELLEN.md"],
        }
    if register_entry is not None:
        family = register_entry.get("family", "")
        if "negativ" in family.lower() or "abnahme" in family.lower():
            research_class = "own-counterexample-or-negative-control"
        elif "historisch" in family.lower() or "arbeitsfassungen" in family.lower():
            research_class = "own-historical-research"
        elif "bezug" in family.lower() or "pruefquellen" in family.lower() or "kontrollen" in family.lower():
            research_class = "own-mathematical-helper"
        else:
            research_class = "own-current-research"
        return {
            "researchClass": research_class,
            "researchCandidate": True,
            "authorshipStatus": "register-backed-research-family-individual-authorship-not-inferred",
            "authorshipReviewRequired": False,
            "evidence": ["register/eigene-lean-dateien.json", "docs/LIZENZEN.md"],
            "registerFamily": family,
            "registerAttributionBasis": register_entry.get("attribution_basis"),
        }
    # forschung/ and projekte/ have research roles, but role membership alone does
    # not prove individual authorship. Keep that stronger question visible.
    review = True
    low = rel.lower()
    if "mathverify" in low:
        research_class = "own-research-workstock-authorship-review"
        evidence = ["forschung/module.json", "register/eigene-lean-dateien.json", "docs/QUELLEN.md"]
    elif "korrektur" in low:
        research_class = "own-correction"
        evidence = ["forschung/module.json"]
    elif any(token in low for token in ("gegenprobe", "negativ", "no-go", "nogo", "counterexample", "widerleg")):
        research_class = "own-counterexample-or-negative-control"
        evidence = ["forschung/module.json"]
    elif any(token in low for token in ("archiv", "historisch", "vorlage", "fassung")):
        research_class = "own-historical-research"
        evidence = ["forschung/module.json", "docs/QUELLEN.md"]
    else:
        research_class = "own-current-research"
        evidence = ["forschung/module.json"]
    return {
        "researchClass": research_class,
        "researchCandidate": True,
        "authorshipStatus": "research-role-only-authorship-review-required",
        "authorshipReviewRequired": review,
        "evidence": evidence,
    }


def tree_entries(repo: Path, ref: str) -> list[tuple[str, str]]:
    # ls-tree does not support the recursive '*.lean' pathspec used by
    # ls-files. Read the complete tree and filter Lean paths explicitly.
    raw = git(repo, "ls-tree", "-r", "-z", ref, text=False)
    result = []
    for record in raw.split(b"\0"):
        if not record:
            continue
        meta, path = record.split(b"\t", 1)
        decoded_path = path.decode()
        if not decoded_path.endswith(".lean"):
            continue
        _mode, _kind, blob = meta.split()
        result.append((blob.decode(), decoded_path))
    return result


def additional_repository_inventory(spec: dict, main_hashes: dict[str, str]) -> dict:
    """Inventory a supplementary public repository without executing its code."""
    repo = Path(spec["path"]).resolve()
    name = spec["name"]
    url = spec["url"]
    refs = git(repo, "for-each-ref", "--format=%(refname)", "refs/heads", "refs/remotes").splitlines()
    reports = []
    all_new_hashes = set()
    for ref in refs:
        commit = git(repo, "rev-parse", ref).strip()
        entries = tree_entries(repo, ref)
        files = []
        for blob, rel in entries:
            data = git(repo, "show", f"{ref}:{rel}", text=False)
            digest = sha_bytes(data)
            match = main_hashes.get(digest)
            files.append({
                "path": rel,
                "gitBlob": blob,
                "sha256": digest,
                "mainMatch": match,
            })
            if match is None:
                all_new_hashes.add(digest)
        reports.append({
            "ref": ref,
            "commit": commit,
            "leanFiles": len(files),
            "files": files,
            "status": "inventoried-only-not-merged-not-replayed",
        })
    return {
        "name": name,
        "url": url,
        "securityReview": spec.get("securityReview", "not-assessed"),
        "executionStatus": "not-executed",
        "localPathOmittedFromPublicReport": True,
        "refs": reports,
        "leanFilesAcrossRefs": sum(ref["leanFiles"] for ref in reports),
        "newContentHashesNotInMain": sorted(all_new_hashes),
        "newContentCountNotInMain": len(all_new_hashes),
    }


def branch_inventory(repo: Path, main_ref: str) -> list[dict]:
    main_entries = tree_entries(repo, main_ref)
    main_blobs = {blob for blob, _ in main_entries}
    refs = git(repo, "for-each-ref", "--format=%(refname)", "refs/heads", "refs/remotes").splitlines()
    reports = []
    for ref in refs:
        commit = git(repo, "rev-parse", ref).strip()
        entries = tree_entries(repo, ref)
        blobs = {blob for blob, _ in entries}
        roots = Counter(path.split("/", 1)[0] for _, path in entries)
        new_paths = sorted(path for blob, path in entries if blob not in main_blobs)
        reports.append({
            "ref": ref,
            "commit": commit,
            "sameCommitAsMain": commit == git(repo, "rev-parse", main_ref).strip(),
            "leanFiles": len(entries),
            "distinctGitBlobs": len(blobs),
            "filesByRoot": dict(sorted(roots.items())),
            "researchCandidateFiles": sum(not path.startswith("third-party/") for _, path in entries),
            "externalReferenceFiles": sum(path.startswith("third-party/") for _, path in entries),
            "blobIdsNotPresentInMain": len(blobs - main_blobs),
            "pathsWithBlobIdsNotPresentInMain": new_paths,
            "status": "inventoried-only-not-merged-not-replayed",
        })
    return reports


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: python3 scripts/repository_inventory.py OUT_DIR", file=sys.stderr)
        return 2
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    commit = git(BEWEISE, "rev-parse", "HEAD").strip()
    tracked = [Path(p) for p in git(BEWEISE, "ls-files", "*.lean").splitlines() if p]
    assert len(tracked) == len(set(tracked)), "duplicate tracked paths"
    register_list = load(BEWEISE / "register/eigene-lean-dateien.json")
    register = {entry["path"]: entry for entry in register_list}
    quittung = load(BEWEISE / "forschung/belege/quittung.json")
    receipt_by_key = defaultdict(list)
    for record in quittung.get("module", []):
        path = record.get("pfad")
        digest = record.get("source_sha256")
        if path and digest:
            receipt_by_key[(path, digest)].append(record)
    modules = load(ATLAS / "modules.json")
    old_manifest = load(ATLAS / "manifest.json")
    indexed_by_path = {entry["file"]: entry for entry in modules["modules"]}
    indexed_hashes = defaultdict(list)
    for entry in modules["modules"]:
        indexed_hashes[entry["fullSourceSha256"]].append(entry["file"])

    files = []
    content = {}
    for rel_path in tracked:
        rel = rel_path.as_posix()
        path = BEWEISE / rel_path
        data = path.read_bytes()
        digest = sha_bytes(data)
        source = data.decode("utf-8", errors="replace")
        _masked, mask_status = mask(source, with_status=True)
        declarations = lexical_declarations(source)
        legacy_count = len(list(LEGACY_DECL_RE.finditer(source)))
        classification = classify(rel, register.get(rel))
        records = receipt_by_key.get((rel, digest), [])
        statuses = sorted({record.get("status", "UNKNOWN") for record in records})
        strong = [record for record in records if record.get("status") in STRONG_STATUSES]
        replay_status = strong[0]["status"] if strong else (statuses[0] if statuses else "NOT_REPLAYED_AT_THIS_PATH_HASH")
        header_flags = [line.strip()[:300] for line in source.splitlines()[:15] if HEADER_RE.search(line)][:4]
        entry = {
            "path": rel,
            "sha256": digest,
            "bytes": len(data),
            "root": rel.split("/", 1)[0],
            **classification,
            "indexedInLegacyPortal": rel in indexed_by_path,
            "sameHashIndexedInLegacyPortal": digest in indexed_hashes,
            "legacyRegexDeclarationCount": legacy_count,
            "lexicalDeclarationCount": len(declarations),
            "lexicalMaskStatus": mask_status,
            "replayStatusAtExactPathAndHash": replay_status,
            "replayReceiptIds": [record.get("id") for record in records],
            "headerFlags": header_flags,
        }
        files.append(entry)
        if classification["researchCandidate"] and digest not in content:
            content[digest] = {
                "sha256": digest,
                "paths": [],
                "researchClasses": set(),
                "authorshipStatuses": set(),
                "indexedPaths": [],
                "declarations": declarations,
                "legacyRegexDeclarationCount": legacy_count,
                "replayStatusesAtExactPaths": set(),
                "contentWarnings": set(),
            }
        if classification["researchCandidate"]:
            group = content[digest]
            group["paths"].append(rel)
            group["researchClasses"].add(classification["researchClass"])
            group["authorshipStatuses"].add(classification["authorshipStatus"])
            group["replayStatusesAtExactPaths"].add(replay_status)
            if classification.get("contentWarning"):
                group["contentWarnings"].add(classification["contentWarning"])
            if rel in indexed_by_path:
                group["indexedPaths"].append(rel)

    content_list = []
    for group in content.values():
        group["researchClasses"] = sorted(group["researchClasses"])
        group["authorshipStatuses"] = sorted(group["authorshipStatuses"])
        group["replayStatusesAtExactPaths"] = sorted(group["replayStatusesAtExactPaths"])
        group["contentWarnings"] = sorted(group["contentWarnings"])
        group["pathCount"] = len(group["paths"])
        group["lexicalDeclarationCount"] = len(group["declarations"])
        content_list.append(group)
    content_list.sort(key=lambda group: group["sha256"])

    research_files = [entry for entry in files if entry["researchCandidate"]]
    external_files = [entry for entry in files if not entry["researchCandidate"]]
    omitted = [entry for entry in research_files if not entry["indexedInLegacyPortal"]]
    omitted_duplicates = [entry for entry in omitted if entry["sameHashIndexedInLegacyPortal"]]
    omitted_new = [entry for entry in omitted if not entry["sameHashIndexedInLegacyPortal"]]
    research_hashes = {entry["sha256"] for entry in research_files}
    new_content = [group for group in content_list if group["sha256"] not in indexed_hashes]
    indexed_files = [entry for entry in research_files if entry["indexedInLegacyPortal"]]
    indexed_content = [group for group in content_list if group["indexedPaths"]]
    main_hash_scopes = {}
    for entry in files:
        main_hash_scopes.setdefault(
            entry["sha256"],
            "research-candidate" if entry["researchCandidate"] else "external-reference",
        )
    additional_specs = json.loads(os.environ.get("ADDITIONAL_REPOSJSON", "[]"))
    additional_reports = [additional_repository_inventory(spec, main_hash_scopes) for spec in additional_specs]
    duplicate_missing = [{
        "path": entry["path"],
        "sha256": entry["sha256"],
        "alreadyIndexedPaths": indexed_hashes[entry["sha256"]],
        "researchClass": entry["researchClass"],
    } for entry in omitted_duplicates]

    def counts(items: list[dict], key: str) -> dict:
        return dict(sorted(Counter(entry[key] for entry in items).items()))

    def unique_by(items: list[dict], key: str) -> dict:
        values = defaultdict(set)
        for entry in items:
            values[entry[key]].add(entry["sha256"])
        return {k: len(v) for k, v in sorted(values.items())}

    lexical_occurrence_kinds = Counter()
    lexical_unique_kinds = Counter()
    for group in content_list:
        for declaration in group["declarations"]:
            lexical_unique_kinds[declaration["kind"]] += 1
            lexical_occurrence_kinds[declaration["kind"]] += group["pathCount"]

    summary = {
        "schemaVersion": 1,
        "scannerVersion": SCANNER_VERSION,
        "sourceCommit": commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "inputs": {
            "repositoryInventoryScriptSha256": sha_file(Path(__file__)),
            "researchRegisterSha256": sha_file(BEWEISE / "register/eigene-lean-dateien.json"),
            "moduleListSha256": sha_file(BEWEISE / "forschung/module.json"),
            "replayReceiptSha256": sha_file(BEWEISE / "forschung/belege/quittung.json"),
            "legacyModulesSha256": sha_file(ATLAS / "modules.json"),
            "legacyManifestSha256": sha_file(ATLAS / "manifest.json"),
        },
        "files": {
            "completeTrackedLeanFiles": len(files),
            "unclosedBlockCommentFiles": sum(entry["lexicalMaskStatus"]["unclosedBlockComment"] for entry in files),
            "unclosedStringFiles": sum(entry["lexicalMaskStatus"]["unclosedString"] for entry in files),
            "byRoot": counts(files, "root"),
            "distinctHashesByRoot": unique_by(files, "root"),
            "completeDistinctHashes": len({entry["sha256"] for entry in files}),
            "researchCandidateFiles": len(research_files),
            "researchCandidateDistinctHashes": len(research_hashes),
            "documentedExternalReferenceFiles": len(external_files),
            "documentedExternalDistinctHashes": len({entry["sha256"] for entry in external_files}),
        },
        "legacyIndexComparison": {
            "indexedFiles": len(modules["modules"]),
            "indexedDistinctHashes": len(indexed_hashes),
            "indexedDeclarations": old_manifest["indexed"]["declarations"],
            "omittedResearchCandidateFiles": len(omitted),
            "omittedFilesByteIdenticalToIndexedContent": len(omitted_duplicates),
            "omittedFilesWithNewContentHash": len(omitted_new),
            "researchCandidateHashesMissingFromLegacyIndex": len(new_content),
            "fileOccurrenceCoverage": f"{len(modules['modules'])}/{len(research_files)}",
            "distinctContentCoverage": f"{len(indexed_hashes)}/{len(research_hashes)}",
            "declarationCoverage": "not-computable-from-legacy-regex-count",
        },
        "researchClasses": {
            "fileOccurrences": counts(research_files, "researchClass"),
            "distinctContentByClass": unique_by(research_files, "researchClass"),
            "note": "A byte-identical file can occur in several research classes; class counts are not additive to a global unique total.",
        },
        "declarations": {
            "legacyRegexOccurrencesInResearchCandidates": sum(entry["legacyRegexDeclarationCount"] for entry in research_files),
            "lexicalOccurrencesInResearchCandidates": sum(entry["lexicalDeclarationCount"] for entry in research_files),
            "legacyIndexedFilesLegacyRegexOccurrences": sum(entry["legacyRegexDeclarationCount"] for entry in indexed_files),
            "legacyIndexedFilesLexicalOccurrences": sum(entry["lexicalDeclarationCount"] for entry in indexed_files),
            "additionalLexicalDeclarationsInAlreadyIndexedFiles": sum(entry["lexicalDeclarationCount"] - entry["legacyRegexDeclarationCount"] for entry in indexed_files),
            "legacyIndexedDistinctContentLegacyRegexDeclarations": sum(group["legacyRegexDeclarationCount"] for group in indexed_content),
            "legacyIndexedDistinctContentLexicalDeclarations": sum(group["lexicalDeclarationCount"] for group in indexed_content),
            "missingNewContentLexicalDeclarations": sum(group["lexicalDeclarationCount"] for group in new_content),
            "lexicalDistinctContentDeclarations": sum(group["lexicalDeclarationCount"] for group in content_list),
            "lexicalOccurrencesByKind": dict(sorted(lexical_occurrence_kinds.items())),
            "lexicalDistinctContentByKind": dict(sorted(lexical_unique_kinds.items())),
            "elaboratedCompleteTotal": None,
            "generatedDeclarationCoverage": "not-assessed-except-separate-lean-environment-pilot",
            "warning": "Lexical counts are a lower-bound work inventory, not a complete Lean environment and not a proof count. Attribute-aware matching can still miss macros and generated declarations.",
        },
        "authorship": {
            "verifiedOwnCurrentDeclarationTotal": None,
            "verifiedOwnHistoricalDeclarationTotal": None,
            "verifiedOwnCompleteTotal": None,
            "reason": "Research role, directory name, replay status and git labels do not prove individual authorship. Files marked authorshipReviewRequired need upstream/provenance review before an own-total is published.",
            "reviewRequiredFiles": sum(entry["authorshipReviewRequired"] for entry in files),
            "registerBackedResearchFiles": sum(entry["authorshipStatus"].startswith("register-backed") for entry in files),
            "documentedHistoricalFiles": sum(entry["authorshipStatus"] == "documented-own-historical-material" for entry in files),
            "documentedExternalFiles": len(external_files),
        },
        "additionalRepositories": [{
            "name": report["name"],
            "url": report["url"],
            "securityReview": report["securityReview"],
            "executionStatus": report["executionStatus"],
            "leanFilesAcrossRefs": report["leanFilesAcrossRefs"],
            "newContentCountNotInMain": report["newContentCountNotInMain"],
        } for report in additional_reports],
        "warnings": [
            "6909 is the legacy regex index of eigen/forschung/projekte only, not a complete repository or own-declaration total.",
            "Historical templates and skeletons can contain sorry, false or formally refuted statements; they are not promoted to checked results.",
            "Replay evidence is accepted only at exact path AND source SHA-256; same stem or same bytes elsewhere is not silently transferred.",
            "Third-party files are inventoried as external references and are not included in research-candidate totals.",
            "Branch reports are inventories only; no branch is merged, elaborated or replayed by this script.",
        ],
    }
    dump(out / "summary.json", summary)
    dump(out / "files.json", {"sourceCommit": commit, "scannerVersion": SCANNER_VERSION, "count": len(files), "items": files})
    dump(out / "research-content.json", {"sourceCommit": commit, "count": len(content_list), "items": content_list})
    dump(out / "missing-content.json", {"sourceCommit": commit, "count": len(new_content), "items": new_content})
    dump(out / "duplicate-missing-files.json", {"sourceCommit": commit, "count": len(duplicate_missing), "items": duplicate_missing})
    dump(out / "branches.json", {"mainRef": "main", "sourceCommit": commit, "items": branch_inventory(BEWEISE, "main")})
    if additional_reports:
        dump(out / "additional-repositories.json", {"sourceCommit": commit, "items": additional_reports})
    print(json.dumps({
        "tracked": len(files),
        "researchCandidates": len(research_files),
        "external": len(external_files),
        "legacyIndexed": len(modules["modules"]),
        "omitted": len(omitted),
        "omittedDuplicates": len(omitted_duplicates),
        "newContent": len(new_content),
        "lexicalOccurrences": summary["declarations"]["lexicalOccurrencesInResearchCandidates"],
        "lexicalUniqueContent": summary["declarations"]["lexicalDistinctContentDeclarations"],
        "authorshipReviewRequired": summary["authorship"]["reviewRequiredFiles"],
        "additionalRepositoryNewContent": sum(report["newContentCountNotInMain"] for report in additional_reports),
        "out": str(out),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
