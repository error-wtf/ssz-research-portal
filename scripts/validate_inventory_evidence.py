#!/usr/bin/env python3
"""Recompute and validate the public repository-inventory evidence bundle."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
from datetime import datetime, timezone
from pathlib import Path

PORTAL = Path(__file__).resolve().parent.parent
REPO = Path(os.environ.get("BEWEISE_REPO", PORTAL.parent / "beweise-repo")).resolve()
BASE = PORTAL / "data/proof-atlas/repository-inventory/main-0bf3722"
PILOT = BASE / "lean-environment-pilot"
EXPECTED_COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
EXPECTED_EXTRACTOR = "f9d54a29648929cb42311870273518b035641ea4056d1c698ee0a6c0fbacb4ec"
SIGNATURE_KEYS = ["module", "name", "kind", "type", "value", "axioms", "levelParams", "isUnsafe", "isPartial"]


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def constant_signature(path: Path) -> dict:
    data = load(path)
    rows = [{key: row.get(key) for key in SIGNATURE_KEYS} for row in data["items"] if row["module"] != "AxiomControl"]
    rows.sort(key=lambda row: (row["module"], row["name"], row["kind"]))
    encoded = json.dumps(rows, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    return {"count": len(rows), "sha256": sha_bytes(encoded)}


def diff_paths(old, new, path: str = "") -> list[str]:
    if type(old) is not type(new):
        return [path]
    if isinstance(old, dict):
        result = []
        for key in sorted(set(old) | set(new)):
            if key not in old or key not in new:
                result.append(f"{path}/{key}")
            else:
                result.extend(diff_paths(old[key], new[key], f"{path}/{key}"))
        return result
    if isinstance(old, list):
        if len(old) != len(new):
            return [f"{path}/length"]
        result = []
        for index, (left, right) in enumerate(zip(old, new)):
            result.extend(diff_paths(left, right, f"{path}/{index}"))
        return result
    return [] if old == new else [path]


def main() -> int:
    checks = []

    def check(name: str, condition: bool, evidence) -> None:
        checks.append({"check": name, "ok": bool(condition), "evidence": evidence})

    summary = load(BASE / "summary.json")
    files = load(BASE / "files.json")
    content = load(BASE / "research-content.json")
    missing = load(BASE / "missing-content.json")
    duplicates = load(BASE / "duplicate-missing-files.json")
    branches = load(BASE / "branches.json")
    additional = load(BASE / "additional-repositories.json")
    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    tracked = subprocess.check_output(["git", "-C", str(REPO), "ls-files", "*.lean"], text=True).splitlines()
    check("source-revision", head == summary["sourceCommit"] == files["sourceCommit"] == EXPECTED_COMMIT, head)
    check("complete-tracked-path-set", sorted(tracked) == sorted(item["path"] for item in files["items"]), {"tracked": len(tracked), "reported": len(files["items"])})
    bad_hashes = [item["path"] for item in files["items"] if sha_file(REPO / item["path"]) != item["sha256"]]
    check("all-source-sha256", not bad_hashes, {"checked": len(files["items"]), "mismatches": bad_hashes})

    items = files["items"]
    research = [item for item in items if item["researchCandidate"]]
    external = [item for item in items if not item["researchCandidate"]]
    expected_file_counts = {
        "completeTrackedLeanFiles": 2463,
        "researchCandidateFiles": 862,
        "documentedExternalReferenceFiles": 1601,
        "completeDistinctHashes": 2344,
        "researchCandidateDistinctHashes": 746,
        "documentedExternalDistinctHashes": 1598,
    }
    actual_file_counts = {
        "completeTrackedLeanFiles": len(items),
        "researchCandidateFiles": len(research),
        "documentedExternalReferenceFiles": len(external),
        "completeDistinctHashes": len({item["sha256"] for item in items}),
        "researchCandidateDistinctHashes": len({item["sha256"] for item in research}),
        "documentedExternalDistinctHashes": len({item["sha256"] for item in external}),
    }
    check("file-and-content-counts", all(summary["files"][key] == value == actual_file_counts[key] for key, value in expected_file_counts.items()), actual_file_counts)
    check("root-counts", summary["files"]["byRoot"] == {"eigen": 299, "forschung": 430, "projekte": 37, "quellen": 96, "third-party": 1601}, summary["files"]["byRoot"])
    radial = next(item for item in items if item["path"] == "eigen/ssz-verwandt/spektral-und-gitter/8e18454b020a/RadialCoverCertificate.lean")
    check("mask-warnings-remain-visible", summary["files"]["unclosedBlockCommentFiles"] == 1 and summary["files"]["unclosedStringFiles"] == 0 and radial["lexicalMaskStatus"]["unclosedBlockComment"] and radial["lexicalDeclarationCount"] == 0, {"summary": {key: summary["files"][key] for key in ("unclosedBlockCommentFiles", "unclosedStringFiles")}, "radial": radial["lexicalMaskStatus"]})
    check("research-content-groups", content["count"] == len(content["items"]) == 746, content["count"])
    check("missing-new-content", missing["count"] == len(missing["items"]) == 63, missing["count"])
    check("duplicate-missing-files", duplicates["count"] == len(duplicates["items"]) == 33, duplicates["count"])
    check("legacy-coverage", summary["legacyIndexComparison"]["omittedResearchCandidateFiles"] == 96 and summary["legacyIndexComparison"]["indexedDeclarations"] == 6909, summary["legacyIndexComparison"])
    declarations = summary["declarations"]
    check("lexical-lower-bound", declarations["lexicalOccurrencesInResearchCandidates"] == 8639 and declarations["lexicalDistinctContentDeclarations"] == 7404 and declarations["missingNewContentLexicalDeclarations"] == 908 and declarations["additionalLexicalDeclarationsInAlreadyIndexedFiles"] == 159, declarations)
    check("no-inflated-elaborated-or-own-total", declarations["elaboratedCompleteTotal"] is None and summary["authorship"]["verifiedOwnCompleteTotal"] is None and summary["authorship"]["reviewRequiredFiles"] == 467, {"elaborated": declarations["elaboratedCompleteTotal"], "authorship": summary["authorship"]})

    actual_refs = subprocess.check_output(["git", "-C", str(REPO), "for-each-ref", "--format=%(refname)", "refs/heads", "refs/remotes"], text=True).splitlines()
    reported_refs = [item["ref"] for item in branches["items"]]
    check("all-eight-refs", sorted(actual_refs) == sorted(reported_refs) and len(reported_refs) == 8, reported_refs)
    remote = next(item for item in branches["items"] if item["ref"] == "refs/remotes/origin/research/prime-inversion-traversal")
    expected_new_paths = [
        "forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1Nichtverschwunden.lean",
        "forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean",
    ]
    check("remote-only-blobs", remote["pathsWithBlobIdsNotPresentInMain"] == expected_new_paths, remote["pathsWithBlobIdsNotPresentInMain"])
    check("branches-not-promoted", all(item["status"] == "inventoried-only-not-merged-not-replayed" for item in branches["items"]), "inventory only")
    check("additional-repository", len(additional["items"]) == 1 and additional["items"][0]["newContentCountNotInMain"] == 0 and additional["items"][0]["leanFilesAcrossRefs"] == 9 and additional["items"][0]["executionStatus"] == "not-executed", summary["additionalRepositories"])

    spec_paths = [PORTAL / "scripts/lean-environment-pilot-input.json"] + [PORTAL / f"scripts/lean-environment-pilot-input-v{version}.json" for version in range(2, 5)]
    specs = [load(path) for path in spec_paths]
    original_dirs = {1: PILOT / "original/revision-1", 2: PILOT / "original/revision-2", 3: PILOT / "original/revision-3", 4: PILOT / "original/revision-4"}
    chain = []
    for version in range(2, 5):
        spec = specs[version - 1]
        supersedes = spec["supersedes"]
        original_summary = original_dirs[version - 1] / "summary.json"
        summary_key = "strictRunSummarySha256" if version == 2 else "runSummarySha256"
        row = {
            "revision": version,
            "inputPinOk": supersedes["inputSha256"] == sha_file(spec_paths[version - 2]),
            "originalSummaryPinOk": supersedes[summary_key] == sha_file(original_summary),
        }
        if "failedCompileLogSha256" in supersedes:
            row["failedCompileLogPinOk"] = supersedes["failedCompileLogSha256"] == sha_file(original_dirs[version - 1] / "SSZAnalyticTargets.compile.log")
        chain.append(row)
    check("original-revision-hash-chain", all(all(value for key, value in row.items() if key.endswith("Ok")) for row in chain), chain)

    expected_rows = {1: 16, 2: 58, 3: 70, 4: 199}
    expected_compiled = {1: 2, 2: 5, 3: 6, 4: 7}
    expected_ok = {1: False, 2: False, 3: False, 4: True}
    replay = []
    for version in range(1, 5):
        fresh_dir = PILOT / f"frozen-replay/revision-{version}"
        fresh = load(fresh_dir / "summary.json")
        original = load(original_dirs[version] / "summary.json")
        fresh_signature = constant_signature(fresh_dir / "declarations.json")
        original_signature = constant_signature(original_dirs[version] / "declarations.json")
        differences = diff_paths(original, fresh)
        row = {
            "revision": version,
            "specSha256": sha_file(spec_paths[version - 1]),
            "originalSummarySha256": sha_file(original_dirs[version] / "summary.json"),
            "freshSummarySha256": sha_file(fresh_dir / "summary.json"),
            "originalExtractorSha256": original["inputs"]["extractorSha256"],
            "freshExtractorSha256": fresh["inputs"]["extractorSha256"],
            "targetRows": fresh["environment"]["targetRowCount"],
            "compiledModules": fresh["compiledModuleCount"],
            "failedModules": fresh["failedModules"],
            "ok": fresh["ok"],
            "strictVerificationOk": fresh["strictVerificationOk"],
            "targetAxioms": fresh["axioms"]["targetUnion"],
            "negativeControls": fresh["negativeControls"],
            "originalConstantSignature": original_signature,
            "freshConstantSignature": fresh_signature,
            "constantSignaturesMatch": original_signature == fresh_signature,
            "summaryDifferencePaths": differences,
            "observedFreshExitCode": 0 if expected_ok[version] else 1,
        }
        replay.append(row)
        check(f"fresh-revision-{version}-identity", fresh["inputs"]["specSha256"] == row["specSha256"] and fresh["inputs"]["extractorSha256"] == EXPECTED_EXTRACTOR == sha_file(PORTAL / "scripts/lean_environment_inventory.py"), {"spec": row["specSha256"], "extractor": fresh["inputs"]["extractorSha256"]})
        check(f"fresh-revision-{version}-result", fresh["environment"]["targetRowCount"] == expected_rows[version] and fresh["compiledModuleCount"] == expected_compiled[version] and fresh["ok"] is expected_ok[version] and fresh["strictVerificationOk"] is False, {"rows": fresh["environment"]["targetRowCount"], "compiled": fresh["compiledModuleCount"], "failed": fresh["failedModules"], "ok": fresh["ok"], "strict": fresh["strictVerificationOk"]})
        check(f"fresh-revision-{version}-controls-and-axioms", fresh["negativeControls"] == {"sorryWarningAsErrorRejected": True, "customAxiomDetected": True} and set(fresh["axioms"]["targetUnion"]) <= {"propext", "Classical.choice", "Quot.sound"} and fresh["axioms"]["targetWhitelistOk"], {"axioms": fresh["axioms"], "controls": fresh["negativeControls"]})
        check(f"revision-{version}-constant-replay", original_signature == fresh_signature, {"original": original_signature, "fresh": fresh_signature})
        check(f"fresh-revision-{version}-no-oleans", not list(fresh_dir.rglob("*.olean")), "build products removed")
    final_kind_counts = load(PILOT / "frozen-replay/revision-4/summary.json")["environment"]["targetKindCounts"]
    check("revision-4-all-constant-kinds", final_kind_counts == {"constructor": 4, "def": 94, "inductive": 4, "recursor": 4, "theorem": 93}, final_kind_counts)

    private_markers = []
    for path in BASE.rglob("*"):
        if path.is_file() and path.name != "validation.json":
            text = path.read_text(encoding="utf-8", errors="replace")
            for marker in ("/home/", "/root/", "/tmp/"):
                if marker in text:
                    private_markers.append({"file": path.relative_to(BASE).as_posix(), "marker": marker})
    check("public-private-path-scan", not private_markers, private_markers)

    report = {
        "schemaVersion": 1,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "sourceCommit": EXPECTED_COMMIT,
        "ok": all(item["ok"] for item in checks),
        "checks": checks,
        "originalRevisionChain": chain,
        "frozenReplay": replay,
        "revisionPinSemantics": "The supersedes runSummarySha256 values in input revisions 2-4 pin the preserved original runs, not the later frozen-extractor replay. Fresh summaries have separate hashes above; no historical pin was rewritten.",
        "scope": "Evidence validation only. Lexical inventory is a lower bound; authorship review, complete elaboration, independent kernel replay, Nanoda, InfoTree/goals extraction, mathematical review, curation and public portal coverage remain separate and open.",
    }
    (BASE / "validation.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "checks": len(checks), "failed": [item["check"] for item in checks if not item["ok"]], "report": str(BASE / "validation.json")}, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
