#!/usr/bin/env python3
"""Generate the modular Proof Atlas JSON bundles from error-wtf/beweise."""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

from repository_inventory import classify as classify_research
from repository_inventory import lexical_declarations, mask

BEWEISE = Path(os.environ.get("BEWEISE_REPO", "../beweise-repo")).resolve()
PORTAL = Path(__file__).resolve().parent.parent
OUT = PORTAL / "data" / "proof-atlas"

def own_source_roots(repo: Path) -> list[str]:
    """Include numbered Green and SSZ revisions in the checkout and at HEAD, even after local deletion."""
    tracked = subprocess.check_output(
        ["git", "-C", str(repo), "ls-tree", "-d", "--name-only", "HEAD", "docs/"],
        text=True,
    ).splitlines()
    present = [path.relative_to(repo).as_posix() for path in (repo / "docs").glob("*-v*")
               if path.is_dir() and not path.is_symlink()]
    revisions = sorted(path for path in set(tracked + present)
                       if re.fullmatch(r"docs/(?:rh-green|ssz)-v[0-9]+(?:-b[0-9]+)?", path))
    return ["eigen", "forschung", "projekte", *revisions]


DECL_RE = re.compile(
    r"^(?P<priv>private\s+)?(?P<noncomp>noncomputable\s+)?(?P<kind>theorem|lemma|def|structure|instance|inductive|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)",
    re.M,
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)", re.M)
AXIOM_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def get_commit(repo: Path) -> str:
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


def classify_domain(rel: str) -> str:
    low = rel.lower()
    if "rh_a11" in low or "rh-green" in low or "riemann" in low or "prime" in low or "zeta" in low or "ptatg" in low or "moebius" in low:
        return "rh"
    if "v26_sagnacclosure" in low or "v25" in low or "sagnac" in low or "euler" in low or "diophant" in low:
        return "ssz-v26-v27"
    if "t09_vorarbeiten" in low or "/m1" in low or "ssz-gm-korrektur" in low or "plateau" in low:
        return "ssz-m1"
    if "carmen" in low or "originale" in low or "basics" in low:
        return "ssz-core"
    if "mathverify" in low:
        return "mathverify"
    if "ssz" in low or "phasemodelle" in low or "gesamtmanuskript" in low or "ppn" in low:
        return "ssz-versions"
    return "other"


def parse_compile_log_evidence(log_path: Path) -> dict:
    """Parse a log without assuming that an adjacent file is current.

    Candidate mode accepts the log only when its explicit QUELLE digest equals
    the current source SHA-256. Full-name axiom rows are kept separate from the
    legacy short-name aliases to avoid cross-namespace transfers.
    """
    if not log_path.exists():
        return {"present": False, "ok": False, "sourceSha256": None, "axioms": {}, "fullAxioms": {}}
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    ok = "ENDE 0" in txt
    source = re.search(r"^QUELLE\s+([0-9a-fA-F]{64})\s*$", txt, re.M)
    raw = re.sub(r",\n\s+", ", ", txt)
    axioms: dict[str, list[str]] = {}
    full_axioms: dict[str, list[str]] = {}
    for line in raw.splitlines():
        m = AXIOM_RE.match(line.strip())
        if m:
            full = m.group(1)
            ax = [x.strip() for x in m.group(2).split(",") if x.strip()]
            axioms[full] = ax
            full_axioms[full] = ax
            axioms[full.split(".")[-1]] = ax
        elif "does not depend on any axioms" in line:
            mm = re.match(r"^'([^']+)'", line.strip())
            if mm:
                full = mm.group(1)
                axioms[full] = []
                full_axioms[full] = []
                axioms[full.split(".")[-1]] = []
    return {
        "present": True,
        "ok": ok,
        "sourceSha256": source.group(1).lower() if source else None,
        "axioms": axioms,
        "fullAxioms": full_axioms,
    }


def parse_compile_log(log_path: Path) -> tuple[bool, dict[str, list[str]]]:
    """Legacy-compatible view; candidate mode uses the hash-aware evidence."""
    evidence = parse_compile_log_evidence(log_path)
    return evidence["ok"], evidence["axioms"]


def extract_sig(lines: list[str], idx: int) -> str:
    buf = []
    for j in range(idx, min(idx + 5, len(lines))):
        s = lines[j].rstrip()
        buf.append(s)
        if ":=" in s or " where" in s:
            break
    sig = " ".join(buf).strip()
    if len(sig) > 360:
        sig = sig[:357] + "..."
    return sig


def stable_id(rel: str, name: str, line_no: int) -> str:
    h = hashlib.sha1(f"{rel}:{name}:{line_no}".encode()).hexdigest()[:10]
    safe = re.sub(r"[^a-zA-Z0-9_]+", "-", name).strip("-").lower()[:40]
    return f"{safe}-{h}"


def tracked_lean_paths(repo: Path) -> list[Path]:
    """Return the complete tracked Lean tree, not a root allowlist."""
    raw = subprocess.check_output(["git", "-C", str(repo), "ls-files", "*.lean"], text=True)
    return [repo / rel for rel in raw.splitlines() if rel]


def legacy_declaration_rows(src: str) -> list[dict]:
    rows = []
    for match in DECL_RE.finditer(src):
        rows.append({
            "name": match.group("name"),
            "kind": match.group("kind"),
            "line": src.count("\n", 0, match.start()) + 1,
            "offset": match.start(),
            "private": bool(match.group("priv")),
        })
    return rows


def candidate_declaration_rows(rel: str, src: str) -> tuple[list[dict], list[dict], dict]:
    """Create masked lexical candidates and explicit legacy exclusions.

    Exact legacy matches retain their original stable ID. A legacy ASCII prefix
    of a real Unicode name is an ID alias, not an exclusion. Legacy matches inside
    comments/strings are excluded with their old ID and a machine-readable reason.
    """
    masked, mask_status = mask(src, with_status=True)
    masked_lines = masked.splitlines()
    rows = lexical_declarations(src)
    legacy = legacy_declaration_rows(src)
    used: set[int] = set()
    for row in rows:
        candidates = [
            (index, old) for index, old in enumerate(legacy)
            if index not in used and old["line"] == row["line"] and old["kind"] == row["kind"]
        ]
        selected = next(((index, old) for index, old in candidates if old["name"] == row["name"]), None)
        if selected is None:
            def unicode_prefix(item: tuple[int, dict]) -> bool:
                _index, old = item
                remainder = row["name"][len(old["name"]):]
                return row["name"].startswith(old["name"]) and bool(remainder) and not remainder.isascii()
            selected = next((item for item in candidates if unicode_prefix(item)), None)
        if selected is not None:
            index, old = selected
            used.add(index)
            row["_idName"] = old["name"]
            row["_legacyName"] = old["name"]
            row["_idBasis"] = "legacy-exact" if old["name"] == row["name"] else "legacy-unicode-alias"
        else:
            row["_idName"] = row["name"]
            row["_legacyName"] = None
            row["_idBasis"] = "new-masked-lexical"
    exclusions = []
    for index, old in enumerate(legacy):
        if index in used:
            continue
        line_text = masked_lines[old["line"] - 1] if old["line"] <= len(masked_lines) else ""
        reason = "legacy-regex-inside-comment-or-string" if not line_text.strip() else "legacy-regex-only-review-required"
        exclusions.append({
            "legacyId": stable_id(rel, old["name"], old["line"]),
            "file": rel,
            "line": old["line"],
            "kind": old["kind"],
            "name": old["name"],
            "reason": reason,
            "maskedSourceLine": line_text,
        })
    return rows, exclusions, mask_status


def candidate_namespaces(src: str, rows: list[dict]) -> tuple[list[str], list[str]]:
    """Best-effort nested namespace/section tracking on masked source lines."""
    masked = mask(src)
    events: dict[int, list[tuple[int, str, str | None]]] = defaultdict(list)
    for line_no, line in enumerate(masked.splitlines(), 1):
        for kind, pattern in (
            ("namespace", r"^\s*namespace\s+(\S+)"),
            ("section", r"^\s*section(?:\s+(\S+))?\s*$"),
            ("end", r"^\s*end(?:\s+(\S+))?\s*$"),
        ):
            match = re.match(pattern, line)
            if match:
                events[line_no].append((match.start(), kind, match.group(1)))
                break
    by_line: dict[int, list[int]] = defaultdict(list)
    for index, row in enumerate(rows):
        by_line[row["line"]].append(index)
    stack: list[tuple[str, str | None]] = []
    namespaces = [""] * len(rows)
    warnings: list[str] = []
    for line_no in range(1, len(masked.splitlines()) + 1):
        for _column, kind, name in sorted(events.get(line_no, [])):
            if kind in ("namespace", "section"):
                stack.append((kind, name))
            elif name:
                match_index = next((i for i in range(len(stack) - 1, -1, -1) if stack[i][1] == name), None)
                if match_index is None:
                    warnings.append(f"unmatched end {name} at line {line_no}")
                else:
                    del stack[match_index:]
            elif stack:
                stack.pop()
            else:
                warnings.append(f"unmatched end at line {line_no}")
        namespace = ".".join(
            part for kind, name in stack if kind == "namespace" and name for part in name.split(".")
        )
        for index in by_line.get(line_no, []):
            namespaces[index] = namespace
    return namespaces, warnings


def module_has_documentation(path: Path, stem: str) -> bool:
    for candidate_dir in [
        path.parent,
        BEWEISE / "docs/module",
        BEWEISE / "docs/mathverify-nachweise",
        BEWEISE / "forschung/riemann/prim-inversion",
        BEWEISE / "forschung/ssz/phasemodelle/v25",
        BEWEISE / "forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN",
    ]:
        if candidate_dir.exists() and any(stem.lower() in file.name.lower() for file in candidate_dir.glob("*.md")):
            return True
    return False


# Directories whose compile-log-audited theorem counts are reported in the
# manifest.  The counts are DERIVED from the indexed declarations below, never
# hardcoded, so they cannot silently drift from the actual evidence.
BEWEISVERSUCHE_DIRS = {
    "RH_A11": "forschung/abdeckung/dossiers/beweisversuche/RH_A11/",
    "V26_SagnacClosure": "forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/",
    "T09_Vorarbeiten": "forschung/abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/",
}
SORRY_RE = re.compile(r"\bsorry\b")


def count_sorry_tokens(src: str) -> int:
    """Count actual `sorry` placeholder tokens in Lean source.

    Line comments, (nested) block comments and string literals are stripped
    first so documentation text like "ohne `sorry`" is not miscounted as an
    open proof placeholder.
    """
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j == -1 else j + 1
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            i += 1
            continue
        if src[i] == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    break
                j += 1
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return len(SORRY_RE.findall("".join(out)))


def legacy_main() -> None:
    """Preserve the production index byte semantics during candidate migration."""
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "domains").mkdir(parents=True, exist_ok=True)

    commit = get_commit(BEWEISE)
    short_commit = commit[:7]
    quittung = json.loads((BEWEISE / "forschung/belege/quittung.json").read_text(encoding="utf-8"))
    mod_reg = json.loads((BEWEISE / "forschung/module.json").read_text(encoding="utf-8"))

    replay_modules_map: dict[str, str] = {}
    open_gates: set[str] = set()
    for g in mod_reg.get("gruppen", []):
        gid = g.get("id", "")
        for m_entry in g.get("module", []):
            stem = m_entry if isinstance(m_entry, str) else (m_entry.get("modul") or m_entry.get("name") or "")
            if stem:
                replay_modules_map[stem] = gid
        for t in g.get("tore", []):
            if isinstance(t, str):
                open_gates.add(t)
            elif isinstance(t, dict):
                open_gates.add(t.get("modul") or t.get("name") or "")

    quittung_mods: dict[str, dict] = {}
    q_mods_raw = quittung.get("module", {})
    if isinstance(q_mods_raw, dict):
        quittung_mods = q_mods_raw
    elif isinstance(q_mods_raw, list):
        for entry in q_mods_raw:
            if isinstance(entry, dict):
                k = entry.get("modul") or entry.get("name") or entry.get("id") or ""
                if k:
                    quittung_mods[k] = entry

    # Collect ALL own Lean files across eigen/, forschung/, projekte/, and numbered Green and SSZ revisions (excluding third-party/ & quellen/)
    lean_paths: list[Path] = []
    for root_name in own_source_roots(BEWEISE):
        root_dir = BEWEISE / root_name
        if not root_dir.exists():
            continue
        for root, dirs, files in os.walk(root_dir):
            dirs[:] = [d for d in dirs if d not in {".lake", "build", ".git", "__pycache__"}]
            for fn in sorted(files):
                if fn.endswith(".lean"):
                    lean_paths.append(Path(root) / fn)
    lean_paths.sort()

    modules_out: list[dict] = []
    domain_buckets: dict[str, list[dict]] = defaultdict(list)
    name_to_ids: dict[str, list[str]] = defaultdict(list)

    # First pass: index all declarations
    all_decls_raw: list[tuple[dict, str]] = []
    kind_counts: dict[str, int] = defaultdict(int)
    status_counts: dict[str, int] = defaultdict(int)
    file_sorry_counts: dict[str, int] = {}

    for path in lean_paths:
        rel = path.relative_to(BEWEISE).as_posix()
        stem = path.stem
        domain = classify_domain(rel)
        fhash = sha256_file(path)
        src = path.read_text(encoding="utf-8", errors="replace")
        file_sorry_counts[rel] = count_sorry_tokens(src)
        lines = src.splitlines()
        ns_m = NS_RE.search(src)
        ns = ns_m.group(1) if ns_m else ""

        log_path = path.with_suffix(".compile.log")
        log_ok, log_axioms = parse_compile_log(log_path)

        in_replay = stem in replay_modules_map or stem in quittung_mods
        is_open_gate = stem in open_gates or rel in open_gates
        if is_open_gate:
            mod_status = "OPEN_GATE"
        elif in_replay:
            mod_status = "STRENG_NANODA"
        elif log_ok:
            mod_status = "KERNEL_AUDITED"
        else:
            mod_status = "INDEXED"

        has_md = False
        for candidate_dir in [
            path.parent,
            BEWEISE / "docs/module",
            BEWEISE / "docs/mathverify-nachweise",
            BEWEISE / "forschung/riemann/prim-inversion",
            BEWEISE / "forschung/ssz/phasemodelle/v25",
            BEWEISE / "forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN",
        ]:
            if candidate_dir.exists() and any(stem.lower() in f.name.lower() for f in candidate_dir.glob("*.md")):
                has_md = True
                break

        decl_count = 0
        for m in DECL_RE.finditer(src):
            name = m.group("name")
            kind = m.group("kind")
            is_priv = bool(m.group("priv"))
            line_no = src.count("\n", 0, m.start()) + 1
            full_name = f"{ns}.{name}" if ns and "." not in name else name
            did = stable_id(rel, name, line_no)
            sig = extract_sig(lines, line_no - 1)
            log_ax = log_axioms.get(full_name)
            if log_ax is None:
                log_ax = log_axioms.get(name)
            ax = log_ax
            axioms_evidence = "compile-log" if log_ax is not None else None

            decl_obj = {
                "id": did,
                "name": name,
                "fullName": full_name,
                "kind": kind,
                "private": is_priv,
                "domain": domain,
                "file": rel,
                "line": line_no,
                "sha256": fhash[:16],
                "fullSourceSha256": fhash,
                "commit": short_commit,
                "url": f"https://github.com/error-wtf/beweise/blob/{commit}/{rel}#L{line_no}",
                "signature": sig,
                "status": mod_status,
                "axioms": ax,
                "axiomsEvidence": axioms_evidence,
                "hasDoc": has_md,
                "docScope": "module" if has_md else None,
                "deps": [],
            }
            all_decls_raw.append((decl_obj, src[m.start():min(len(src), m.start() + 2500)]))
            name_to_ids[name].append(did)
            kind_counts[kind] += 1
            status_counts[mod_status] += 1
            decl_count += 1

        modules_out.append({
            "file": rel,
            "stem": stem,
            "namespace": ns,
            "domain": domain,
            "status": mod_status,
            "sha256": fhash[:16],
            "fullSourceSha256": fhash,
            "url": f"https://github.com/error-wtf/beweise/blob/{commit}/{rel}",
            "hasDoc": has_md,
            "hasCompileLog": log_path.exists(),
            "declarations": decl_count,
            "axiomsAudited": len(log_axioms) // 2 if log_axioms else 0,
        })

    # Second pass: real declaration-level reference edges (bounded & fast)
    # Build lookup of unique theorem/lemma names >= 8 chars to avoid false positives on short names
    lookup_names = [n for n, ids in name_to_ids.items() if len(ids) == 1 and len(n) >= 8]
    lookup_set = set(lookup_names)
    token_re = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
    edge_count = 0
    for decl_obj, body in all_decls_raw:
        refs = []
        seen = {decl_obj["id"]}
        for tok in token_re.findall(body):
            if tok in lookup_set and tok != decl_obj["name"]:
                tid = name_to_ids[tok][0]
                if tid not in seen:
                    seen.add(tid)
                    refs.append(tid)
                    if len(refs) >= 12:
                        break
        decl_obj["deps"] = refs
        edge_count += len(refs)
        domain_buckets[decl_obj["domain"]].append(decl_obj)

    # Write domain bundles
    domain_summary = {}
    for dom, items in sorted(domain_buckets.items()):
        (OUT / "domains" / f"{dom}.json").write_text(
            json.dumps({"domain": dom, "count": len(items), "items": items}, ensure_ascii=False, separators=(",", ":")),
            encoding="utf-8",
        )
        domain_summary[dom] = {
            "declarations": len(items),
            "thm_lemma": sum(1 for x in items if x["kind"] in ("theorem", "lemma")),
            "nanoda": sum(1 for x in items if x["status"] == "STRENG_NANODA"),
            "kernel_audited": sum(1 for x in items if x["status"] == "KERNEL_AUDITED"),
            "open_gate": sum(1 for x in items if x["status"] == "OPEN_GATE"),
            "documented": 0,  # no declaration-level documentation is inferred from module files
            "inDocumentedModules": sum(1 for x in items if x["hasDoc"]),
        }

    # Write modules index
    (OUT / "modules.json").write_text(
        json.dumps({"commit": commit, "count": len(modules_out), "modules": modules_out}, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )

    # Open obligations (strictly honest!)
    open_obligations = [
        {
            "id": "rh-producer",
            "domain": "rh",
            "title": "Unbedingter arithmetischer RH-Producer & RiemannHypothesis",
            "statement": "∀ ε ∈ (0,1/2), ∃ C, ∀ X ≥ 1: -C·X^(-1/2+ε) ≤ elemT X",
            "status": "OPEN",
            "notes": "A11DirectClosure.riemannHypothesis_of_elem_producer und ElemArithmeticReduction.riemannHypothesis_of_mertensHarm_bound sind frisch kompiliert und axiomgeprüft. Beide bleiben bedingte Reduktionen. Die gewichtete Mertens-Schranke ist klassisch zu RH äquivalent; aus RH folgt über sie auch der elemT-Producer. Eine schwächere unabhängige Producer-Formulierung ist nicht etabliert.",
        },
        {
            "id": "rh-a11-direct",
            "domain": "rh",
            "title": "A11-DIRECT: analytischer Consumer",
            "statement": "Producer → holomorphe Produktidentität → Mathlibs RiemannHypothesis",
            "status": "CLOSED_CONDITIONAL",
            "notes": "Die analytische Kette ist unter ihrer expliziten Producer-Voraussetzung geschlossen. Das ist kein unbedingter RH-Beweis.",
        },
        {
            "id": "rh-poisson-fourier",
            "domain": "rh",
            "title": "Separate Poisson–Fourier–Mellin-Kette",
            "statement": "Poisson-Summation, Fourier-Inversion und Mellin-Fortsetzung für den kanonischen Kern",
            "status": "OPEN",
            "notes": "Dieser separate Zweig ist von der geschlossenen elementaren A11-DIRECT-Kette zu unterscheiden und bleibt offen.",
        },
        {
            "id": "m1-t09-cap-deficit",
            "domain": "ssz-m1",
            "title": "M1 / T09: CAP-DEFICIT, obere Feldschranke, Straffheit & FinitePlateauTarget",
            "statement": "E* - (W₂(p, y) + W₄(p, y)) ≤ C · c (0 < c ≤ exp(y))",
            "status": "OPEN",
            "notes": "8/9 analytische M1-Zieltypen bewiesen. Stand V31 (docs/ssz-v31): saturation_iff_barrier beweist, dass eine Sättigung bei endlicher Ladung genau dann vorliegt, wenn ein B>0 mit E* − (W₂ + W₄) ≤ B·√δ für alle Profile existiert (δ = Quotient der linear majorisierten Materieenergie durch J); finitePlateauTarget_iff zerlegt FinitePlateauTarget zusätzlich in die Existenz von Minimierern unterhalb E*. Sättigungsschranke und Minimiererexistenz bleiben offen; die Identifikation mit der radialen Kapazität ist analytischer Entwurf. Die ältere Reduktion über M1PlateauGravityReduction.lean bleibt unverändert bestehen.",
        },
        {
            "id": "v26-clock-selection",
            "domain": "ssz-v26-v27",
            "title": "V26/V27: Unabhängige physikalische Selektion von D_in = sech η",
            "statement": "Physikalische Auszeichnung von sech η sowie von τ, N, m ohne Zirkularität",
            "status": "OPEN",
            "notes": "ClockSelectionNoGo.lean beweist die Nicht-Eindeutigkeit allein aus Standardaxiomen (Gegenfamilie D_λ).",
        },
        {
            "id": "ssz-dynamic-metric",
            "domain": "ssz-versions",
            "title": "Gemeinsame dynamische 3D-Raumzeitmetrik inkl. nichtstationärer Rotation",
            "statement": "Konsistente 4D-Metrik, Euler-/Coriolis-/Zentrifugalterme und Uhrenraten",
            "status": "OPEN",
            "notes": "Reine Uhrenratenfunktion allein bestimmt keine vollständige 4D-Metrik.",
        },
    ]
    (OUT / "open-obligations.json").write_text(
        json.dumps({"commit": commit, "items": open_obligations}, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # Coverage audit
    total_decls = len(all_decls_raw)
    total_thm = sum(kind_counts[k] for k in ("theorem", "lemma"))
    module_doc_decls = sum(1 for d, _ in all_decls_raw if d["hasDoc"])
    coverage = {
        "commit": commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "totalLeanFiles": len(lean_paths),
        "totalDeclarations": total_decls,
        "totalTheoremsAndLemmas": total_thm,
        "totalDependencyEdges": edge_count,
        "documentedDeclarations": 0,
        "documentedRatio": 0.0,
        "declarationsInDocumentedModules": module_doc_decls,
        "byDomain": domain_summary,
        "note": "Modul-Doku wird nicht als deklarationsbezogene Erklärung gezählt. Importbeziehungen werden nicht als Theoremabhängigkeiten gezählt; deps enthält ausschließlich eindeutige syntaktische Deklarationsreferenzen.",
    }
    (OUT / "coverage-audit.json").write_text(
        json.dumps(coverage, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # Top-level manifest (strictly separating receipt numbers from indexed counts)
    receipt_numbers = quittung.get("zahlen", {})

    # Derived beweisversuche audit counts: theorem/lemma declarations whose
    # module has a successful declaration-level compile log (status
    # KERNEL_AUDITED) under each beweisversuche directory, plus the module count
    # and the actual `sorry` occurrences in those sources.  This replaces the
    # former hardcoded numbers so the manifest cannot silently drift.
    beweisversuche_audited: dict[str, dict] = {}
    for key, prefix in BEWEISVERSUCHE_DIRS.items():
        module_files = [
            p.relative_to(BEWEISE).as_posix()
            for p in lean_paths
            if p.relative_to(BEWEISE).as_posix().startswith(prefix)
        ]
        audited_theorems = sum(
            1
            for decl, _ in all_decls_raw
            if decl["file"].startswith(prefix)
            and decl["kind"] in ("theorem", "lemma")
            and decl["status"] == "KERNEL_AUDITED"
        )
        beweisversuche_audited[key] = {
            "modules": len(module_files),
            "theorems": audited_theorems,
            "sorry": sum(file_sorry_counts.get(rel, 0) for rel in module_files),
            "basis": (
                "Derived from indexed theorem/lemma declarations in modules with a "
                f"successful compile log (status KERNEL_AUDITED) under {prefix}; "
                "sorry counts actual `sorry` tokens in those sources after stripping "
                "comments and string literals."
            ),
        }

    manifest = {
        "sourceRepo": "https://github.com/error-wtf/beweise",
        "commit": commit,
        "shortCommit": short_commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "replayReceipt": {
            "modules": receipt_numbers.get("module"),
            "groups": receipt_numbers.get("gruppen"),
            "nanodaTheorems": receipt_numbers.get("nanoda"),
            "intentionallyRedGates": receipt_numbers.get("tore"),
            "completedAt": quittung.get("beendet_utc"),
            "failedChecks": len(quittung.get("fehlgeschlagen", [])),
        },
        "beweisversucheAudited": beweisversuche_audited,
        "indexed": {
            "leanFiles": len(lean_paths),
            "declarations": total_decls,
            "theoremsAndLemmas": total_thm,
            "dependencyEdges": edge_count,
            "byKind": dict(sorted(kind_counts.items())),
            "byStatus": dict(sorted(status_counts.items())),
            "byDomain": domain_summary,
        },
        "openObligationsCount": len(open_obligations),
    }
    (OUT / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    print(
        f"PROOF_ATLAS_BUILT commit={short_commit} lean_files={len(lean_paths)} "
        f"decls={total_decls} thm_lemma={total_thm} edges={edge_count} domains={len(domain_buckets)}"
    )


def candidate_main(output: Path) -> None:
    """Build a separate full-tree lexical candidate without touching production."""
    production = OUT
    out = output.resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit("candidate output must be fresh/empty; refusing to mix revisions")
    out.mkdir(parents=True, exist_ok=True)
    (out / "domains").mkdir(parents=True, exist_ok=True)

    commit = get_commit(BEWEISE)
    short_commit = commit[:7]
    quittung = json.loads((BEWEISE / "forschung/belege/quittung.json").read_text(encoding="utf-8"))
    mod_reg = json.loads((BEWEISE / "forschung/module.json").read_text(encoding="utf-8"))
    register_list = json.loads((BEWEISE / "register/eigene-lean-dateien.json").read_text(encoding="utf-8"))
    register = {entry["path"]: entry for entry in register_list}
    curation = {}
    for path in sorted((production / "curation").glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        curation[record["id"]] = record

    receipt_by_key: dict[tuple[str, str], list[dict]] = defaultdict(list)
    receipt_stems = set()
    q_mods_raw = quittung.get("module", {})
    q_entries = q_mods_raw if isinstance(q_mods_raw, list) else list(q_mods_raw.values())
    for entry in q_entries:
        if not isinstance(entry, dict):
            continue
        stem = entry.get("modul") or entry.get("name") or ""
        if stem:
            receipt_stems.add(stem)
        if entry.get("pfad") and entry.get("source_sha256"):
            receipt_by_key[(entry["pfad"], entry["source_sha256"])].append(entry)
    registry_stems = set()
    open_gate_stems = set()
    for group in mod_reg.get("gruppen", []):
        for entry in group.get("module", []):
            stem = entry if isinstance(entry, str) else (entry.get("modul") or entry.get("name") or "")
            if stem:
                registry_stems.add(stem)
        for entry in group.get("tore", []):
            stem = entry if isinstance(entry, str) else (entry.get("modul") or entry.get("name") or "")
            if stem:
                open_gate_stems.add(stem)

    lean_paths = tracked_lean_paths(BEWEISE)
    modules_out: list[dict] = []
    domain_buckets: dict[str, list[dict]] = defaultdict(list)
    name_to_ids: dict[str, list[str]] = defaultdict(list)
    all_decls_raw: list[tuple[dict, str]] = []
    legacy_exclusions: list[dict] = []
    kind_counts: dict[str, int] = defaultdict(int)
    status_counts: dict[str, int] = defaultdict(int)
    file_sorry_counts: dict[str, int] = {}
    external_lexical_occurrences = 0
    research_file_count = 0

    for path in lean_paths:
        rel = path.relative_to(BEWEISE).as_posix()
        stem = path.stem
        domain = classify_domain(rel)
        fhash = sha256_file(path)
        src = path.read_text(encoding="utf-8", errors="replace")
        lines = src.splitlines()
        classification = classify_research(rel, register.get(rel))
        research_candidate = classification["researchCandidate"]
        if research_candidate:
            research_file_count += 1
            file_sorry_counts[rel] = count_sorry_tokens(src)
        rows, exclusions, mask_status = candidate_declaration_rows(rel, src)
        namespaces, namespace_warnings = candidate_namespaces(src, rows)
        for exclusion in exclusions:
            exclusion.update({
                "researchCandidate": research_candidate,
                "researchClass": classification["researchClass"],
                "curationConflict": exclusion["legacyId"] in curation,
            })
        legacy_exclusions.extend(exclusions)
        if not research_candidate:
            external_lexical_occurrences += len(rows)

        log_path = path.with_suffix(".compile.log")
        log = parse_compile_log_evidence(log_path)
        log_hash_matches = bool(log["present"] and log["sourceSha256"] == fhash)
        log_accepted = bool(log["ok"] and log_hash_matches)
        receipts = receipt_by_key.get((rel, fhash), [])
        receipt_statuses = sorted({entry.get("status", "UNKNOWN") for entry in receipts})
        if receipts:
            mod_status = receipt_statuses[0] if len(receipt_statuses) == 1 else "MIXED_RECEIPT_STATUSES_REVIEW"
            status_basis = "exact-path-sha256-receipt"
        elif log_accepted:
            mod_status = "KERNEL_AUDITED"
            status_basis = "adjacent-compile-log-exact-source-sha256"
        else:
            mod_status = "INDEXED"
            status_basis = "lexical-only-no-exact-verification-evidence"
        has_md = module_has_documentation(path, stem)
        stem_only = stem in registry_stems or stem in receipt_stems

        for index, row in enumerate(rows):
            if not research_candidate:
                continue
            name = row["name"]
            kind = row["kind"]
            line_no = row["line"]
            namespace = namespaces[index]
            full_name = f"{namespace}.{name}" if namespace else name
            did = stable_id(rel, row["_idName"], line_no)
            log_ax = log["fullAxioms"].get(full_name) if log_accepted else None
            decl_obj = {
                "id": did,
                "name": name,
                "fullName": full_name,
                "kind": kind,
                "private": row["private"],
                "modifiers": row["modifiers"],
                "domain": domain,
                "file": rel,
                "line": line_no,
                "sourceOffset": row["offset"],
                "sha256": fhash[:16],
                "fullSourceSha256": fhash,
                "commit": short_commit,
                "url": f"https://github.com/error-wtf/beweise/blob/{commit}/{rel}#L{line_no}",
                "signature": extract_sig(lines, line_no - 1),
                "status": mod_status,
                "statusBasis": status_basis,
                "statusScope": "module-evidence-not-declaration-curation",
                "axioms": log_ax,
                "axiomsEvidence": "compile-log" if log_ax is not None else None,
                "axiomsEvidenceBasis": "exact-path-sha256" if log_ax is not None else None,
                "hasDoc": has_md,
                "docScope": "module" if has_md else None,
                "deps": [],
                "researchCandidate": True,
                "researchClass": classification["researchClass"],
                "authorshipStatus": classification["authorshipStatus"],
                "authorshipReviewRequired": classification["authorshipReviewRequired"],
                "extractionBasis": "masked-lexical-candidate-not-elaborated-environment",
                "legacyId": did if row["_legacyName"] is not None else None,
                "legacyName": row["_legacyName"],
                "idBasis": row["_idBasis"],
                "hasAttribute": row["hasAttribute"],
                "anonymous": row["anonymous"],
            }
            body = src[row["offset"]:min(len(src), row["offset"] + 2500)]
            all_decls_raw.append((decl_obj, body))
            name_to_ids[name].append(did)
            kind_counts[kind] += 1
            status_counts[mod_status] += 1

        modules_out.append({
            "file": rel,
            "stem": stem,
            "namespace": namespaces[0] if namespaces else "",
            "namespaces": sorted({namespace for namespace in namespaces if namespace}),
            "namespaceWarnings": namespace_warnings,
            "domain": domain,
            "status": mod_status,
            "statusBasis": status_basis,
            "statusScope": "module-evidence-not-declaration-curation",
            "sha256": fhash[:16],
            "fullSourceSha256": fhash,
            "url": f"https://github.com/error-wtf/beweise/blob/{commit}/{rel}",
            "hasDoc": has_md,
            "hasCompileLog": log["present"],
            "compileLog": {
                "present": log["present"],
                "ok": log["ok"],
                "sourceSha256": log["sourceSha256"],
                "sourceHashMatches": log_hash_matches,
                "acceptedForCandidateStatus": log_accepted,
            },
            "replayReceiptIds": [entry.get("id") for entry in receipts],
            "replayStatusesAtExactPathAndHash": receipt_statuses,
            "stemOnlyEvidenceNotTransferred": bool(stem_only and not receipts),
            "openGateStemMatchRequiresExactEvidence": stem in open_gate_stems,
            "declarations": len(rows),
            "declarationItemsIncluded": research_candidate,
            "legacyRegexDeclarationCount": len(legacy_declaration_rows(src)),
            "legacyExcludedDeclarationCount": len(exclusions),
            "lexicalMaskStatus": mask_status,
            "researchCandidate": research_candidate,
            "researchClass": classification["researchClass"],
            "authorshipStatus": classification["authorshipStatus"],
            "authorshipReviewRequired": classification["authorshipReviewRequired"],
            "evidence": classification["evidence"],
        })

    lookup_names = [name for name, ids in name_to_ids.items() if len(ids) == 1 and len(name) >= 8]
    lookup_set = set(lookup_names)
    token_re = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
    edge_count = 0
    for decl_obj, body in all_decls_raw:
        refs = []
        seen = {decl_obj["id"]}
        for token in token_re.findall(body):
            if token in lookup_set and token != decl_obj["name"]:
                target = name_to_ids[token][0]
                if target not in seen:
                    seen.add(target)
                    refs.append(target)
                    if len(refs) >= 12:
                        break
        decl_obj["deps"] = refs
        decl_obj["depEvidence"] = "unique-syntactic-lexical-reference-not-kernel-dependency"
        edge_count += len(refs)
        domain_buckets[decl_obj["domain"]].append(decl_obj)

    domain_summary = {}
    for domain, items in sorted(domain_buckets.items()):
        (out / "domains" / f"{domain}.json").write_text(
            json.dumps({"domain": domain, "count": len(items), "items": items}, ensure_ascii=False, separators=(",", ":")),
            encoding="utf-8",
        )
        domain_summary[domain] = {
            "declarations": len(items),
            "thm_lemma": sum(1 for item in items if item["kind"] in ("theorem", "lemma")),
            "nanoda": sum(1 for item in items if item["status"] == "STRENG_NANODA"),
            "kernel_audited": sum(1 for item in items if item["status"] == "KERNEL_AUDITED"),
            "open_gate": sum(1 for item in items if item["status"] in ("OPEN_GATE", "OFFEN_ERWARTET_ROT")),
            "documented": 0,
            "inDocumentedModules": sum(1 for item in items if item["hasDoc"]),
        }

    (out / "modules.json").write_text(json.dumps({
        "commit": commit,
        "count": len(modules_out),
        "researchCandidateCount": research_file_count,
        "externalReferenceCount": len(modules_out) - research_file_count,
        "scope": "all tracked modules; declaration items only for research candidates; external references remain separate",
        "modules": modules_out,
    }, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    (out / "legacy-exclusions.json").write_text(json.dumps({
        "commit": commit,
        "count": len(legacy_exclusions),
        "curationConflictCount": sum(1 for item in legacy_exclusions if item["curationConflict"]),
        "items": legacy_exclusions,
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    old_declarations = {}
    for path in sorted((production / "domains").glob("*.json")):
        payload = json.loads(path.read_text(encoding="utf-8"))
        for item in payload.get("items", []):
            old_declarations[item["id"]] = item
    candidate_declarations = {item["id"]: item for item, _body in all_decls_raw}
    if len(candidate_declarations) != len(all_decls_raw):
        raise SystemExit("duplicate candidate declaration IDs; refusing reconciliation")
    legacy_id_items = [
        {
            "id": did,
            "name": item.get("name"),
            "fullName": item.get("fullName"),
            "kind": item.get("kind"),
            "file": item.get("file"),
            "line": item.get("line"),
            "fullSourceSha256": item.get("fullSourceSha256"),
        }
        for did, item in sorted(old_declarations.items())
    ]
    (out / "legacy-id-inventory.json").write_text(json.dumps({
        "sourceCommit": commit,
        "count": len(legacy_id_items),
        "scope": "preserved production ID/hash reference for durable candidate reconciliation",
        "items": legacy_id_items,
    }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    old_ids = set(old_declarations)
    candidate_ids = set(candidate_declarations)
    exclusion_ids = {item["legacyId"] for item in legacy_exclusions}
    missing_legacy = sorted(old_ids - candidate_ids - exclusion_ids)
    curation_reconciliation = []
    for did, record in sorted(curation.items()):
        candidate = candidate_declarations.get(did)
        curation_reconciliation.append({
            "id": did,
            "candidatePresent": candidate is not None,
            "expectedFullSourceSha256": record.get("fullSourceSha256"),
            "candidateFullSourceSha256": candidate.get("fullSourceSha256") if candidate else None,
            "hashMatch": bool(candidate and candidate.get("fullSourceSha256") == record.get("fullSourceSha256")),
        })
    reconciliation = {
        "schemaVersion": 1,
        "sourceCommit": commit,
        "legacyDeclarationCount": len(old_ids),
        "candidateDeclarationCount": len(candidate_ids),
        "preservedLegacyIdCount": len(old_ids & candidate_ids),
        "excludedLegacyIdCount": len(old_ids & exclusion_ids),
        "newCandidateIdCount": len(candidate_ids - old_ids),
        "missingLegacyIds": missing_legacy,
        "legacyCommentOrStringExclusions": sorted(old_ids & exclusion_ids),
        "curationRecords": len(curation),
        "curationHashMismatchIds": [row["id"] for row in curation_reconciliation if not row["hashMatch"]],
        "curation": curation_reconciliation,
        "ok": not missing_legacy and all(row["hashMatch"] for row in curation_reconciliation),
        "scope": "ID/hash reconciliation only; candidate status and lexical extraction are not production curation or elaborated verification",
    }
    (out / "id-reconciliation.json").write_text(json.dumps(reconciliation, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if not reconciliation["ok"]:
        raise SystemExit("candidate ID/curation reconciliation failed; see id-reconciliation.json")

    total_decls = len(all_decls_raw)
    total_thm = sum(kind_counts[kind] for kind in ("theorem", "lemma"))
    coverage = {
        "commit": commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "mode": "full-tree-lexical-candidate",
        "totalTrackedLeanFiles": len(lean_paths),
        "researchCandidateLeanFiles": research_file_count,
        "externalReferenceLeanFiles": len(lean_paths) - research_file_count,
        "totalDeclarations": total_decls,
        "totalTheoremsAndLemmas": total_thm,
        "externalLexicalOccurrencesNotInDomainBundles": external_lexical_occurrences,
        "totalDependencyEdges": edge_count,
        "documentedDeclarations": 0,
        "documentedRatio": 0.0,
        "declarationsInDocumentedModules": sum(1 for item, _body in all_decls_raw if item["hasDoc"]),
        "elaboratedCompleteTotal": None,
        "verifiedOwnCompleteTotal": None,
        "byDomain": domain_summary,
        "note": "Masked lexical lower bound for research candidates. External modules are counted separately. No declaration is promoted to curated, own-verified, or fully elaborated by this candidate run.",
    }
    (out / "coverage-audit.json").write_text(json.dumps(coverage, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    receipt_numbers = quittung.get("zahlen", {})
    manifest = {
        "sourceRepo": "https://github.com/error-wtf/beweise",
        "commit": commit,
        "shortCommit": short_commit,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "mode": "full-tree-lexical-candidate-not-production",
        "inputs": {
            "generatorSha256": sha256_file(Path(__file__)),
            "lexicalInventorySha256": sha256_file(Path(__file__).with_name("repository_inventory.py")),
            "researchRegisterSha256": sha256_file(BEWEISE / "register/eigene-lean-dateien.json"),
            "replayReceiptSha256": sha256_file(BEWEISE / "forschung/belege/quittung.json"),
        },
        "replayReceipt": {
            "modules": receipt_numbers.get("module"),
            "groups": receipt_numbers.get("gruppen"),
            "nanodaTheorems": receipt_numbers.get("nanoda"),
            "intentionallyRedGates": receipt_numbers.get("tore"),
            "completedAt": quittung.get("beendet_utc"),
            "failedChecks": len(quittung.get("fehlgeschlagen", [])),
            "scope": "receipt totals only; not candidate declaration totals",
        },
        "repositoryCoverage": {
            "trackedLeanFiles": len(lean_paths),
            "researchCandidateFiles": research_file_count,
            "externalReferenceFiles": len(lean_paths) - research_file_count,
            "externalLexicalOccurrencesNotInDomainBundles": external_lexical_occurrences,
            "allRefsInventoriedSeparately": True,
        },
        "indexed": {
            "scope": "research-candidate masked lexical occurrences; not verified own total",
            "leanFiles": research_file_count,
            "declarations": total_decls,
            "theoremsAndLemmas": total_thm,
            "dependencyEdges": edge_count,
            "byKind": dict(sorted(kind_counts.items())),
            "byStatus": dict(sorted(status_counts.items())),
            "byDomain": domain_summary,
        },
        "statusRule": "Only exact path+SHA-256 receipts or adjacent ENDE 0 logs with QUELLE equal to the current source hash affect status. Stem-only matches and stale logs are not transferred.",
        "idReconciliation": {key: value for key, value in reconciliation.items() if key != "curation"},
        "elaboratedCompleteTotal": None,
        "verifiedOwnCompleteTotal": None,
    }
    (out / "manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"PROOF_ATLAS_CANDIDATE_BUILT commit={short_commit} tracked_files={len(lean_paths)} "
        f"research_files={research_file_count} decls={total_decls} thm_lemma={total_thm} "
        f"legacy_preserved={reconciliation['preservedLegacyIdCount']} "
        f"legacy_excluded={reconciliation['excludedLegacyIdCount']} new={reconciliation['newCandidateIdCount']} "
        f"curation_hash_ok={not reconciliation['curationHashMismatchIds']} out={out}"
    )


def main() -> None:
    """Default remains the legacy production build for existing coverage checks."""
    legacy_main()


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("legacy", "candidate"), default="legacy")
    parser.add_argument("--output", type=Path, help="fresh output directory required in candidate mode")
    args = parser.parse_args()
    if args.mode == "candidate":
        if args.output is None:
            parser.error("--output is required in candidate mode")
        candidate_main(args.output if args.output.is_absolute() else PORTAL / args.output)
    else:
        if args.output is not None:
            parser.error("--output is only supported in candidate mode; legacy uses data/proof-atlas")
        legacy_main()
