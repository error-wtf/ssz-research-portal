#!/usr/bin/env python3
"""Compute the exact full-coverage set difference and conservative progress counts.

Usage: python3 scripts/audit_full_coverage.py OUT_DIR

ALL_DECLARATIONS comes from every domain bundle. COMPLETED requires a 14/14
queue item and a matching publicEvidence content hash. Browser-tested counts
only versioned ok QA reports that contain actual browser/interaction checks.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
ATLAS = ROOT / "data/proof-atlas"
DOMAINS = ["rh", "ssz-core", "ssz-m1", "ssz-v26-v27", "ssz-versions", "mathverify", "other"]
BROWSER_RE = re.compile(r"viz|player|mobile|browser|preset|slider|interaktion|chromium|click", re.I)


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def report_paths(value, found=None):
    if found is None:
        found = set()
    if isinstance(value, dict):
        path = value.get("path")
        if isinstance(path, str) and path.endswith("report.json"):
            found.add(path)
        evidence_dir = value.get("evidenceDir")
        if isinstance(evidence_dir, str) and evidence_dir:
            found.add(evidence_dir.rstrip("/") + "/report.json")
        for child in value.values():
            report_paths(child, found)
    elif isinstance(value, list):
        for child in value:
            report_paths(child, found)
    return found


def main() -> int:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    declarations = []
    for domain in DOMAINS:
        payload = load(ATLAS / "domains" / f"{domain}.json")
        for item in payload["items"]:
            declarations.append((domain, item))
    all_ids = [item["id"] for _, item in declarations]
    assert len(all_ids) == len(set(all_ids)), "duplicate declaration IDs across domains"
    queue = load(ATLAS / "queue-items.json")
    items = queue["items"]
    assert len(items) == len(all_ids)
    by_id = {item["id"]: item for item in items}
    assert set(by_id) == set(all_ids)
    work = load(ATLAS / "work-queue.json")
    curation_index = load(ATLAS / "curation-index.json")

    # Content-addressed index of real QA reports. A hash mentioned in a note
    # counts only if the referenced report exists and passes browser checks.
    report_index = {}
    for path in sorted((ATLAS / "qa").rglob("report.json")):
        try:
            report = load(path)
        except (json.JSONDecodeError, UnicodeError):
            continue
        digest = sha(path)
        report_index[digest] = (path, report)

    public_valid = {}
    public_errors = []
    for did in all_ids:
        record_path = ATLAS / "curation" / f"{did}.json"
        if not record_path.is_file():
            continue
        record = load(record_path)
        evidence = record.get("publicEvidence")
        detail = record.get("detailPage") or {}
        page = ROOT / str(detail.get("path", ""))
        valid = bool(
            isinstance(evidence, dict) and evidence.get("httpStatus") == 200
            and isinstance(evidence.get("url"), str)
            and evidence["url"].startswith("https://error-wtf.github.io/ssz-research-portal/")
            and page.is_file() and evidence.get("contentSha256") == sha(page)
            and evidence.get("sourceHash") == by_id[did].get("sourceHash")
        )
        public_valid[did] = valid
        if by_id[did].get("fields", {}).get("publicly_reachable") and not valid:
            public_errors.append(did)

    completed = []
    completion_errors = []
    for did in all_ids:
        item = by_id[did]
        flags = item.get("fields", {})
        strict = bool(item.get("complete") and len(flags) == 14 and all(flags.values()) and public_valid.get(did))
        if strict:
            completed.append(did)
        if item.get("complete") and not strict:
            completion_errors.append(did)
    completed_set = set(completed)
    missing = [did for did in all_ids if did not in completed_set]

    browser_tested = []
    browser_reports = {}
    for did in completed:
        record_path = ATLAS / "curation" / f"{did}.json"
        if not record_path.is_file():
            continue
        record = load(record_path)
        candidates = {}
        for rel in sorted(report_paths(record)):
            path = ROOT / rel
            if not path.is_file():
                continue
            try:
                candidates[rel] = (path, load(path))
            except (json.JSONDecodeError, UnicodeError):
                continue
        mentioned_hashes = set(re.findall(r"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])",
                                          json.dumps(record, ensure_ascii=False)))
        for digest in mentioned_hashes:
            if digest not in report_index:
                continue
            path, report = report_index[digest]
            rel = str(path.relative_to(ROOT))
            candidates[rel] = (path, report)
        good = []
        for rel, (path, report) in sorted(candidates.items()):
            checks = report.get("checks") or []
            browser_checks = [c for c in checks if isinstance(c, dict) and BROWSER_RE.search(str(c.get("name", "")))]
            if report.get("ok") is True and browser_checks and all(c.get("ok") is True for c in browser_checks):
                good.append({"path": rel, "sha256": sha(path), "browserChecks": len(browser_checks)})
        if good:
            browser_tested.append(did)
            browser_reports[did] = good
    browser_gap = [did for did in completed if did not in set(browser_tested)]

    def count(flag):
        return sum(1 for item in items if item.get("fields", {}).get(flag) is True)

    progress = {
        "Gesamtbestand": len(all_ids),
        "Individuell erklärt": count("explanation_present"),
        "Vollständig hergeleitet": count("derivation_complete"),
        "Individuell visualisiert": count("visualization"),
        "Mathematisch gegengeprüft": count("derivation_verified"),
        "Interaktionen im Browser geprüft": len(browser_tested),
        "Öffentlich verifiziert": count("publicly_reachable"),
        "Vollständig abgeschlossen": len(completed),
        "Noch vollständig aufzuarbeiten": len(missing),
    }
    coverage = {
        "schemaVersion": 1,
        "sourceCommit": work.get("sourceCommit"),
        "generatedFrom": "domain bundles + queue-items + curation publicEvidence + versioned QA reports",
        "progress": progress,
        "allDeclarationCount": len(all_ids),
        "completedDeclarationCount": len(completed),
        "missingDeclarationCount": len(missing),
        "completedDeclarationIds": completed,
        "browserTestedDeclarationIds": browser_tested,
        "browserEvidence": browser_reports,
        "browserEvidenceGapIds": browser_gap,
        "browserEvidenceGapCount": len(browser_gap),
        "browserCountBasis": "Conservative: only completed declarations with a versioned ok report containing passing browser/interaction checks, found by path or exact report SHA-256; notes without a matching real report are not counted.",
        "publicEvidenceErrors": public_errors,
        "completionErrors": completion_errors,
        "queueFieldTotals": work.get("fieldTotals"),
        "curationRecords": len(curation_index.get("items", [])),
        "genericPlayersNotCounted": work.get("genericPlaceholderCounts"),
        "ok": not public_errors and not completion_errors and len(completed) + len(missing) == len(all_ids),
        "fullCoverageAccepted": not public_errors and not completion_errors and not missing and not browser_gap,
    }
    (out / "coverage.json").write_text(json.dumps(coverage, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    missing_payload = {
        "schemaVersion": 1,
        "sourceCommit": work.get("sourceCommit"),
        "allDeclarationCount": len(all_ids),
        "completedDeclarationCount": len(completed),
        "missingDeclarationCount": len(missing),
        "setDefinition": "MISSING_DECLARATIONS = ALL_DECLARATIONS - COMPLETED_DECLARATIONS; COMPLETED requires strict 14/14 and valid publicEvidence",
        "missingDeclarationIds": missing,
        "browserEvidenceGapCount": len(browser_gap),
        "browserEvidenceGapIds": browser_gap,
        "fullCoverageAccepted": coverage["fullCoverageAccepted"],
    }
    (out / "missing-declarations.json").write_text(json.dumps(missing_payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"ok": coverage["ok"], "fullCoverageAccepted": coverage["fullCoverageAccepted"],
                      "progress": progress, "browserEvidenceGapCount": len(browser_gap),
                      "publicEvidenceErrors": public_errors, "completionErrors": completion_errors,
                      "coverage": str(out / "coverage.json"), "missing": str(out / "missing-declarations.json")},
                     ensure_ascii=False, indent=2))
    return 0 if coverage["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
