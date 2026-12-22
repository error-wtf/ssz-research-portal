#!/usr/bin/env python3
"""Fresh-build and integration validation for the separate atlas candidate."""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CANDIDATE = ROOT / "data/proof-atlas/candidate-main-0bf3722"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def without_generated_at(path: Path):
    value = load(path)
    if isinstance(value, dict):
        value.pop("generatedAt", None)
    return value


def main() -> int:
    checks = []

    def check(name: str, ok: bool, evidence) -> None:
        checks.append({"check": name, "ok": bool(ok), "evidence": evidence})

    for script in ("test_build_proof_atlas.py", "test_proof_atlas_candidate.py"):
        result = subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / script)], cwd=ROOT, capture_output=True, text=True)
        check(script, result.returncode == 0, {"exitCode": result.returncode, "stderrTail": result.stderr[-1000:]})
    legacy = subprocess.run([sys.executable, "-B", "scripts/check_source_coverage.py", "--check"], cwd=ROOT, capture_output=True, text=True)
    check("legacy-production-unchanged", legacy.returncode == 0 and "SOURCE_COVERAGE CURRENT" in legacy.stdout and "CHANGED_EXISTING 0" in legacy.stdout, {"exitCode": legacy.returncode, "sourceCoverageCurrent": "SOURCE_COVERAGE CURRENT" in legacy.stdout})

    comparisons = []
    with tempfile.TemporaryDirectory(prefix="atlas-candidate-validation-") as temporary:
        fresh = Path(temporary) / "candidate"
        result = subprocess.run(
            [sys.executable, "-B", "scripts/build_proof_atlas.py", "--mode", "candidate", "--output", str(fresh)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        check("fresh-candidate-build", result.returncode == 0, {"exitCode": result.returncode, "stderrTail": result.stderr[-1000:]})
        if result.returncode == 0:
            fresh_files = sorted(path for path in fresh.rglob("*") if path.is_file())
            for fresh_path in fresh_files:
                rel = fresh_path.relative_to(fresh)
                actual_path = CANDIDATE / rel
                exists = actual_path.is_file()
                if not exists:
                    comparisons.append({"file": rel.as_posix(), "ok": False, "reason": "missing"})
                    continue
                if rel.as_posix() in ("manifest.json", "coverage-audit.json"):
                    equal = without_generated_at(actual_path) == without_generated_at(fresh_path)
                else:
                    equal = actual_path.read_bytes() == fresh_path.read_bytes()
                comparisons.append({
                    "file": rel.as_posix(),
                    "ok": equal,
                    "actualSha256": sha(actual_path),
                    "freshSha256": sha(fresh_path),
                    "comparison": "json-without-generatedAt" if rel.as_posix() in ("manifest.json", "coverage-audit.json") else "byte-identical",
                })
    check("fresh-artifact-reproduction", bool(comparisons) and all(item["ok"] for item in comparisons), comparisons)

    private = []
    for path in CANDIDATE.rglob("*"):
        if path.is_file() and path.name not in ("validation.json", "SHA256SUMS"):
            text = path.read_text(encoding="utf-8", errors="replace")
            for marker in ("/home/", "/root/", "/tmp/"):
                if marker in text:
                    private.append({"file": path.relative_to(CANDIDATE).as_posix(), "marker": marker})
    check("public-private-path-scan", not private, private)

    reconciliation = load(CANDIDATE / "id-reconciliation.json")
    check("id-and-curation-reconciliation", reconciliation["ok"] and reconciliation["legacyDeclarationCount"] == 6909 and reconciliation["candidateDeclarationCount"] == 8639 and reconciliation["preservedLegacyIdCount"] == 6901 and reconciliation["excludedLegacyIdCount"] == 8 and reconciliation["newCandidateIdCount"] == 1738 and len(reconciliation["curation"]) == 41, {key: value for key, value in reconciliation.items() if key != "curation"})
    report = {
        "schemaVersion": 1,
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "ok": all(item["ok"] for item in checks),
        "checks": checks,
        "scope": "Separate lexical candidate validation only. Production data/proof-atlas remains unchanged. This is not complete elaboration, authorship review, mathematical curation, visualization, or public individual-page coverage.",
    }
    (CANDIDATE / "validation.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": report["ok"], "checks": len(checks), "failed": [item["check"] for item in checks if not item["ok"]]}, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
