#!/usr/bin/env python3
"""Verify final canonical public bytes and central endpoints for A_derivative.

Use after the final metadata commit. The output may intentionally live outside
the portal to avoid a deployment-metadata loop. No credentials are read.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
BASE = "https://error-wtf.github.io/ssz-research-portal/"
UNIT = "a_derivative-6a41c19cdd"
ARTIFACTS = [
    "proofs/xi-phase-a-derivative.html",
    "data/proof-atlas/curation/a_derivative-6a41c19cdd.json",
    "data/proof-atlas/curation-index.json",
    "data/proof-atlas/queue-items.json",
    "data/proof-atlas/work-queue.json",
    "data/proof-atlas/worker-state.json",
    "data/proof-atlas/review/xi-phase-a-derivative.md",
    "data/proof-atlas/review/xi-phase-a-derivative-initial.md",
    "data/proof-atlas/review/xi-phase-a-derivative-binding.md",
    "data/proof-atlas/review/xi-phase-a-derivative-principles.csv",
    "data/proof-atlas/review/xi-phase-a-derivative-principles-initial.csv",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-c1-pre/registration.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-c1-pre/deployment.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-c1-pre/report.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-c2-post/report.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-c2-repeat/report.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-finalization.json",
    "data/proof-atlas/qa/portal-shell-public-a-derivative/report.json",
    "data/proof-atlas/qa/proofs-library-public-a-derivative/report.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-public-atlas/report.json",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/numerical-references.json",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/source-record.json",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/evidence-summary.json",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/integrity-reproduction.json",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/process-incidents.md",
    "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/delta-review-input/manifest.json",
]
THEME_MANIFEST_REL = "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
_theme_manifest = json.loads((ROOT / THEME_MANIFEST_REL).read_text(encoding="utf-8"))
ARTIFACTS += sorted(_theme_manifest["pages"])
ARTIFACTS += [entry["path"] for entry in _theme_manifest["beforeCopies"]]
ARTIFACTS += [
    THEME_MANIFEST_REL,
    "data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md",
    "data/proof-atlas/qa/theme-portal-full-03/report.json",
    "data/proof-atlas/qa/portal-unittests-local-a-derivative-final.json",
    "data/proof-atlas/qa/xi-phase-a-derivative-local-finalization.json",
    "data/proof-atlas/qa/theme-portal-public-c1-pre/report.json",
    "data/proof-atlas/qa/theme-portal-public-c1-pre/deployment.json",
    "data/proof-atlas/qa/theme-portal-public-c1-pre/theme-registration.json",
    "data/proof-atlas/qa/theme-portal-public-c2-post/report.json",
    "data/proof-atlas/qa/theme-portal-public-c2-repeat/report.json",
    "proofs.html",
    "proof-atlas.html",
]
for _path in sorted((ROOT / "data/proof-atlas/curation").glob("*.json")):
    _record = json.loads(_path.read_text(encoding="utf-8"))
    if _record.get("detailPage", {}).get("path") in _theme_manifest["pages"]:
        ARTIFACTS.append(_path.relative_to(ROOT).as_posix())
ARTIFACTS = list(dict.fromkeys(ARTIFACTS))
ENDPOINTS = ["index.html", "proofs.html", "proof-atlas.html", "evidence.html", "theory.html",
             "tests.html", "reproducibility.html", "proofs/xi-phase-a-derivative.html"]


def fetch(url):
    request = Request(url, headers={"User-Agent": "error-wtf-a-derivative-final-verification/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=60) as response:
        return response.status, response.read()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--portal-commit", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    if len(args.portal_commit) != 40 or any(c not in "0123456789abcdef" for c in args.portal_commit):
        parser.error("full lowercase commit SHA required")
    deployment_status, deployment_bytes = fetch(BASE + "data/proof-atlas/deployment.json?verify=" + args.portal_commit)
    deployment = json.loads(deployment_bytes)
    deployment_ok = deployment_status == 200 and deployment.get("portalCommit") == args.portal_commit
    rows = []
    for rel in ARTIFACTS:
        local_path = ROOT / rel
        if not local_path.is_file():
            raise RuntimeError(f"local artifact missing: {rel}")
        local = local_path.read_bytes()
        status, public = fetch(BASE + rel + "?verify=" + args.portal_commit)
        rows.append({"path": rel, "httpStatus": status, "localSha256": hashlib.sha256(local).hexdigest(),
                     "publicSha256": hashlib.sha256(public).hexdigest(), "byteIdentical": status == 200 and local == public})
    endpoints = []
    for rel in ENDPOINTS:
        status, _ = fetch(BASE + rel + "?verify=" + args.portal_commit)
        endpoints.append({"path": rel, "httpStatus": status, "ok": status == 200})
    report = {"schemaVersion": 1, "ok": deployment_ok and all(row["byteIdentical"] for row in rows) and all(row["ok"] for row in endpoints),
              "unit": UNIT, "portalCommit": args.portal_commit, "checkedAt": datetime.now(timezone.utc).isoformat(),
              "deployment": {"httpStatus": deployment_status, "portalCommit": deployment.get("portalCommit"),
                             "publishedAt": deployment.get("publishedAt"), "sha256": hashlib.sha256(deployment_bytes).hexdigest(), "ok": deployment_ok},
              "artifacts": rows, "endpoints": endpoints,
              "scope": "Actual canonical public bytes and central HTTP endpoints only; not a new mathematical review, Nanoda replay or RH/M1/T09/SSZ closure."}
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("PUBLIC_BYTE_VERIFICATION_OK" if report["ok"] else "PUBLIC_BYTE_VERIFICATION_FAILED", len(rows), "artifacts", len(endpoints), "endpoints")
    print("REPORT", out)
    print("REPORT_SHA256", hashlib.sha256(out.read_bytes()).hexdigest())
    if not report["ok"]:
        print(json.dumps({"deployment": report["deployment"],
                          "failedArtifacts": [row for row in rows if not row["byteIdentical"]],
                          "failedEndpoints": [row for row in endpoints if not row["ok"]]}, indent=2))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
