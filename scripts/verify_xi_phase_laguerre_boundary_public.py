#!/usr/bin/env python3
"""Verify the deployed laguerre_boundary C3 artifact set against local versioned bytes.

Usage: python3 scripts/verify_xi_phase_laguerre_boundary_public.py PORTAL_COMMIT OUTPUT_JSON
OUTPUT_JSON must be outside the portal repository. Every artifact collected
from the public-finalization report, plus the central registry/review files,
must be HTTP 200 and byte-identical to the local C3 file. The canonical
deployment metadata must independently name PORTAL_COMMIT. No credentials,
Lean replay, Nanoda, external review or research-closure claim is involved.
"""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
UNIT = "laguerre_boundary-476ac6558f"
FINAL_REL = "data/proof-atlas/qa/xi-phase-laguerre-boundary-public-finalization.json"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
C1 = "51f2a58acd3b275b9b8f6295e4245aeff3ebde9c"
C2 = "9bdaf8bba3094ed765f1b0d0b3772ce1aa63e8cb"
PAGE_SHA = "80904e3adbecf033fd6562bdb80a90144a0983db39ccffc25f29c52ca4ed63b7"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fetch(path, commit):
    url = PREFIX + path + ("?" if "?" not in path else "&") + "verify=" + commit
    request = Request(url, headers={"User-Agent": "error-wtf-laguerre-boundary-c3-verifier/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read(), response.geturl()


def collect_artifacts(value, found):
    if isinstance(value, dict):
        path = value.get("path")
        digest = value.get("sha256")
        if isinstance(path, str) and isinstance(digest, str) and len(digest) == 64:
            found[path] = digest
        for child in value.values():
            collect_artifacts(child, found)
    elif isinstance(value, list):
        for child in value:
            collect_artifacts(child, found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portal_commit")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    commit = args.portal_commit
    if len(commit) != 40 or any(c not in "0123456789abcdef" for c in commit):
        parser.error("PORTAL_COMMIT must be a full lowercase SHA-1")
    output = args.output.resolve()
    try:
        output.relative_to(ROOT)
    except ValueError:
        pass
    else:
        parser.error("OUTPUT_JSON must be outside the portal repository")

    final_path = ROOT / FINAL_REL
    final = json.loads(final_path.read_text(encoding="utf-8"))
    curation = json.loads((ROOT / CURATION_REL).read_text(encoding="utf-8"))
    assert final["ok"] and final["unit"] == UNIT and final["status"] == "VERIFIED_PUBLIC_C2_LOCAL_L0"
    assert final["firstPublicRegistrationCommit"] == C1 and final["verifiedPublicPortalCommit"] == C2
    assert curation["finalization"]["status"] == "VERIFIED_PUBLIC_C2_LOCAL_L0"
    assert curation["finalization"]["verifiedPublicPortalCommit"] == C2
    assert curation["publicEvidence"]["portalCommit"] == C1

    artifacts = {}
    collect_artifacts(final, artifacts)
    for rel in (
        FINAL_REL,
        CURATION_REL,
        "scripts/finalize_xi_phase_laguerre_boundary_public.py",
        "scripts/verify_xi_phase_laguerre_boundary_public.py",
        "scripts/register_xi_phase_laguerre_boundary_public_evidence.py",
        "scripts/finalize_xi_phase_laguerre_boundary_local.py",
        "data/proof-atlas/review/xi-phase-laguerre-boundary.md",
        "data/proof-atlas/review/xi-phase-laguerre-boundary-delta.md",
        "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/source-record.json",
        "data/proof-atlas/review/xi-phase-laguerre-boundary-pending.md",
        "data/proof-atlas/review/xi-phase-laguerre-boundary-principles.csv",
        "data/proof-atlas/qa/xi-phase-laguerre-boundary-local-finalization.json",
        "data/proof-atlas/qa/xi-phase-laguerre-boundary-public-c1-pre/registration.json",
        "data/proof-atlas/curation-index.json",
        "data/proof-atlas/work-queue.json",
        "data/proof-atlas/queue-items.json",
        "data/proof-atlas/worker-state.json",
        "index.html",
        "theory.html",
        "proofs.html",
        "proof-atlas.html",
        "evidence.html",
        "tests.html",
        "reproducibility.html",
        "repositories.html",
    ):
        artifacts.setdefault(rel, sha((ROOT / rel).read_bytes()))

    deployment_status, deployment_bytes, deployment_url = fetch("data/proof-atlas/deployment.json", commit)
    assert deployment_status == 200
    deployment = json.loads(deployment_bytes)
    assert deployment.get("portalCommit") == commit and deployment.get("pageUrl") == PREFIX

    checks = []
    for rel, expected in sorted(artifacts.items()):
        local = (ROOT / rel).read_bytes()
        assert sha(local) == expected, f"local artifact hash changed before fetch: {rel}"
        status, public, url = fetch(rel, commit)
        row = {"path": rel, "url": url, "httpStatus": status, "expectedSha256": expected,
               "servedSha256": sha(public), "bytes": len(public),
               "byteIdentical": status == 200 and public == local}
        checks.append(row)
        assert row["byteIdentical"], f"public artifact mismatch: {rel}"

    central = []
    for rel in ("", "index.html", "proofs.html", "proof-atlas.html", "evidence.html"):
        status, public, url = fetch(rel, commit)
        row = {"path": rel or "/", "url": url, "httpStatus": status, "bytes": len(public), "sha256": sha(public)}
        central.append(row)
        assert status == 200, f"central endpoint HTTP failure: {rel or '/'}"

    public_worker = json.loads(fetch("data/proof-atlas/worker-state.json", commit)[1])
    public_work = json.loads(fetch("data/proof-atlas/work-queue.json", commit)[1])
    assert public_worker.get("active") is None
    assert public_work.get("curationRecords") == 49 and public_work.get("fullyComplete14of14") == 49
    assert public_work.get("fieldTotals", {}).get("publicly_reachable") == 49 and public_work.get("staleCount") == 0

    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "portalCommit": commit,
        "deployment": {"url": deployment_url, "httpStatus": deployment_status, "portalCommit": deployment["portalCommit"],
                       "publishedAt": deployment.get("publishedAt"), "sha256": sha(deployment_bytes)},
        "artifactCount": len(checks), "artifactsByteIdentical": len(checks), "artifacts": checks,
        "centralEndpoints": central, "publicPageSha256": PAGE_SHA,
        "queue": {"workerActive": None, "curationRecords": 49, "fullyComplete14of14": 49,
                  "publiclyReachable": 49, "staleCount": 0},
        "scope": ("C3 public byte identity and HTTP reachability for the bound laguerre_boundary artifact set only. "
                  "C1 registration and C2 functional verification remain historically pinned. No new Lean/Nanoda replay, "
                  "external review, RH/sign-gate/M1/T09/SSZ closure or full-coverage claim."),
    }
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_LAGUERRE_BOUNDARY_C3_PUBLIC_VERIFICATION_OK", commit)
    print("ARTIFACTS_BYTE_IDENTICAL", len(checks), "/", len(checks))
    print("CENTRAL_ENDPOINTS_HTTP_200", len(central), "/", len(central))
    print("REPORT_SHA256", sha(output.read_bytes()))


if __name__ == "__main__":
    main()
