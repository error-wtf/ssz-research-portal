#!/usr/bin/env python3
"""Verify the deployed P_derivative C3 artifact set against local versioned bytes.

Usage: python3 scripts/verify_xi_phase_p_derivative_public.py PORTAL_COMMIT OUTPUT_JSON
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
UNIT = "p_derivative-031384e8ce"
FINAL_REL = "data/proof-atlas/qa/xi-phase-p-derivative-public-finalization.json"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
C1 = "a99403f2d7a043f8b7f8bed3c802c6b34b549952"
C2 = "9f57e23d3eb849330574e1a55a7d7db48f1acc60"
PAGE_SHA = "e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fetch(path, commit):
    url = PREFIX + path + ("?" if "?" not in path else "&") + "verify=" + commit
    request = Request(url, headers={"User-Agent": "error-wtf-p-derivative-c3-verifier/1", "Cache-Control": "no-cache"})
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
        "scripts/finalize_xi_phase_p_derivative_public.py",
        "scripts/verify_xi_phase_p_derivative_public.py",
        "scripts/register_xi_phase_p_derivative_public_evidence.py",
        "scripts/finalize_xi_phase_p_derivative_local.py",
        "data/proof-atlas/review/xi-phase-p-derivative.md",
        "data/proof-atlas/review/xi-phase-p-derivative-delta.md",
        "data/proof-atlas/review/xi-phase-p-derivative-delta2.md",
        "data/proof-atlas/review/xi-phase-p-derivative-redaction-delta.md",
        "data/proof-atlas/review/xi-phase-p-derivative-redaction-delta2.md",
        "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/path-redaction-manifest.json",
        "data/proof-atlas/review/xi-phase-p-derivative-pending.md",
        "data/proof-atlas/review/xi-phase-p-derivative-principles.csv",
        "data/proof-atlas/qa/xi-phase-p-derivative-local-finalization.json",
        "data/proof-atlas/qa/xi-phase-p-derivative-public-c1b-pre/registration.json",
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
    assert public_work.get("curationRecords") == 48 and public_work.get("fullyComplete14of14") == 48
    assert public_work.get("fieldTotals", {}).get("publicly_reachable") == 48 and public_work.get("staleCount") == 0

    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "portalCommit": commit,
        "deployment": {"url": deployment_url, "httpStatus": deployment_status, "portalCommit": deployment["portalCommit"],
                       "publishedAt": deployment.get("publishedAt"), "sha256": sha(deployment_bytes)},
        "artifactCount": len(checks), "artifactsByteIdentical": len(checks), "artifacts": checks,
        "centralEndpoints": central, "publicPageSha256": PAGE_SHA,
        "queue": {"workerActive": None, "curationRecords": 48, "fullyComplete14of14": 48,
                  "publiclyReachable": 48, "staleCount": 0},
        "scope": ("C3 public byte identity and HTTP reachability for the bound P_derivative artifact set only. "
                  "C1 registration and C2 functional verification remain historically pinned. No new Lean/Nanoda replay, "
                  "external review, RH/sign-gate/M1/T09/SSZ closure or full-coverage claim."),
    }
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_P_DERIVATIVE_C3_PUBLIC_VERIFICATION_OK", commit)
    print("ARTIFACTS_BYTE_IDENTICAL", len(checks), "/", len(checks))
    print("CENTRAL_ENDPOINTS_HTTP_200", len(central), "/", len(central))
    print("REPORT_SHA256", sha(output.read_bytes()))


if __name__ == "__main__":
    main()
