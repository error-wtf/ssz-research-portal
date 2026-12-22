#!/usr/bin/env python3
"""Register first public evidence for weighted_split from actual public bytes.

This is deliberately declaration-specific: the generic shell recorder only
revalidates records that already have publicEvidence. No old content hash is
copied to a new page and no local-only report can satisfy this registration.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
UNIT = "weighted_split-59b5a4963b"
PAGE_REL = "proofs/rh-weighted-split.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
HEX40 = re.compile(r"^[0-9a-f]{40}$")


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def relative_path(value: str) -> Path:
    pure = PurePosixPath(value)
    if pure.is_absolute() or ".." in pure.parts or not pure.parts:
        raise ValueError(f"unsafe repository-relative path: {value}")
    path = ROOT.joinpath(*pure.parts)
    path.resolve().relative_to(ROOT)
    return path


def fetch(url: str) -> tuple[int, bytes]:
    request = Request(url, headers={"User-Agent": "error-wtf-weighted-split-public-registration/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--portal-commit", required=True)
    parser.add_argument("--browser-report", required=True)
    parser.add_argument("--evidence-dir", required=True)
    args = parser.parse_args()
    if not HEX40.fullmatch(args.portal_commit):
        parser.error("--portal-commit must be a full lowercase SHA-1")
    report_path = relative_path(args.browser_report)
    evidence_dir = relative_path(args.evidence_dir)
    report_rel = report_path.relative_to(ROOT).as_posix()
    evidence_rel = evidence_dir.relative_to(ROOT).as_posix()
    if not report_rel.startswith("data/proof-atlas/qa/") or not evidence_rel.startswith("data/proof-atlas/qa/"):
        raise ValueError("report and evidence directory must be under data/proof-atlas/qa/")
    if report_path.parent != evidence_dir:
        raise ValueError("browser report must be inside the evidence directory")

    report = json.loads(report_path.read_text(encoding="utf-8"))
    local_page = (ROOT / PAGE_REL).read_bytes()
    local_page_sha = sha_bytes(local_page)
    if not report.get("ok") or report.get("unit") != UNIT or report.get("mode") != "pre":
        raise ValueError("a green declaration-specific public pre report is required")
    if report.get("base") != PUBLIC_PREFIX.rstrip("/") or report.get("public") is not True:
        raise ValueError("report was not executed against the canonical public portal")
    if report.get("pageSha256") != local_page_sha or report.get("passed") != report.get("total"):
        raise ValueError("report page hash or check count is stale")
    if report.get("consoleErrors") or report.get("pageErrors") or report.get("responseErrors"):
        raise ValueError("public pre report contains browser or response errors")

    deployment_status, deployment_bytes = fetch(PUBLIC_PREFIX + "data/proof-atlas/deployment.json?register=" + args.portal_commit)
    if deployment_status != 200:
        raise ValueError(f"deployment metadata HTTP {deployment_status}")
    deployment = json.loads(deployment_bytes)
    if deployment.get("portalCommit") != args.portal_commit:
        raise ValueError(f"public deployment commit {deployment.get('portalCommit')} != {args.portal_commit}")
    if deployment.get("pageUrl") != PUBLIC_PREFIX:
        raise ValueError("unexpected deployment pageUrl")
    published_at = deployment.get("publishedAt")
    if not isinstance(published_at, str) or not published_at.endswith("Z"):
        raise ValueError("invalid deployment publishedAt")

    page_url = PUBLIC_PREFIX + PAGE_REL
    page_status, public_page = fetch(page_url + "?register=" + args.portal_commit)
    if page_status != 200 or public_page != local_page:
        raise ValueError(f"public page is not byte-identical: HTTP {page_status}")
    public_page_sha = sha_bytes(public_page)
    if public_page_sha != local_page_sha or public_page_sha != report["pageSha256"]:
        raise ValueError("public/local/report page hashes differ")

    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    if curation.get("id") != UNIT or curation.get("detailPage", {}).get("path") != PAGE_REL:
        raise ValueError("curation identity or detail page mismatch")
    if curation.get("publicEvidence") is not None:
        raise ValueError("first-registration procedure requires publicEvidence=null")
    if curation.get("review", {}).get("status") != "verified" or curation.get("derivationVerified") is not True:
        raise ValueError("local mathematical review is not verified")
    source_hash = curation.get("sourceHash")
    if not isinstance(source_hash, str) or not curation.get("fullSourceSha256", "").startswith(source_hash):
        raise ValueError("curation source hash mismatch")

    checked_at = datetime.now(timezone.utc).isoformat()
    public_evidence = {
        "checkedAt": checked_at,
        "contentSha256": public_page_sha,
        "contentVerified": "public-bytes-byte-identical-to-local",
        "deploymentPublishedAt": published_at,
        "evidenceDir": evidence_rel,
        "httpStatus": 200,
        "portalCommit": args.portal_commit,
        "sourceHash": source_hash,
        "url": page_url,
        "browserReport": report_rel,
        "browserReportSha256": sha_file(report_path),
        "browserCheckCount": report["passed"],
        "declarationReview": "data/proof-atlas/review/rh-weighted-split.md",
    }
    curation["publicEvidence"] = public_evidence
    curation.setdefault("publicEvidenceHistory", [])
    curation["publicQaEvidence"] = {
        "pre": {
            "path": report_rel,
            "sha256": sha_file(report_path),
            "passed": report["passed"],
            "total": report["total"],
            "pageSha256": public_page_sha,
            "mode": "public-c1-pre",
        }
    }
    curation["scopeNote"] = (
        f"PUBLIC_EVIDENCE_REGISTERED_POST_QA_PENDING nur für weighted_split-59b5a4963b. "
        f"Die tatsächliche öffentliche C1-Seite ist byte-identisch und die öffentliche Pre-QA ist {report['passed']}/{report['total']} grün; "
        "publicEvidence ist deshalb erstmals registriert. Der öffentliche Post-/Repeat-Lauf bleibt als separater "
        "Nachweis ausstehend. Kein RH-Fortschritt, keine hS/hcoef-Herleitung, kein Nanoda-Replay und kein Abschluss "
        "anderer Kopien-IDs."
    )
    curation["finalization"]["status"] = "PUBLIC_EVIDENCE_REGISTERED_POST_QA_PENDING"
    curation["finalization"]["publicEvidence"] = public_evidence
    for key, procedure in (("publicly_reachable", "Actual canonical public URL, deployment metadata and byte identity"),
                           ("public_content_verified", "Declaration-specific public Chromium interactions and served artifacts")):
        curation.setdefault("qualityEvidence", {})[key] = {
            "procedure": procedure,
            "checker": "Coordinator public fetch + Chromium QA",
            "checkedAt": checked_at,
            "sourceRevision": curation["sourceCommit"],
            "contentSha256": public_page_sha,
            "result": "PASS_C1_PRE_POST_PENDING",
            "evidencePath": report_rel,
            "error": None,
        }
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    registration = {
        "schemaVersion": 1,
        "ok": True,
        "unit": UNIT,
        "mode": "first-public-registration-from-actual-public-bytes",
        "portalCommit": args.portal_commit,
        "deploymentPublishedAt": published_at,
        "deploymentSha256": sha_bytes(deployment_bytes),
        "deploymentEvidence": (evidence_dir / "deployment.json").relative_to(ROOT).as_posix(),
        "registeredAt": checked_at,
        "pageUrl": page_url,
        "pageSha256": public_page_sha,
        "browserReport": report_rel,
        "browserReportSha256": sha_file(report_path),
        "browserCheckCount": report["passed"],
        "previousPublicEvidence": None,
        "publicEvidence": public_evidence,
        "scope": "Actual public deployment metadata, byte identity and declaration-specific public browser interactions only. Post/repeat evidence remains separate; no new kernel replay, RH/M1/SSZ closure or external third-party review is claimed.",
    }
    evidence_dir.mkdir(parents=True, exist_ok=True)
    (evidence_dir / "deployment.json").write_bytes(deployment_bytes)
    (evidence_dir / "registration.json").write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "unit": UNIT, "portalCommit": args.portal_commit,
                      "pageSha256": public_page_sha, "browserCheckCount": report["passed"],
                      "registration": (evidence_dir / "registration.json").relative_to(ROOT).as_posix()}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
