#!/usr/bin/env python3
"""Register C1 public evidence for laguerre_limit from actual public bytes.

Requires canonical deployment metadata, public/local byte identity and a green
public 160-check Chromium report. C2 post/repeat remains separate. No Nanoda,
external review or RH/M1/T09/SSZ closure is claimed.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
UNIT = "laguerre_limit-c24fe88703"
PAGE_REL = "proofs/xi-phase-laguerre-limit.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/xi-phase-laguerre-limit.md"
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
HEX40 = re.compile(r"^[0-9a-f]{40}$")
BROWSER_CHECK_COUNT = 160


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    return sha_bytes(path.read_bytes())


def relative_path(value):
    pure = PurePosixPath(value)
    if pure.is_absolute() or ".." in pure.parts or not pure.parts:
        raise ValueError(f"unsafe repository-relative path: {value}")
    path = ROOT.joinpath(*pure.parts)
    path.resolve().relative_to(ROOT)
    return path


def fetch(url):
    request = Request(url, headers={"User-Agent": "error-wtf-laguerre-limit-public-registration/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def main():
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
        raise ValueError("browser report must be inside evidence directory")
    report = json.loads(report_path.read_text(encoding="utf-8"))
    local_page = (ROOT / PAGE_REL).read_bytes()
    local_sha = sha_bytes(local_page)
    if not report.get("ok") or report.get("unit") != UNIT:
        raise ValueError("green declaration-specific public pre report required")
    if report.get("base") != PUBLIC_PREFIX.rstrip("/"):
        raise ValueError("report not executed against canonical public portal")
    if report.get("passed") != report.get("total") or report.get("total") != BROWSER_CHECK_COUNT:
        raise ValueError(f"public pre report is not {BROWSER_CHECK_COUNT}/{BROWSER_CHECK_COUNT}")
    if report.get("pageSha256") != local_sha or report.get("servedPageSha256") != local_sha:
        raise ValueError("report page hash is stale")
    if report.get("consoleErrors") or report.get("pageErrors") or report.get("responseErrors"):
        raise ValueError("public pre report contains browser/response errors")

    deployment_status, deployment_bytes = fetch(PUBLIC_PREFIX + "data/proof-atlas/deployment.json?register=" + args.portal_commit)
    if deployment_status != 200:
        raise ValueError(f"deployment metadata HTTP {deployment_status}")
    deployment = json.loads(deployment_bytes)
    if deployment.get("portalCommit") != args.portal_commit or deployment.get("pageUrl") != PUBLIC_PREFIX:
        raise ValueError("public deployment identity mismatch")
    published_at = deployment.get("publishedAt")
    if not isinstance(published_at, str) or not published_at.endswith("Z"):
        raise ValueError("invalid deployment publishedAt")
    page_url = PUBLIC_PREFIX + PAGE_REL
    page_status, public_page = fetch(page_url + "?register=" + args.portal_commit)
    if page_status != 200 or public_page != local_page:
        raise ValueError(f"public page not byte-identical: HTTP {page_status}")
    public_sha = sha_bytes(public_page)

    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    if curation.get("id") != UNIT or curation.get("detailPage", {}).get("path") != PAGE_REL:
        raise ValueError("curation identity/page mismatch")
    if curation.get("publicEvidence") is not None:
        raise ValueError("first registration requires publicEvidence=null")
    if curation.get("review", {}).get("status") != "verified" or curation.get("derivationVerified") is not True:
        raise ValueError("local mathematical review not verified")
    if curation.get("finalization", {}).get("status") != "VERIFIED_LOCAL_L0_PUBLICATION_PENDING":
        raise ValueError("local finalization prerequisite missing")
    source_hash = curation.get("sourceHash")
    if not isinstance(source_hash, str) or not curation.get("fullSourceSha256", "").startswith(source_hash):
        raise ValueError("curation source hash mismatch")

    checked_at = datetime.now(timezone.utc).isoformat()
    public_evidence = {
        "checkedAt": checked_at, "contentSha256": public_sha,
        "contentVerified": "public-bytes-byte-identical-to-local",
        "deploymentPublishedAt": published_at, "evidenceDir": evidence_rel,
        "httpStatus": 200, "portalCommit": args.portal_commit, "sourceHash": source_hash,
        "url": page_url, "browserReport": report_rel, "browserReportSha256": sha_file(report_path),
        "browserCheckCount": BROWSER_CHECK_COUNT, "declarationReview": REVIEW_REL,
        "numericalReferenceSha256": report.get("numericalReferenceSha256"),
    }
    curation["publicEvidence"] = public_evidence
    curation.setdefault("publicEvidenceHistory", [])
    curation["publicQaEvidence"] = {"pre": {"path": report_rel, "sha256": sha_file(report_path),
                                            "passed": BROWSER_CHECK_COUNT, "total": BROWSER_CHECK_COUNT, "pageSha256": public_sha, "mode": "public-c1-pre"}}
    curation["scopeNote"] = (f"PUBLIC_EVIDENCE_REGISTERED_POST_QA_PENDING nur für {UNIT}/RHPhaseParity.laguerre_limit. "
                             "Die tatsächliche öffentliche C1-Seite ist byte-identisch und die öffentliche Pre-QA ist 160/160 grün; "
                             "publicEvidence ist erstmals registriert. Öffentliche Post-/Repeat-/Shell-/Bibliotheks-/Atlas-/Theme-Nachweise bleiben ausstehend. "
                             "Turn-1-LOCAL_L0_PASS- und Delta-Turn-2+3-Reviews bleiben versioniert und LOCAL_L0; alle Reviewer-P2s wurden über den Delta-Prozess behoben (openP2=0), kosmetische P3s sind mit Dispositionen dokumentiert. "
                             "Kein neuer Nanoda-Replay, keine externe Drittprüfung und kein RH-/Sign-Gate-/Laguerre-Ungleichungs-/M1/T09-/SSZ-Abschluss.")
    curation["finalization"]["status"] = "PUBLIC_EVIDENCE_REGISTERED_POST_QA_PENDING"
    curation["finalization"]["publicEvidence"] = public_evidence
    for key, procedure in (("publicly_reachable", "Actual canonical public URL, deployment metadata and byte identity"),
                           ("public_content_verified", "Declaration-specific public Chromium interactions and served artifacts")):
        curation.setdefault("qualityEvidence", {})[key] = {
            "procedure": procedure, "checker": "Coordinator public fetch + Chromium QA", "checkedAt": checked_at,
            "sourceRevision": curation["sourceCommit"], "contentSha256": public_sha,
            "result": "PASS_C1_PRE_POST_PENDING", "evidencePath": report_rel, "error": None,
        }
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    registration = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "first-public-registration-from-actual-public-bytes",
                    "portalCommit": args.portal_commit, "deploymentPublishedAt": published_at,
                    "deploymentSha256": sha_bytes(deployment_bytes),
                    "deploymentEvidence": (evidence_dir / "deployment.json").relative_to(ROOT).as_posix(),
                    "registeredAt": checked_at, "pageUrl": page_url, "pageSha256": public_sha,
                    "browserReport": report_rel, "browserReportSha256": sha_file(report_path),
                    "browserCheckCount": BROWSER_CHECK_COUNT, "previousPublicEvidence": None, "publicEvidence": public_evidence,
                    "scope": "Actual public deployment metadata, byte identity and declaration-specific public browser interactions only. C2 post/repeat remains separate; no new kernel replay, Nanoda, external review or RH/M1/T09/SSZ closure."}
    evidence_dir.mkdir(parents=True, exist_ok=True)
    (evidence_dir / "deployment.json").write_bytes(deployment_bytes)
    (evidence_dir / "registration.json").write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "unit": UNIT, "portalCommit": args.portal_commit, "pageSha256": public_sha,
                      "browserCheckCount": BROWSER_CHECK_COUNT,
                      "registration": (evidence_dir / "registration.json").relative_to(ROOT).as_posix()}, indent=2))


if __name__ == "__main__":
    main()
