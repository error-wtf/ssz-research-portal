#!/usr/bin/env python3
"""Register actual C1 public bytes for the portal-wide theme delta.

Preserves every previous publicEvidence object in publicEvidenceHistory and
requires canonical deployment metadata, public/local byte identity for all 11
changed pages, and a green public 72-page/970-check theme report. C2 post/repeat
remains separate. No mathematical or RH/M1/T09/SSZ closure is claimed.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
MANIFEST_REL = "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
REVIEW_REL = "data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md"
HEX40 = re.compile(r"^[0-9a-f]{40}$")
EXPECTED_IDS = {
    "a4-2fa23dbcce", "a3closed-1122fca9d3", "a4-0d6546b1a1", "a3closed-fada94f6f5",
    "a4-2ec5c2e4eb", "a3closed-48a02cfd15", "endpoint_c_positive-1552b4abf4",
    "weighted_split-59b5a4963b", "gammarec_pos-cfb1586c10", "drec_pos-fca6caf990",
    "one_le_gammarec-b6b8de8aa6", "ratio_eq-a440f61fa6", "a4-d8afd8733f",
}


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
    request = Request(url, headers={"User-Agent": "error-wtf-theme-delta-public-registration/1", "Cache-Control": "no-cache"})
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
        raise ValueError("theme report must be inside evidence directory")

    report = json.loads(report_path.read_text(encoding="utf-8"))
    if not report.get("ok") or report.get("base") != PUBLIC_PREFIX.rstrip("/"):
        raise ValueError("green canonical public theme report required")
    if report.get("pageCount") != 72 or report.get("checkCount") != 970:
        raise ValueError("public theme report is not 72 pages/970 checks")
    if report.get("failedChecks") or report.get("failedContrasts") or report.get("responseErrors"):
        raise ValueError("public theme report has failed checks/contrasts/responses")
    if any(row.get("errors") for row in report.get("pages", [])):
        raise ValueError("public theme report has page-row errors")
    # Fail closed on any diagnostic beyond the independently reviewed baseline.
    if len(report.get("consoleErrors", [])) != 90 or any("Content Security Policy" not in row.get("text", "") for row in report["consoleErrors"]):
        raise ValueError("new or changed console diagnostics require review")
    if len(report.get("pageErrors", [])) != 2 or any(row.get("page") != "atlas.html" or "length" not in row.get("text", "") for row in report["pageErrors"]):
        raise ValueError("new or changed page errors require review")

    deployment_status, deployment_bytes = fetch(PUBLIC_PREFIX + "data/proof-atlas/deployment.json?theme-register=" + args.portal_commit)
    if deployment_status != 200:
        raise ValueError(f"deployment metadata HTTP {deployment_status}")
    deployment = json.loads(deployment_bytes)
    if deployment.get("portalCommit") != args.portal_commit or deployment.get("pageUrl") != PUBLIC_PREFIX:
        raise ValueError("public deployment identity mismatch")
    published_at = deployment.get("publishedAt")
    if not isinstance(published_at, str) or not published_at.endswith("Z"):
        raise ValueError("invalid deployment publishedAt")

    manifest_path = ROOT / MANIFEST_REL
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest.get("revision") != 3 or len(manifest.get("pages", {})) != 11:
        raise ValueError("theme manifest revision/coverage mismatch")
    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    if "Verdict: VALID" not in review_text or sha_file(manifest_path) not in review_text:
        raise ValueError("technical theme VALID review is not bound to manifest")
    report_rows = {row["path"]: row for row in report["pages"]}
    curation_paths = sorted((ROOT / "data/proof-atlas/curation").glob("*.json"))
    records_by_page = {}
    for path in curation_paths:
        record = json.loads(path.read_text(encoding="utf-8"))
        rel = record.get("detailPage", {}).get("path")
        if rel in manifest["pages"]:
            records_by_page.setdefault(rel, []).append((path, record))
    actual_ids = {record["id"] for rows in records_by_page.values() for _, record in rows}
    if actual_ids != EXPECTED_IDS or set(records_by_page) != set(manifest["pages"]):
        raise ValueError("legacy curation id/page coverage mismatch")

    checked_at = datetime.now(timezone.utc).isoformat()
    page_registrations = []
    for rel, entry in sorted(manifest["pages"].items()):
        local_bytes = (ROOT / rel).read_bytes()
        if sha_bytes(local_bytes) != entry["afterSha256"]:
            raise ValueError(f"local theme page hash stale: {rel}")
        status, public_bytes = fetch(PUBLIC_PREFIX + rel + "?theme-register=" + args.portal_commit)
        if status != 200 or public_bytes != local_bytes:
            raise ValueError(f"public theme page not byte-identical: {rel} HTTP {status}")
        row = report_rows.get(rel)
        if not row:
            raise ValueError(f"theme report missing page: {rel}")
        passed = sum(1 for check in row["checks"] if check["ok"])
        total = len(row["checks"])
        if passed != total:
            raise ValueError(f"theme page checks not green: {rel}")
        for path, record in records_by_page[rel]:
            previous = record.get("publicEvidence")
            if not isinstance(previous, dict) or previous.get("contentSha256") != entry["beforeSha256"]:
                raise ValueError(f"previous public evidence does not match pinned before bytes: {record['id']}")
            if record.get("finalization", {}).get("status") == "PUBLIC_THEME_DELTA_REGISTERED_POST_QA_PENDING":
                raise ValueError(f"theme registration already executed: {record['id']}")
            previous_copy = json.loads(json.dumps(previous))
            previous_copy["supersededAt"] = checked_at
            previous_copy["supersededByPortalCommit"] = args.portal_commit
            previous_copy["supersededByContentSha256"] = entry["afterSha256"]
            previous_copy["supersededReason"] = "portal-wide-technical-theme-delta"
            record.setdefault("publicEvidenceHistory", []).append(previous_copy)
            current = json.loads(json.dumps(previous))
            current.update({
                "checkedAt": checked_at,
                "contentSha256": entry["afterSha256"],
                "contentVerified": "public-bytes-byte-identical-to-local",
                "deploymentPublishedAt": published_at,
                "evidenceDir": evidence_rel,
                "httpStatus": 200,
                "portalCommit": args.portal_commit,
                "url": PUBLIC_PREFIX + rel,
                "browserReport": report_rel,
                "browserReportSha256": sha_file(report_path),
                "browserCheckCount": passed,
                "browserCheckTotal": total,
                "portalThemePageCount": 72,
                "portalThemeCheckCount": 970,
                "previousContentSha256": entry["beforeSha256"],
                "themeDeltaManifest": MANIFEST_REL,
                "themeDeltaManifestSha256": sha_file(manifest_path),
                "themeDeltaReview": REVIEW_REL,
                "themeDeltaReviewSha256": sha_file(ROOT / REVIEW_REL),
            })
            record["publicEvidence"] = current
            record.setdefault("publicQaEvidence", {})["themeC1Pre"] = {
                "mode": "public-theme-c1-pre", "path": report_rel, "sha256": sha_file(report_path),
                "passed": passed, "total": total, "pageSha256": entry["afterSha256"],
                "portalPages": 72, "portalChecks": 970,
            }
            for key in ("publicly_reachable", "public_content_verified"):
                record.setdefault("qualityEvidence", {})[key] = {
                    "procedure": "Actual canonical public byte identity and portal-wide light/dark/mobile theme interactions",
                    "checker": "Coordinator public fetch + Chromium QA",
                    "checkedAt": checked_at,
                    "sourceRevision": record["sourceCommit"],
                    "contentSha256": entry["afterSha256"],
                    "result": "PASS_C1_THEME_PRE_POST_PENDING",
                    "evidencePath": report_rel,
                    "error": None,
                }
            finalization = record.setdefault("finalization", {})
            finalization.setdefault("previousStatus", finalization.get("status"))
            finalization["status"] = "PUBLIC_THEME_DELTA_REGISTERED_POST_QA_PENDING"
            finalization["themeDelta"] = {
                "status": "PUBLIC_C1_REGISTERED_POST_QA_PENDING",
                "previousContentSha256": entry["beforeSha256"],
                "contentSha256": entry["afterSha256"],
                "portalCommit": args.portal_commit,
                "report": report_rel,
                "reportSha256": sha_file(report_path),
            }
            record["themeDeltaScopeNote"] = (
                "PUBLIC_THEME_C1_REGISTERED_POST_QA_PENDING: neue öffentliche Theme-Bytes sind byte-identisch und der "
                "portalweite C1-Theme-Report ist grün. Vorherige Public Evidence bleibt in publicEvidenceHistory. "
                "Öffentliche Post-/Repeat-/Shell-/Bibliotheks-/Atlas-Nachweise bleiben ausstehend; keine neue mathematische "
                "Verifikation oder RH-/M1/T09-/SSZ-Aussage folgt aus der Präsentationänderung."
            )
        page_registrations.append({
            "path": rel, "previousSha256": entry["beforeSha256"], "publicSha256": entry["afterSha256"],
            "httpStatus": 200, "browserChecks": passed, "browserCheckTotal": total,
            "curationIds": [record["id"] for _, record in records_by_page[rel]],
        })

    # Write the already updated objects exactly once per record.
    for rows in records_by_page.values():
        for path, record in rows:
            path.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    registration = {
        "schemaVersion": 1, "ok": True, "mode": "public-theme-delta-c1-registration",
        "portalCommit": args.portal_commit, "deploymentPublishedAt": published_at,
        "deploymentSha256": sha_bytes(deployment_bytes), "registeredAt": checked_at,
        "browserReport": report_rel, "browserReportSha256": sha_file(report_path),
        "portalPages": 72, "portalChecks": 970,
        "separateConsoleDiagnostics": len(report["consoleErrors"]),
        "separatePageErrors": len(report["pageErrors"]),
        "manifest": {"path": MANIFEST_REL, "sha256": sha_file(manifest_path)},
        "review": {"path": REVIEW_REL, "sha256": sha_file(ROOT / REVIEW_REL)},
        "pages": page_registrations,
        "curationIds": sorted(actual_ids),
        "scope": "Actual public C1 bytes and theme interactions only. Previous evidence preserved; C2 post/repeat remains separate. No mathematical or RH/M1/T09/SSZ closure.",
    }
    evidence_dir.mkdir(parents=True, exist_ok=True)
    (evidence_dir / "deployment.json").write_bytes(deployment_bytes)
    (evidence_dir / "theme-registration.json").write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "portalCommit": args.portal_commit, "pages": len(page_registrations),
                      "curationRecords": len(actual_ids), "portalChecks": 970,
                      "registration": (evidence_dir / "theme-registration.json").relative_to(ROOT).as_posix()}, indent=2))


if __name__ == "__main__":
    main()
