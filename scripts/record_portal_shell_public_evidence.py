#!/usr/bin/env python3
"""Record public shell evidence only from fetched bytes and a green public browser report.

The previous publicEvidence object is preserved in publicEvidenceHistory.  This
script never copies an old content hash to a new page and never marks a page
public from a local report alone. It revalidates records that already have
publicEvidence; a first public registration needs a declaration-specific
procedure. Pending drafts are excluded only when their IDs are explicitly
passed with --allow-pending-id and are listed in the resulting report.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.request import Request, urlopen

from portal_shell import SHELL_VERSION

ROOT = Path(__file__).resolve().parent.parent
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
DEPLOYMENT_URL = PUBLIC_PREFIX + "data/proof-atlas/deployment.json"
DELTA_REVIEW = "data/proof-atlas/review/portal-shell-migration-delta.md"
HEX40 = re.compile(r"^[0-9a-f]{40}$")


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def relative_path(value: str) -> Path:
    pure = PurePosixPath(value)
    if pure.is_absolute() or ".." in pure.parts or not pure.parts:
        raise ValueError(f"unsafe repository-relative path: {value}")
    path = ROOT.joinpath(*pure.parts)
    path.resolve().relative_to(ROOT)
    return path


def fetch(url: str) -> tuple[int, bytes]:
    request = Request(url, headers={"User-Agent": "SSZ-public-evidence-verifier/1"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--portal-commit", required=True)
    parser.add_argument("--browser-report", required=True, help="repository-relative green public qa_portal_shell.py report")
    parser.add_argument("--evidence-dir", required=True, help="repository-relative output directory")
    parser.add_argument("--expected-records", type=int, default=41,
                        help="expected records with previous publicEvidence (baseline: 41)")
    parser.add_argument("--expected-pages", type=int, default=37,
                        help="expected distinct pages with previous publicEvidence (baseline: 37)")
    parser.add_argument("--allow-pending-id", action="append", default=[],
                        help="explicit draft ID excluded from this baseline revalidation; repeatable")
    args = parser.parse_args()
    if args.expected_records < 0 or args.expected_pages < 0:
        parser.error("expected counts must be non-negative")
    if len(set(args.allow_pending_id)) != len(args.allow_pending_id):
        parser.error("--allow-pending-id must not contain duplicates")
    if not HEX40.fullmatch(args.portal_commit):
        parser.error("--portal-commit must be a full lowercase SHA-1")
    browser_path = relative_path(args.browser_report)
    evidence_dir = relative_path(args.evidence_dir)
    browser_relative = browser_path.relative_to(ROOT).as_posix()
    evidence_relative = evidence_dir.relative_to(ROOT).as_posix()
    if not browser_relative.startswith("data/proof-atlas/qa/") or not evidence_relative.startswith("data/proof-atlas/qa/"):
        raise ValueError("browser report and evidence directory must be under data/proof-atlas/qa/")
    if not (ROOT / DELTA_REVIEW).is_file():
        raise ValueError(f"missing delta review: {DELTA_REVIEW}")
    browser = json.loads(browser_path.read_text(encoding="utf-8"))
    if not browser.get("ok") or browser.get("mode") != "local-chromium-portal-shell":
        raise ValueError("browser report is not a green portal-shell report")
    if browser.get("base") != PUBLIC_PREFIX.rstrip("/"):
        raise ValueError("browser report was not executed against the canonical public portal")
    tested = browser.get("testedAssets") or {}
    if tested.get("shellVersion") != SHELL_VERSION or not isinstance(browser.get("testedAt"), str):
        raise ValueError("browser report is not pinned to the current shell and test time")
    for key, relative in {
        "proofPageCssSha256": "assets/css/proof-page.css",
        "proofPageJsSha256": "assets/js/proof-page.js",
        "siteJsSha256": "assets/js/site.js",
        "qaScriptSha256": "scripts/qa_portal_shell.py",
    }.items():
        if tested.get(key) != sha((ROOT / relative).read_bytes()):
            raise ValueError(f"browser report asset hash is stale: {key}")
    if (browser.get("pageCount") != args.expected_pages
            or browser.get("passedPageCount") != args.expected_pages or browser.get("failedLinks")):
        raise ValueError(f"public browser report does not cover all {args.expected_pages} expected pages and links")
    browser_pages = {row["path"]: row for row in browser["pages"]}
    if len(browser_pages) != args.expected_pages or not all(row.get("ok") for row in browser_pages.values()):
        raise ValueError("public browser report has a missing or failed page")

    deployment_status, deployment_bytes = fetch(DEPLOYMENT_URL)
    if deployment_status != 200:
        raise ValueError(f"deployment metadata HTTP {deployment_status}")
    deployment = json.loads(deployment_bytes)
    if deployment.get("portalCommit") != args.portal_commit:
        raise ValueError(f"public deployment commit {deployment.get('portalCommit')} != {args.portal_commit}")
    if deployment.get("pageUrl") != PUBLIC_PREFIX:
        raise ValueError("unexpected public deployment pageUrl")
    published_at = deployment.get("publishedAt")
    if not isinstance(published_at, str) or not published_at.endswith("Z"):
        raise ValueError("invalid deployment publishedAt")

    records = []
    pending_records = []
    for path in sorted((ROOT / "data/proof-atlas/curation").glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        detail = record.get("detailPage") or {}
        relative = detail.get("path")
        if relative:
            previous = record.get("publicEvidence")
            if not isinstance(previous, dict):
                if record.get("id") in args.allow_pending_id:
                    pending_records.append(record.get("id"))
                    continue
                raise ValueError(f"missing previous publicEvidence for {record.get('id')}; "
                                 "use an explicit --allow-pending-id only for a baseline revalidation")
            source_hash = previous.get("sourceHash")
            if not isinstance(source_hash, str) or not record.get("fullSourceSha256", "").startswith(source_hash):
                raise ValueError(f"source hash mismatch for {record.get('id')}")
            records.append((path, record, relative))
    if set(pending_records) != set(args.allow_pending_id):
        raise ValueError(f"allowed pending IDs do not match actual pending records: {pending_records}")
    if (len(records) != args.expected_records
            or len({relative for _, _, relative in records}) != args.expected_pages):
        raise ValueError(f"expected {args.expected_records} public curation records on "
                         f"{args.expected_pages} distinct pages")
    if set(browser_pages) != {relative for _, _, relative in records}:
        raise ValueError("browser pages and public curation detail pages differ")

    def verify(item):
        path, record, relative = item
        url = PUBLIC_PREFIX + relative
        status, public_bytes = fetch(url + "?shell-evidence=" + args.portal_commit)
        local_bytes = (ROOT / relative).read_bytes()
        public_hash = sha(public_bytes)
        local_hash = sha(local_bytes)
        previous = record.get("publicEvidence")
        row = {
            "id": record["id"],
            "path": relative,
            "url": url,
            "httpStatus": status,
            "localSha256": local_hash,
            "publicSha256": public_hash,
            "byteIdentical": status == 200 and public_bytes == local_bytes,
            "previousContentSha256": previous.get("contentSha256") if isinstance(previous, dict) else None,
            "browserCheckCount": len(browser_pages[relative]["checks"]),
            "browserOk": browser_pages[relative]["ok"],
        }
        if not row["byteIdentical"] or not row["browserOk"]:
            raise ValueError(f"public verification failed for {record['id']}: {row}")
        return path, record, relative, url, public_hash, previous, row

    with ThreadPoolExecutor(max_workers=6) as pool:
        verified = list(pool.map(verify, records))

    checked_at = datetime.now(timezone.utc).isoformat()
    evidence_dir.mkdir(parents=True, exist_ok=True)
    (evidence_dir / "deployment.json").write_bytes(deployment_bytes)
    rows = []
    for path, record, relative, url, public_hash, previous, row in verified:
        if not isinstance(previous, dict):
            raise ValueError(f"missing previous publicEvidence for {record['id']}")
        source_hash = previous.get("sourceHash")
        if not isinstance(source_hash, str) or not record.get("fullSourceSha256", "").startswith(source_hash):
            raise ValueError(f"source hash mismatch for {record['id']}")
        history = record.setdefault("publicEvidenceHistory", [])
        entry = {
            "supersededAt": checked_at,
            "reason": f"native-portal-shell-{SHELL_VERSION}",
            "deltaReview": DELTA_REVIEW,
            "evidence": previous,
        }
        if entry not in history:
            history.append(entry)
        record["publicEvidence"] = {
            "checkedAt": checked_at,
            "contentSha256": public_hash,
            "deploymentPublishedAt": published_at,
            "evidenceDir": evidence_relative,
            "httpStatus": 200,
            "portalCommit": args.portal_commit,
            "sourceHash": source_hash,
            "url": url,
            "contentVerified": "public-bytes-byte-identical-to-local",
            "browserReport": browser_relative,
            "browserReportSha256": sha(browser_path.read_bytes()),
            "browserCheckCount": row["browserCheckCount"],
            "deltaReview": DELTA_REVIEW,
        }
        path.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        rows.append(row)

    report = {
        "schemaVersion": 1,
        "ok": True,
        "mode": "public-shell-content-and-browser-evidence",
        "portalCommit": args.portal_commit,
        "deploymentPublishedAt": published_at,
        "checkedAt": checked_at,
        "recordCount": len(rows),
        "distinctPageCount": len({row["path"] for row in rows}),
        "expectedRecordCount": args.expected_records,
        "expectedPageCount": args.expected_pages,
        "pendingRecordsExcludedFromBaseline": sorted(pending_records),
        "browserReport": browser_relative,
        "browserReportSha256": sha(browser_path.read_bytes()),
        "browserCheckCount": browser["checkCount"],
        "uniqueLocalLinksChecked": browser["uniqueLocalLinksChecked"],
        "deltaReview": DELTA_REVIEW,
        "scriptSha256": sha(Path(__file__).read_bytes()),
        "pages": rows,
        "scope": "Public byte identity and native-shell browser interactions only. Previous mathematical reviews and declaration-specific QA remain separate; no new kernel replay, mathematical proof, RH/M1/SSZ closure or external third-party review is claimed.",
    }
    (evidence_dir / "content-hashes.json").write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({key: report[key] for key in ("ok", "portalCommit", "recordCount", "distinctPageCount", "browserCheckCount", "uniqueLocalLinksChecked")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
