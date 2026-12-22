#!/usr/bin/env python3
"""Register weighted_split C2 public post/repeat evidence without rewriting C1.

Fail-closed against actual deployment metadata, saved public byte comparisons,
declaration-specific public browser reports, shell, library and atlas evidence.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.request import Request, urlopen

from portal_shell import SHELL_VERSION

ROOT = Path(__file__).resolve().parent.parent
UNIT = "weighted_split-59b5a4963b"
PAGE_REL = "proofs/rh-weighted-split.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/rh-weighted-split.md"
PUBLIC_REVIEW_REL = "data/proof-atlas/review/rh-weighted-split-public-c2.md"
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
PAGE_SHA = "8943c11f16b8791d09f066da808c0ed5df0a22a3227bc40ca6abaad68b57a52f"
HEX40 = re.compile(r"^[0-9a-f]{40}$")
PRE_REL = "data/proof-atlas/qa/rh-weighted-split-public-c1-pre/report.json"
POST_REL = "data/proof-atlas/qa/rh-weighted-split-public-c2-post/report.json"
REPEAT_REL = "data/proof-atlas/qa/rh-weighted-split-public-c2-repeat/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-public-c2-weighted/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-public-c2-weighted/report.json"
ATLAS_REL = "data/proof-atlas/qa/rh-weighted-split-public-c2-atlas/report.json"
BASELINE_REL = "data/proof-atlas/qa/proofs-library-public-c2-exp/report.json"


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
    request = Request(url, headers={"User-Agent": "error-wtf-weighted-split-c2-final-registration/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def artifact(path: Path) -> dict[str, str]:
    return {"path": path.relative_to(ROOT).as_posix(), "sha256": sha_file(path)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--portal-commit", required=True, help="actual public C2 commit")
    parser.add_argument("--evidence-dir", required=True)
    args = parser.parse_args()
    if not HEX40.fullmatch(args.portal_commit):
        parser.error("--portal-commit must be a full lowercase SHA-1")
    evidence_dir = relative_path(args.evidence_dir)
    evidence_rel = evidence_dir.relative_to(ROOT).as_posix()
    if not evidence_rel.startswith("data/proof-atlas/qa/"):
        raise ValueError("evidence directory must be under data/proof-atlas/qa/")

    deployment_path = evidence_dir / "deployment.json"
    byte_path = evidence_dir / "public-byte-verification.json"
    saved_deployment_bytes = deployment_path.read_bytes()
    saved_deployment = json.loads(saved_deployment_bytes)
    byte_verification = json.loads(byte_path.read_text(encoding="utf-8"))
    if saved_deployment.get("portalCommit") != args.portal_commit or byte_verification.get("portalCommit") != args.portal_commit:
        raise ValueError("saved deployment/byte verification commit mismatch")
    expected_compared = {PAGE_REL, CURATION_REL, REVIEW_REL, "data/proof-atlas/queue-items.json", "data/proof-atlas/work-queue.json"}
    if not byte_verification.get("ok") or not all(row.get("byteIdentical") for row in byte_verification.get("artifacts", [])):
        raise ValueError("saved public C2 byte verification is not green")
    if {row.get("path") for row in byte_verification.get("artifacts", [])} != expected_compared:
        raise ValueError("expected page, curation, review and two queue byte comparisons")

    status, deployment_bytes = fetch(PUBLIC_PREFIX + "data/proof-atlas/deployment.json?finalize=" + args.portal_commit)
    if status != 200 or deployment_bytes != saved_deployment_bytes:
        raise ValueError("public deployment changed or is not byte-identical to saved C2 metadata")
    deployment = json.loads(deployment_bytes)
    if deployment.get("pageUrl") != PUBLIC_PREFIX or not deployment.get("publishedAt", "").endswith("Z"):
        raise ValueError("invalid public deployment metadata")
    status, public_page = fetch(PUBLIC_PREFIX + PAGE_REL + "?finalize=" + args.portal_commit)
    local_page = (ROOT / PAGE_REL).read_bytes()
    if status != 200 or public_page != local_page or sha_bytes(public_page) != PAGE_SHA:
        raise ValueError("public page is not the pinned byte-identical page")

    def public_report(rel: str, mode: str) -> tuple[Path, dict]:
        path = ROOT / rel
        report = json.loads(path.read_text(encoding="utf-8"))
        if not report.get("ok") or report.get("unit") != UNIT or report.get("mode") != mode:
            raise ValueError(f"invalid public declaration report: {rel}")
        if report.get("base") != PUBLIC_PREFIX.rstrip("/") or report.get("public") is not True:
            raise ValueError(f"report not executed against canonical public portal: {rel}")
        if report.get("pageSha256") != PAGE_SHA or report.get("passed") != 230 or report.get("total") != 230:
            raise ValueError(f"stale public declaration report: {rel}")
        if report.get("consoleErrors") or report.get("pageErrors") or report.get("responseErrors"):
            raise ValueError(f"public browser errors: {rel}")
        return path, report

    pre_path, pre = public_report(PRE_REL, "pre")
    post_path, post = public_report(POST_REL, "post")
    repeat_path, repeat = public_report(REPEAT_REL, "post")
    if post_path.read_bytes() != repeat_path.read_bytes():
        raise ValueError("C2 post and repeat reports are not byte-identical")

    shell_path = ROOT / SHELL_REL
    shell = json.loads(shell_path.read_text(encoding="utf-8"))
    if not shell.get("ok") or shell.get("base") != PUBLIC_PREFIX.rstrip("/"):
        raise ValueError("public shell report is not green/canonical")
    if shell.get("pageCount") != 40 or shell.get("passedPageCount") != 40 or shell.get("failedLinks"):
        raise ValueError("public shell page/link coverage mismatch")
    if shell.get("checkCount") != 1116 or shell.get("uniqueLocalLinksChecked") != 426:
        raise ValueError("public shell check/link counts mismatch")
    tested = shell.get("testedAssets") or {}
    if tested.get("shellVersion") != SHELL_VERSION or tested.get("qaScriptSha256") != sha_file(ROOT / "scripts/qa_portal_shell.py"):
        raise ValueError("public shell asset pins are stale")

    library_path = ROOT / LIBRARY_REL
    library = json.loads(library_path.read_text(encoding="utf-8"))
    summary = library.get("summary") or {}
    pagination = summary.get("pagination") or {}
    if not library.get("ok") or library.get("base") != PUBLIC_PREFIX.rstrip("/") or library.get("checkCount") != 210:
        raise ValueError("public library report mismatch")
    if summary.get("curationRecords") != 44 or summary.get("curatedHtmlPages") != 40 or summary.get("declarations") != 6909:
        raise ValueError("public library curation/declaration counts mismatch")
    if pagination.get("rowsCollected") != 6909 or pagination.get("pagesVisited") != 70 or pagination.get("missing") != 0 or pagination.get("extra") != 0:
        raise ValueError("public library pagination is incomplete")
    for key in ("consoleErrors", "pageErrors", "responseErrors"):
        if library.get(key):
            raise ValueError(f"public library browser errors: {key}")
    baseline_path = ROOT / BASELINE_REL
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    if library.get("samplePageErrors") != baseline.get("samplePageErrors") or len(library.get("samplePageErrors", [])) != 9:
        raise ValueError("new or changed optional-sample errors beyond the preserved public baseline")

    atlas_path = ROOT / ATLAS_REL
    atlas = json.loads(atlas_path.read_text(encoding="utf-8"))
    if not atlas.get("ok") or atlas.get("unit") != UNIT or atlas.get("passed") != 9 or atlas.get("total") != 9:
        raise ValueError("public atlas deep-link report mismatch")
    if atlas.get("base") != PUBLIC_PREFIX.rstrip("/") or atlas.get("consoleErrors") or atlas.get("pageErrors") or atlas.get("responseErrors"):
        raise ValueError("public atlas browser errors")

    public_review_path = ROOT / PUBLIC_REVIEW_REL
    public_review_text = public_review_path.read_text(encoding="utf-8")
    if args.portal_commit not in public_review_text or "VERIFIED_PUBLIC_C2_POST_REPEAT" not in public_review_text:
        raise ValueError("public C2 appendix is missing or stale")

    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    if curation.get("id") != UNIT or curation.get("detailPage", {}).get("path") != PAGE_REL:
        raise ValueError("curation identity mismatch")
    previous_public = curation.get("publicEvidence")
    if not isinstance(previous_public, dict) or not HEX40.fullmatch(previous_public.get("portalCommit", "")):
        raise ValueError("C1 publicEvidence must be present and preserved")
    if previous_public.get("contentSha256") != PAGE_SHA or curation.get("publicEvidenceHistory") != []:
        raise ValueError("unexpected previous public evidence/history")
    if curation.get("review", {}).get("status") != "verified" or curation.get("derivationVerified") is not True:
        raise ValueError("local mathematical review is not verified")

    checked_at = datetime.now(timezone.utc).isoformat()
    public_qa = curation.setdefault("publicQaEvidence", {})
    public_qa["pre"] = {"path": PRE_REL, "sha256": sha_file(pre_path), "passed": 230, "total": 230,
                        "pageSha256": PAGE_SHA, "mode": "public-c1-pre"}
    public_qa["post"] = {"path": POST_REL, "sha256": sha_file(post_path), "passed": 230, "total": 230,
                         "pageSha256": PAGE_SHA, "mode": "public-c2-post"}
    public_qa["repeat"] = {"path": REPEAT_REL, "sha256": sha_file(repeat_path), "passed": 230, "total": 230,
                           "pageSha256": PAGE_SHA, "mode": "public-c2-repeat-byte-identical-to-post"}
    public_qa["publicShell"] = {"path": SHELL_REL, "sha256": sha_file(shell_path), "pages": 40,
                                "checks": 1116, "links": 426, "mode": "public-c2-shell"}
    public_qa["publicLibrary"] = {"path": LIBRARY_REL, "sha256": sha_file(library_path), "checks": 210,
                                  "curationRecords": 44, "curatedHtmlPages": 40, "rowsCollected": 6909,
                                  "pagesVisited": 70, "mode": "public-c2-library",
                                  "optionalSampleErrorsBaseline": {"path": BASELINE_REL, "sha256": sha_file(baseline_path),
                                  "count": 9, "comparison": "byte-identical-to-preserved-reference-baseline"}}
    public_qa["atlasDeepLink"] = {"path": ATLAS_REL, "sha256": sha_file(atlas_path), "passed": 9, "total": 9,
                                  "mode": "public-c2-atlas"}

    curation["scopeNote"] = (
        "VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL nur für weighted_split-59b5a4963b. "
        "publicEvidence bindet die tatsächlich geprüfte C1-Content-Revision; öffentliche C2-Post- und Repeat-QA sind jeweils 230/230, "
        "die Shell 40/40 mit 1.116 Checks/426 Links, die Bibliothek 210/210 mit 44 Datensätzen auf 40 Seiten und 6.909 Zeilen, "
        "der Atlas-Deep-Link 9/9. Spätere Evidenz-Metadaten ändern keine Seitenbytes. "
        "Kein RH-Fortschritt, keine hS/hcoef-Herleitung, kein Nanoda-Replay, keine externe Drittprüfung und kein Abschluss anderer Kopien-IDs."
    )
    curation["publicVerificationScope"] = (
        "PUBLIC_COORDINATOR_C2: tatsächliche öffentliche Bytes und Chromium-Interaktionen; keine externe Drittprüfung. "
        "Der mathematische Reviewstatus bleibt ausdrücklich LOCAL_L0; Nanoda und Gesamt-Repository-Build bleiben NOT_RUN."
    )
    curation["finalization"].update({
        "status": "VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL",
        "finalizedAt": checked_at, "publicVerifiedAt": checked_at, "publicEvidence": previous_public,
        "note": "Vier read-only Review-Turns; lokale und öffentliche Coordinator-Evidenz getrennt. C1 publicEvidence bleibt unverändert; C2 post/repeat/shell/library/atlas sind separate Nachweise. Kein Nanoda, keine externe Drittprüfung und keine Vollabdeckung der 6.909 Deklarationen.",
    })
    for key in ("publicly_reachable", "public_content_verified"):
        curation.setdefault("qualityEvidence", {})[key].update({
            "checkedAt": checked_at, "contentSha256": PAGE_SHA, "result": "PASS_PUBLIC_C2_POST_REPEAT",
            "evidencePath": POST_REL, "error": None,
        })
    for key in ("portal_shell_verified", "navigation_verified"):
        curation.setdefault("qualityEvidence", {})[key].update({
            "procedure": "Local and actual public native-shell/navigation browser verification",
            "checkedAt": checked_at, "result": "PASS_LOCAL_AND_PUBLIC_C2",
            "evidencePath": SHELL_REL, "contentSha256": sha_file(shell_path), "error": None,
        })
    curation.setdefault("qualityEvidence", {})["public_library_verified"] = {
        "procedure": "Actual public pagination and all 6.909 rows", "checker": "Coordinator-QA/Chromium",
        "checkedAt": checked_at, "sourceRevision": curation["sourceCommit"], "contentSha256": sha_file(library_path),
        "result": "PASS_PUBLIC_C2", "evidencePath": LIBRARY_REL, "error": None,
    }
    curation.setdefault("qualityEvidence", {})["atlas_deep_link_verified"] = {
        "procedure": "Public Proofs -> Atlas fragment -> individual page and interaction", "checker": "Coordinator-QA/Chromium",
        "checkedAt": checked_at, "sourceRevision": curation["sourceCommit"], "contentSha256": sha_file(atlas_path),
        "result": "PASS_PUBLIC_C2", "evidencePath": ATLAS_REL, "error": None,
    }
    curation["reviewArtifacts"]["report"]["sha256"] = sha_file(ROOT / REVIEW_REL)
    curation["publicReviewArtifacts"] = {"report": artifact(public_review_path)}
    curation["integrityAudit"]["checkedAt"] = checked_at
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    registration = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "public-c2-post-metadata-registration",
        "portalCommit": args.portal_commit, "deploymentPublishedAt": deployment["publishedAt"],
        "deploymentSha256": sha_bytes(deployment_bytes), "registeredAt": checked_at,
        "pageUrl": PUBLIC_PREFIX + PAGE_REL, "pageSha256": PAGE_SHA,
        "publicEvidencePreserved": previous_public, "byteVerification": artifact(byte_path),
        "reports": {"pre": artifact(pre_path), "post": artifact(post_path), "repeat": artifact(repeat_path),
                    "publicShell": artifact(shell_path), "publicLibrary": artifact(library_path),
                    "publicLibraryBaseline": artifact(baseline_path), "atlasDeepLink": artifact(atlas_path),
                    "publicReview": artifact(public_review_path)},
        "scope": "Actual C2 deployment and byte comparisons plus public post/repeat/shell/library/atlas evidence. C1 publicEvidence is preserved; later metadata does not change page bytes. No new kernel replay, Nanoda, external review or RH/M1/T09/SSZ closure is claimed.",
    }
    (evidence_dir / "registration.json").write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "unit": UNIT, "portalCommit": args.portal_commit,
                      "publicEvidencePreservedCommit": previous_public["portalCommit"], "post": "230/230", "repeat": "230/230",
                      "shell": "40/40", "library": "210/210", "atlas": "9/9",
                      "registration": (evidence_dir / "registration.json").relative_to(ROOT).as_posix()}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
