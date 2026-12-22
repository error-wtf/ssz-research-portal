#!/usr/bin/env python3
"""Register C2 public post/repeat evidence without rewriting C1 publicEvidence.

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
UNIT = "energy_reduction-1aed8cb6e3"
PAGE_REL = "proofs/rh-energy-reduction.html"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/rh-energy-reduction.md"
PUBLIC_PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
C1_COMMIT = "4106437a575b7262c6875c026c074d06872941b9"
PAGE_SHA = "dc563c86e51970aefcd3d8a8bd7c6074c277363e2f355f3b88804a146675cd3f"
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
    request = Request(url, headers={"User-Agent": "error-wtf-energy-c2-final-registration/1", "Cache-Control": "no-cache"})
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
    if not byte_verification.get("ok") or not all(row.get("byteIdentical") for row in byte_verification.get("artifacts", [])):
        raise ValueError("saved public C2 byte verification is not green")
    if len(byte_verification.get("artifacts", [])) != 5:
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

    # The saved comparison was taken before intentional review/curation metadata edits.
    # Page, curation and queue locals must still match that pre-edit comparison now.
    compared = {row["path"]: row for row in byte_verification["artifacts"]}
    for rel in (PAGE_REL, CURATION_REL, "data/proof-atlas/queue-items.json", "data/proof-atlas/work-queue.json"):
        if sha_file(ROOT / rel) != compared[rel]["localSha256"]:
            raise ValueError(f"local pre-edit artifact changed unexpectedly: {rel}")

    def public_report(rel: str, mode: str) -> tuple[Path, dict]:
        path = ROOT / rel
        report = json.loads(path.read_text(encoding="utf-8"))
        if not report.get("ok") or report.get("unit") != UNIT or report.get("mode") != mode:
            raise ValueError(f"invalid public declaration report: {rel}")
        if report.get("base") != PUBLIC_PREFIX.rstrip("/") or report.get("public") is not True:
            raise ValueError(f"report not executed against canonical public portal: {rel}")
        if report.get("pageSha256") != PAGE_SHA or report.get("passed") != 302 or report.get("total") != 302:
            raise ValueError(f"stale public declaration report: {rel}")
        if report.get("consoleErrors") or report.get("pageErrors") or report.get("responseErrors"):
            raise ValueError(f"public browser errors: {rel}")
        return path, report

    pre_path, pre = public_report("data/proof-atlas/qa/rh-energy-reduction-public-c1-pre/report.json", "pre")
    post_path, post = public_report("data/proof-atlas/qa/rh-energy-reduction-public-c2-post/report.json", "post")
    repeat_path, repeat = public_report("data/proof-atlas/qa/rh-energy-reduction-public-c2-repeat/report.json", "post")
    if post_path.read_bytes() != repeat_path.read_bytes():
        raise ValueError("C2 post and repeat reports are not byte-identical")

    shell_path = ROOT / "data/proof-atlas/qa/portal-shell-public-c2-energy/report.json"
    shell = json.loads(shell_path.read_text(encoding="utf-8"))
    if not shell.get("ok") or shell.get("base") != PUBLIC_PREFIX.rstrip("/"):
        raise ValueError("public shell report is not green/canonical")
    if shell.get("pageCount") != 39 or shell.get("passedPageCount") != 39 or shell.get("failedLinks"):
        raise ValueError("public shell page/link coverage mismatch")
    if shell.get("checkCount") != 1087 or shell.get("uniqueLocalLinksChecked") != 420:
        raise ValueError("public shell check/link counts mismatch")
    tested = shell.get("testedAssets") or {}
    if tested.get("shellVersion") != SHELL_VERSION or tested.get("qaScriptSha256") != sha_file(ROOT / "scripts/qa_portal_shell.py"):
        raise ValueError("public shell asset pins are stale")

    library_path = ROOT / "data/proof-atlas/qa/proofs-library-public-c2-energy/report.json"
    library = json.loads(library_path.read_text(encoding="utf-8"))
    summary = library.get("summary") or {}
    pagination = summary.get("pagination") or {}
    if not library.get("ok") or library.get("base") != PUBLIC_PREFIX.rstrip("/") or library.get("checkCount") != 210:
        raise ValueError("public library report mismatch")
    if summary.get("curationRecords") != 43 or summary.get("curatedHtmlPages") != 39 or summary.get("declarations") != 6909:
        raise ValueError("public library curation/declaration counts mismatch")
    if pagination.get("rowsCollected") != 6909 or pagination.get("missing") != 0 or pagination.get("extra") != 0:
        raise ValueError("public library pagination is incomplete")
    for key in ("consoleErrors", "pageErrors", "responseErrors"):
        if library.get(key):
            raise ValueError(f"public library browser errors: {key}")
    library_baseline_path = ROOT / "data/proof-atlas/qa/proofs-library-public-c2-exp/report.json"
    library_baseline = json.loads(library_baseline_path.read_text(encoding="utf-8"))
    if library.get("samplePageErrors") != library_baseline.get("samplePageErrors") or len(library.get("samplePageErrors", [])) != 9:
        raise ValueError("new or changed optional-sample errors beyond the preserved public baseline")

    atlas_path = ROOT / "data/proof-atlas/qa/rh-energy-reduction-public-c2-atlas-02/report.json"
    atlas = json.loads(atlas_path.read_text(encoding="utf-8"))
    if not atlas.get("ok") or atlas.get("unit") != UNIT or atlas.get("passed") != 9 or atlas.get("total") != 9:
        raise ValueError("public atlas deep-link report mismatch")
    if atlas.get("base") != PUBLIC_PREFIX.rstrip("/") or atlas.get("consoleErrors") or atlas.get("pageErrors") or atlas.get("responseErrors"):
        raise ValueError("public atlas browser errors")
    atlas_failed_path = ROOT / "data/proof-atlas/qa/rh-energy-reduction-public-c2-atlas/report.json"
    atlas_failed = json.loads(atlas_failed_path.read_text(encoding="utf-8"))
    if atlas_failed.get("ok") is not False or atlas_failed.get("passed") != 8 or atlas_failed.get("total") != 9:
        raise ValueError("initial atlas failed report is not preserved as expected")

    curation_path = ROOT / CURATION_REL
    curation = json.loads(curation_path.read_text(encoding="utf-8"))
    if curation.get("id") != UNIT or curation.get("detailPage", {}).get("path") != PAGE_REL:
        raise ValueError("curation identity mismatch")
    previous_public = curation.get("publicEvidence")
    if not isinstance(previous_public, dict) or previous_public.get("portalCommit") != C1_COMMIT:
        raise ValueError("C1 publicEvidence must be preserved, not rewritten")
    if previous_public.get("contentSha256") != PAGE_SHA or curation.get("publicEvidenceHistory") != []:
        raise ValueError("unexpected previous public evidence/history")
    if curation.get("review", {}).get("status") != "verified" or curation.get("derivationVerified") is not True:
        raise ValueError("local mathematical review is not verified")

    checked_at = datetime.now(timezone.utc).isoformat()
    public_qa = curation.setdefault("publicQaEvidence", {})
    public_qa["pre"] = {"path": pre_path.relative_to(ROOT).as_posix(), "sha256": sha_file(pre_path),
                        "passed": 302, "total": 302, "pageSha256": PAGE_SHA, "mode": "public-c1-pre"}
    public_qa["post"] = {"path": post_path.relative_to(ROOT).as_posix(), "sha256": sha_file(post_path),
                         "passed": 302, "total": 302, "pageSha256": PAGE_SHA, "mode": "public-c2-post"}
    public_qa["repeat"] = {"path": repeat_path.relative_to(ROOT).as_posix(), "sha256": sha_file(repeat_path),
                           "passed": 302, "total": 302, "pageSha256": PAGE_SHA, "mode": "public-c2-repeat-byte-identical-to-post"}
    public_qa["publicShell"] = {"path": shell_path.relative_to(ROOT).as_posix(), "sha256": sha_file(shell_path),
                                "pages": 39, "checks": 1087, "links": 420, "mode": "public-c2-shell"}
    public_qa["publicLibrary"] = {"path": library_path.relative_to(ROOT).as_posix(), "sha256": sha_file(library_path),
                                  "checks": 210, "curationRecords": 43, "curatedHtmlPages": 39,
                                  "rowsCollected": 6909, "mode": "public-c2-library",
                                  "optionalSampleErrorsBaseline": {"path": library_baseline_path.relative_to(ROOT).as_posix(),
                                  "sha256": sha_file(library_baseline_path), "count": 9,
                                  "comparison": "byte-identical-to-preserved-reference-baseline"}}
    public_qa["atlasDeepLink"] = {"path": atlas_path.relative_to(ROOT).as_posix(), "sha256": sha_file(atlas_path),
                                  "passed": 9, "total": 9, "mode": "public-c2-atlas"}
    public_qa["atlasInitialFailed"] = {"path": atlas_failed_path.relative_to(ROOT).as_posix(), "sha256": sha_file(atlas_failed_path),
                                       "passed": 8, "total": 9, "ok": False,
                                       "mode": "preserved-assertion-error-full-id-not-rendered-in-body"}

    curation["scopeNote"] = (
        "VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL nur für energy_reduction-1aed8cb6e3. "
        "publicEvidence bindet die tatsächlich geprüfte C1-Content-Revision; öffentliche C2-Post- und Repeat-QA sind jeweils 302/302, "
        "die Shell 39/39 mit 1.087 Checks/420 Links, die Bibliothek 210/210 mit 43 Datensätzen auf 39 Seiten und 6.909 Zeilen, "
        "der Atlas-Deep-Link 9/9. Der initiale 8/9-Atlas-Assertion-Fehllauf bleibt erhalten. Spätere Evidenz-Metadaten ändern keine Seitenbytes. "
        "Kein RH-Fortschritt, keine hprod/hdAP-Herleitung, kein Nanoda-Replay, keine externe Drittprüfung und kein Abschluss anderer Kopien-IDs."
    )
    curation["finalization"].update({
        "status": "VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL",
        "finalizedAt": checked_at,
        "publicVerifiedAt": checked_at,
        "publicEvidence": previous_public,
        "note": "Drei read-only Review-Turns; lokale und öffentliche Coordinator-Evidenz getrennt. C1 publicEvidence bleibt unverändert; C2 post/repeat/shell/library/atlas sind separate Nachweise. Kein Nanoda, keine externe Drittprüfung und keine Vollabdeckung der 6.909 Deklarationen.",
    })
    for key in ("publicly_reachable", "public_content_verified"):
        curation.setdefault("qualityEvidence", {})[key].update({
            "checkedAt": checked_at, "contentSha256": PAGE_SHA, "result": "PASS_PUBLIC_C2_POST_REPEAT",
            "evidencePath": post_path.relative_to(ROOT).as_posix(), "error": None,
        })
    for key in ("portal_shell_verified", "navigation_verified"):
        curation.setdefault("qualityEvidence", {})[key].update({
            "procedure": "Local and actual public native-shell/navigation browser verification",
            "checkedAt": checked_at, "result": "PASS_LOCAL_AND_PUBLIC_C2",
            "evidencePath": shell_path.relative_to(ROOT).as_posix(), "contentSha256": sha_file(shell_path), "error": None,
        })
    curation.setdefault("qualityEvidence", {})["public_library_verified"] = {
        "procedure": "Actual public pagination and all 6.909 rows", "checker": "Coordinator-QA/Chromium",
        "checkedAt": checked_at, "sourceRevision": curation["sourceCommit"], "contentSha256": sha_file(library_path),
        "result": "PASS_PUBLIC_C2", "evidencePath": library_path.relative_to(ROOT).as_posix(), "error": None,
    }
    curation.setdefault("qualityEvidence", {})["atlas_deep_link_verified"] = {
        "procedure": "Public Proofs -> Atlas fragment -> individual page and interaction", "checker": "Coordinator-QA/Chromium",
        "checkedAt": checked_at, "sourceRevision": curation["sourceCommit"], "contentSha256": sha_file(atlas_path),
        "result": "PASS_PUBLIC_C2", "evidencePath": atlas_path.relative_to(ROOT).as_posix(), "error": None,
    }
    curation["reviewArtifacts"]["report"]["sha256"] = sha_file(ROOT / REVIEW_REL)
    curation["integrityAudit"]["checkedAt"] = checked_at
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    registration = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "public-c2-post-metadata-registration",
        "portalCommit": args.portal_commit, "deploymentPublishedAt": deployment["publishedAt"],
        "deploymentSha256": sha_bytes(deployment_bytes), "registeredAt": checked_at,
        "pageUrl": PUBLIC_PREFIX + PAGE_REL, "pageSha256": PAGE_SHA,
        "publicEvidencePreserved": previous_public,
        "byteVerification": artifact(byte_path),
        "reports": {"pre": artifact(pre_path), "post": artifact(post_path), "repeat": artifact(repeat_path),
                    "publicShell": artifact(shell_path), "publicLibrary": artifact(library_path),
                    "publicLibraryBaseline": artifact(library_baseline_path),
                    "atlasDeepLink": artifact(atlas_path), "atlasInitialFailed": artifact(atlas_failed_path)},
        "scope": "Actual C2 deployment and byte comparisons plus public post/repeat/shell/library/atlas evidence. C1 publicEvidence is preserved; later metadata does not change page bytes. No new kernel replay, Nanoda, external review or RH/M1/T09/SSZ closure is claimed.",
    }
    (evidence_dir / "registration.json").write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "unit": UNIT, "portalCommit": args.portal_commit,
                      "publicEvidencePreservedCommit": C1_COMMIT, "post": "302/302", "repeat": "302/302",
                      "shell": "39/39", "library": "210/210", "atlas": "9/9",
                      "registration": (evidence_dir / "registration.json").relative_to(ROOT).as_posix()}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
