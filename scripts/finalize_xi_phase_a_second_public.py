"""Fail-closed public C2 finalization for exactly one A_second unit.

Validates canonical C2 deployment bytes, pre/post/repeat declaration QA,
public light/dark theme passes, shell, complete library pagination, atlas
deep links, formal pins, three LOCAL_L0 reviews and the released worker.
No legacy theme record is involved. Nanoda, external review, RH/M1/T09/SSZ
closure and full repository coverage remain unclaimed.
"""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_second-1c16dda788"
NAME = "RHPhaseParity.A_second"
C1 = "7bbda9b80d0257658c81a93e7fd39cb65890d5ce"
C2 = "cf31e3abd8f5b9d2915294c50f717e64f9236b32"
PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
BASE = PREFIX.rstrip("/")
PAGE_REL = "proofs/xi-phase-a-second.html"
PAGE_SHA = "6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl"
PIN_SHA = "a7df26822819c817d4f307c9179f48dc133b021de721fc04cdffe93a9c06dab2"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
EV = "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722"
OUT_REL = "data/proof-atlas/qa/xi-phase-a-second-public-finalization.json"
DEPLOYMENT_REL = "data/proof-atlas/qa/xi-phase-a-second-public-c2-post/deployment.json"
PRE_REL = "data/proof-atlas/qa/xi-phase-a-second-public-c1-pre/report.json"
POST_REL = "data/proof-atlas/qa/xi-phase-a-second-public-c2-post/report.json"
REPEAT_REL = "data/proof-atlas/qa/xi-phase-a-second-public-c2-repeat/report.json"
THEME_PRE_REL = "data/proof-atlas/qa/theme-portal-a-second-public-c1-pre/report.json"
THEME_POST_REL = "data/proof-atlas/qa/theme-portal-a-second-public-c2-post/report.json"
THEME_REPEAT_REL = "data/proof-atlas/qa/theme-portal-a-second-public-c2-repeat/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-a-second-public-c2/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-a-second-public-c2/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-a-second-public-c2-atlas/report.json"


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha(rel):
    return sha_bytes((ROOT / rel).read_bytes())


def load(rel):
    return json.loads((ROOT / rel).read_text(encoding="utf-8"))


def artifact(rel):
    path = ROOT / rel
    return {"path": rel, "sha256": sha(rel), "bytes": path.stat().st_size}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def fetch(url):
    request = Request(url, headers={"User-Agent": "error-wtf-a-second-public-finalizer/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def page_report(rel):
    report = load(rel)
    require(report.get("ok") and report.get("unit") == UNIT and report.get("base") == BASE, f"page report identity: {rel}")
    require(report.get("passed") == report.get("total") == 83, f"page report not 83/83: {rel}")
    require(report.get("pageSha256") == report.get("localPageSha256") == report.get("servedPageSha256") == PAGE_SHA,
            f"page report hash: {rel}")
    require(report.get("httpStatus") == 200, f"page report HTTP: {rel}")
    require(not report.get("consoleErrors") and not report.get("pageErrors") and not report.get("responseErrors"),
            f"page report browser errors: {rel}")
    require(report.get("numericalReferenceSha256") == sha(f"{EV}/numerical-references.json"), f"reference pin: {rel}")
    return report


def theme_report(rel):
    report = load(rel)
    require(report.get("ok") and report.get("base") == BASE and report.get("pageCount") == 73
            and report.get("checkCount") == 984, f"theme identity/counts: {rel}")
    require(not report.get("failedChecks") and not report.get("failedContrasts") and not report.get("responseErrors"),
            f"theme failures: {rel}")
    require(len(report.get("consoleErrors", [])) == 90 and len(report.get("pageErrors", [])) == 2,
            f"theme diagnostic baseline: {rel}")
    return report


def main():
    require(sha(PAGE_REL) == PAGE_SHA and sha(PIN_REL) == PIN_SHA, "reviewed page/kernel pin changed")
    status, deployment_bytes = fetch(PREFIX + "data/proof-atlas/deployment.json?finalize=" + C2)
    require(status == 200, "canonical deployment metadata unavailable")
    deployment = json.loads(deployment_bytes)
    require(deployment.get("portalCommit") == C2 and deployment.get("pageUrl") == PREFIX, "public deployment is not C2")
    require(isinstance(deployment.get("publishedAt"), str) and deployment["publishedAt"].endswith("Z"), "invalid publishedAt")
    status, public_page = fetch(PREFIX + PAGE_REL + "?finalize=" + C2)
    require(status == 200 and public_page == (ROOT / PAGE_REL).read_bytes(), "public C2 page bytes differ")
    deployment_path = ROOT / DEPLOYMENT_REL
    deployment_path.write_bytes(deployment_bytes)

    pre = page_report(PRE_REL)
    post = page_report(POST_REL)
    repeat = page_report(REPEAT_REL)
    require((ROOT / POST_REL).read_bytes() == (ROOT / REPEAT_REL).read_bytes(), "post/repeat reports not byte-identical")
    require(pre["servedPageSha256"] == post["servedPageSha256"] == repeat["servedPageSha256"] == sha_bytes(public_page),
            "pre/post/repeat public page identity mismatch")
    theme_pre = theme_report(THEME_PRE_REL)
    theme_post = theme_report(THEME_POST_REL)
    theme_repeat = theme_report(THEME_REPEAT_REL)

    shell = load(SHELL_REL)
    require(shell.get("ok") and shell.get("base") == BASE and shell.get("pageCount") == shell.get("passedPageCount") == 43,
            "public shell not 43/43")
    require(shell.get("checkCount") == 1206 and shell.get("uniqueLocalLinksChecked") == 453 and not shell.get("failedLinks"),
            "public shell checks/links")
    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library.get("ok") and library.get("base") == BASE and len(library.get("checks", [])) == 210
            and all(row.get("ok") for row in library["checks"]), "public library not 210/210")
    require(summary.get("curationRecords") == 47 and summary.get("curatedHtmlPages") == 43
            and summary.get("declarations") == 6909, "public library record/page/declaration counts")
    pagination = summary["pagination"]
    require(pagination.get("rowsCollected") == 6909 and pagination.get("pagesVisited") == 70
            and pagination.get("missing") == pagination.get("extra") == 0, "public library pagination")
    require(len(library.get("samplePageErrors", [])) == 8 and not library.get("consoleErrors")
            and not library.get("pageErrors") and not library.get("responseErrors"), "public library diagnostic baseline")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(rel) == expected, f"public library tested input stale: {rel}")
    atlas = load(ATLAS_REL)
    require(atlas.get("ok") and atlas.get("base") == BASE and atlas.get("unit") == UNIT
            and atlas.get("passed") == atlas.get("total") == 10, "public atlas not 10/10")
    require(not atlas.get("consoleErrors") and not atlas.get("pageErrors") and not atlas.get("responseErrors"),
            "public atlas browser errors")

    for suffix in ("run1", "run2"):
        target_rel = f"{EV}/official-{suffix}/reproduction.json"
        control_rel = f"{EV}/official-control-{suffix}/reproduction.json"
        target = load(target_rel)
        control = load(control_rel)
        require(target.get("ok") and target.get("recordEqualsPin") and target.get("noSorryAx"), f"official target {suffix}")
        require(control.get("ok") and not control.get("independentChainUsesTarget"), f"official control {suffix}")
    require((ROOT / f"{EV}/official-run1/reproduction.json").read_bytes()
            == (ROOT / f"{EV}/official-run2/reproduction.json").read_bytes(), "official target runs differ")
    require((ROOT / f"{EV}/official-control-run1/reproduction.json").read_bytes()
            == (ROOT / f"{EV}/official-control-run2/reproduction.json").read_bytes(), "official control runs differ")
    for rel, marker in (
        ("data/proof-atlas/review/xi-phase-a-second-initial.md", "Verdict: VALID"),
        ("data/proof-atlas/review/xi-phase-a-second-delta.md", "DELTA VERDICT:      VALID"),
        ("data/proof-atlas/review/xi-phase-a-second-redaction-delta.md", "Third-delta verdict: VALID"),
    ):
        require(marker in (ROOT / rel).read_text(encoding="utf-8"), f"review verdict missing: {rel}")
    require(PAGE_SHA in (ROOT / "data/proof-atlas/review/xi-phase-a-second.md").read_text(encoding="utf-8"),
            "combined review page binding missing")

    worker = load("data/proof-atlas/worker-state.json")
    work = load("data/proof-atlas/work-queue.json")
    queue = load("data/proof-atlas/queue-items.json")
    item = next(row for row in queue["items"] if row["id"] == UNIT)
    require(worker.get("active") is None, "worker claim still active")
    require(work.get("curationRecords") == 47 and work.get("fullyComplete14of14") == 47
            and work.get("fieldTotals", {}).get("publicly_reachable") == 47 and work.get("staleCount") == 0,
            "public queue counts")
    require(item.get("complete") and not item.get("nextActions") and all(item.get("fields", {}).values()),
            "target queue item incomplete")
    require(work.get("nextActionCounts", {}).get("deploy_and_http_verify", 0) == 0, "public-pending work remains")
    require(not [row for row in queue["items"] if "deploy_and_http_verify" in row.get("nextActions", [])],
            "legacy or new deployment pending ID remains")

    curation_path = ROOT / CURATION_REL
    curation = load(CURATION_REL)
    require(curation.get("id") == UNIT and curation.get("fullName") == NAME and curation.get("derivationVerified") is True,
            "curation identity/derivation")
    require(curation.get("finalization", {}).get("status") == "PUBLIC_EVIDENCE_REGISTERED_POST_QA_PENDING",
            "C1 registration prerequisite")
    public_evidence = curation.get("publicEvidence") or {}
    require(public_evidence.get("portalCommit") == C1 and public_evidence.get("contentSha256") == PAGE_SHA
            and public_evidence.get("httpStatus") == 200, "C1 public evidence pin")
    theme_evidence = curation.get("themeEvidence") or {}
    require(theme_evidence.get("sharedCssChanged") is False and theme_evidence.get("changedLegacyPages") == 0
            and theme_evidence.get("affectedLegacyCurationRecords") == 0, "legacy theme records are in scope")
    require(curation.get("localQaEvidence") and load("data/proof-atlas/qa/xi-phase-a-second-local-finalization.json").get("ok"),
            "local L0 evidence missing")

    now = datetime.now(timezone.utc).isoformat()
    curation["publicQaEvidence"] = {
        "pre": {**artifact(PRE_REL), "passed": 83, "total": 83, "mode": "public-c1-pre"},
        "post": {**artifact(POST_REL), "passed": 83, "total": 83, "mode": "public-c2-post"},
        "repeat": {**artifact(REPEAT_REL), "passed": 83, "total": 83, "mode": "public-c2-repeat", "byteIdenticalToPost": True},
        "themePre": {**artifact(THEME_PRE_REL), "pages": 73, "checks": 984},
        "themePost": {**artifact(THEME_POST_REL), "pages": 73, "checks": 984},
        "themeRepeat": {**artifact(THEME_REPEAT_REL), "pages": 73, "checks": 984},
        "shell": {**artifact(SHELL_REL), "pages": 43, "checks": 1206, "links": 453, "failedLinks": 0},
        "library": {**artifact(LIBRARY_REL), "checks": 210, "records": 47, "htmlPages": 43, "rows": 6909, "paginationPages": 70},
        "atlas": {**artifact(ATLAS_REL), "passed": 10, "total": 10},
        "deployment": artifact(DEPLOYMENT_REL),
    }
    curation["themeEvidence"].update({
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0",
        "publicReports": {"pre": artifact(THEME_PRE_REL), "post": artifact(THEME_POST_REL), "repeat": artifact(THEME_REPEAT_REL)},
        "publicPages": 73, "publicChecks": 984, "publicFailedChecks": 0, "publicFailedContrasts": 0,
        "separateConsoleDiagnostics": 90, "separatePageErrors": 2,
    })

    def qe(result, procedure, evidence_path, content_sha, checker="Coordinator public fetch + Chromium QA"):
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha, "error": None,
                "evidencePath": evidence_path, "procedure": procedure, "result": result,
                "sourceRevision": curation["sourceCommit"]}

    quality = curation.setdefault("qualityEvidence", {})
    quality["publicly_reachable"] = qe("PASS_PUBLIC_C2", "Canonical C2 deployment metadata and byte-identical public page", DEPLOYMENT_REL, sha(DEPLOYMENT_REL))
    quality["public_content_verified"] = qe("PASS_PUBLIC_C2_POST_REPEAT", "Public 83/83 post and byte-identical repeat mathematical browser QA", POST_REL, sha(POST_REL))
    quality["visualization_browser_tested"] = qe("PASS_PUBLIC_C2", "Public t/h/presets/table/SVG/desktop/mobile interactions", POST_REL, sha(POST_REL))
    quality["proof_player_complete"] = qe("PASS_PUBLIC_C2", "Public individual six-step player controls", POST_REL, sha(POST_REL))
    quality["theme_portal_verified"] = qe("PASS_PUBLIC_C2", "Public 73 pages and 984/984 light/dark/mobile checks, post plus repeat", THEME_POST_REL, sha(THEME_POST_REL))
    quality["portal_shell_verified"] = qe("PASS_PUBLIC_C2", "Public native shell 43/43, 1206 checks and 453 links", SHELL_REL, sha(SHELL_REL))
    quality["navigation_verified"] = qe("PASS_PUBLIC_C2", "Public main navigation, breadcrumbs, theme and mobile navigation", SHELL_REL, sha(SHELL_REL))
    quality["public_library_verified"] = qe("PASS_PUBLIC_C2", "Public 210/210 checks and all 6909 rows over 70 pages", LIBRARY_REL, sha(LIBRARY_REL))
    quality["atlas_deep_link_verified"] = qe("PASS_PUBLIC_C2", "Public Proofs to Atlas to individual page deep link", ATLAS_REL, sha(ATLAS_REL))

    curation["finalization"] = {
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "finalizedAt": now, "independentReviewTurns": 3,
        "openP0": 0, "openP1": 0, "openP2": 0, "publicEvidence": public_evidence,
        "firstPublicRegistrationCommit": C1, "verifiedPublicPortalCommit": C2,
        "note": ("Initial, packaging-delta and byte-exact path-redaction-delta VALID reviews remain LOCAL_L0. "
                 "Canonical C1 registration and C2 public post/repeat evidence are bound separately. Nanoda and external third-party review NOT_RUN. "
                 "No RH/sign-gate/M1/T09/SSZ closure or full-coverage claim."),
    }
    curation.setdefault("publicEvidenceHistory", []).append({
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "checkedAt": now, "portalCommit": C2,
        "pageSha256": PAGE_SHA, "postReport": POST_REL, "repeatReport": REPEAT_REL,
        "postReportSha256": sha(POST_REL), "repeatReportSha256": sha(REPEAT_REL),
    })
    curation["scopeNote"] = (
        f"VERIFIED_PUBLIC_C2_LOCAL_L0 nur für {UNIT}/RHPhaseParity.A_second. C1-Öffentlichregistrierung und kanonische C2-Deployment-Bytes "
        "sind getrennt gebunden; öffentliche Pre-/Post-/Repeat-QA jeweils 83/83, Post und Repeat byte-identisch. Theme Pre/Post/Repeat jeweils "
        "73 Seiten und 984/984 Checks; 90 Legacy-CSP- und zwei Atlas-Diagnosen sowie acht Bibliotheks-Stichprobenbefunde bleiben separat. "
        "Shell 43/43 mit 1206 Checks/453 Links, Bibliothek 210/210 mit 47 Datensätzen/43 Seiten/allen 6909 Zeilen, Atlas 10/10. "
        "Drei unabhängige Reviews bleiben LOCAL_L0; kein neuer Nanoda-Replay, keine externe Drittprüfung, kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss "
        "und keine Vollabdeckung; 6862 weitere mathematical_curation-Verpflichtungen bleiben offen."
    )
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "declaration": NAME,
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "mode": "public-c2-post-repeat-finalization",
        "finalizedAt": now, "firstPublicRegistrationCommit": C1, "verifiedPublicPortalCommit": C2,
        "deployment": artifact(DEPLOYMENT_REL), "deploymentPublishedAt": deployment["publishedAt"],
        "page": artifact(PAGE_REL), "publicPageSha256": sha_bytes(public_page), "curation": artifact(CURATION_REL),
        "pageQa": {"pre": artifact(PRE_REL), "post": artifact(POST_REL), "repeat": artifact(REPEAT_REL),
                   "passed": 83, "total": 83, "postRepeatByteIdentical": True},
        "themeQa": {"pre": artifact(THEME_PRE_REL), "post": artifact(THEME_POST_REL), "repeat": artifact(THEME_REPEAT_REL),
                    "pages": 73, "checks": 984, "failedChecks": 0, "failedContrasts": 0,
                    "separateConsoleDiagnostics": 90, "separatePageErrors": 2, "responseErrors": 0},
        "shell": {**artifact(SHELL_REL), "pages": 43, "checks": 1206, "links": 453, "failedLinks": 0},
        "library": {**artifact(LIBRARY_REL), "checks": 210, "records": 47, "htmlPages": 43,
                    "rows": 6909, "paginationPages": 70, "separateSamplePageErrors": 8},
        "atlas": {**artifact(ATLAS_REL), "passed": 10, "total": 10},
        "formal": {"kernelPin": artifact(PIN_REL), "targetRun": artifact(f"{EV}/official-run1/reproduction.json"),
                   "controlRun": artifact(f"{EV}/official-control-run1/reproduction.json"), "nanoda": "NOT_RUN"},
        "reviews": {"initial": artifact("data/proof-atlas/review/xi-phase-a-second-initial.md"),
                    "packagingDelta": artifact("data/proof-atlas/review/xi-phase-a-second-delta.md"),
                    "pathRedactionDelta": artifact("data/proof-atlas/review/xi-phase-a-second-redaction-delta.md"),
                    "scope": "LOCAL_L0", "turns": 3},
        "queue": {"curationRecords": 47, "fullyComplete14of14": 47, "publiclyReachable": 47,
                  "staleCount": 0, "workerActive": None, "remainingMathematicalCuration": 6862},
        "legacyThemeRecordsInScope": 0,
        "scope": ("Actual canonical C2 public bytes and functional evidence for this one unit only. LOCAL_L0 mathematical review; "
                  "no Nanoda, external third-party review, RH/sign-gate/M1/T09/SSZ closure or full 6909-declaration coverage claim."),
    }
    out = ROOT / OUT_REL
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_A_SECOND_PUBLIC_FINALIZATION_OK", UNIT, report["status"])
    print("CURATION_SHA256", sha(CURATION_REL))
    print("REPORT_SHA256", sha(OUT_REL))
    print("PUBLIC_PAGE_SHA256", sha_bytes(public_page))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"PUBLIC_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
