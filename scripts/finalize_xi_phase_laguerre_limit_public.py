#!/usr/bin/env python3
"""Fail-closed public C2 finalization for exactly one laguerre_limit unit.

Validates canonical C2 deployment bytes, pre/post/repeat declaration QA,
public light/dark theme post+repeat passes, shell, complete library pagination,
atlas deep links, formal pins, the LOCAL_L0 review records and the released
worker. Honest deviation from the P_derivative template: no separate public
theme PRE run exists for this unit (the C1->C2 window is used for page pre-QA
plus registration). Instead the finalizer verifies via git that NO HTML/CSS/JS
asset changed between C1 and C2, so the public theme surface at C1 was
byte-identical to C2; theme evidence is public post+repeat plus the already
bound local full run. Nanoda, external review, RH/M1/T09/SSZ closure and full
repository coverage remain unclaimed.
"""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent.parent
UNIT = "laguerre_limit-c24fe88703"
NAME = "RHPhaseParity.laguerre_limit"
C1 = "18ec61323ed8d92c2c0d10136edac94d70e8e32e"
C2 = "57672658402e5609163b6a9f6c66314f9a33b52f"
PREFIX = "https://error-wtf.github.io/ssz-research-portal/"
BASE = PREFIX.rstrip("/")
PAGE_REL = "proofs/xi-phase-laguerre-limit.html"
PAGE_SHA = "c9b6caa3a9a2f855cbe632c7c2ad3a0bb528f64bde203d8678a2ec7177b32759"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"
PIN_SHA = "465da493aa48530c0246d131b9dc60e577e3e25f2e0c0796b90d12b1ec53e4a2"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
EV = "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
OUT_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-finalization.json"
DEPLOYMENT_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-c2-post/deployment.json"
PRE_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-c1-pre/report.json"
POST_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-c2-post/report.json"
REPEAT_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-c2-repeat/report.json"
THEME_POST_REL = "data/proof-atlas/qa/theme-portal-laguerre-limit-public-c2-post/report.json"
THEME_REPEAT_REL = "data/proof-atlas/qa/theme-portal-laguerre-limit-public-c2-repeat/report.json"
THEME_LOCAL_REL = "data/proof-atlas/qa/theme-portal-laguerre-limit-full-01/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-laguerre-limit-public-c2/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-laguerre-limit-public-c2/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-laguerre-limit-public-c2-atlas/report.json"
PAGE_CHECKS = 160
THEME_PAGES = 76
THEME_CHECKS = 1026
SHELL_PAGES = 46
SHELL_CHECKS = 1299
SHELL_LINKS = 481
LIBRARY_CHECKS = 210
LIBRARY_RECORDS = 50
LIBRARY_HTML_PAGES = 46
LIBRARY_DECLARATIONS = 6909
LIBRARY_ROWS = 6909
LIBRARY_PAGINATION_PAGES = 70
LIBRARY_SAMPLE_PAGE_ERRORS = 8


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
    request = Request(url, headers={"User-Agent": "error-wtf-laguerre-limit-public-finalizer/1", "Cache-Control": "no-cache"})
    with urlopen(request, timeout=45) as response:
        return response.status, response.read()


def page_report(rel):
    report = load(rel)
    require(report.get("ok") and report.get("unit") == UNIT and report.get("base") == BASE, f"page report identity: {rel}")
    require(report.get("passed") == report.get("total") == PAGE_CHECKS, f"page report not {PAGE_CHECKS}/{PAGE_CHECKS}: {rel}")
    require(report.get("pageSha256") == report.get("localPageSha256") == report.get("servedPageSha256") == PAGE_SHA,
            f"page report hash: {rel}")
    require(report.get("httpStatus") == 200, f"page report HTTP: {rel}")
    require(not report.get("consoleErrors") and not report.get("pageErrors") and not report.get("responseErrors"),
            f"page report browser errors: {rel}")
    require(report.get("numericalReferenceSha256") == sha(f"{EV}/numerical-references.json"), f"reference pin: {rel}")
    return report


def theme_report(rel):
    report = load(rel)
    require(report.get("ok") and report.get("base") == BASE and report.get("pageCount") == THEME_PAGES
            and report.get("checkCount") == THEME_CHECKS, f"theme identity/counts: {rel}")
    require(report.get("checkCount") == sum(len(row["checks"]) for row in report["pages"]),
            f"theme checkCount inconsistent: {rel}")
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
    deployment_path.parent.mkdir(parents=True, exist_ok=True)
    deployment_path.write_bytes(deployment_bytes)

    # Honest replacement for a public theme PRE run: verify via git that no
    # HTML/CSS/JS asset changed between C1 and C2, so the public theme surface
    # at C1 was byte-identical to the C2 surface tested by post+repeat.
    changed = subprocess.run(["git", "diff", "--name-only", C1, C2], cwd=ROOT,
                             capture_output=True, text=True, check=True).stdout.split()
    asset_changes = [f for f in changed if f.endswith((".html", ".css", ".js"))]
    require(not asset_changes, f"theme-relevant assets changed between C1 and C2: {asset_changes}")
    theme_local = load(THEME_LOCAL_REL)
    require(theme_local.get("ok") and theme_local.get("pageCount") == THEME_PAGES
            and theme_local.get("checkCount") == THEME_CHECKS, "local full theme run binding")

    pre = page_report(PRE_REL)
    post = page_report(POST_REL)
    repeat = page_report(REPEAT_REL)
    require((ROOT / POST_REL).read_bytes() == (ROOT / REPEAT_REL).read_bytes(), "post/repeat reports not byte-identical")
    require((ROOT / PRE_REL).read_bytes() == (ROOT / POST_REL).read_bytes(),
            "pre/post reports not byte-identical (page bytes unchanged C1->C2, deterministic QA)")
    require(pre["servedPageSha256"] == post["servedPageSha256"] == repeat["servedPageSha256"] == sha_bytes(public_page),
            "pre/post/repeat public page identity mismatch")
    theme_post = theme_report(THEME_POST_REL)
    theme_repeat = theme_report(THEME_REPEAT_REL)

    shell = load(SHELL_REL)
    require(shell.get("ok") and shell.get("base") == BASE
            and shell.get("pageCount") == shell.get("passedPageCount") == SHELL_PAGES,
            f"public shell not {SHELL_PAGES}/{SHELL_PAGES}")
    require(shell.get("checkCount") == SHELL_CHECKS and shell.get("uniqueLocalLinksChecked") == SHELL_LINKS
            and not shell.get("failedLinks"), "public shell checks/links")
    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library.get("ok") and library.get("base") == BASE and len(library.get("checks", [])) == LIBRARY_CHECKS
            and all(row.get("ok") for row in library["checks"]), f"public library not {LIBRARY_CHECKS}/{LIBRARY_CHECKS}")
    require(summary.get("curationRecords") == LIBRARY_RECORDS and summary.get("curatedHtmlPages") == LIBRARY_HTML_PAGES
            and summary.get("declarations") == LIBRARY_DECLARATIONS, "public library record/page/declaration counts")
    pagination = summary["pagination"]
    require(pagination.get("rowsCollected") == LIBRARY_ROWS and pagination.get("pagesVisited") == LIBRARY_PAGINATION_PAGES
            and pagination.get("missing") == pagination.get("extra") == 0, "public library pagination")
    require(len(library.get("samplePageErrors", [])) == LIBRARY_SAMPLE_PAGE_ERRORS and not library.get("consoleErrors")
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
        ("data/proof-atlas/review/xi-phase-laguerre-limit.md", "Verdict: LOCAL_L0_PASS"),
        ("data/proof-atlas/review/xi-phase-laguerre-limit-delta.md", "derivationVerified: true"),
        ("data/proof-atlas/review/xi-phase-laguerre-limit-pending.md", "Verdict: PENDING"),
    ):
        require(marker in (ROOT / rel).read_text(encoding="utf-8"), f"review marker missing: {rel}")
    require(PAGE_SHA in (ROOT / "data/proof-atlas/review/xi-phase-laguerre-limit-delta.md").read_text(encoding="utf-8"),
            "delta review page binding missing")

    worker = load("data/proof-atlas/worker-state.json")
    work = load("data/proof-atlas/work-queue.json")
    queue = load("data/proof-atlas/queue-items.json")
    item = next(row for row in queue["items"] if row["id"] == UNIT)
    require(worker.get("active") is None, "worker claim still active")
    require(work.get("curationRecords") == LIBRARY_RECORDS and work.get("fullyComplete14of14") == LIBRARY_RECORDS
            and work.get("fieldTotals", {}).get("publicly_reachable") == LIBRARY_RECORDS and work.get("staleCount") == 0,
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
    require(curation.get("localQaEvidence") and load("data/proof-atlas/qa/xi-phase-laguerre-limit-local-finalization.json").get("ok"),
            "local L0 evidence missing")

    now = datetime.now(timezone.utc).isoformat()
    curation["publicQaEvidence"] = {
        "pre": {**artifact(PRE_REL), "passed": PAGE_CHECKS, "total": PAGE_CHECKS, "mode": "public-c1-pre"},
        "post": {**artifact(POST_REL), "passed": PAGE_CHECKS, "total": PAGE_CHECKS, "mode": "public-c2-post"},
        "repeat": {**artifact(REPEAT_REL), "passed": PAGE_CHECKS, "total": PAGE_CHECKS, "mode": "public-c2-repeat",
                   "byteIdenticalToPost": True},
        "themePost": {**artifact(THEME_POST_REL), "pages": THEME_PAGES, "checks": THEME_CHECKS},
        "themeRepeat": {**artifact(THEME_REPEAT_REL), "pages": THEME_PAGES, "checks": THEME_CHECKS},
        "themeLocalFull": {**artifact(THEME_LOCAL_REL), "pages": THEME_PAGES, "checks": THEME_CHECKS,
                           "note": "local full run; public pre run replaced by git-verified C1->C2 asset identity (no HTML/CSS/JS change)"},
        "shell": {**artifact(SHELL_REL), "pages": SHELL_PAGES, "checks": SHELL_CHECKS, "links": SHELL_LINKS, "failedLinks": 0},
        "library": {**artifact(LIBRARY_REL), "checks": LIBRARY_CHECKS, "records": LIBRARY_RECORDS,
                    "htmlPages": LIBRARY_HTML_PAGES, "rows": LIBRARY_ROWS, "paginationPages": LIBRARY_PAGINATION_PAGES},
        "atlas": {**artifact(ATLAS_REL), "passed": 10, "total": 10},
        "deployment": artifact(DEPLOYMENT_REL),
    }
    curation["themeEvidence"].update({
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0",
        "publicReports": {"post": artifact(THEME_POST_REL), "repeat": artifact(THEME_REPEAT_REL)},
        "publicPages": THEME_PAGES, "publicChecks": THEME_CHECKS, "publicFailedChecks": 0, "publicFailedContrasts": 0,
        "separateConsoleDiagnostics": 90, "separatePageErrors": 2,
        "publicPreRunReplacement": ("Kein separater oeffentlicher Theme-Pre-Lauf fuer diese Einheit (C1->C2-Fenster zu kurz fuer einen 25-35-min-Lauf). "
                                    "Git-verifiziert: zwischen C1 und C2 aenderten sich keine HTML/CSS/JS-Assets, die "
                                    "oeffentliche Theme-Oberflaeche war daher byte-identisch; Evidence ist Post+Repeat "
                                    "gegen C2 plus der gebundene lokale Full-Lauf."),
    })

    def qe(result, procedure, evidence_path, content_sha, checker="Coordinator public fetch + Chromium QA"):
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha, "error": None,
                "evidencePath": evidence_path, "procedure": procedure, "result": result,
                "sourceRevision": curation["sourceCommit"]}

    quality = curation.setdefault("qualityEvidence", {})
    quality["publicly_reachable"] = qe("PASS_PUBLIC_C2", "Canonical C2 deployment metadata and byte-identical public page", DEPLOYMENT_REL, sha(DEPLOYMENT_REL))
    quality["public_content_verified"] = qe("PASS_PUBLIC_C2_POST_REPEAT", f"Public {PAGE_CHECKS}/{PAGE_CHECKS} post and byte-identical repeat mathematical browser QA", POST_REL, sha(POST_REL))
    quality["visualization_browser_tested"] = qe("PASS_PUBLIC_C2", "Public t/u/sign/presets/table/SVG/desktop/mobile interactions", POST_REL, sha(POST_REL))
    quality["proof_player_complete"] = qe("PASS_PUBLIC_C2", "Public individual proof player controls", POST_REL, sha(POST_REL))
    quality["theme_portal_verified"] = qe("PASS_PUBLIC_C2", f"Public {THEME_PAGES} pages and {THEME_CHECKS}/{THEME_CHECKS} light/dark/mobile checks, post plus repeat; pre replaced by git-verified C1->C2 asset identity", THEME_POST_REL, sha(THEME_POST_REL))
    quality["portal_shell_verified"] = qe("PASS_PUBLIC_C2", f"Public native shell {SHELL_PAGES}/{SHELL_PAGES}, {SHELL_CHECKS} checks and {SHELL_LINKS} links", SHELL_REL, sha(SHELL_REL))
    quality["navigation_verified"] = qe("PASS_PUBLIC_C2", "Public main navigation, breadcrumbs, theme and mobile navigation", SHELL_REL, sha(SHELL_REL))
    quality["public_library_verified"] = qe("PASS_PUBLIC_C2", f"Public {LIBRARY_CHECKS}/{LIBRARY_CHECKS} checks and all {LIBRARY_ROWS} rows over {LIBRARY_PAGINATION_PAGES} pages", LIBRARY_REL, sha(LIBRARY_REL))
    quality["atlas_deep_link_verified"] = qe("PASS_PUBLIC_C2", "Public Proofs to Atlas to individual page deep link", ATLAS_REL, sha(ATLAS_REL))

    curation["finalization"] = {
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "finalizedAt": now, "independentReviewTurns": 3,
        "openP0": 0, "openP1": 0, "openP2": 0, "publicEvidence": public_evidence,
        "firstPublicRegistrationCommit": C1, "verifiedPublicPortalCommit": C2,
        "note": ("Turn-1 LOCAL_L0_PASS and delta turns 2+3 CONFIRMED remain LOCAL_L0. "
                 "Canonical C1 registration and C2 public post/repeat evidence are bound separately. "
                 "No separate public theme pre run exists for this unit; git verifies that no HTML/CSS/JS asset "
                 "changed between C1 and C2, so the C1 public theme surface was byte-identical to C2. "
                 "All reviewer P2s were resolved via the delta process (openP2=0); cosmetic P3s remain "
                 "documented with dispositions. Nanoda and external third-party review NOT_RUN. "
                 "No RH/sign-gate/M1/T09/SSZ closure or full-coverage claim."),
    }
    curation.setdefault("publicEvidenceHistory", []).append({
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "checkedAt": now, "portalCommit": C2,
        "pageSha256": PAGE_SHA, "postReport": POST_REL, "repeatReport": REPEAT_REL,
        "postReportSha256": sha(POST_REL), "repeatReportSha256": sha(REPEAT_REL),
    })
    curation["scopeNote"] = (
        f"VERIFIED_PUBLIC_C2_LOCAL_L0 nur für {UNIT}/RHPhaseParity.laguerre_limit. C1-Öffentlichregistrierung und kanonische C2-Deployment-Bytes "
        f"sind getrennt gebunden; öffentliche Pre-/Post-/Repeat-QA jeweils {PAGE_CHECKS}/{PAGE_CHECKS} und wegen unveränderter Seiten-Bytes "
        f"zwischen C1 und C2 sogar byte-identisch. Theme Post/Repeat jeweils {THEME_PAGES} Seiten und {THEME_CHECKS}/{THEME_CHECKS} Checks; "
        "ein separater öffentlicher Theme-Pre-Lauf existiert für diese Einheit nicht (C1→C2-Fenster zu kurz); git-verifiziert änderten sich "
        "zwischen C1 und C2 keine HTML/CSS/JS-Assets, die öffentliche Theme-Oberfläche war also byte-identisch, Evidence ist Post+Repeat "
        f"gegen C2 plus der gebundene lokale Full-Lauf. 90 Legacy-CSP- und zwei Atlas-Diagnosen sowie acht Bibliotheks-Stichprobenbefunde "
        f"bleiben separat. Shell {SHELL_PAGES}/{SHELL_PAGES} mit {SHELL_CHECKS} Checks/{SHELL_LINKS} Links, Bibliothek {LIBRARY_CHECKS}/{LIBRARY_CHECKS} "
        f"mit {LIBRARY_RECORDS} Datensätzen/{LIBRARY_HTML_PAGES} Seiten/allen {LIBRARY_ROWS} Zeilen, Atlas 10/10. "
        "Drei unabhängige Review-Turns bleiben LOCAL_L0; alle Reviewer-P2s über den Delta-Prozess behoben; kein neuer Nanoda-Replay, "
        "keine externe Drittprüfung, kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung; die übrigen "
        "mathematical_curation-Verpflichtungen bleiben offen."
    )
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "declaration": NAME,
        "status": "VERIFIED_PUBLIC_C2_LOCAL_L0", "mode": "public-c2-post-repeat-finalization",
        "finalizedAt": now, "firstPublicRegistrationCommit": C1, "verifiedPublicPortalCommit": C2,
        "deployment": artifact(DEPLOYMENT_REL), "deploymentPublishedAt": deployment["publishedAt"],
        "page": artifact(PAGE_REL), "publicPageSha256": sha_bytes(public_page), "curation": artifact(CURATION_REL),
        "pageQa": {"pre": artifact(PRE_REL), "post": artifact(POST_REL), "repeat": artifact(REPEAT_REL),
                   "passed": PAGE_CHECKS, "total": PAGE_CHECKS, "postRepeatByteIdentical": True,
                   "prePostByteIdentical": True},
        "themeQa": {"post": artifact(THEME_POST_REL), "repeat": artifact(THEME_REPEAT_REL),
                    "localFull": artifact(THEME_LOCAL_REL),
                    "pages": THEME_PAGES, "checks": THEME_CHECKS, "failedChecks": 0, "failedContrasts": 0,
                    "separateConsoleDiagnostics": 90, "separatePageErrors": 2, "responseErrors": 0,
                    "preRunReplacement": {"kind": "git-asset-identity", "from": C1, "to": C2,
                                          "htmlCssJsChanges": asset_changes, "changedFiles": changed}},
        "shell": {**artifact(SHELL_REL), "pages": SHELL_PAGES, "checks": SHELL_CHECKS, "links": SHELL_LINKS, "failedLinks": 0},
        "library": {**artifact(LIBRARY_REL), "checks": LIBRARY_CHECKS, "records": LIBRARY_RECORDS, "htmlPages": LIBRARY_HTML_PAGES,
                    "rows": LIBRARY_ROWS, "paginationPages": LIBRARY_PAGINATION_PAGES, "separateSamplePageErrors": LIBRARY_SAMPLE_PAGE_ERRORS},
        "atlas": {**artifact(ATLAS_REL), "passed": 10, "total": 10},
        "formal": {"kernelPin": artifact(PIN_REL), "targetRun": artifact(f"{EV}/official-run1/reproduction.json"),
                   "controlRun": artifact(f"{EV}/official-control-run1/reproduction.json"), "nanoda": "NOT_RUN"},
        "reviews": {"turn1": artifact("data/proof-atlas/review/xi-phase-laguerre-limit.md"),
                    "delta": artifact("data/proof-atlas/review/xi-phase-laguerre-limit-delta.md"),
                    "pendingPlaceholder": artifact("data/proof-atlas/review/xi-phase-laguerre-limit-pending.md"),
                    "scope": "LOCAL_L0", "turns": 3},
        "queue": {"curationRecords": LIBRARY_RECORDS, "fullyComplete14of14": LIBRARY_RECORDS, "publiclyReachable": LIBRARY_RECORDS,
                  "staleCount": 0, "workerActive": None},
        "legacyThemeRecordsInScope": 0,
        "scope": ("Actual canonical C2 public bytes and functional evidence for this one unit only. LOCAL_L0 mathematical review; "
                  "no Nanoda, external third-party review, RH/sign-gate/M1/T09/SSZ closure or full 6909-declaration coverage claim. "
                  "No separate public theme pre run; replaced by git-verified C1->C2 HTML/CSS/JS asset identity plus public post+repeat."),
    }
    out = ROOT / OUT_REL
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_LAGUERRE_LIMIT_PUBLIC_FINALIZATION_OK", UNIT, report["status"])
    print("CURATION_SHA256", sha(CURATION_REL))
    print("REPORT_SHA256", sha(OUT_REL))
    print("PUBLIC_PAGE_SHA256", sha_bytes(public_page))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"PUBLIC_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
