#!/usr/bin/env python3
"""Fail-closed LOCAL_L0 finalization for p_derivative-031384e8ce.

Requires the preserved PENDING placeholder, turn-1 LOCAL_L0_PASS review, turn-2
delta review binding the current page revision, turn-3 curation-binding
confirmation, schema-2 P01-P08 goldset, verified curation/ingest, declaration
QA (99/99, byte-identical repeat), all-page shell/theme, library, atlas,
builders and unit tests. Public evidence and Nanoda remain NOT_RUN. No
RH/M1/T09/SSZ closure is claimed.
"""
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "p_derivative-031384e8ce"
NAME = "RHPhaseParity.P_derivative"
PAGE_REL = "proofs/xi-phase-p-derivative.html"
PAGE_SHA = "e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b"
TURN1_PAGE_SHA = "81c66049d90a04d85caff48a5e20c1dc74011302b0d013e434a325a44bdf2324"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl"
PIN_SHA = "cd5c7e48be5e9ae7bbcb9c5f88f2681a4eb9dd5831e90c2182dceabd17a257df"
EV_REL = "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722"
RUN_SHA = "47d1a555a2165911cfcba1402a989ef53efe86605f4fe130980805a62728543b"
CONTROL_SHA = "9a22262d6f6422b5e4c52348d7e831af855930fd649bc87fb824e315f2ed865e"
REFERENCE_SHA = "12f45879a3f351bdfab780d431543077d1f7c118e64f7f05f2fec339796c27ea"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative.md"
DELTA_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-delta.md"
TURN3_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-delta2.md"
TURN4_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-redaction-delta.md"
TURN5_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-redaction-delta2.md"
REDACTION_MANIFEST_REL = f"{EV_REL}/path-redaction-manifest.json"
PENDING_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-pending.md"
GOLD_REL = "data/proof-atlas/review/xi-phase-p-derivative-principles.csv"
INCIDENTS_REL = f"{EV_REL}/process-incidents.md"
QA_REL = "data/proof-atlas/qa/xi-phase-p-derivative-local-preliminary-04/report.json"
QA_REPEAT_REL = "data/proof-atlas/qa/xi-phase-p-derivative-local-repeat-03/report.json"
QA_SHA = "629f8b220fad0cea040cd2dd62000bbcc10539bddc5043061270ae5b22bc381b"
TURN3_QA_SHA = "9a5a4d049d72cbbaa86451efda1002ce7ef9f4b734960218ed94b7cc8f6c7e89"
QA_SCRIPT_REL = "scripts/qa_xi_phase_p_derivative_page.py"
TURN6_REVIEW_REL = "data/proof-atlas/review/xi-phase-p-derivative-final-bindings.md"
SHELL_REL = "data/proof-atlas/qa/portal-shell-p-derivative-local-02/report.json"
SHELL_FAILED_REL = "data/proof-atlas/qa/portal-shell-p-derivative-local/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-p-derivative-local-03/report.json"
LIBRARY_PRE_INGEST_REL = "data/proof-atlas/qa/proofs-library-p-derivative-local-02/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-p-derivative-local-atlas/report.json"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
THEME_REL = "data/proof-atlas/qa/theme-portal-p-derivative-full-01/report.json"
UNITTEST_REL = "data/proof-atlas/qa/portal-unittests-p-derivative-local.log"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def artifact(rel):
    path = ROOT / rel
    return {"path": rel, "sha256": sha(path)}


def load(rel):
    return json.loads((ROOT / rel).read_text(encoding="utf-8"))


def main():
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "page is not the reviewed revision")
    require(sha(ROOT / PIN_REL) == PIN_SHA, "kernel pin changed")
    require(sha(ROOT / f"{EV_REL}/numerical-references.json") == REFERENCE_SHA, "numerical references changed")

    pending_text = (ROOT / PENDING_REVIEW_REL).read_text(encoding="utf-8")
    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    delta_text = (ROOT / DELTA_REVIEW_REL).read_text(encoding="utf-8")
    turn3_text = (ROOT / TURN3_REVIEW_REL).read_text(encoding="utf-8")
    turn4_text = (ROOT / TURN4_REVIEW_REL).read_text(encoding="utf-8")
    require("Verdict: PENDING" in pending_text, "honest pending placeholder not preserved")
    require("Verdict: LOCAL_L0_PASS" in review_text and "derivationVerified: true" in review_text,
            "turn-1 LOCAL_L0_PASS missing")
    require(TURN1_PAGE_SHA in review_text and PIN_SHA in review_text and RUN_SHA in review_text,
            "turn-1 review hash binding incomplete")
    require("derivationVerified: true" in delta_text and PAGE_SHA in delta_text,
            "delta review does not bind the current page revision")
    require("CURATION BINDING CONFIRMED" in turn3_text and PAGE_SHA in turn3_text and TURN3_QA_SHA in turn3_text,
            "turn-3 curation-binding confirmation missing or stale")
    require("REDACTION DELTA REFUTED" in turn4_text, "honest turn-4 refutation not preserved")
    turn5_text = (ROOT / TURN5_REVIEW_REL).read_text(encoding="utf-8")
    require("REDACTION DELTA CONFIRMED" in turn5_text, "turn-5 redaction-delta confirmation missing")
    turn6_text = (ROOT / TURN6_REVIEW_REL).read_text(encoding="utf-8")
    require("FINAL BINDINGS CONFIRMED" in turn6_text, "turn-6 final-bindings confirmation missing")
    redaction_manifest = load(REDACTION_MANIFEST_REL)
    require(redaction_manifest["status"] == "VERIFIED_LOCAL_L0_PATH_REDACTION", "path redaction not verified")
    for row in redaction_manifest["files"]:
        require(sha(ROOT / row["path"]) == row["redactedSha256"], f"redacted file stale: {row['path']}")

    with (ROOT / GOLD_REL).open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    require(len(rows) == 8 and {row["claim-id"] for row in rows} == {f"P{i:02d}" for i in range(1, 9)},
            "goldset P01-P08 invalid")
    require(all(row["status"] in {"PASS", "JUDGMENT"} for row in rows), "negative final goldset verdict")
    require(all(row["evidence-level"] in {"L0", "L1"} for row in rows), "goldset evidence below L1")
    require(all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in rows), "open P0/P1")
    p05 = next(row for row in rows if row["claim-id"] == "P05")
    require(p05["status"] == "JUDGMENT" and p05["resolution"] == "not-applicable", "P05 not not-applicable")
    p07 = next(row for row in rows if row["claim-id"] == "P07")
    require(p07["status"] == "PASS" and p07["resolution"] == "closed" and "LOCAL_L0" in p07["evidence-summary"],
            "P07 local scope missing")

    qa = load(QA_REL)
    qa_repeat = load(QA_REPEAT_REL)
    require(sha(ROOT / QA_REL) == QA_SHA and sha(ROOT / QA_REPEAT_REL) == QA_SHA, "QA reports not byte-identical at pinned hash")
    require((ROOT / QA_REL).read_bytes() == (ROOT / QA_REPEAT_REL).read_bytes(), "QA repeat not byte-identical")
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 99, "declaration QA not 99/99")
    require(qa["pageSha256"] == qa["localPageSha256"] == qa["servedPageSha256"] == PAGE_SHA, "QA page hash stale")
    require(qa["numericalReferenceSha256"] == REFERENCE_SHA, "QA reference hash stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    require(all(item["exists"] for item in qa["localEvidenceLinks"]), "QA local evidence link missing")
    require(qa.get("qaScriptSha256") == sha(ROOT / QA_SCRIPT_REL), "QA script hash stale vs report")

    shell = load(SHELL_REL)
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 44, "shell not 44/44")
    require(shell["checkCount"] == 1237 and shell["uniqueLocalLinksChecked"] == 463 and not shell["failedLinks"],
            "shell counts/links")
    require(load(SHELL_FAILED_REL)["ok"] is False, "preserved failed shell run missing")

    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library["ok"] and len(library["checks"]) == 210 and all(x["ok"] for x in library["checks"]),
            "library not 210/210")
    require(summary["curationRecords"] == 48 and summary["curatedHtmlPages"] == 44 and summary["declarations"] == 6909,
            "library counts")
    require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["pagesVisited"] == 70
            and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0, "library pagination")
    require(len(library.get("samplePageErrors", [])) == 8, "known sample-error baseline changed")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(ROOT / rel) == expected, f"library testedInput stale at local finalization: {rel}")
    require(load(LIBRARY_PRE_INGEST_REL)["ok"], "preserved pre-ingest library run missing")

    atlas = load(ATLAS_REL)
    require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 10, "atlas not 10/10")

    builders = load(BUILDERS_REL)
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 19, "builders not 19")
    require(builders["byteIdenticalCount"] == 18 and builders["curatedBreadcrumbOverrideCount"] == 1,
            "builder identity/override counts")
    own_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_xi_phase_p_derivative_page.py"))
    require(own_builder["ok"] and own_builder["byteIdentical"] and own_builder["afterSha256"] == PAGE_SHA,
            "own builder not byte-identical")
    a4_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_e067b2a3radial_a4_page.py"))
    require(a4_builder["curatedBreadcrumbOverridePreserved"] and a4_builder["restoredAfterOverride"]
            and a4_builder["beforeSha256"] == a4_builder["afterSha256"], "a4 override restoration not preserved")

    theme = load(THEME_REL)
    require(theme["ok"] and theme["pageCount"] == 74, "portal theme audit not 74 pages")
    require(theme["checkCount"] == sum(len(row["checks"]) for row in theme["pages"]), "theme checkCount inconsistent")
    require(not theme["failedChecks"] and not theme["failedContrasts"] and not theme["responseErrors"],
            "theme audit failures")
    require(len(theme["consoleErrors"]) == 90 and len(theme["pageErrors"]) == 2,
            "separate theme diagnostic baseline changed")
    own_theme = next(row for row in theme["pages"] if row["path"] == PAGE_REL)
    require(all(item["ok"] for item in own_theme["checks"]) and not own_theme["errors"],
            "own page theme checks failed")

    unittest_text = (ROOT / UNITTEST_REL).read_text(encoding="utf-8")
    require("Ran 125 tests" in unittest_text and "OK (skipped=9)" in unittest_text,
            "unittest suite not 125/9 skipped")

    for suffix in ("run1", "run2"):
        report_path = ROOT / f"{EV_REL}/official-{suffix}/reproduction.json"
        report = load(f"{EV_REL}/official-{suffix}/reproduction.json")
        require(sha(report_path) == RUN_SHA and report["ok"] and report["recordEqualsPin"] and report["noSorryAx"],
                f"official {suffix} invalid")
        require(report["recordCount"] == 15 and report["axiomProbe"]["coveredCount"] == 15,
                f"official {suffix} coverage")
        control_path = ROOT / f"{EV_REL}/official-control-{suffix}/reproduction.json"
        control = load(f"{EV_REL}/official-control-{suffix}/reproduction.json")
        require(sha(control_path) == CONTROL_SHA and control["ok"] and not control["independentChainUsesTarget"],
                f"control {suffix} invalid")
        require(control["contamination"]["whitelistRejected"] and control["sorryControl"]["strictCompileRejected"]
                and control["brokenTarget"]["strictCompileRejected"], f"control {suffix} negative failure")
    require((ROOT / f"{EV_REL}/official-run1/reproduction.json").read_bytes()
            == (ROOT / f"{EV_REL}/official-run2/reproduction.json").read_bytes(), "target runs not byte-identical")
    require((ROOT / f"{EV_REL}/official-control-run1/reproduction.json").read_bytes()
            == (ROOT / f"{EV_REL}/official-control-run2/reproduction.json").read_bytes(),
            "control runs not byte-identical")

    queue = load("data/proof-atlas/queue-items.json")
    item = next(row for row in queue["items"] if row["id"] == UNIT)
    require(not item["complete"] and item["nextActions"] == ["deploy_and_http_verify"],
            "local queue is not exactly public-pending")
    require(all(value for key, value in item["fields"].items() if key != "publicly_reachable"),
            "local queue field false")
    require(not item["fields"]["publicly_reachable"], "public flag prematurely true")
    work = load("data/proof-atlas/work-queue.json")
    require(work["curationRecords"] == 48 and work["fullyComplete14of14"] == 47 and work["staleCount"] == 0,
            "pre-public counts")
    require(work["fieldTotals"]["derivation_verified"] == 48 and work["fieldTotals"]["publicly_reachable"] == 47,
            "pre-public field counts")
    require(work["nextActionCounts"].get("deploy_and_http_verify") == 1, "expected exactly one public-pending unit")
    deploy_ids = {row["id"] for row in queue["items"] if "deploy_and_http_verify" in row["nextActions"]}
    require(deploy_ids == {UNIT}, "public-pending id set mismatch")

    curation_path = ROOT / CURATION_REL
    curation = load(CURATION_REL)
    require(curation["derivationVerified"] is True and curation["review"]["status"] == "verified"
            and curation["integrityAudit"]["status"] == "verified" and curation["publicEvidence"] is None,
            "curation not locally verified/public-pending")
    require(curation["themeEvidence"]["mathematicalPageSha256"] == PAGE_SHA, "curation page binding stale")
    require(curation["formalEvidence"]["browserQA"]["sha256"] == QA_SHA, "curation QA binding stale")
    now = datetime.now(timezone.utc).isoformat()

    def qe(result, procedure, evidence_path, content_sha=None, checker="Coordinator-QA", error=None):
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha, "error": error,
                "evidencePath": evidence_path, "procedure": procedure, "result": result,
                "sourceRevision": curation["sourceCommit"]}

    curation["localQaEvidence"] = {
        "mode": "local-registered-current-page-bytes", "pageSha256": PAGE_SHA, "passed": 99, "total": 99,
        "report": artifact(QA_REL), "repeatReport": artifact(QA_REPEAT_REL),
        "numericalReferences": artifact(f"{EV_REL}/numerical-references.json"),
        "shell": {**artifact(SHELL_REL), "pages": 44, "checks": shell["checkCount"],
                  "links": shell["uniqueLocalLinksChecked"], "failedLinks": 0},
        "preservedFailedShellRun": artifact(SHELL_FAILED_REL),
        "builders": {**artifact(BUILDERS_REL), "count": 19, "byteIdentical": 18, "curatedOverrides": 1},
        "library": artifact(LIBRARY_REL), "libraryPreIngest": artifact(LIBRARY_PRE_INGEST_REL),
        "atlas": artifact(ATLAS_REL),
        "theme": {**artifact(THEME_REL), "pages": 74, "checks": theme["checkCount"], "failedChecks": 0,
                  "failedContrasts": 0, "separateConsoleDiagnostics": 90, "separatePageErrors": 2},
        "unittests": artifact(UNITTEST_REL),
        "incidents": artifact(INCIDENTS_REL),
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    }
    curation["formalEvidence"]["browserQA"] = artifact(QA_REL)
    curation["reviewArtifacts"] = {
        "report": artifact(REVIEW_REL), "deltaReport": artifact(DELTA_REVIEW_REL),
        "turn3Report": artifact(TURN3_REVIEW_REL), "redactionDeltaReport": artifact(TURN4_REVIEW_REL),
        "redactionDeltaConfirmation": artifact(TURN5_REVIEW_REL),
        "finalBindingsReport": artifact(TURN6_REVIEW_REL),
        "pathRedactionManifest": artifact(REDACTION_MANIFEST_REL),
        "pendingPlaceholder": artifact(PENDING_REVIEW_REL),
        "goldSet": artifact(GOLD_REL), "incidents": artifact(INCIDENTS_REL),
    }
    curation["qualityEvidence"] = {
        "indexed": qe("PASS", "Atlas-Inventar", "data/proof-atlas/domains/rh.json",
                      sha(ROOT / "data/proof-atlas/domains/rh.json"), "Coordinator/Ingest"),
        "source_linked": qe("PASS", "GitHub-Quelllink und voller Hash", PAGE_REL, PAGE_SHA),
        "detail_page": qe("PASS_LOCAL", "Individuelle Theoremseite lokal gerendert", PAGE_REL, PAGE_SHA),
        "type_verified": qe("PASS_KERNEL_EXPORT", "TrustLevel-0 elaborierter Typ", PIN_REL, PIN_SHA,
                            "Lean Kernel Export + Coordinator-QA"),
        "explanation_present": qe("PASS_LOCAL_L0", "Individuelle deutsche/englische Erklärung", PAGE_REL, PAGE_SHA,
                                  "Read-only turn-1 and delta review + Coordinator-QA"),
        "derivation_complete": qe("PASS", "Sechs individuelle Schritte der HasDerivAt-Produktregel vollständig",
                                  PAGE_REL, PAGE_SHA),
        "derivation_verified": qe("PASS_LOCAL_L0", "Unabhängiger Read-only-Review Turn 1 plus Delta plus Turn-3-Bindung",
                                  TURN3_REVIEW_REL, sha(ROOT / TURN3_REVIEW_REL),
                                  "p-derivative-independent-review + Coordinator-Bindung"),
        "visualization_implemented": qe("PASS", "Individueller x/t/h-Produktregel-Explorer mit erstem zentralem Quotienten",
                                        PAGE_REL + "#visualization", PAGE_SHA),
        "visualization_math_verified": qe("PASS_NUMERICAL_NOT_PROOF",
                                          "Versionierte dps=60-Referenzen und unabhängige dps=50-QA; Lab-Diskretisierung explizit offengelegt",
                                          QA_REL, sha(ROOT / QA_REL), "mpmath + Coordinator-QA"),
        "visualization_browser_tested": qe("PASS_LOCAL", "x/t/logh/Presets/Tabelle/SVG/Desktop/Mobile",
                                           QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "proof_player": qe("PASS_INDIVIDUAL", "Sechs autorierte Schritte, kein generischer Player",
                           PAGE_REL + "#proof-player", PAGE_SHA),
        "proof_player_complete": qe("PASS_LOCAL", "Direktauswahl/Auto/Pause/Reset/Timeline/Mobile",
                                    QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "deps_checked": qe("PASS", "Vollständige 91 typeDeps/177 proofDeps und Negativliste", PIN_REL, PIN_SHA,
                           "Lean Export + Read-only Review"),
        "axioms_checked": qe("PASS", "Target-first Axiomprobe aller 15 Modulkonstanten",
                             f"{EV_REL}/official-run1/axiom-probe.log",
                             sha(ROOT / f"{EV_REL}/official-run1/axiom-probe.log"), "Lean + Coordinator-QA"),
        "kernel_receipt": qe("PASS_COORDINATOR", "Zwei frische Compile/Export/Probe-Reports byte-identisch",
                             f"{EV_REL}/official-run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
        "nanoda_receipt": qe("NOT_RUN", "Kein neuer deklarationsspezifischer Nanoda-Nachweis", None, None,
                             "Coordinator", "Nicht als erfüllt gezählt; 20-Modul-Cache ist kein Frisch-Build."),
        "revision_current": qe("PASS", "Source Commit, voller Hash und Zielblock",
                               f"{EV_REL}/source-record.json", sha(ROOT / f"{EV_REL}/source-record.json"),
                               "Coordinator-QA/Git"),
        "portal_shell_verified": qe("PASS_LOCAL",
                                    f"Native Shell 44/44, {shell['checkCount']} Checks, {shell['uniqueLocalLinksChecked']} Links",
                                    SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal",
                                  SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "theme_portal_verified": qe("PASS_LOCAL",
                                    f"74/74 Seiten, {theme['checkCount']}/{theme['checkCount']} Theme-Checks; Residualdiagnosen separat",
                                    THEME_REL, sha(ROOT / THEME_REL), "Coordinator-QA/Chromium"),
        "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator",
                                 "Noch kein Deployment; nicht als erfüllt gezählt."),
        "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None,
                                      None, "Coordinator", "Noch keine öffentliche Browser-QA."),
        "public_library_verified": qe("PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen", LIBRARY_REL,
                                      sha(ROOT / LIBRARY_REL), "Coordinator-QA/Chromium"),
        "atlas_deep_link_verified": qe("PASS_LOCAL", "Lokaler Proofs → Atlas → Einzelseiten-Deep-Link", ATLAS_REL,
                                       sha(ROOT / ATLAS_REL), "Coordinator-QA/Chromium"),
    }
    curation["finalization"] = {
        "status": "VERIFIED_LOCAL_L0_PUBLICATION_PENDING", "finalizedAt": now,
        "independentReviewTurns": 5, "openP0": 0, "openP1": 0, "openP2": 0,
        "publicEvidence": None,
        "note": ("Turn-1 LOCAL_L0_PASS, Turn-2 Delta (beide Änderungen valid; einziger neuer P1 waren die "
                 "veralteten Pending-Kurationsbindungen, durch die verifizierte Regeneration aufgelöst), "
                 "Turn-3-Kurationsbindungsbestätigung und Turn-4-Redaktions-Delta (packaging-only Pfad-Redaction "
                 "des preserved Fehler-Logs) versioniert. LOCAL_L0 only. Public evidence und Nanoda "
                 "NOT_RUN. Keine externe Drittprüfung und kein RH/M1/T09/SSZ-Abschluss."),
    }
    curation["scopeNote"] = (
        "VERIFIED_LOCAL_L0_PUBLICATION_PENDING nur für p_derivative-031384e8ce/RHPhaseParity.P_derivative. "
        "Turn-1 LOCAL_L0_PASS, Turn-2 Delta, Turn-3-Bindung, Turn-4-Refutation und Turn-5-Bestätigung versioniert; 99/99 lokale QA (byte-identischer "
        "Repeat), Shell 44/44, 19 Builder mit 18 byte-identisch plus ein dokumentierter a4-Override, "
        "Bibliothek 48 Datensätze/44 Seiten, Atlas 10/10, Theme 74/74 Seiten und 125 Unittests (9 skipped). "
        "Acht Bibliotheks-CSP-Befunde sowie 90 CSP-/zwei Atlas-Diagnosen bleiben separat. Fail-closed "
        "Zwischenstand: 47 vollständig und genau diese neue Einheit Public-Pending. PublicEvidence und "
        "öffentliche Nachbindung bleiben ausstehend. Kein neuer Nanoda-Replay, keine externe Drittprüfung, "
        "kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung der 6.909 Deklarationen."
    )
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-turn1-delta-turn3-redaction-refuted-confirmed-finalization",
        "finalizedAt": now, "curation": artifact(CURATION_REL), "review": artifact(REVIEW_REL),
        "deltaReview": artifact(DELTA_REVIEW_REL), "turn3Review": artifact(TURN3_REVIEW_REL),
        "redactionDeltaReview": artifact(TURN4_REVIEW_REL), "redactionDeltaConfirmation": artifact(TURN5_REVIEW_REL),
        "finalBindingsReview": artifact(TURN6_REVIEW_REL),
        "pathRedactionManifest": artifact(REDACTION_MANIFEST_REL),
        "pendingPlaceholder": artifact(PENDING_REVIEW_REL), "goldSet": artifact(GOLD_REL),
        "page": artifact(PAGE_REL), "qa": artifact(QA_REL), "qaRepeat": artifact(QA_REPEAT_REL),
        "shell": artifact(SHELL_REL), "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL),
        "builders": artifact(BUILDERS_REL), "theme": artifact(THEME_REL), "unittests": artifact(UNITTEST_REL),
        "publicEvidence": None,
        "prePublicCounts": {"curationRecords": 48, "fullyComplete14of14": 47, "newUnitPublicPending": 1,
                            "deployAndHttpVerify": 1, "staleCount": 0},
        "scope": ("LOCAL_L0 only after turn-1 LOCAL_L0_PASS, turn-2 delta, turn-3 curation-binding "
                  "confirmation, the honestly preserved turn-4 redaction refutation and the turn-5 redaction confirmation. No public reachability/content "
                  "verification, Nanoda, external review or RH/M1/T09/SSZ closure."),
    }
    report_path = ROOT / "data/proof-atlas/qa/xi-phase-p-derivative-local-finalization.json"
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_P_DERIVATIVE_LOCAL_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(curation_path))
    print("REPORT_SHA256", sha(report_path))
    print("SHELL_COUNTS", shell["pageCount"], shell["checkCount"], shell["uniqueLocalLinksChecked"])
    print("THEME_COUNTS", theme["pageCount"], theme["checkCount"])


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"LOCAL_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
