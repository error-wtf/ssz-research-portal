#!/usr/bin/env python3
"""Fail-closed LOCAL_L0 finalization for a_ramp-6b7a7389f5.

Requires the preserved PENDING placeholder, preserved turn-1 LOCAL_L0_FAIL
review, delta turn 2 LOCAL_L0_PASS_DELTA_CONFIRMED binding the current page
revision, schema-2 P01-P08 goldset, verified curation/ingest, declaration QA
(258/258, byte-identical repeat under verified curation), all-page shell/theme,
library (last), atlas, builders and unit tests. Public evidence and Nanoda
remain NOT_RUN. No PNT/Mertens/R_cheb/RH/M1/T09/SSZ closure is claimed.
"""
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_ramp-6b7a7389f5"
NAME = "RH.ChebyshevRamp.A_ramp"
PAGE_REL = "proofs/chebyshev-ramp-a-ramp.html"
PAGE_SHA = "ba22f1fb4afa5084a80119f813faa734bb5ea00ee8f4dcaa7ed6b5113b2f42ca"
TURN1_PAGE_SHA = "2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed"
PIN_REL = "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
PIN_SHA = "4baa18cd0e7e151f2c95af1294c168f0f3377c204f2d5f05b4347d030f5a00ce"
EV_REL = "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
RUN_SHA = "45bdebc21992df72f30e10d1e888da56887361587cbf622e61d9f1e9532265f2"
CONTROL_SHA = "fbf09a27f743f54edc2ab5e98b577d37d6566f5c02d78942c3519aa1674bbed8"
REFERENCE_SHA = "f9b1c0e72bd9dcf35f1c1141a21f762db21f3964e6f2aae55e0c67451c11edfd"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/chebyshev-ramp-a-ramp.md"
DELTA_REVIEW_REL = "data/proof-atlas/review/chebyshev-ramp-a-ramp-delta.md"
PENDING_REVIEW_REL = "data/proof-atlas/review/chebyshev-ramp-a-ramp-pending.md"
GOLD_REL = "data/proof-atlas/review/chebyshev-ramp-a-ramp-principles.csv"
INCIDENTS_REL = f"{EV_REL}/process-incidents.md"
QA_REL = "data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-verified-01/report.json"
QA_REPEAT_REL = "data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-verified-repeat-01/report.json"
QA_TURN1_REL = "data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-01/report.json"
QA_TURN2_REL = "data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-02/report.json"
QA_SHA = "b82c700db32beac2127add4ce57f7d13b74eb411ebd728e7c32a90c2b12807d8"
QA_SCRIPT_REL = "scripts/qa_chebyshev_ramp_a_ramp_page.py"
SHELL_REL = "data/proof-atlas/qa/portal-shell-a-ramp-local-02/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-a-ramp-local-01/report.json"
ATLAS_REL = "data/proof-atlas/qa/chebyshev-ramp-a-ramp-atlas-local-03/report.json"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
THEME_REL = "data/proof-atlas/qa/theme-portal-a-ramp-full-01/report.json"
UNITTEST_REL = "data/proof-atlas/qa/portal-unittests-a-ramp-local-02.log"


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
    require("Verdict: PENDING" in pending_text, "honest pending placeholder not preserved")
    require("LOCAL_L0_FAIL" in review_text and "**derivationVerified:** `false`" in review_text,
            "preserved turn-1 LOCAL_L0_FAIL missing")
    require(TURN1_PAGE_SHA in review_text and PIN_SHA in review_text and RUN_SHA in review_text,
            "turn-1 review hash binding incomplete")
    require("LOCAL_L0_PASS_DELTA_CONFIRMED" in delta_text and "derivationVerified: true" in delta_text
            and PAGE_SHA in delta_text and TURN1_PAGE_SHA in delta_text
            and PIN_SHA in delta_text and RUN_SHA in delta_text and CONTROL_SHA in delta_text,
            "delta review does not bind the current page revision and formal evidence")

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
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 258, "declaration QA not 258/258")
    require(qa["pageSha256"] == qa["localPageSha256"] == qa["servedPageSha256"] == PAGE_SHA, "QA page hash stale")
    require(qa["numericalReferenceSha256"] == REFERENCE_SHA, "QA reference hash stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    require(all(item["exists"] for item in qa["localEvidenceLinks"]), "QA local evidence link missing")
    require(qa.get("qaScriptSha256") == sha(ROOT / QA_SCRIPT_REL), "QA script hash stale vs report")
    require(any("verified curation has honest review chain bound to page" == item["name"] and item["ok"]
                for item in qa["checks"]), "verified-curation QA branch not exercised")
    qa_t1 = load(QA_TURN1_REL)
    qa_t2 = load(QA_TURN2_REL)
    require(qa_t1["ok"] is True and qa_t1["passed"] == 225 and qa_t1["pageSha256"] == TURN1_PAGE_SHA,
            "preserved turn-1 page QA report missing")
    require(qa_t2["ok"] is True and qa_t2["passed"] == 258 and qa_t2["pageSha256"] == PAGE_SHA,
            "preserved turn-2 pending page QA report missing")

    shell = load(SHELL_REL)
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 47, "shell not 47/47")
    require(shell["checkCount"] == 1329 and shell["uniqueLocalLinksChecked"] == 488 and not shell["failedLinks"],
            "shell counts/links")

    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library["ok"] and len(library["checks"]) == 210 and all(x["ok"] for x in library["checks"]),
            "library not 210/210")
    require(summary["curationRecords"] == 51 and summary["curatedHtmlPages"] == 47 and summary["declarations"] == 6909,
            "library counts")
    require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["pagesVisited"] == 70
            and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0, "library pagination")
    require(len(library.get("samplePageErrors", [])) == 8, "known sample-error baseline changed")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(ROOT / rel) == expected, f"library testedInput stale at local finalization: {rel}")

    atlas = load(ATLAS_REL)
    require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 10, "atlas not 10/10")

    builders = load(BUILDERS_REL)
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 22, "builders not 22")
    require(builders["byteIdenticalCount"] == 21 and builders["curatedBreadcrumbOverrideCount"] == 1,
            "builder identity/override counts")
    own_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_chebyshev_ramp_a_ramp_page.py"))
    require(own_builder["ok"] and own_builder["byteIdentical"] and own_builder["afterSha256"] == PAGE_SHA,
            "own builder not byte-identical")
    a4_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_e067b2a3radial_a4_page.py"))
    require(a4_builder["curatedBreadcrumbOverridePreserved"] and a4_builder["restoredAfterOverride"]
            and a4_builder["beforeSha256"] == a4_builder["afterSha256"], "a4 override restoration not preserved")

    theme = load(THEME_REL)
    require(theme["ok"] and theme["pageCount"] == 77, "portal theme audit not 77 pages")
    require(theme["checkCount"] == sum(len(row["checks"]) for row in theme["pages"]) and theme["checkCount"] == 1040,
            "theme checkCount inconsistent")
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
        require(report["recordCount"] == 17 and report["axiomProbe"]["coveredCount"] == 17,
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
    require(work["curationRecords"] == 51 and work["fullyComplete14of14"] == 50 and work["staleCount"] == 0,
            "pre-public counts")
    require(work["fieldTotals"]["derivation_verified"] == 51 and work["fieldTotals"]["publicly_reachable"] == 50,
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
        "mode": "local-registered-current-page-bytes", "pageSha256": PAGE_SHA, "passed": 258, "total": 258,
        "report": artifact(QA_REL), "repeatReport": artifact(QA_REPEAT_REL),
        "preservedTurn1PageQa": artifact(QA_TURN1_REL),
        "preservedTurn2PendingPageQa": artifact(QA_TURN2_REL),
        "numericalReferences": artifact(f"{EV_REL}/numerical-references.json"),
        "shell": {**artifact(SHELL_REL), "pages": 47, "checks": shell["checkCount"],
                  "links": shell["uniqueLocalLinksChecked"], "failedLinks": 0},
        "builders": {**artifact(BUILDERS_REL), "count": 22, "byteIdentical": 21, "curatedOverrides": 1},
        "library": artifact(LIBRARY_REL),
        "atlas": artifact(ATLAS_REL),
        "theme": {**artifact(THEME_REL), "pages": 77, "checks": theme["checkCount"], "failedChecks": 0,
                  "failedContrasts": 0, "separateConsoleDiagnostics": 90, "separatePageErrors": 2},
        "unittests": artifact(UNITTEST_REL),
        "incidents": artifact(INCIDENTS_REL),
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    }
    curation["formalEvidence"]["browserQA"] = artifact(QA_REL)
    curation["reviewArtifacts"] = {
        "report": artifact(REVIEW_REL), "deltaReport": artifact(DELTA_REVIEW_REL),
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
        "derivation_complete": qe("PASS", "Sechs individuelle Schritte (Definition, X<=1/X=2, A(3)=ln 2/6, Modulkontext, Antizirkularität, Konsumenten & Grenzen)",
                                  PAGE_REL, PAGE_SHA),
        "derivation_verified": qe("PASS_LOCAL_L0", "Unabhängiger Read-only-Review Turn 1 (LOCAL_L0_FAIL preserviert) + Delta-Turn 2 (LOCAL_L0_PASS_DELTA_CONFIRMED)",
                                  DELTA_REVIEW_REL, sha(ROOT / DELTA_REVIEW_REL),
                                  "chebyshev-ramp-a-ramp-independent-review + Coordinator-Bindung"),
        "visualization_implemented": qe("PASS", "Zwei interaktive Plots (A_ramp vs. ln X + c0, R_cheb um 0), Slider log10(X), c0-Toggle, 19 feste X-Zeilen, 6 Sprungstellen",
                                        PAGE_REL + "#visualization", PAGE_SHA),
        "visualization_math_verified": qe("PASS_NUMERICAL_NOT_PROOF",
                                          "Versionierte dps=60-Referenzen, Decimal-Formatierung mit vollen Exponenten und QA aller statischen Restzellen",
                                          QA_REL, sha(ROOT / QA_REL), "mpmath + Coordinator-QA"),
        "visualization_browser_tested": qe("PASS_LOCAL", "log10(X)/c0/Presets/Tabelle/X=0.5-Randfall/SVG/Desktop/Mobile",
                                           QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "proof_player": qe("PASS_INDIVIDUAL", "Sechs autorierte Schritte, kein generischer Player",
                           PAGE_REL + "#proof-player", PAGE_SHA),
        "proof_player_complete": qe("PASS_LOCAL", "Direktauswahl/Auto/Pause/Reset/Timeline/Mobile",
                                    QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "deps_checked": qe("PASS", "Vollständige 1 typeDep/35 proofDeps und Negativliste", PIN_REL, PIN_SHA,
                           "Lean Export + Read-only Review"),
        "axioms_checked": qe("PASS", "Target-first Axiomprobe aller 17 Modulkonstanten (15 #print axioms + 2 Lean.collectAxioms)",
                             f"{EV_REL}/official-run1/axiom-probe.log",
                             sha(ROOT / f"{EV_REL}/official-run1/axiom-probe.log"), "Lean + Coordinator-QA"),
        "kernel_receipt": qe("PASS_COORDINATOR", "Zwei 100% frische Compile/Export/Probe-Reports byte-identisch (Olean 109157ad…, Quittung 6c34e772…)",
                             f"{EV_REL}/official-run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
        "nanoda_receipt": qe("NOT_RUN", "Kein neuer deklarationsspezifischer Nanoda-Nachweis", None, None,
                             "Coordinator", "Nicht als erfüllt gezählt; Quittungsvergleich ist kein neuer Nanoda-Replay."),
        "revision_current": qe("PASS", "Source Commit, voller Hash und Zielblock",
                               f"{EV_REL}/source-record.json", sha(ROOT / f"{EV_REL}/source-record.json"),
                               "Coordinator-QA/Git"),
        "portal_shell_verified": qe("PASS_LOCAL",
                                    f"Native Shell 47/47, {shell['checkCount']} Checks, {shell['uniqueLocalLinksChecked']} Links",
                                    SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal",
                                  SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "theme_portal_verified": qe("PASS_LOCAL",
                                    f"77/77 Seiten, {theme['checkCount']}/{theme['checkCount']} Theme-Checks; Residualdiagnosen separat",
                                    THEME_REL, sha(ROOT / THEME_REL), "Coordinator-QA/Chromium"),
        "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator",
                                 "Noch kein Deployment; nicht als erfüllt gezählt."),
        "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None,
                                      None, "Coordinator", "Noch keine öffentliche Browser-QA."),
        "public_library_verified": qe("PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen", LIBRARY_REL,
                                      sha(ROOT / LIBRARY_REL), "Coordinator-QA/Chromium"),
        "atlas_deep_link_verified": qe("PASS_LOCAL", "Lokaler Proofs -> Atlas -> Einzelseiten-Deep-Link", ATLAS_REL,
                                       sha(ROOT / ATLAS_REL), "Coordinator-QA/Chromium"),
    }
    curation["finalization"] = {
        "status": "VERIFIED_LOCAL_L0_PUBLICATION_PENDING", "finalizedAt": now,
        "independentReviewTurns": 2, "openP0": 0, "openP1": 0, "openP2": 0,
        "publicEvidence": None,
        "note": ("Turn-1 LOCAL_L0_FAIL (preserviert, Seite 2f94dbcc…) und Delta-Turn 2 "
                 "(LOCAL_L0_PASS_DELTA_CONFIRMED; derivationVerified: true für finale "
                 "Seitenrevision ba22f1fb… und Referenzen f9b1c0e7…) versioniert. Alle "
                 "Turn-1-Befunde (1× P1 Exponenten-Abschneidung, 2× P2 QA-Lücke/X=0.5-Marker, "
                 "9× P3) wurden vollständig behoben (openP0=openP1=openP2=0). "
                 "LOCAL_L0 only. Public evidence und Nanoda NOT_RUN. Keine externe "
                 "Drittprüfung und kein PNT-/Mertens-/R_cheb-/RH-/M1/T09-/SSZ-Abschluss."),
    }
    curation["scopeNote"] = (
        "VERIFIED_LOCAL_L0_PUBLICATION_PENDING nur für a_ramp-6b7a7389f5/RH.ChebyshevRamp.A_ramp. "
        "Turn-1 LOCAL_L0_FAIL (preserviert) und Delta-Turn 2 LOCAL_L0_PASS_DELTA_CONFIRMED versioniert; "
        "258/258 lokale QA unter verifizierter Kuration (byte-identischer Repeat, SHA b82c700d…), "
        "Shell 47/47, 22 Builder mit 21 byte-identisch plus ein dokumentierter a4-Override, "
        "Bibliothek 51 Datensätze/47 Seiten, Atlas 10/10, Theme 77/77 Seiten mit 1040 Checks "
        "und 125 Unittests (9 skipped). Acht Bibliotheks-CSP-Befunde sowie 90 CSP-/zwei Atlas-Diagnosen "
        "bleiben separat; alle Turn-1-Befunde (1× P1, 2× P2, 9× P3) behoben. Fail-closed Zwischenstand: "
        "50 vollständig und genau diese neue Einheit Public-Pending. PublicEvidence und öffentliche "
        "Nachbindung bleiben ausstehend. Kein neuer Nanoda-Replay, keine externe Drittprüfung, "
        "kein PNT-/Mertens-/R_cheb-Asymptotik-/RH-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung der 6.909 Deklarationen."
    )
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-turn1-delta-finalization",
        "finalizedAt": now, "curation": artifact(CURATION_REL), "review": artifact(REVIEW_REL),
        "deltaReview": artifact(DELTA_REVIEW_REL),
        "pendingPlaceholder": artifact(PENDING_REVIEW_REL), "goldSet": artifact(GOLD_REL),
        "page": artifact(PAGE_REL), "qa": artifact(QA_REL), "qaRepeat": artifact(QA_REPEAT_REL),
        "preservedTurn1PageQa": artifact(QA_TURN1_REL),
        "preservedTurn2PendingPageQa": artifact(QA_TURN2_REL),
        "shell": artifact(SHELL_REL), "library": artifact(LIBRARY_REL),
        "atlas": artifact(ATLAS_REL),
        "builders": artifact(BUILDERS_REL), "theme": artifact(THEME_REL), "unittests": artifact(UNITTEST_REL),
        "publicEvidence": None,
        "prePublicCounts": {"curationRecords": 51, "fullyComplete14of14": 50, "newUnitPublicPending": 1,
                            "deployAndHttpVerify": 1, "staleCount": 0},
        "scope": ("LOCAL_L0 only after preserved turn-1 LOCAL_L0_FAIL and delta turn 2 "
                  "LOCAL_L0_PASS_DELTA_CONFIRMED binding the current page revision. No public "
                  "reachability/content verification, Nanoda, external review or "
                  "PNT/Mertens/R_cheb/RH/M1/T09/SSZ closure."),
    }
    report_path = ROOT / "data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-finalization.json"
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("A_RAMP_LOCAL_FINALIZATION_OK", UNIT)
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
