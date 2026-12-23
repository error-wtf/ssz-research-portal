#!/usr/bin/env python3
"""Fail-closed LOCAL_L0 finalization for a_second-1c16dda788.

Requires initial, packaging-delta and path-redaction-delta VALID reviews, schema-2 goldset, verified
curation/ingest, declaration QA, all-page shell/theme, library, atlas, builders
and unit tests. Public evidence and Nanoda remain NOT_RUN. No RH/M1/T09/SSZ
closure is claimed.
"""
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_second-1c16dda788"
NAME = "RHPhaseParity.A_second"
PAGE_REL = "proofs/xi-phase-a-second.html"
PAGE_SHA = "6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl"
PIN_SHA = "a7df26822819c817d4f307c9179f48dc133b021de721fc04cdffe93a9c06dab2"
EV_REL = "data/proof-atlas/evidence/a_second-1c16dda788_0bf3722"
RUN_SHA = "16aeccac95cd65da68138c92839d5ca5faec53b88b3a152d9d842801bfb9a350"
CONTROL_SHA = "9d189cd35c05dcd93413c2ab81b21d5690118ee3e6a24cff4085c4c3cfe698a3"
REFERENCE_SHA = "e68923b85c9201477f9c6a427aac59a8e1090641ca8e3eec92df947b7b892ded"
DELTA_MANIFEST_SHA = "f032cf6734fd80d1b65b8b91b65970610a14a839bd6fa9aeb689fd8c2f260e09"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/xi-phase-a-second.md"
INITIAL_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-second-initial.md"
DELTA_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-second-delta.md"
REDACTION_DELTA_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-second-redaction-delta.md"
REDACTION_MANIFEST_REL = f"{EV_REL}/path-redaction-manifest.json"
REDACTED_REVIEW_INPUT_REL = f"{EV_REL}/review-input/README.md"
PENDING_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-second-pending.md"
GOLD_REL = "data/proof-atlas/review/xi-phase-a-second-principles.csv"
BINDING_REL = "data/proof-atlas/review/xi-phase-a-second-binding.md"
QA_REL = "data/proof-atlas/qa/xi-phase-a-second-local-final/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-a-second-local/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-a-second-local-final/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-a-second-local-atlas-final/report.json"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
THEME_REL = "data/proof-atlas/qa/theme-portal-a-second-full-01/report.json"
UNITTEST_REL = "data/proof-atlas/qa/portal-unittests-a-second-local.log"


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
    require(sha(ROOT / f"{EV_REL}/delta-review-input/manifest.json") == DELTA_MANIFEST_SHA, "delta manifest changed")
    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    initial_text = (ROOT / INITIAL_REVIEW_REL).read_text(encoding="utf-8")
    delta_text = (ROOT / DELTA_REVIEW_REL).read_text(encoding="utf-8")
    redaction_delta_text = (ROOT / REDACTION_DELTA_REVIEW_REL).read_text(encoding="utf-8")
    redaction_manifest = load(REDACTION_MANIFEST_REL)
    pending_text = (ROOT / PENDING_REVIEW_REL).read_text(encoding="utf-8")
    binding_text = (ROOT / BINDING_REL).read_text(encoding="utf-8")
    require("Verdict: PENDING" in pending_text, "honest pending placeholder not preserved")
    require("VALID" in initial_text and "derivationVerified: true" in initial_text, "initial VALID missing")
    require("DELTA VERDICT:      VALID" in delta_text and "no new P0/P1/P2" in delta_text, "packaging delta VALID missing")
    require("DELTA VERDICT:      VALID" in redaction_delta_text and "Third-delta verdict: VALID" in redaction_delta_text
            and "no new P0/P1/P2" in redaction_delta_text, "path-redaction delta VALID missing")
    require(redaction_manifest["status"] == "VERIFIED_LOCAL_L0_PATH_REDACTION", "path redaction not verified")
    require(redaction_manifest["thirdDeltaReview"]["sha256"] == sha(ROOT / REDACTION_DELTA_REVIEW_REL), "redaction review pin stale")
    for row in redaction_manifest["files"]:
        require(sha(ROOT / row["path"]) == row["redactedSha256"], f"redacted file stale: {row['path']}")
    require("Verdict: VALID" in review_text and "derivationVerified: true" in review_text, "final VALID missing")
    require(PAGE_SHA in review_text and PIN_SHA in review_text and RUN_SHA in review_text and DELTA_MANIFEST_SHA in review_text,
            "final review full-hash binding incomplete")
    bound_files = [PAGE_REL, PIN_REL, REVIEW_REL, INITIAL_REVIEW_REL, DELTA_REVIEW_REL, PENDING_REVIEW_REL,
                   GOLD_REL, QA_REL, SHELL_REL, LIBRARY_REL, ATLAS_REL, BUILDERS_REL, THEME_REL, UNITTEST_REL,
                   REDACTION_DELTA_REVIEW_REL, REDACTION_MANIFEST_REL, REDACTED_REVIEW_INPUT_REL,
                   f"{EV_REL}/delta-review-input/manifest.json", f"{EV_REL}/preliminary-target-validation/failure.json",
                   f"{EV_REL}/numerical-references.json", f"{EV_REL}/source-record.json", f"{EV_REL}/evidence-summary.json",
                   f"{EV_REL}/official-run1/reproduction.json", f"{EV_REL}/official-control-run1/reproduction.json",
                   "scripts/finalize_xi_phase_a_second_local.py"]
    for rel in bound_files:
        require(sha(ROOT / rel) in binding_text, f"binding missing {rel}")

    with (ROOT / GOLD_REL).open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    require(len(rows) == 8 and {row["claim-id"] for row in rows} == {f"P{i:02d}" for i in range(1, 9)}, "goldset P01-P08 invalid")
    require(all(row["status"] in {"PASS", "JUDGMENT"} for row in rows), "negative final goldset verdict")
    require(all(row["evidence-level"] in {"L0", "L1"} for row in rows), "goldset evidence below L1")
    require(all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in rows), "open P0/P1")
    p05 = next(row for row in rows if row["claim-id"] == "P05")
    require(p05["status"] == "JUDGMENT" and p05["resolution"] == "not-applicable", "P05 not not-applicable")
    p07 = next(row for row in rows if row["claim-id"] == "P07")
    require(p07["status"] == "PASS" and p07["resolution"] == "closed" and "LOCAL_L0" in p07["evidence-summary"], "P07 local scope missing")

    qa = load(QA_REL)
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 83, "declaration QA not 83/83")
    require(qa["pageSha256"] == qa["localPageSha256"] == qa["servedPageSha256"] == PAGE_SHA, "QA page hash stale")
    require(qa["numericalReferenceSha256"] == REFERENCE_SHA, "QA reference hash stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    require(all(item["exists"] for item in qa["localEvidenceLinks"]), "QA local evidence link missing")
    shell = load(SHELL_REL)
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 43, "shell not 43/43")
    require(shell["checkCount"] == 1206 and shell["uniqueLocalLinksChecked"] == 453 and not shell["failedLinks"], "shell counts/links")
    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library["ok"] and len(library["checks"]) == 210 and all(x["ok"] for x in library["checks"]), "library not 210/210")
    require(summary["curationRecords"] == 47 and summary["curatedHtmlPages"] == 43 and summary["declarations"] == 6909, "library counts")
    require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["pagesVisited"] == 70
            and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0, "library pagination")
    require(len(library.get("samplePageErrors", [])) == 8, "known sample-error baseline changed")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(ROOT / rel) == expected, f"library testedInput stale at local finalization: {rel}")
    atlas = load(ATLAS_REL)
    require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 10, "atlas not 10/10")
    builders = load(BUILDERS_REL)
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 18, "builders not 18")
    require(builders["byteIdenticalCount"] == 17 and builders["curatedBreadcrumbOverrideCount"] == 1, "builder identity/override counts")
    own_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_xi_phase_a_second_page.py"))
    require(own_builder["ok"] and own_builder["byteIdentical"] and own_builder["afterSha256"] == PAGE_SHA, "own builder not byte-identical")
    a4_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_e067b2a3radial_a4_page.py"))
    require(a4_builder["curatedBreadcrumbOverridePreserved"] and a4_builder["restoredAfterOverride"]
            and a4_builder["beforeSha256"] == a4_builder["afterSha256"], "a4 override restoration not preserved")

    theme = load(THEME_REL)
    require(theme["ok"] and theme["pageCount"] == 73 and theme["checkCount"] == 984, "portal theme audit not 73/984")
    require(not theme["failedChecks"] and not theme["failedContrasts"] and not theme["responseErrors"], "theme audit failures")
    require(len(theme["consoleErrors"]) == 90 and len(theme["pageErrors"]) == 2, "separate theme diagnostic baseline changed")
    unittest_text = (ROOT / UNITTEST_REL).read_text(encoding="utf-8")
    require("Ran 125 tests" in unittest_text and "OK (skipped=9)" in unittest_text, "unittest suite not 125/9 skipped")

    for suffix in ("run1", "run2"):
        report_path = ROOT / f"{EV_REL}/official-{suffix}/reproduction.json"
        report = load(f"{EV_REL}/official-{suffix}/reproduction.json")
        require(sha(report_path) == RUN_SHA and report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"official {suffix} invalid")
        require(report["recordCount"] == 15 and report["axiomProbe"]["coveredCount"] == 15, f"official {suffix} coverage")
        control_path = ROOT / f"{EV_REL}/official-control-{suffix}/reproduction.json"
        control = load(f"{EV_REL}/official-control-{suffix}/reproduction.json")
        require(sha(control_path) == CONTROL_SHA and control["ok"] and not control["independentChainUsesTarget"], f"control {suffix} invalid")
        require(control["contamination"]["whitelistRejected"] and control["sorryControl"]["strictCompileRejected"]
                and control["brokenTarget"]["strictCompileRejected"], f"control {suffix} negative failure")
    queue = load("data/proof-atlas/queue-items.json")
    item = next(row for row in queue["items"] if row["id"] == UNIT)
    require(not item["complete"] and item["nextActions"] == ["deploy_and_http_verify"], "local queue is not exactly 13/14 public-pending")
    require(all(value for key, value in item["fields"].items() if key != "publicly_reachable"), "local queue field false")
    require(not item["fields"]["publicly_reachable"], "public flag prematurely true")
    work = load("data/proof-atlas/work-queue.json")
    require(work["curationRecords"] == 47 and work["fullyComplete14of14"] == 46 and work["staleCount"] == 0, "pre-public counts")
    require(work["fieldTotals"]["derivation_verified"] == 47 and work["fieldTotals"]["publicly_reachable"] == 46, "pre-public field counts")
    require(work["nextActionCounts"].get("deploy_and_http_verify") == 1, "expected exactly one public-pending unit")
    deploy_ids = {row["id"] for row in queue["items"] if "deploy_and_http_verify" in row["nextActions"]}
    require(deploy_ids == {UNIT}, "public-pending id set mismatch")

    curation_path = ROOT / CURATION_REL
    curation = load(CURATION_REL)
    require(curation["derivationVerified"] is True and curation["review"]["status"] == "verified"
            and curation["integrityAudit"]["status"] == "verified" and curation["publicEvidence"] is None, "curation not locally verified/public-pending")
    now = datetime.now(timezone.utc).isoformat()

    def qe(result, procedure, evidence_path, content_sha=None, checker="Coordinator-QA", error=None):
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha, "error": error,
                "evidencePath": evidence_path, "procedure": procedure, "result": result,
                "sourceRevision": curation["sourceCommit"]}

    curation["localQaEvidence"] = {
        "mode": "local-registered-current-page-bytes", "pageSha256": PAGE_SHA, "passed": 83, "total": 83,
        "report": artifact(QA_REL), "numericalReferences": artifact(f"{EV_REL}/numerical-references.json"),
        "shell": {**artifact(SHELL_REL), "pages": 43, "checks": shell["checkCount"], "links": shell["uniqueLocalLinksChecked"], "failedLinks": 0},
        "builders": {**artifact(BUILDERS_REL), "count": 18, "byteIdentical": 17, "curatedOverrides": 1},
        "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL), "binding": artifact(BINDING_REL),
        "theme": {**artifact(THEME_REL), "pages": 73, "checks": 984, "failedChecks": 0, "failedContrasts": 0,
                  "separateConsoleDiagnostics": 90, "separatePageErrors": 2},
        "unittests": artifact(UNITTEST_REL),
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    }
    curation["formalEvidence"]["browserQA"] = artifact(QA_REL)
    curation["reviewArtifacts"] = {"report": artifact(REVIEW_REL), "initialReport": artifact(INITIAL_REVIEW_REL),
                                   "deltaReport": artifact(DELTA_REVIEW_REL), "pendingPlaceholder": artifact(PENDING_REVIEW_REL),
                                   "goldSet": artifact(GOLD_REL), "turnDeltaBinding": artifact(BINDING_REL),
                                   "deltaManifest": artifact(f"{EV_REL}/delta-review-input/manifest.json"),
                                   "redactionDeltaReport": artifact(REDACTION_DELTA_REVIEW_REL),
                                   "pathRedactionManifest": artifact(REDACTION_MANIFEST_REL),
                                   "redactedReviewInput": artifact(REDACTED_REVIEW_INPUT_REL),
                                   "packagingFailureRecord": artifact(f"{EV_REL}/preliminary-target-validation/failure.json")}
    curation["qualityEvidence"] = {
        "indexed": qe("PASS", "Atlas-Inventar", "data/proof-atlas/domains/rh.json", sha(ROOT / "data/proof-atlas/domains/rh.json"), "Coordinator/Ingest"),
        "source_linked": qe("PASS", "GitHub-Quelllink und voller Hash", PAGE_REL, PAGE_SHA),
        "detail_page": qe("PASS_LOCAL", "Individuelle Theoremseite lokal gerendert", PAGE_REL, PAGE_SHA),
        "type_verified": qe("PASS_KERNEL_EXPORT", "TrustLevel-0 elaborierter Typ", PIN_REL, PIN_SHA, "Lean Kernel Export + Coordinator-QA"),
        "explanation_present": qe("PASS_LOCAL_L0", "Individuelle deutsche/englische Erklärung", PAGE_REL, PAGE_SHA, "Read-only initial and delta review + Coordinator-QA"),
        "derivation_complete": qe("PASS", "Sechs individuelle Schritte der zweiten Kettenregel vollständig", PAGE_REL, PAGE_SHA),
        "derivation_verified": qe("PASS_LOCAL_L0", "Unabhängiger Initial-, Packaging- und Redaktions-Delta-Review", BINDING_REL, sha(ROOT / BINDING_REL), "a_second_independent_review + Coordinator-Bindung"),
        "visualization_implemented": qe("PASS", "Individueller t/h-Zweite-Ableitungs- und Konvergenzexplorer", PAGE_REL + "#visualization", PAGE_SHA),
        "visualization_math_verified": qe("PASS_NUMERICAL_NOT_PROOF", "Versionierte dps=60-Referenzen und unabhängige dps=50-QA", QA_REL, sha(ROOT / QA_REL), "mpmath + Coordinator-QA"),
        "visualization_browser_tested": qe("PASS_LOCAL", "t/h/Presets/Tabelle/SVG/Desktop/Mobile", QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "proof_player": qe("PASS_INDIVIDUAL", "Sechs autorisierte Schritte, kein generischer Player", PAGE_REL + "#proof-player", PAGE_SHA),
        "proof_player_complete": qe("PASS_LOCAL", "Direktauswahl/Auto/Pause/Reset/Timeline/Mobile", QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "deps_checked": qe("PASS", "Vollständige 74 typeDeps/148 proofDeps und Negativliste", PIN_REL, PIN_SHA, "Lean Export + Read-only Review"),
        "axioms_checked": qe("PASS", "Target-first Axiomprobe aller 15 Modulkonstanten", f"{EV_REL}/official-run1/axiom-probe.log", sha(ROOT / f"{EV_REL}/official-run1/axiom-probe.log"), "Lean + Coordinator-QA"),
        "kernel_receipt": qe("PASS_COORDINATOR", "Zwei frische Compile/Export/Probe-Reports", f"{EV_REL}/official-run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
        "nanoda_receipt": qe("NOT_RUN", "Kein neuer deklarationsspezifischer Nanoda-Nachweis", None, None, "Coordinator", "Nicht als erfüllt gezählt; 20-Modul-Cache ist kein Frisch-Build."),
        "revision_current": qe("PASS", "Source Commit, voller Hash und Zielblock", f"{EV_REL}/source-record.json", sha(ROOT / f"{EV_REL}/source-record.json"), "Coordinator-QA/Git"),
        "portal_shell_verified": qe("PASS_LOCAL", f"Native Shell 43/43, {shell['checkCount']} Checks, {shell['uniqueLocalLinksChecked']} Links", SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal", SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "theme_portal_verified": qe("PASS_LOCAL", "73/73 Seiten, 984/984 Theme-Checks; Residualdiagnosen separat", THEME_REL, sha(ROOT / THEME_REL), "Coordinator-QA/Chromium"),
        "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator", "Noch kein Deployment; nicht als erfüllt gezählt."),
        "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None, None, "Coordinator", "Noch keine öffentliche Browser-QA."),
        "public_library_verified": qe("PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen", LIBRARY_REL, sha(ROOT / LIBRARY_REL), "Coordinator-QA/Chromium"),
        "atlas_deep_link_verified": qe("PASS_LOCAL", "Lokaler Proofs → Atlas → Einzelseiten-Deep-Link", ATLAS_REL, sha(ROOT / ATLAS_REL), "Coordinator-QA/Chromium"),
    }
    curation["finalization"] = {"status": "VERIFIED_LOCAL_L0_PUBLICATION_PENDING", "finalizedAt": now,
                                "independentReviewTurns": 3, "openP0": 0, "openP1": 0, "openP2": 0,
                                "publicEvidence": None,
                                "note": "Initial VALID, packaging-delta VALID and byte-exact path-redaction-delta VALID preserved separately; retrospective wrong-unit record honestly disclaimed. LOCAL_L0 only. Public evidence and Nanoda NOT_RUN. No external third-party review or RH/M1/T09/SSZ closure."}
    curation["scopeNote"] = ("VERIFIED_LOCAL_L0_PUBLICATION_PENDING nur für a_second-1c16dda788/RHPhaseParity.A_second. "
                             "Initial VALID, Packaging-Delta-VALID und byte-exakter Redaktions-Delta-VALID versioniert; 83/83 lokale QA, Shell 43/43, 18 Builder mit 17 byte-identisch plus ein dokumentierter a4-Override, "
                             "Bibliothek 47 Datensätze/43 Seiten, Atlas 10/10, Theme 73/73 Seiten mit 984/984 Checks und 125 Unittests (9 skipped). "
                             "Acht Bibliotheks-CSP-Befunde sowie 90 CSP-/zwei Atlas-Diagnosen bleiben separat. Fail-closed Zwischenstand: 46 vollständig und genau diese neue Einheit Public-Pending; keine Legacy-Theme-Pendings. "
                             "PublicEvidence und öffentliche Nachbindung bleiben ausstehend. Kein neuer Nanoda-Replay, keine externe Drittprüfung, kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung der 6.909 Deklarationen.")
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-initial-delta-redaction-finalization",
              "finalizedAt": now, "curation": artifact(CURATION_REL), "review": artifact(REVIEW_REL),
              "initialReview": artifact(INITIAL_REVIEW_REL), "deltaReview": artifact(DELTA_REVIEW_REL),
              "redactionDeltaReview": artifact(REDACTION_DELTA_REVIEW_REL), "pathRedactionManifest": artifact(REDACTION_MANIFEST_REL),
              "pendingPlaceholder": artifact(PENDING_REVIEW_REL), "binding": artifact(BINDING_REL), "goldSet": artifact(GOLD_REL),
              "page": artifact(PAGE_REL), "qa": artifact(QA_REL), "shell": artifact(SHELL_REL),
              "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL), "builders": artifact(BUILDERS_REL),
              "theme": artifact(THEME_REL), "unittests": artifact(UNITTEST_REL), "publicEvidence": None,
              "prePublicCounts": {"curationRecords": 47, "fullyComplete14of14": 46, "legacyThemePublicPending": 0,
                                  "newUnitPublicPending": 1, "deployAndHttpVerify": 1, "staleCount": 0},
              "scope": "LOCAL_L0 only after initial VALID, packaging-delta VALID and byte-exact path-redaction-delta VALID. No public reachability/content verification, Nanoda, external review or RH/M1/T09/SSZ closure."}
    report_path = ROOT / "data/proof-atlas/qa/xi-phase-a-second-local-finalization.json"
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_A_SECOND_LOCAL_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(curation_path))
    print("REPORT_SHA256", sha(report_path))
    print("SHELL_COUNTS", shell["pageCount"], shell["checkCount"], shell["uniqueLocalLinksChecked"])


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"LOCAL_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
