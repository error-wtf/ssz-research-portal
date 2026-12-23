#!/usr/bin/env python3
"""Fail-closed LOCAL_L0 finalization for a_derivative-6a41c19cdd.

Requires a final independent VALID delta review, schema-2 goldset, verified
curation/ingest, declaration QA, all-page shell, library, atlas and builders.
Public evidence and Nanoda remain NOT_RUN. No RH/M1/T09/SSZ closure is claimed.
"""
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a_derivative-6a41c19cdd"
NAME = "RHPhaseParity.A_derivative"
PAGE_REL = "proofs/xi-phase-a-derivative.html"
PAGE_SHA = "258dd0d04ec489ff6f0cd921582391440f12c3aa7e238f0d120eca6c30976c3d"
PIN_REL = "data/proof-atlas/kernel-exports/xi_phase_a_derivative.jsonl"
PIN_SHA = "f29befbc03cf9a665471c5ac0e79e139d66362fb83d9a3e0f5fe81c6da1a22d8"
EV_REL = "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722"
RUN_SHA = "3b180aae8d48c74c9a3f4bf4d87f441bcffd0def16b7de485588b14887de9457"
CONTROL_SHA = "e3a863748e08fb845a2e7b067305c706495c97c6c6101c4ea42f0db6dfa19313"
DELTA_MANIFEST_SHA = "2f6d0576fa53f6f601226d55da5584dd4beb8c65e27b686d1f87da7d2b36eaec"
REFERENCE_SHA = "98ba8f633f29c30a4d4675013f084d6a5dede0863f5772f2158882c17f2ec41a"
CURATION_REL = f"data/proof-atlas/curation/{UNIT}.json"
REVIEW_REL = "data/proof-atlas/review/xi-phase-a-derivative.md"
INITIAL_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-derivative-initial.md"
GOLD_REL = "data/proof-atlas/review/xi-phase-a-derivative-principles.csv"
BINDING_REL = "data/proof-atlas/review/xi-phase-a-derivative-binding.md"
QA_REL = "data/proof-atlas/qa/xi-phase-a-derivative-local-final/report.json"
SHELL_REL = "data/proof-atlas/qa/portal-shell-local-a-derivative-final/report.json"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-local-a-derivative-final/report.json"
ATLAS_REL = "data/proof-atlas/qa/xi-phase-a-derivative-local-atlas-final/report.json"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
THEME_REL = "data/proof-atlas/qa/theme-portal-full-03/report.json"
THEME_MANIFEST_REL = "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
THEME_REVIEW_REL = "data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md"
UNITTEST_REL = "data/proof-atlas/qa/portal-unittests-local-a-derivative-final.json"
A4_PAGE_REL = "proofs/e067b2a3radial-a4.html"
A4_PAGE_SHA = "d3be76392182c3211f7616328a402ae029b6151638ad8c2264607cb600e6e417"
LEGACY_THEME_PUBLIC_PENDING_IDS = {
    "a4-2fa23dbcce", "a3closed-1122fca9d3", "a4-0d6546b1a1", "a3closed-fada94f6f5",
    "a4-2ec5c2e4eb", "a3closed-48a02cfd15", "endpoint_c_positive-1552b4abf4",
    "weighted_split-59b5a4963b", "gammarec_pos-cfb1586c10", "drec_pos-fca6caf990",
    "one_le_gammarec-b6b8de8aa6", "ratio_eq-a440f61fa6", "a4-d8afd8733f",
}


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
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "page is not the delta-reviewed revision")
    require(sha(ROOT / PIN_REL) == PIN_SHA, "kernel pin changed")
    require(sha(ROOT / f"{EV_REL}/numerical-references.json") == REFERENCE_SHA, "numerical references changed")
    require(sha(ROOT / f"{EV_REL}/delta-review-input/manifest.json") == DELTA_MANIFEST_SHA, "delta manifest changed")
    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    initial_text = (ROOT / INITIAL_REVIEW_REL).read_text(encoding="utf-8")
    binding_text = (ROOT / BINDING_REL).read_text(encoding="utf-8")
    theme_review_text = (ROOT / THEME_REVIEW_REL).read_text(encoding="utf-8")
    require("Verdict: VALID" in theme_review_text and sha(ROOT / THEME_MANIFEST_REL) in theme_review_text,
            "technical theme VALID/manifest binding missing")
    require("Verdict: INVALID" in initial_text and "derivationVerified: true" in initial_text, "initial INVALID not preserved")
    require("Verdict: VALID" in review_text and "derivationVerified: true" in review_text, "final VALID delta missing")
    require(PAGE_SHA in review_text and PIN_SHA in review_text and RUN_SHA in review_text and DELTA_MANIFEST_SHA in review_text,
            "final review hash binding incomplete")
    require("Verdict: INVALID" in review_text and "Verdict: VALID" in review_text, "initial/final verdict history missing")
    for rel in (PAGE_REL, PIN_REL, REVIEW_REL, GOLD_REL, QA_REL, SHELL_REL, LIBRARY_REL, ATLAS_REL, BUILDERS_REL,
                THEME_REL, THEME_MANIFEST_REL, THEME_REVIEW_REL, UNITTEST_REL):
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
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 72, "declaration QA not 72/72")
    require(qa["pageSha256"] == qa["localPageSha256"] == qa["servedPageSha256"] == PAGE_SHA, "QA page hash stale")
    require(qa["numericalReferenceSha256"] == REFERENCE_SHA, "QA reference hash stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    require(all(item["exists"] for item in qa["localEvidenceLinks"]), "QA local evidence link missing")
    shell = load(SHELL_REL)
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 42, "shell not 42/42")
    require(not shell["failedLinks"], "shell failed links")
    library = load(LIBRARY_REL)
    summary = library["summary"]
    require(library["ok"] and len(library["checks"]) == 210 and all(x["ok"] for x in library["checks"]), "library not 210/210")
    require(summary["curationRecords"] == 46 and summary["curatedHtmlPages"] == 42 and summary["declarations"] == 6909, "library counts")
    require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["pagesVisited"] == 70
            and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0, "library pagination")
    require(len(library.get("samplePageErrors", [])) == 8, "known sample-error baseline changed; metric title fix must be documented")
    for rel, expected in library.get("testedInputs", {}).items():
        require(sha(ROOT / rel) == expected, f"library testedInput stale: {rel}")
    atlas = load(ATLAS_REL)
    require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 10, "atlas not 10/10")
    builders = load(BUILDERS_REL)
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 17, "builders not 17")
    require(builders["byteIdenticalCount"] == 16 and builders["curatedBreadcrumbOverrideCount"] == 1, "builder identity/override counts")
    own_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_xi_phase_a_derivative_page.py"))
    require(own_builder["ok"] and own_builder["byteIdentical"] and own_builder["afterSha256"] == PAGE_SHA, "own builder not byte-identical")
    a4_builder = next(row for row in builders["builders"] if row["builder"].endswith("build_e067b2a3radial_a4_page.py"))
    require(a4_builder["curatedBreadcrumbOverridePreserved"] and a4_builder["restoredAfterOverride"]
            and sha(ROOT / A4_PAGE_REL) == a4_builder["beforeSha256"] == A4_PAGE_SHA,
            "a4 override restoration not preserved")

    theme = load(THEME_REL)
    require(theme["ok"] and theme["pageCount"] == 72 and theme["checkCount"] == 970, "portal theme audit not 72/970")
    require(not theme["failedChecks"] and not theme["failedContrasts"] and not theme["responseErrors"], "theme audit failures")
    require(len(theme["consoleErrors"]) == 90 and len(theme["pageErrors"]) == 2, "separate theme diagnostic baseline changed")
    theme_manifest = load(THEME_MANIFEST_REL)
    require(theme_manifest["revision"] == 3 and len(theme_manifest["pages"]) == len(theme_manifest["beforeCopies"]) == 11,
            "theme manifest revision/coverage invalid")
    require(theme_manifest["themeReport"]["sha256"] == sha(ROOT / THEME_REL), "theme manifest/report hash mismatch")
    for rel, entry in theme_manifest["pages"].items():
        require(sha(ROOT / rel) == entry["afterSha256"], f"theme page hash stale: {rel}")
        before_rel = f"data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/before/{rel}"
        require(sha(ROOT / before_rel) == entry["beforeSha256"], f"theme before copy hash stale: {rel}")
    for entry in theme_manifest["artifacts"]:
        require(sha(ROOT / entry["path"]) == entry["afterSha256"], f"theme artifact hash stale: {entry['path']}")
    unittests = load(UNITTEST_REL)
    require(unittests["ok"] and unittests["tests"] == 124 and unittests["skipped"] == 9
            and unittests["failures"] == unittests["errors"] == 0, "unittest suite not 124/9 skipped")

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
    require(work["curationRecords"] == 46 and work["fullyComplete14of14"] == 32 and work["staleCount"] == 0,
            "fail-closed pre-public counts must be 32 complete plus 14 public-pending")
    require(work["fieldTotals"]["derivation_verified"] == 46 and work["fieldTotals"]["publicly_reachable"] == 32,
            "pre-public field counts")
    require(work["nextActionCounts"].get("deploy_and_http_verify") == 14, "expected 13 legacy theme pending plus new unit")
    deploy_ids = {row["id"] for row in queue["items"] if "deploy_and_http_verify" in row["nextActions"]}
    require(deploy_ids == LEGACY_THEME_PUBLIC_PENDING_IDS | {UNIT}, "legacy theme public-pending id set mismatch")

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
        "mode": "local-registered-current-page-bytes", "pageSha256": PAGE_SHA, "passed": 72, "total": 72,
        "report": artifact(QA_REL), "numericalReferences": artifact(f"{EV_REL}/numerical-references.json"),
        "shell": {**artifact(SHELL_REL), "pages": 42, "checks": shell["checkCount"], "links": shell["uniqueLocalLinksChecked"], "failedLinks": 0},
        "builders": {**artifact(BUILDERS_REL), "count": 17, "byteIdentical": 16, "curatedOverrides": 1},
        "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL), "binding": artifact(BINDING_REL),
        "theme": {**artifact(THEME_REL), "pages": 72, "checks": 970, "failedChecks": 0, "failedContrasts": 0,
                  "separateConsoleDiagnostics": 90, "separatePageErrors": 2},
        "themeManifest": artifact(THEME_MANIFEST_REL), "themeReview": artifact(THEME_REVIEW_REL),
        "unittests": artifact(UNITTEST_REL),
        "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
    }
    curation["formalEvidence"]["browserQA"] = artifact(QA_REL)
    curation["reviewArtifacts"] = {"report": artifact(REVIEW_REL), "initialReport": artifact(INITIAL_REVIEW_REL),
                                   "goldSet": artifact(GOLD_REL), "turnDeltaBinding": artifact(BINDING_REL),
                                   "themeReview": artifact(THEME_REVIEW_REL), "themeManifest": artifact(THEME_MANIFEST_REL),
                                   "deltaManifest": artifact(f"{EV_REL}/delta-review-input/manifest.json")}
    curation["qualityEvidence"] = {
        "indexed": qe("PASS", "Atlas-Inventar", "data/proof-atlas/domains/rh.json", sha(ROOT / "data/proof-atlas/domains/rh.json"), "Coordinator/Ingest"),
        "source_linked": qe("PASS", "GitHub-Quelllink und voller Hash", PAGE_REL, PAGE_SHA),
        "detail_page": qe("PASS_LOCAL", "Individuelle Theoremseite lokal gerendert", PAGE_REL, PAGE_SHA),
        "type_verified": qe("PASS_KERNEL_EXPORT", "TrustLevel-0 elaborierter Typ", PIN_REL, PIN_SHA, "Lean Kernel Export + Coordinator-QA"),
        "explanation_present": qe("PASS_LOCAL_L0", "Individuelle deutsche/englische Erklärung", PAGE_REL, PAGE_SHA, "Read-only Delta-Review + Coordinator-QA"),
        "derivation_complete": qe("PASS", "Fünf individuelle Kettenregelschritte vollständig", PAGE_REL, PAGE_SHA),
        "derivation_verified": qe("PASS_LOCAL_L0", "Unabhängiger Delta-Review nach initialem INVALID", BINDING_REL, sha(ROOT / BINDING_REL), "a_derivative_review + Coordinator-Bindung"),
        "visualization_implemented": qe("PASS", "Individueller t/h-Kettenregel- und Konvergenzexplorer", PAGE_REL + "#visualization", PAGE_SHA),
        "visualization_math_verified": qe("PASS_NUMERICAL_NOT_PROOF", "Versionierte dps=60-Referenzen und unabhängige dps=50-QA", QA_REL, sha(ROOT / QA_REL), "mpmath + Coordinator-QA"),
        "visualization_browser_tested": qe("PASS_LOCAL", "t/h/Presets/Tabelle/SVG/Desktop/Mobile", QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "proof_player": qe("PASS_INDIVIDUAL", "Fünf autorisierte Schritte, kein generischer Player", PAGE_REL + "#proof-player", PAGE_SHA),
        "proof_player_complete": qe("PASS_LOCAL", "Direktauswahl/Auto/Pause/Reset/Timeline/Mobile", QA_REL, sha(ROOT / QA_REL), "Coordinator-QA/Chromium"),
        "deps_checked": qe("PASS", "Vollständige 74 typeDeps/103 proofDeps und Negativliste", PIN_REL, PIN_SHA, "Lean Export + Read-only Review"),
        "axioms_checked": qe("PASS", "Target-first Axiomprobe aller 15 Modulkonstanten", f"{EV_REL}/official-run1/axiom-probe.log", sha(ROOT / f"{EV_REL}/official-run1/axiom-probe.log"), "Lean + Coordinator-QA"),
        "kernel_receipt": qe("PASS_COORDINATOR", "Zwei frische Compile/Export/Probe-Reports", f"{EV_REL}/official-run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
        "nanoda_receipt": qe("NOT_RUN", "Kein neuer deklarationsspezifischer Nanoda-Nachweis", None, None, "Coordinator", "Nicht als erfüllt gezählt; 20-Modul-Cache ist kein Frisch-Build."),
        "revision_current": qe("PASS", "Source Commit, voller Hash und Zielblock", f"{EV_REL}/source-record.json", sha(ROOT / f"{EV_REL}/source-record.json"), "Coordinator-QA/Git"),
        "portal_shell_verified": qe("PASS_LOCAL", f"Native Shell 42/42, {shell['checkCount']} Checks, {shell['uniqueLocalLinksChecked']} Links", SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal", SHELL_REL, sha(ROOT / SHELL_REL), "Coordinator-QA/Chromium"),
        "theme_portal_verified": qe("PASS_LOCAL", "72/72 Seiten, 970/970 Theme-Checks; unabhängiger technischer Delta-Review VALID", THEME_REL, sha(ROOT / THEME_REL), "theme-delta-review + Coordinator-QA/Chromium"),
        "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator", "Noch kein Deployment; nicht als erfüllt gezählt."),
        "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None, None, "Coordinator", "Noch keine öffentliche Browser-QA."),
        "public_library_verified": qe("PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen", LIBRARY_REL, sha(ROOT / LIBRARY_REL), "Coordinator-QA/Chromium"),
        "atlas_deep_link_verified": qe("PASS_LOCAL", "Lokaler Proofs → Atlas → Einzelseiten-Deep-Link", ATLAS_REL, sha(ROOT / ATLAS_REL), "Coordinator-QA/Chromium"),
    }
    curation["finalization"] = {"status": "VERIFIED_LOCAL_L0_PUBLICATION_PENDING", "finalizedAt": now,
                                "independentReviewTurns": 2, "openP0": 0, "openP1": 0, "openP2": 0,
                                "publicEvidence": None,
                                "note": "Initial INVALID preserved; final mathematical delta VALID and technical theme-delta VALID for exact revisions. LOCAL_L0 only. Public evidence, legacy theme rebinding and Nanoda NOT_RUN. No external third-party review or RH/M1/T09/SSZ closure."}
    curation["scopeNote"] = ("VERIFIED_LOCAL_L0_PUBLICATION_PENDING nur für a_derivative-6a41c19cdd/RHPhaseParity.A_derivative. "
                             "Initial INVALID und Delta-VALID versioniert; 72/72 lokale QA, Shell 42/42, Builder 16 byte-identisch plus ein dokumentierter a4-Override, "
                             "Bibliothek 46 Datensätze/42 Seiten, Atlas 10/10, Theme 72/72 Seiten mit 970/970 Checks und 124 Unittests (9 skipped). "
                             "Technischer Theme-Delta-Review VALID; acht Bibliotheks-CSP-Befunde sowie 90 CSP-/zwei Atlas-Diagnosen bleiben separat. "
                             "Fail-closed Zwischenstand: 32 vollständig, 13 Legacy-Theme-Public-Pending und diese neue Einheit Public-Pending; alte Content-Hashes werden nicht als Nachweis für neue Bytes verwendet. "
                             "PublicEvidence und öffentliche Nachbindung bleiben ausstehend. Kein neuer Nanoda-Replay, keine externe Drittprüfung, "
                             "kein RH-/Sign-Gate-/M1/T09-/SSZ-Abschluss und keine Vollabdeckung der 6.909 Deklarationen.")
    curation_path.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-delta-finalization",
              "finalizedAt": now, "curation": artifact(CURATION_REL), "review": artifact(REVIEW_REL),
              "initialReview": artifact(INITIAL_REVIEW_REL), "binding": artifact(BINDING_REL), "goldSet": artifact(GOLD_REL),
              "page": artifact(PAGE_REL), "qa": artifact(QA_REL), "shell": artifact(SHELL_REL),
              "library": artifact(LIBRARY_REL), "atlas": artifact(ATLAS_REL), "builders": artifact(BUILDERS_REL),
              "theme": artifact(THEME_REL), "themeManifest": artifact(THEME_MANIFEST_REL),
              "themeReview": artifact(THEME_REVIEW_REL), "unittests": artifact(UNITTEST_REL),
              "publicEvidence": None,
              "prePublicCounts": {"curationRecords": 46, "fullyComplete14of14": 32, "legacyThemePublicPending": 13,
                                  "newUnitPublicPending": 1, "deployAndHttpVerify": 14, "staleCount": 0},
              "scope": "LOCAL_L0 only after initial INVALID, final mathematical delta VALID and technical theme-delta VALID. No public reachability/content verification, legacy public rebinding, Nanoda, external review or RH/M1/T09/SSZ closure."}
    report_path = ROOT / "data/proof-atlas/qa/xi-phase-a-derivative-local-finalization.json"
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("XI_A_DERIVATIVE_LOCAL_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(curation_path))
    print("REPORT_SHA256", sha(report_path))
    print("SHELL_COUNTS", shell["pageCount"], shell["checkCount"], shell["uniqueLocalLinksChecked"])


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"LOCAL_FINALIZATION_FAILED {error}", file=__import__("sys").stderr)
        raise SystemExit(1)
