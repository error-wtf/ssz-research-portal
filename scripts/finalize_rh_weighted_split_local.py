#!/usr/bin/env python3
"""Fail-closed local schema-2 finalization for weighted_split-59b5a4963b.

Requires the final read-only review, current page/QA/shell/library/atlas evidence,
and frozen formal artifacts. Writes no public evidence and claims no Nanoda,
external third-party review, RH/M1/T09/SSZ closure, or other copy-ID completion.
"""
from __future__ import annotations

import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "weighted_split-59b5a4963b"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
SOURCE_SHA = "eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333"
PAGE_REL = "proofs/rh-weighted-split.html"
PAGE_SHA = "8943c11f16b8791d09f066da808c0ed5df0a22a3227bc40ca6abaad68b57a52f"
BUILDER_REL = "scripts/build_rh_weighted_split_page.py"
BUILDER_SHA = "00e2847603d5c8ee75693491f8556fd15aa95f9f07786731a8ffb38e3a17cd0d"
QA_REL = "scripts/qa_rh_weighted_split_page.py"
QA_SHA = "6a425d50289c9432942e8d7afb7e843ab072065280d6d0bfc176aff8605d1e2b"
EV_REL = "data/proof-atlas/evidence/weighted_split_59b5a4963b_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/weighted_split.jsonl"
PIN_SHA = "2a00d65cb3c2d9090e53eeafec8ad67c4e77aa76a964bafc5f0efd2c35466f81"
REVIEW_REL = "data/proof-atlas/review/rh-weighted-split.md"
BINDING_REL = "data/proof-atlas/review/rh-weighted-split-turn4-binding.md"
BINDING_SHA = "f75791229cddaf79736aeca3b4093564adc33ebba04066cf528cc3e2e7cb8358"
GOLD_REL = "data/proof-atlas/review/rh-weighted-split-principles.csv"
QA_REPORT_REL = "data/proof-atlas/qa/rh-weighted-split-registered-local/report.json"
QA_REPORT_SHA = "cc98ceb749b831e8a5e674100ef23351eb4702ac614b913db856fed6c8149745"
SHELL_REL = "data/proof-atlas/qa/portal-shell-local-weighted-02/report.json"
SHELL_SHA = "11b2c1ef7445894efae7fa6fc12fc6479dc280684d7be8b0bc649f3720d3a4e7"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
BUILDERS_SHA = "4d5ed2f9f8b492250c6eac66b54018b5539a472648be14bd318bc7a9fb1c6622"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-local-weighted/report.json"
LIBRARY_SHA = "9fc66475d96bcbd5ece261d72a08e57529e156b0b5a56652abafc86665fa7651"
ATLAS_REL = "data/proof-atlas/qa/rh-weighted-split-local-atlas/report.json"
ATLAS_SHA = "25c13597cc9a8a220bde261fd2aca616f836fceec29b0488efd33334891ed682"
REVISIONS_REL = "data/proof-atlas/qa/rh-weighted-split-revisions.json"
REVISIONS_SHA = "175acc82188c310520dfdb5ed4d887325548ad844440ae4393f2494ce5c7e8e5"
RUN_SHA = "c6f9a402a556996243a276e962c4af298e5319a148dc0091677e7a94cb238478"
CONTROL_SHA = "3ab976cd71340efbef34146187d473eff49b78327052c4d33f0c5e8ecebe4331"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def artifact(rel: str) -> dict[str, str]:
    path = ROOT / rel
    return {"path": rel, "sha256": sha(path)}


def main() -> int:
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "page hash is not the reviewed final candidate")
    require(sha(ROOT / BUILDER_REL) == BUILDER_SHA, "builder hash changed")
    require(sha(ROOT / QA_REL) == QA_SHA, "QA script hash changed")
    require(sha(ROOT / PIN_REL) == PIN_SHA, "kernel pin changed")
    require(sha(ROOT / QA_REPORT_REL) == QA_REPORT_SHA, "registered local QA report changed")
    require(sha(ROOT / SHELL_REL) == SHELL_SHA, "shell report changed")
    require(sha(ROOT / BUILDERS_REL) == BUILDERS_SHA, "builders report is stale")
    require(sha(ROOT / LIBRARY_REL) == LIBRARY_SHA, "library report changed")
    require(sha(ROOT / ATLAS_REL) == ATLAS_SHA, "atlas report changed")
    require(sha(ROOT / REVISIONS_REL) == REVISIONS_SHA, "revisions record changed")

    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    binding_text = (ROOT / BINDING_REL).read_text(encoding="utf-8")
    require(sha(ROOT / BINDING_REL) == BINDING_SHA, "Turn-4 binding hash changed")
    require("Turn 4: VALID" in binding_text, "final read-only Turn-4 VALID binding is missing")
    require("VERIFIED_LOCAL_L0_FINAL_CANDIDATE" in review_text, "local L0 scope marker missing")
    require("publicEvidence" in review_text and "null" in review_text, "public-pending boundary missing")
    with (ROOT / GOLD_REL).open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    require(len(rows) == 8 and {row["claim-id"] for row in rows} == {f"P{i:02d}" for i in range(1, 9)},
            "goldset must contain P01-P08 exactly once")
    require(all(row["status"] in {"PASS", "JUDGMENT"} for row in rows), "negative final goldset verdict")
    require(all(row["evidence-level"] in {"L0", "L1"} for row in rows), "PASS requires L0/L1")
    p07 = next(row for row in rows if row["claim-id"] == "P07")
    require(p07["status"] == "PASS" and "LOCAL_L0" in p07["claim-text"] + p07["evidence-summary"],
            "P07 is not explicitly LOCAL_L0-scoped")
    require("NOT_RUN" in p07["evidence-summary"], "P07 missing NOT_RUN boundaries")
    require(all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in rows),
            "open P0/P1 finding")

    qa = json.loads((ROOT / QA_REPORT_REL).read_text(encoding="utf-8"))
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 230, "declaration QA not 230/230")
    require(qa["pageSha256"] == PAGE_SHA and qa["builderSha256"] == BUILDER_SHA
            and qa["qaScriptSha256"] == QA_SHA, "QA revision pins are stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    draft_qa = ROOT / "data/proof-atlas/qa/rh-weighted-split-local-draft-02/report.json"
    require(draft_qa.read_bytes() == (ROOT / QA_REPORT_REL).read_bytes(), "registered QA is not byte-identical to draft-02")

    shell = json.loads((ROOT / SHELL_REL).read_text(encoding="utf-8"))
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 40, "shell not 40/40")
    require(shell["checkCount"] == 1116 and shell["uniqueLocalLinksChecked"] == 426 and not shell["failedLinks"],
            "shell check/link counts mismatch")
    builders = json.loads((ROOT / BUILDERS_REL).read_text(encoding="utf-8"))
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 15,
            "builders not 15/15")
    weighted_builder = next(row for row in builders["builders"] if row["builder"].endswith(BUILDER_REL.split("/")[-1]))
    require(weighted_builder["ok"] and weighted_builder["afterSha256"] == PAGE_SHA,
            "builders report does not pin current page")

    library = json.loads((ROOT / LIBRARY_REL).read_text(encoding="utf-8"))
    summary = library["summary"]
    require(library["ok"] and library["checkCount"] == 210, "library not 210/210")
    require(summary["curationRecords"] == 44 and summary["curatedHtmlPages"] == 40
            and summary["declarations"] == 6909, "library counts mismatch")
    require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["pagesVisited"] == 70
            and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0,
            "library pagination incomplete")
    baseline = json.loads((ROOT / "data/proof-atlas/qa/proofs-library-local-energy-final/report.json").read_text(encoding="utf-8"))
    require(library["samplePageErrors"] == baseline["samplePageErrors"] and len(library["samplePageErrors"]) == 9,
            "sample errors differ from preserved baseline")
    atlas = json.loads((ROOT / ATLAS_REL).read_text(encoding="utf-8"))
    require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 9, "atlas not 9/9")

    revisions = json.loads((ROOT / REVISIONS_REL).read_text(encoding="utf-8"))
    require(revisions["current"]["page"]["sha256"] == PAGE_SHA, "revisions page pin stale")
    require(revisions["current"]["buildersQa"]["sha256"] == BUILDERS_SHA
            and revisions["current"]["buildersQa"]["pageSha256"] == PAGE_SHA, "revisions builder pin stale")
    require(len(revisions.get("p2ReviewResponses", [])) == 2, "P2 responses missing")

    evidence = json.loads((ROOT / EV_REL / "source-record.json").read_text(encoding="utf-8"))
    require(evidence["unit"] == UNIT and evidence["sourceCommit"] == COMMIT
            and evidence["sourceSha256"] == SOURCE_SHA and evidence["recordsDeepEqual"], "formal evidence identity mismatch")
    require(len(evidence["failedAttempts"]) == 3 and evidence["negativeControls"]["controlRevision"] == 2,
            "failed attempts/control revision missing")
    for run in ("run1", "run2"):
        report = json.loads((ROOT / EV_REL / run / "reproduction.json").read_text(encoding="utf-8"))
        require(report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"{run} not official/green")
        require(sha(ROOT / EV_REL / run / "reproduction.json") == RUN_SHA, f"{run} report hash mismatch")
        control = json.loads((ROOT / EV_REL / "negative-controls" / run / "reproduction.json").read_text(encoding="utf-8"))
        require(control["ok"] and control["contamination"]["whitelistRejected"]
                and control["sorryControl"]["strictCompileRejected"]
                and control["brokenTarget"]["strictCompileRejected"], f"{run} controls failed")
        require(sha(ROOT / EV_REL / "negative-controls" / run / "reproduction.json") == CONTROL_SHA,
                f"{run} control hash mismatch")

    now = datetime.now(timezone.utc).isoformat()
    review_sha = sha(ROOT / REVIEW_REL)
    gold_sha = sha(ROOT / GOLD_REL)
    require(review_sha == "ca2508dd5c49b707e390769e26d32ce060e34eb7634ef23735e04d0ebaed0fd9"
            and gold_sha == "5d3e2e6cfa3b1989233bc315070aec4b1deeed1aed8a1218ce1e4f68173f872c",
            "final mathematical review bytes changed")
    require(review_sha in binding_text and gold_sha in binding_text, "Turn-4 binding does not pin review bytes")

    def qe(result: str, procedure: str, evidence_path: str | None, content_sha: str | None,
           checker: str = "Coordinator-QA", error: str | None = None) -> dict:
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha,
                "error": error, "evidencePath": evidence_path, "procedure": procedure,
                "result": result, "sourceRevision": COMMIT}

    curation = {
        "id": UNIT,
        "fullName": "weighted_split",
        "sourceCommit": COMMIT,
        "sourceHash": "eda102a09c308727",
        "fullSourceSha256": SOURCE_SHA,
        "repoHeadAtLastValidationTime": COMMIT,
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "explanation": (
            "weighted_split beweist für reelle SΦ,w',w aus 0≤SΦ und SΦ(w')²+2w²=0 die Konjunktion "
            "SΦ(w')²=0 ∧ 2w²=0. Die individuelle deutsch/englische Seite erklärt die Nichtnegativität "
            "beider Summanden und die Nullsumme, zeigt den exakten elaborierten Typ und synchronisiert "
            "ein Labor für SΦ,w',w, beide Terme und Residuen mit vier didaktischen Schritten entlang "
            "positivity → positivity → refine → linarith. hS/hcoef bleiben nicht hergeleitete "
            "Voraussetzungen; w=0 ist keine direkte Konklusion; keine Analysis, RH, M1/T09 oder SSZ folgt. "
            "Zwei frische offizielle Coordinator-Läufe und zwei Kontrollläufe sind von Nanoda und "
            "externer Drittprüfung ausdrücklich getrennt."
        ),
        "derivation": [
            "Schritt 1 — h1/positivity: Aus 0≤SΦ und (w')²≥0 folgt A:=SΦ(w')²≥0.",
            "Schritt 2 — h2/positivity: Aus 2>0 und w²≥0 folgt B:=2w²≥0.",
            "Schritt 3 — refine ⟨?_, ?_⟩: Die Konjunktion A=0 ∧ B=0 wird didaktisch in zwei Teilziele gespalten; dies ist kein InfoTree-Export.",
            "Schritt 4 — linarith: Aus A+B=0 folgt A=-B≤0 und B=-A≤0; mit A,B≥0 folgt A=0 und B=0.",
        ],
        "derivationVerified": True,
        "derivationVerifiedScope": (
            "VERIFIED_LOCAL_L0 nur für weighted_split-59b5a4963b: vier unabhängige read-only Review-Turns, "
            "exakter Quellblock und Pin, 25 typeDeps/150 proofDeps, nur Classical.choice/Quot.sound/propext, "
            "zwei frische byte-identische Coordinator-Lean-Läufe, zwei Kontrollläufe, Schema-2-Goldset "
            "sowie Coordinator-QA 230/230, Shell 40/40, Builder 15/15, Bibliothek 210/210 und Atlas 9/9. "
            "Nicht verifiziert oder behauptet: hS/hcoef-Herleitung, w=0 als direkte Konklusion, Analysis, "
            "RH/M1/T09/SSZ-Abschluss, Nanoda, Gesamt-Repository-Build, externe Drittprüfung, InfoTree-Ziele, "
            "öffentliche Erreichbarkeit und andere Kopien-IDs."
        ),
        "kernelEvidence": {
            "path": PIN_REL, "recordName": "weighted_split", "sha256": PIN_SHA,
            "note": "TrustLevel-0-Record aus zwei frischen offiziellen Läufen; 25 typeDeps/150 proofDeps; nur Classical.choice/Quot.sound/propext; kein Nanoda-Replay.",
        },
        "historyEvidence": {
            "path": f"{EV_REL}/history-verification.json",
            "sha256": sha(ROOT / EV_REL / "history-verification.json"),
            "note": "Drei per git show erzeugte byte-identische Snapshots; Coordinator-Evidenz, keine allgemeine Versionsunabhängigkeit.",
        },
        "reproductionEvidence": {
            "fixedInputs": artifact(f"{EV_REL}/reproduction-inputs.json"),
            "run1": artifact(f"{EV_REL}/run1/reproduction.json"),
            "run2": artifact(f"{EV_REL}/run2/reproduction.json"),
            "script": artifact("scripts/reproduce_weighted_split_unit.py"),
            "negativeControls": {
                "run1": artifact(f"{EV_REL}/negative-controls/run1/reproduction.json"),
                "run2": artifact(f"{EV_REL}/negative-controls/run2/reproduction.json"),
                "script": artifact("scripts/reproduce_weighted_split_negative_controls.py"),
                "inputs": artifact(f"{EV_REL}/negative-controls/reproduction-inputs.json"),
                "revision": 2,
            },
            "result": "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS",
            "note": "Beide offiziellen Reports recordEqualsPin=true/noSorryAx=true und Exit 0 für Compile/Export/Axiomprobe; sechs Textartefakte und olean byte-identisch. Preliminary nur Pin-Erstellung. Kein Nanoda und keine externe Drittprüfung.",
        },
        "localQaEvidence": {
            "mode": "local-registered-current-page-bytes",
            "pageSha256": PAGE_SHA, "passed": 230, "total": 230,
            "path": QA_REPORT_REL, "sha256": QA_REPORT_SHA,
            "builder": artifact(BUILDER_REL), "qaScript": artifact(QA_REL),
            "revisionRecord": artifact(REVISIONS_REL),
            "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
            "shell": {"path": SHELL_REL, "sha256": SHELL_SHA, "pages": 40, "checks": 1116, "links": 426, "failedLinks": 0},
            "builders": {"path": BUILDERS_REL, "sha256": BUILDERS_SHA, "count": 15, "byteIdentical": 15},
            "library": {"path": LIBRARY_REL, "sha256": LIBRARY_SHA, "checks": 210, "curationRecords": 44,
                        "curatedHtmlPages": 40, "rowsCollected": 6909, "pagesVisited": 70,
                        "optionalSampleErrorsBaseline": "data/proof-atlas/qa/proofs-library-local-energy-final/report.json",
                        "optionalSampleErrorsCount": 9},
            "atlas": {"path": ATLAS_REL, "sha256": ATLAS_SHA, "passed": 9, "total": 9},
        },
        "publicQaEvidence": {},
        "publicEvidence": None,
        "publicEvidenceHistory": [],
        "qualityEvidence": {
            "indexed": qe("PASS", "Atlas-Inventar", "data/proof-atlas/domains/rh.json", sha(ROOT / "data/proof-atlas/domains/rh.json"), "Coordinator/Ingest"),
            "source_linked": qe("PASS", "GitHub-Quelllink und voller Hash", PAGE_REL, PAGE_SHA),
            "detail_page": qe("PASS", "Individuelle Seite lokal gerendert", PAGE_REL, PAGE_SHA),
            "type_verified": qe("PASS", "TrustLevel-0 elaborierter Typ", PIN_REL, PIN_SHA, "Lean Kernel Export + Coordinator-QA"),
            "explanation_present": qe("PASS", "Individuelle deutsche/englische Erklärung", PAGE_REL, PAGE_SHA, "Read-only Review + Coordinator-QA"),
            "derivation_complete": qe("PASS", "Vier didaktische Schritte vollständig", PAGE_REL, PAGE_SHA, "Read-only Review + Coordinator-QA"),
            "derivation_verified": qe("PASS_LOCAL_L0", "Unabhängige Herleitung und Artefaktprüfung", BINDING_REL, BINDING_SHA, "weighted-split-math-review Turns 1–4"),
            "visualization_implemented": qe("PASS", "Interaktives Summanden-/Residuenlabor", PAGE_REL + "#visualization", PAGE_SHA),
            "visualization_math_verified": qe("PASS", "Exakte Fixtures und unabhängige Neuberechnung", QA_REPORT_REL, QA_REPORT_SHA, "Fraction + Read-only Review + QA"),
            "visualization_browser_tested": qe("PASS", "Presets/Slider/SVG/Desktop/Mobile/Nicht-endlich", QA_REPORT_REL, QA_REPORT_SHA, "Coordinator-QA/Chromium"),
            "proof_player": qe("PASS", "Vier synchronisierte Beweisschritte", PAGE_REL + "#proof-player", PAGE_SHA),
            "proof_player_complete": qe("PASS", "Direktauswahl/Auto/Pause/Timeline/Tastatur/Fullscreen/Mobile", QA_REPORT_REL, QA_REPORT_SHA, "Coordinator-QA/Chromium"),
            "deps_checked": qe("PASS", "Vollständige typeDeps/proofDeps und Negativliste", PIN_REL, PIN_SHA, "Lean Export + Read-only Review + QA"),
            "axioms_checked": qe("PASS", "Target-first Axiomprobe beider Modultheoreme", f"{EV_REL}/run1/axiom-probe.log", sha(ROOT / EV_REL / "run1/axiom-probe.log"), "Lean + Coordinator-QA"),
            "kernel_receipt": qe("PASS", "Zwei frische Compile/Export/Probe-Reports", f"{EV_REL}/run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
            "nanoda_receipt": qe("NOT_RUN", "Nanoda nicht ausgeführt", None, None, "Coordinator", "Kein Nanoda-Nachweis; nicht als erfüllt gezählt."),
            "revision_current": qe("PASS", "Source Commit und voller Hash", f"{EV_REL}/source-record.json", sha(ROOT / EV_REL / "source-record.json"), "Coordinator-QA/Git"),
            "portal_shell_verified": qe("PASS_LOCAL", "Native Shell 40/40 mit 1.116 Checks und 426 Links", SHELL_REL, SHELL_SHA, "Coordinator-QA/Chromium"),
            "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal", SHELL_REL, SHELL_SHA, "Coordinator-QA/Chromium"),
            "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator", "Noch kein Deployment und keine öffentliche HTTP-Prüfung; nicht als erfüllt gezählt."),
            "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None, None, "Coordinator", "Noch keine öffentliche Browser-QA; nicht als erfüllt gezählt."),
            "public_library_verified": qe("PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen", LIBRARY_REL, LIBRARY_SHA, "Coordinator-QA/Chromium"),
            "atlas_deep_link_verified": qe("PASS_LOCAL", "Lokaler Proofs → Atlas → Einzelseiten-Deep-Link", ATLAS_REL, ATLAS_SHA, "Coordinator-QA/Chromium"),
        },
        "review": {
            "schemaVersion": 2, "status": "verified", "evidence": REVIEW_REL,
            "reviewer": "weighted-split-math-review (Explore, strikt read-only, Turns 1–4); finale Metadaten-Hashbindung durch Coordinator-Ingest und Validatoren",
        },
        "reviewArtifacts": {"report": {"path": REVIEW_REL, "sha256": review_sha},
                            "turn4Binding": {"path": BINDING_REL, "sha256": BINDING_SHA},
                            "goldSet": {"path": GOLD_REL, "sha256": gold_sha}},
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified",
            "auditor": "weighted-split-math-review (read-only Mathematik/Artefakte, Turns 1–4) plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung",
            "checkedAt": now, "openFindings": [], "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": REVIEW_REL, "turn4Binding": BINDING_REL, "goldSet": GOLD_REL,
            "reproduction": f"{EV_REL}/run1/reproduction.json",
        },
        "finalization": {
            "status": "VERIFIED_LOCAL_L0_PUBLICATION_PENDING", "finalizedAt": now,
            "independentReviewTurns": 4, "openP0": 0, "openP1": 0, "openP2": 0, "openP3": 0,
            "publicEvidence": None,
            "note": "Vier read-only Review-Turns; lokale und öffentliche Coordinator-Evidenz getrennt. Public Evidence bewusst null. Kein Nanoda, keine externe Drittprüfung und keine Vollabdeckung der 6.909 Deklarationen.",
        },
        "scopeNote": (
            "VERIFIED_LOCAL_L0_PUBLICATION_PENDING nur für weighted_split-59b5a4963b. "
            "Lokale Deklarations-QA 230/230, Shell 40/40, Builder 15/15, Bibliothek 210/210 und Atlas 9/9. "
            "publicEvidence ist bewusst null bis zur tatsächlichen öffentlichen Prüfung. Kein RH-Fortschritt, "
            "keine hS/hcoef-Herleitung, kein Nanoda-Replay, keine externe Drittprüfung und kein Abschluss anderer Kopien-IDs."
        ),
    }
    out = ROOT / f"data/proof-atlas/curation/{UNIT}.json"
    out.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    registration = {
        "schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-finalization",
        "finalizedAt": now, "curation": artifact(out.relative_to(ROOT).as_posix()),
        "review": artifact(REVIEW_REL), "turn4Binding": artifact(BINDING_REL), "goldSet": artifact(GOLD_REL),
        "page": artifact(PAGE_REL), "publicEvidence": None,
        "scope": "LOCAL_L0 only. No public reachability/content verification, Nanoda, external third-party review, RH/M1/T09/SSZ closure or other copy-ID completion is claimed.",
    }
    report_path = ROOT / "data/proof-atlas/qa/rh-weighted-split-local-finalization.json"
    report_path.write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("WEIGHTED_SPLIT_LOCAL_FINALIZATION_OK", UNIT)
    print("CURATION_SHA256", sha(out))
    print("REVIEW_SHA256", review_sha)
    print("GOLDSET_SHA256", gold_sha)
    print("REPORT_SHA256", sha(report_path))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
