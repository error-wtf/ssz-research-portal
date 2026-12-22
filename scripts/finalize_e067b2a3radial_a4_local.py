#!/usr/bin/env python3
"""Fail-closed local schema-2 finalization for a4-d8afd8733f.

Initial mode --allow-integration-pending writes publicEvidence=null and marks
library/atlas NOT_RUN. Default mode requires the real local integration
reports. No Nanoda, external review, public reachability, RH/M1/T09/SSZ closure,
or other copy-ID completion is claimed.
"""
from __future__ import annotations

import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UNIT = "a4-d8afd8733f"
NAME = "E067B2A3Radial.a4"
COMMIT = "0bf3722a4e9bb07344f3b615fa00cf148182b36c"
SOURCE_SHA = "5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7"
PAGE_REL = "proofs/e067b2a3radial-a4.html"
PAGE_SHA = "0ac9d53642526ad82d0f55346aae26c967e5b13160a43dae9fe98b3b924024be"
BUILDER_REL = "scripts/build_e067b2a3radial_a4_page.py"
BUILDER_SHA = "dbf665f27a532bae0fc2c7b46ef0034eeaa3b3b715558fafa60f56828d4d825b"
QA_REL = "scripts/qa_e067b2a3radial_a4_page.py"
QA_SHA = "c6c9035d8cc912083030929a5d9727f3995335764926cbaa428ed5c5ba998e10"
EV_REL = "data/proof-atlas/evidence/a4_radial_d8afd8733f_0bf3722"
PIN_REL = "data/proof-atlas/kernel-exports/e067b2a3radial_a4.jsonl"
PIN_SHA = "c0dc3feaff9615a0892c2c41d0dd50c2b5a4574143061a84ba3d21c48d9fdb8c"
REVIEW_REL = "data/proof-atlas/review/e067b2a3radial-a4.md"
BINDING_REL = "data/proof-atlas/review/e067b2a3radial-a4-binding.md"
GOLD_REL = "data/proof-atlas/review/e067b2a3radial-a4-principles.csv"
QA_REPORT_REL = "data/proof-atlas/qa/e067b2a3radial-a4-local/report.json"
QA_REPORT_SHA = "213f9a1f95127448922fc2396438756e34fd95409fc7c5f66d7c9acfd3598d99"
SHELL_REL = "data/proof-atlas/qa/portal-shell-local-a4/report.json"
SHELL_SHA = "95a47603959bdf37ab6ae393d3e0bcb01668b6045b7d283446ff76373685f3a8"
BUILDERS_REL = "data/proof-atlas/qa/portal-shell-builders/report.json"
BUILDERS_SHA = "17268059844c2abef3f74848e379a030704b8e659b11fa514bbb828b4100d639"
LIBRARY_REL = "data/proof-atlas/qa/proofs-library-local-a4/report.json"
ATLAS_REL = "data/proof-atlas/qa/e067b2a3radial-a4-local-atlas-final/report.json"
RUN_SHA = "bd10c01ddaec1d6092a9111543e29d2d7ad3c7554fea30c09c8134718cb80f4c"
CONTROL_SHA = "b7c95cceca6a1f51c48aead04a06cfa442c10e9611de4954488470e22f923704"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def artifact(rel: str) -> dict[str, str]:
    path = ROOT / rel
    return {"path": rel, "sha256": sha(path)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-integration-pending", action="store_true")
    args = parser.parse_args()
    integration_pending = args.allow_integration_pending
    require(sha(ROOT / PAGE_REL) == PAGE_SHA, "page hash is not the reviewed final candidate")
    require(sha(ROOT / BUILDER_REL) == BUILDER_SHA, "builder hash changed")
    require(sha(ROOT / QA_REL) == QA_SHA, "QA script hash changed")
    require(sha(ROOT / PIN_REL) == PIN_SHA, "kernel pin changed")
    require(sha(ROOT / QA_REPORT_REL) == QA_REPORT_SHA, "registered local QA report changed")
    require(sha(ROOT / SHELL_REL) == SHELL_SHA, "shell report changed")
    require(sha(ROOT / BUILDERS_REL) == BUILDERS_SHA, "builders report is stale")
    require((ROOT / QA_REPORT_REL).read_bytes() == (ROOT / "data/proof-atlas/qa/e067b2a3radial-a4-local-draft5/report.json").read_bytes(), "registered QA is not byte-identical to reviewed draft5")

    review_text = (ROOT / REVIEW_REL).read_text(encoding="utf-8")
    binding_text = (ROOT / BINDING_REL).read_text(encoding="utf-8")
    require("VALID" in review_text and "LOCAL_L0" in review_text, "local L0 VALID review marker missing")
    require("kein Lean, Chromium" in review_text and "Coordinator-Evidenz" in review_text, "review execution boundary missing")
    require("publicEvidence" in binding_text and "null" in binding_text, "public-pending boundary missing")
    review_sha = sha(ROOT / REVIEW_REL)
    gold_sha = sha(ROOT / GOLD_REL)
    binding_sha = sha(ROOT / BINDING_REL)
    require(review_sha in binding_text and gold_sha in binding_text and PAGE_SHA in binding_text and QA_REPORT_SHA in binding_text, "binding does not pin final bytes")
    with (ROOT / GOLD_REL).open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    require(len(rows) == 8 and {row["claim-id"] for row in rows} == {f"P{i:02d}" for i in range(1, 9)}, "goldset must contain P01-P08 exactly once")
    require(all(row["status"] in {"PASS", "JUDGMENT"} for row in rows), "negative final goldset verdict")
    require(all(row["evidence-level"] == "L0" for row in rows), "PASS requires L0")
    p05 = next(row for row in rows if row["claim-id"] == "P05")
    require(p05["status"] == "JUDGMENT" and p05["resolution"] == "not-applicable", "P05 not explicitly not-applicable")
    p07 = next(row for row in rows if row["claim-id"] == "P07")
    require(p07["status"] == "PASS" and "NUR LOCAL_L0" in p07["evidence-summary"] and "NOT_RUN" in p07["evidence-summary"], "P07 local scope/NOT_RUN missing")
    require(all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in rows), "open P0/P1 finding")

    qa = json.loads((ROOT / QA_REPORT_REL).read_text(encoding="utf-8"))
    require(qa["ok"] and qa["unit"] == UNIT and qa["passed"] == qa["total"] == 323, "declaration QA not 323/323")
    require(qa["pageSha256"] == PAGE_SHA and qa["builderSha256"] == BUILDER_SHA and qa["qaScriptSha256"] == QA_SHA, "QA revision pins are stale")
    require(not qa["consoleErrors"] and not qa["pageErrors"] and not qa["responseErrors"], "QA browser errors")
    shell = json.loads((ROOT / SHELL_REL).read_text(encoding="utf-8"))
    require(shell["ok"] and shell["pageCount"] == shell["passedPageCount"] == 41, "shell not 41/41")
    require(shell["checkCount"] == 1144 and shell["uniqueLocalLinksChecked"] == 435 and not shell["failedLinks"], "shell check/link counts mismatch")
    builders = json.loads((ROOT / BUILDERS_REL).read_text(encoding="utf-8"))
    require(builders["ok"] and builders["builderCount"] == builders["expectedBuilderCount"] == 16, "builders not 16/16")
    own_builder = next(row for row in builders["builders"] if row["builder"].endswith(BUILDER_REL.split("/")[-1]))
    require(own_builder["ok"] and own_builder["afterSha256"] == PAGE_SHA, "builders report does not pin current page")

    library = None
    atlas = None
    if integration_pending:
        require(not (ROOT / LIBRARY_REL).exists() and not (ROOT / ATLAS_REL).exists(), "pending mode but integration report already exists")
    else:
        library = json.loads((ROOT / LIBRARY_REL).read_text(encoding="utf-8"))
        atlas = json.loads((ROOT / ATLAS_REL).read_text(encoding="utf-8"))
        summary = library["summary"]
        require(library["ok"] and summary["curationRecords"] == 45 and summary["curatedHtmlPages"] == 41 and summary["declarations"] == 6909, "library counts mismatch")
        require(summary["pagination"]["rowsCollected"] == 6909 and summary["pagination"]["missing"] == summary["pagination"]["extra"] == 0, "library pagination incomplete")
        require(atlas["ok"] and atlas["unit"] == UNIT and atlas["passed"] == atlas["total"] == 10, "atlas not 10/10")

    evidence = json.loads((ROOT / EV_REL / "source-record.json").read_text(encoding="utf-8"))
    require(evidence["unit"] == UNIT and evidence["declaration"] == NAME and evidence["sourceCommit"] == COMMIT, "formal evidence identity mismatch")
    require(evidence["sourceSha256"] == SOURCE_SHA and evidence["recordsDeepEqual"], "formal evidence source mismatch")
    require(evidence["record"]["kind"] == "def" and evidence["record"]["typeDepCount"] == 1 and evidence["record"]["proofDepCount"] == 14, "definition/dependency counts mismatch")
    require(len(evidence["failedAttempts"]) == 2 and evidence["negativeControls"]["counterexamplesToDefinitionClaimed"] is False, "failed attempts/control scope missing")
    require(evidence["warningScope"]["expectedAuxiliaryDeclarationWarning"] is True, "warning scope missing")
    require(len(evidence["preexistingEvidence"]) == 3 and evidence["consumerScan"]["moduleImportOrOpenFound"] is True, "sister/consumer scope missing")
    for suffix in ("run1", "run2"):
        report = json.loads((ROOT / EV_REL / f"official-{suffix}/reproduction.json").read_text(encoding="utf-8"))
        require(report["ok"] and report["recordEqualsPin"] and report["noSorryAx"], f"{suffix} not official/green")
        require(sha(ROOT / EV_REL / f"official-{suffix}/reproduction.json") == RUN_SHA, f"{suffix} report hash mismatch")
        control = json.loads((ROOT / EV_REL / f"official-control-{suffix}/reproduction.json").read_text(encoding="utf-8"))
        require(control["ok"] and control["contamination"]["whitelistRejected"] and control["sorryControl"]["strictCompileRejected"] and control["brokenTarget"]["strictCompileRejected"], f"{suffix} controls failed")
        require(sha(ROOT / EV_REL / f"official-control-{suffix}/reproduction.json") == CONTROL_SHA, f"{suffix} control hash mismatch")

    now = datetime.now(timezone.utc).isoformat()

    def qe(result: str, procedure: str, evidence_path: str | None, content_sha: str | None,
           checker: str = "Coordinator-QA", error: str | None = None) -> dict:
        return {"checkedAt": now, "checker": checker, "contentSha256": content_sha,
                "error": error, "evidencePath": evidence_path, "procedure": procedure,
                "result": result, "sourceRevision": COMMIT}

    integration_status = "VERIFIED_LOCAL_L0_PUBLICATION_PENDING" if not integration_pending else "VERIFIED_LOCAL_L0_INTEGRATION_PENDING"
    curation = {
        "id": UNIT, "fullName": NAME, "sourceCommit": COMMIT,
        "sourceHash": "5be7d44901c9600f", "fullSourceSha256": SOURCE_SHA,
        "repoHeadAtLastValidationTime": COMMIT,
        "detailPage": {"path": PAGE_REL, "anchor": "theorem-detail"},
        "proofPlayer": {"path": PAGE_REL, "anchor": "proof-player"},
        "visualization": {"path": PAGE_REL, "anchor": "visualization"},
        "constructionExplorer": {"path": PAGE_REL, "anchor": "visualization", "mode": "individual-definition-construction-explorer",
                                 "queueFieldScope": "proofPlayer und derivation sind historische Queue-Feldnamen; inhaltlich nur Konstruktion, kein Theorem-Beweis."},
        "explanation": (
            "E067B2A3Radial.a4 ist eine noncomputable def, kein Theorem: a4(f,h,φ)(r)=F(φ)(r)·q(f,h)(r)/2 mit "
            "F=2−φ(r) und q=Real.sqrt(f(r)·h(r)). Die individuelle deutsch/englische Seite erklärt die fünf "
            "Konstruktionsschritte, den exakten elaborierten Typ, 1 typeDep/14 proofDeps, die internen Consumer "
            "a3/a3_eq_closed und Leans Totalisierung Real.sqrt(x)=0 für x≤0. Ein individueller Explorer variiert "
            "lineare Profile f=ar+b,h=cr+d,φ=er+g und r, berechnet F,q,a4 sowie die veränderte Formel Fq ohne /2 "
            "und zeichnet q/a4 an 81 Radialpunkten. Fünf synchronisierte Schritte sind ein Konstruktionsexplorer, "
            "keine erfundenen InfoTree-Ziele. Keine Ableitung, Clock-Auswahl, P5-Numerik, RH/M1/T09/SSZ-Aussage, "
            "Nanoda oder externe Drittprüfung wird behauptet. Zwei frische offizielle Coordinator-Läufe und zwei "
            "Kontrollläufe sind von Sister-Evidenz und öffentlichem Nachweis getrennt."
        ),
        "derivation": [
            "Konstruktion 1 — Profile und Punkt: Für f,h,φ:ℝ→ℝ und r:ℝ werden f(r),h(r),φ(r) ausgewertet; es gibt keine Theorem-Voraussetzungen.",
            "Konstruktion 2 — F: gemäß Zeile 11 wird F=2−φ(r) gebildet; sein Vorzeichen ist frei.",
            "Konstruktion 3 — q: gemäß Zeile 12 wird q=Real.sqrt(f(r)·h(r)) gebildet; für x≤0 liefert Lean totalisiert 0, was keine physikalische Domain-Aussage ist.",
            "Konstruktion 4 — a4: gemäß Zeile 14 wird a4=F·q/2 gebildet; der alteredStatementCheck unterscheidet dies von F·q ohne /2.",
            "Konstruktion 5 — Scope: a3 in Zeile 16 und a3_eq_closed in Zeile 21 sind interne Consumer; keine Ableitung, Clock-Auswahl oder Physik folgt aus der Definition.",
        ],
        "derivationVerified": True,
        "derivationVerifiedScope": (
            "VERIFIED_LOCAL_L0 nur für a4-d8afd8733f als CONSTRUCTION, nicht als Theorem-Derivation: unabhängiger "
            "read-only Explore-Review VALID, exakte Quelle/Zielzeile und Pin, 1 typeDep/14 proofDeps, nur "
            "Classical.choice/Quot.sound/propext, zwei frische byte-identische Coordinator-Lean-Läufe mit 11/11-"
            "Probe, zwei Kontrollläufe, Schema-2-Goldset sowie Coordinator-QA 323/323, Shell 41/41 und Builder 16/16. "
            "Nicht verifiziert oder behauptet: Theorem-Herleitung, Ableitung/Regularität, Profilherleitung aus einer "
            "Wirkung, Clock-Auswahl, RH/M1/T09/SSZ-Abschluss, Nanoda, Gesamt-Repository-Build, externe Drittprüfung, "
            "InfoTree-Ziele, öffentliche Erreichbarkeit und andere Kopien-IDs. Reviewer-Grenzen: kein eigener Lean-/"
            "Git-/Chromium-Lauf; vollständige Git-Inventur und olean-Bytes bleiben Coordinator-Evidenz."
        ),
        "kernelEvidence": {"path": PIN_REL, "recordName": NAME, "sha256": PIN_SHA,
                           "note": "TrustLevel-0-Record aus zwei frischen offiziellen Läufen; def, 1 typeDep/14 proofDeps; nur Standardaxiome; kein Nanoda-Replay."},
        "historyEvidence": {"path": f"{EV_REL}/history-verification.json", "sha256": sha(ROOT / EV_REL / "history-verification.json"),
                            "note": "Zwei per git show erzeugte byte-identische Snapshots (16568c2 und HEAD), genau eine getrackte Zieldatei; Coordinator-Evidenz."},
        "reproductionEvidence": {
            "fixedInputs": artifact(f"{EV_REL}/reproduction-inputs.json"),
            "run1": artifact(f"{EV_REL}/official-run1/reproduction.json"),
            "run2": artifact(f"{EV_REL}/official-run2/reproduction.json"),
            "script": artifact("scripts/reproduce_e067b2a3radial_a4_unit.py"),
            "negativeControls": {"run1": artifact(f"{EV_REL}/official-control-run1/reproduction.json"),
                                 "run2": artifact(f"{EV_REL}/official-control-run2/reproduction.json"),
                                 "script": artifact("scripts/reproduce_e067b2a3radial_a4_negative_controls.py"),
                                 "inputs": artifact(f"{EV_REL}/negative-controls/reproduction-inputs.json"), "revision": 2},
            "result": "FRESH_TWO_OFFICIAL_LEAN_COMPILES_KERNEL_EXPORT_AND_AXIOM_PROBES_PLUS_TWO_CONTROL_RUNS",
            "note": "Beide offiziellen Reports recordEqualsPin=true/noSorryAx=true und Exit 0 für Compile/Export/Axiomprobe; 11/11 Konstanten target-first, sechs Textartefakte und olean byte-identisch. Strikter Compile warnungsfrei; Probe bewusst ohne warningAsError mit erhaltener auxLemma-Warnung für F._proof_1. Fünf constructionChecks, kein Gegenbeispiel zur Definition. Kein Nanoda und keine externe Drittprüfung.",
        },
        "localQaEvidence": {
            "mode": "local-registered-current-page-bytes", "pageSha256": PAGE_SHA, "passed": 323, "total": 323,
            "path": QA_REPORT_REL, "sha256": QA_REPORT_SHA,
            "builder": artifact(BUILDER_REL), "qaScript": artifact(QA_REL),
            "revisionRecord": artifact(BINDING_REL), "finalizationScript": artifact(Path(__file__).resolve().relative_to(ROOT).as_posix()),
            "shell": {"path": SHELL_REL, "sha256": SHELL_SHA, "pages": 41, "checks": 1144, "links": 435, "failedLinks": 0},
            "builders": {"path": BUILDERS_REL, "sha256": BUILDERS_SHA, "count": 16, "byteIdentical": 16},
            "library": None if integration_pending else artifact(LIBRARY_REL),
            "atlas": None if integration_pending else artifact(ATLAS_REL),
        },
        "publicQaEvidence": {}, "publicEvidence": None, "publicEvidenceHistory": [],
        "qualityEvidence": {
            "indexed": qe("PASS", "Atlas-Inventar", "data/proof-atlas/domains/ssz-versions.json", sha(ROOT / "data/proof-atlas/domains/ssz-versions.json"), "Coordinator/Ingest"),
            "source_linked": qe("PASS", "GitHub-Quelllink und voller Hash", PAGE_REL, PAGE_SHA),
            "detail_page": qe("PASS", "Individuelle Definitionsseite lokal gerendert", PAGE_REL, PAGE_SHA),
            "type_verified": qe("PASS", "TrustLevel-0 elaborierter Typ", PIN_REL, PIN_SHA, "Lean Kernel Export + Coordinator-QA"),
            "explanation_present": qe("PASS", "Individuelle deutsche/englische Konstruktionserklärung", PAGE_REL, PAGE_SHA, "Read-only Review + Coordinator-QA"),
            "derivation_complete": qe("PASS_CONSTRUCTION_NOT_THEOREM", "Fünf typgerechte Konstruktionsschritte vollständig", PAGE_REL, PAGE_SHA, "Read-only Review + Coordinator-QA"),
            "derivation_verified": qe("PASS_LOCAL_L0_CONSTRUCTION", "Unabhängige Konstruktions- und Artefaktprüfung", BINDING_REL, binding_sha, "radial-a4-independent-review + Coordinator-Bindung"),
            "visualization_implemented": qe("PASS", "Individueller Profil-/Funktionsgraph-Explorer", PAGE_REL + "#visualization", PAGE_SHA),
            "visualization_math_verified": qe("PASS", "Exakte Fixtures, √21 und unabhängige Neuberechnung", QA_REPORT_REL, QA_REPORT_SHA, "Fraction/math.sqrt + Read-only Review + QA"),
            "visualization_browser_tested": qe("PASS", "Presets/Eingaben/SVG/Desktop/Mobile/Ungültig/Overflow", QA_REPORT_REL, QA_REPORT_SHA, "Coordinator-QA/Chromium"),
            "proof_player": qe("PASS_CONSTRUCTION_EXPLORER", "Fünf individuelle Konstruktionsschritte, kein generischer Player", PAGE_REL + "#proof-player", PAGE_SHA),
            "proof_player_complete": qe("PASS_CONSTRUCTION_EXPLORER", "Direktauswahl/Auto/Pause/Timeline/Tastatur/Fullscreen/Mobile", QA_REPORT_REL, QA_REPORT_SHA, "Coordinator-QA/Chromium"),
            "deps_checked": qe("PASS", "Vollständige 1 typeDep/14 proofDeps und Negativliste", PIN_REL, PIN_SHA, "Lean Export + Read-only Review + QA"),
            "axioms_checked": qe("PASS", "Target-first Axiomprobe aller 11 Modulkonstanten", f"{EV_REL}/official-run1/axiom-probe.log", sha(ROOT / EV_REL / "official-run1/axiom-probe.log"), "Lean + Coordinator-QA"),
            "kernel_receipt": qe("PASS_COORDINATOR", "Zwei frische Compile/Export/Probe-Reports", f"{EV_REL}/official-run1/reproduction.json", RUN_SHA, "Coordinator-Lean"),
            "nanoda_receipt": qe("NOT_RUN", "Nanoda nicht ausgeführt", None, None, "Coordinator", "Kein neuer deklarationsspezifischer Nanoda-Nachweis; nicht als erfüllt gezählt."),
            "revision_current": qe("PASS", "Source Commit, voller Hash und Zielzeile", f"{EV_REL}/source-record.json", sha(ROOT / EV_REL / "source-record.json"), "Coordinator-QA/Git"),
            "portal_shell_verified": qe("PASS_LOCAL", "Native Shell 41/41 mit 1.144 Checks und 435 Links", SHELL_REL, SHELL_SHA, "Coordinator-QA/Chromium"),
            "navigation_verified": qe("PASS_LOCAL", "Hauptnavigation/Breadcrumb/Theme/Mobile lokal", SHELL_REL, SHELL_SHA, "Coordinator-QA/Chromium"),
            "publicly_reachable": qe("NOT_RUN", "Öffentlicher Nachweis ausstehend", None, None, "Coordinator", "Noch kein Deployment und keine öffentliche HTTP-Prüfung; nicht als erfüllt gezählt."),
            "public_content_verified": qe("NOT_RUN", "Öffentliche Inhalts- und Interaktionsprüfung ausstehend", None, None, "Coordinator", "Noch keine öffentliche Browser-QA; nicht als erfüllt gezählt."),
            "public_library_verified": qe("NOT_RUN" if integration_pending else "PASS_LOCAL", "Lokale Pagination und alle 6.909 Zeilen" if not integration_pending else "Bibliotheks-QA ausstehend", None if integration_pending else LIBRARY_REL, None if integration_pending else sha(ROOT / LIBRARY_REL), "Coordinator-QA/Chromium", "Integrationsreport fehlt im Pending-Stand." if integration_pending else None),
            "atlas_deep_link_verified": qe("NOT_RUN" if integration_pending else "PASS_LOCAL", "Lokaler Proofs → Atlas → Einzelseiten-Deep-Link" if not integration_pending else "Atlas-QA ausstehend", None if integration_pending else ATLAS_REL, None if integration_pending else sha(ROOT / ATLAS_REL), "Coordinator-QA/Chromium", "Integrationsreport fehlt im Pending-Stand." if integration_pending else None),
        },
        "review": {"schemaVersion": 2, "status": "verified", "evidence": REVIEW_REL,
                   "reviewer": "radial-a4-independent-review (Explore, strikt read-only, Turn 1, VALID LOCAL_L0); finale Metadaten-Hashbindung durch Coordinator-Ingest und Validatoren"},
        "reviewArtifacts": {"report": {"path": REVIEW_REL, "sha256": review_sha},
                            "turn1Binding": {"path": BINDING_REL, "sha256": binding_sha},
                            "goldSet": {"path": GOLD_REL, "sha256": gold_sha}},
        "integrityAudit": {"schemaVersion": 1, "status": "verified",
                           "auditor": "radial-a4-independent-review (read-only Mathematik/Artefakte, Turn 1) plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung",
                           "checkedAt": now, "openFindings": [], "policy": "docs/SCIENTIFIC_INTEGRITY.md",
                           "report": REVIEW_REL, "turn1Binding": BINDING_REL, "goldSet": GOLD_REL,
                           "reproduction": f"{EV_REL}/official-run1/reproduction.json"},
        "finalization": {"status": integration_status, "finalizedAt": now, "independentReviewTurns": 1,
                         "openP0": 0, "openP1": 0, "openP2": 0, "openP3": 0, "publicEvidence": None,
                         "note": "Ein read-only Review-Turn VALID; zwei nicht blockierende kosmetische Beobachtungen dokumentiert. Lokale und öffentliche Coordinator-Evidenz getrennt. Public Evidence bewusst null. Kein Nanoda, keine externe Drittprüfung und keine Vollabdeckung der 6.909 Deklarationen."},
        "scopeNote": (
            integration_status + " nur für a4-d8afd8733f/E067B2A3Radial.a4 als noncomputable def und CONSTRUCTION. "
            "Lokale Deklarations-QA 323/323, Shell 41/41, Builder 16/16" +
            (", Bibliothek/Atlas noch NOT_RUN" if integration_pending else ", Bibliothek und Atlas 10/10") +
            ". publicEvidence ist bewusst null bis zur tatsächlichen öffentlichen Prüfung. Kein RH-Fortschritt, "
            "keine Ableitung/Clock-Auswahl/Physik, kein Nanoda-Replay, keine externe Drittprüfung und kein Abschluss anderer Kopien-IDs."
        ),
    }
    out = ROOT / f"data/proof-atlas/curation/{UNIT}.json"
    out.write_text(json.dumps(curation, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    registration = {"schemaVersion": 1, "ok": True, "unit": UNIT, "mode": "local-schema2-finalization",
                    "finalizedAt": now, "curation": artifact(out.relative_to(ROOT).as_posix()),
                    "review": artifact(REVIEW_REL), "turn1Binding": artifact(BINDING_REL), "goldSet": artifact(GOLD_REL),
                    "page": artifact(PAGE_REL), "publicEvidence": None,
                    "scope": "LOCAL_L0 only. No public reachability/content verification, Nanoda, external third-party review, RH/M1/T09/SSZ closure or other copy-ID completion is claimed."}
    report_path = ROOT / "data/proof-atlas/qa/e067b2a3radial-a4-local-finalization.json"
    report_path.write_text(json.dumps(registration, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("RADIAL_A4_LOCAL_FINALIZATION_OK", UNIT, integration_status)
    print("CURATION_SHA256", sha(out))
    print("REVIEW_SHA256", review_sha)
    print("GOLDSET_SHA256", gold_sha)
    print("REPORT_SHA256", sha(report_path))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
