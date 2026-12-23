#!/usr/bin/env python3
"""Build pending/verified schema-2 curation for a_derivative-6a41c19cdd.

The normalized integrity reproduction is derived fail-closed from two official
reports. It adapts the legacy exitCodes shape required by proof_queue_evidence
without hiding the actual three-module exit codes or cache boundaries.
"""
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722"
UNIT = "a_derivative-6a41c19cdd"
NAME = "RHPhaseParity.A_derivative"
PAGE = ROOT / "proofs/xi-phase-a-derivative.html"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_a_derivative.jsonl"
OUT = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
REVIEW = ROOT / "data/proof-atlas/review/xi-phase-a-derivative.md"
GOLD = ROOT / "data/proof-atlas/review/xi-phase-a-derivative-principles.csv"
THEME_MANIFEST = ROOT / "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json"
THEME_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-a-derivative-theme-delta.md"
THEME_REPORT = ROOT / "data/proof-atlas/qa/theme-portal-full-03/report.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def artifact(path):
    return {"path": path.relative_to(ROOT).as_posix(), "sha256": sha(path), "bytes": path.stat().st_size}


def records(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verified", action="store_true")
    parser.add_argument("--qa-report", default="data/proof-atlas/qa/xi-phase-a-derivative-local-preliminary/report.json")
    args = parser.parse_args()
    run1_path = EV / "official-run1/reproduction.json"
    run2_path = EV / "official-run2/reproduction.json"
    control1_path = EV / "official-control-run1/reproduction.json"
    control2_path = EV / "official-control-run2/reproduction.json"
    run1 = json.loads(run1_path.read_text(encoding="utf-8"))
    run2 = json.loads(run2_path.read_text(encoding="utf-8"))
    control1 = json.loads(control1_path.read_text(encoding="utf-8"))
    control2 = json.loads(control2_path.read_text(encoding="utf-8"))
    assert run1["ok"] and run2["ok"] and run1["recordEqualsPin"] and run2["recordEqualsPin"]
    assert run1["noSorryAx"] and run2["noSorryAx"] and run1["targetRecord"] == run2["targetRecord"]
    assert run1_path.read_bytes() == run2_path.read_bytes()
    assert control1["ok"] and control2["ok"] and control1_path.read_bytes() == control2_path.read_bytes()
    assert control1["independentChainUsesTarget"] is False
    assert control1["contamination"]["whitelistRejected"]
    assert control1["sorryControl"]["strictCompileRejected"] and control1["brokenTarget"]["strictCompileRejected"]
    pin_records = records(PIN)
    assert len(pin_records) == 1 and pin_records[0] == run1["targetRecord"] and pin_records[0]["name"] == NAME
    fresh_exit = {key: value for key, value in run1["exitCodes"].items() if key.startswith("compile")}
    assert fresh_exit == {"compileXiCenter": 0, "compileXiTransverse": 0, "compileXiPhase": 0}
    assert run1["exitCodes"]["kernelExport"] == run1["exitCodes"]["axiomProbe"] == 0
    normalized = {
        "schemaVersion": 1, "unit": UNIT, "declaration": NAME, "ok": True,
        "recordEqualsPin": True, "noSorryAx": True,
        "exitCodes": {"compile": 0, "kernelExport": 0, "axiomProbe": 0},
        "exitCodeSemantics": "compile=0 means all three fresh module compiles succeeded; exact per-module codes are preserved below.",
        "freshCompileExitCodes": fresh_exit,
        "actualExitCodes": run1["exitCodes"],
        "sourceCommit": run1["sourceCommit"], "sourceSha256": run1["sourceSha256"],
        "recordCount": run1["recordCount"], "axiomProbe": run1["axiomProbe"],
        "replayCache": run1["replayCache"], "freshModules": run1["freshModules"],
        "officialReports": [artifact(run1_path), artifact(run2_path)],
        "controlReports": [artifact(control1_path), artifact(control2_path)],
        "boundaries": run1["boundaries"],
    }
    normalized_path = EV / "integrity-reproduction.json"
    normalized_path.write_text(json.dumps(normalized, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    verified = args.verified
    if verified:
        assert REVIEW.is_file() and GOLD.is_file(), "verified mode requires independent review and P01-P08 goldset"
        review_text = REVIEW.read_text(encoding="utf-8")
        assert "Verdict: VALID" in review_text and "derivationVerified: true" in review_text
        assert sha(PAGE) in review_text and sha(PIN) in review_text and sha(run1_path) in review_text
        theme_review_text = THEME_REVIEW.read_text(encoding="utf-8")
        assert "Verdict: VALID" in theme_review_text and sha(THEME_MANIFEST) in theme_review_text
        theme_report = json.loads(THEME_REPORT.read_text(encoding="utf-8"))
        assert theme_report["ok"] and theme_report["pageCount"] == 72 and theme_report["checkCount"] == 970
        assert not theme_report["failedChecks"] and not theme_report["failedContrasts"] and not theme_report["responseErrors"]
        theme_manifest = json.loads(THEME_MANIFEST.read_text(encoding="utf-8"))
        assert theme_manifest["revision"] == 3 and len(theme_manifest["pages"]) == 11 and len(theme_manifest["beforeCopies"]) == 11
    qa_path = ROOT / args.qa_report
    qa = json.loads(qa_path.read_text(encoding="utf-8"))
    assert qa["ok"] is True and qa.get("localPageSha256") == sha(PAGE) and qa.get("servedPageSha256") == sha(PAGE)
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    derivation = [
        "Definition und Einbettung: A(t)=(X(t·I)).re; mit v(t)=t·I ist A=Re∘X∘v. Die imaginäre z-Achse entspricht nach X(z)=xi(1/2+z) der kritischen Geraden.",
        "hv: hasDerivAt_id' für die komplexe Identität, .mul_const I und .comp_ofReal liefern die Ableitung I der reell-komplexen Einbettung v.",
        "hd: (X_entire (t·I)).hasDerivAt liefert die komplexe Ableitung in it; .comp t hv wendet die Kettenregel auf v an. Der Richtungsfaktor ist w·I mit w=deriv X(it).",
        "Projektion und Vorzeichen: reCLM.hasFDerivAt.comp_hasDerivAt komponiert die stetige lineare Realteilprojektion. simpa mit A, Function.comp_def, one_mul, reCLM_apply und Complex.mul_I_re verwendet Re(w·I)=−Im(w), genau den Zieltyp.",
        "Folgerung und Grenzen: .deriv ergibt deriv A t=−(deriv X(t·I)).im. Frische Kernel-Deps nennen A_second und laguerre_boundary als direkte Konsumenten, laguerre_limit nur indirekt; keiner steht in den Ziel-proofDeps. Kein RH-, Vorzeichen-, M1/T09- oder SSZ-Abschluss.",
    ]
    record = {
        "id": UNIT, "fullName": NAME,
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "sourceHash": "504484e0c0bbc3bd",
        "fullSourceSha256": "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6",
        "detailPage": {"path": "proofs/xi-phase-a-derivative.html", "anchor": "theorem-detail"},
        "proofPlayer": {"path": "proofs/xi-phase-a-derivative.html", "anchor": "proof-player"},
        "visualization": {"path": "proofs/xi-phase-a-derivative.html", "anchor": "visualization"},
        "explanation": "A_derivative beweist für jedes reelle t die Kettenregel A′(t)=−Im X′(it) für A(t)=Re X(it). Die individuelle Seite erklärt die Einbettung t↦it, die komplexe Kettenregel über X_entire, die reelle Projektion reCLM und die Vorzeichenidentität Re(wI)=−Im w. Ein interaktives Labor variiert t und h, zeigt w und iw in der komplexen Ebene und vergleicht zwei numerische Differenzenwege samt Residuum; alle Browserwerte sind Approximationen, keine Beweise.",
        "derivation": derivation,
        "derivationVerified": verified,
        "derivationVerifiedScope": "Nur die fünf autorisierten Schritte zur HasDerivAt-Aussage und ihre tatsächliche Lean-Bindung. Ausdrücklich ausgeschlossen: numerische Browserapproximationen als Beweise, der 20-Modul-Cache als Frisch-Build, ein neuer Nanoda-Replay, externe Drittprüfung sowie RH-, Sign-Gate-, M1/T09-, SSZ-, physikalische oder empirische Abschlüsse.",
        "review": {
            "schemaVersion": 2,
            "status": "verified" if verified else "pending",
            "evidence": "data/proof-atlas/review/xi-phase-a-derivative.md",
            "reviewer": "a-derivative-independent-review (Explore, strikt read-only); finale Hashbindung und QA durch Coordinator" if verified else "pending-independent-read-only-review",
        },
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified" if verified else "pending",
            "auditor": "a-derivative-independent-review plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung" if verified else "pending-independent-integrity-review",
            "checkedAt": now, "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "data/proof-atlas/review/xi-phase-a-derivative.md",
            "reproduction": "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/integrity-reproduction.json",
            "goldSet": "data/proof-atlas/review/xi-phase-a-derivative-principles.csv",
        },
        "kernelEvidence": {
            "path": "data/proof-atlas/kernel-exports/xi_phase_a_derivative.jsonl",
            "recordName": NAME, "sha256": sha(PIN), "trustLevel": 0,
            "fullExportPath": "data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/official-run1/kernel-export.raw.log",
            "fullExportSha256": sha(EV / "official-run1/kernel-export.raw.log"),
            "sourceRecord": artifact(EV / "source-record.json"),
            "evidenceSummary": artifact(EV / "evidence-summary.json"),
        },
        "formalEvidence": {
            "status": "TWO_OFFICIAL_TARGET_RUNS_AND_TWO_CONTROL_RUNS_BYTE_IDENTICAL",
            "targetReports": [artifact(run1_path), artifact(run2_path)],
            "controlReports": [artifact(control1_path), artifact(control2_path)],
            "normalizedIntegrityReproduction": artifact(normalized_path),
            "history": artifact(EV / "history-verification.json"),
            "browserQA": artifact(qa_path),
        },
        "themeEvidence": {
            "status": "VERIFIED_LOCAL_L0_PUBLIC_REBINDING_PENDING" if verified else "pending",
            "manifest": artifact(THEME_MANIFEST),
            "independentTechnicalReview": artifact(THEME_REVIEW),
            "portalReport": artifact(THEME_REPORT),
            "portalPages": 72, "portalChecks": 970,
            "changedLegacyPages": 11, "affectedLegacyCurationRecords": 13,
            "mathematicalPageSha256": sha(PAGE),
            "mathematicalPageUnchanged": True,
            "residualDiagnostics": "90 CSP console diagnostics and two atlas.html page errors remain separate; eight library samplePageErrors remain after the metric title fix.",
        },
        "dependencyCacheEvidence": {
            "role": "HASH_PINNED_DEPENDENCY_CACHE_NOT_FRESHLY_REBUILT_NOT_NEW_NANODA",
            "quittungSha256": "6c34e772cd4261e9196633a200c56e699bbb40d778ddf2a3af7fe33ac0dcc9ca",
            "closureCount": 20, "freshModules": ["XiCenter", "XiTransverse", "XiPhase"],
        },
        "publicEvidence": None,
        "scopeNote": "Nur RHPhaseParity.A_derivative an Commit 0bf3722. Kein RH-Beweis, kein geschlossenes Vorzeichentor, kein M1/T09-/SSZ-Ergebnis. Sister-Evidenz und numerische Engine der A-Seite werden nicht als eigene Review- oder Public-Evidenz übernommen. Generische Quell-Stepper und Visualisierungsvorschläge zählen nicht als Kuration.",
        "recordBuiltAt": now,
    }
    OUT.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CURATION", "VERIFIED_PENDING_PUBLIC" if verified else "PENDING_REVIEW", OUT)
    print("CURATION_SHA256", sha(OUT))
    print("INTEGRITY_REPRODUCTION_SHA256", sha(normalized_path))
    print("PAGE_SHA256", sha(PAGE))


if __name__ == "__main__":
    main()
