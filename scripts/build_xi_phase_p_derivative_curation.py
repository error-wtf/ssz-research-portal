#!/usr/bin/env python3
"""Build pending/verified schema-2 curation for p_derivative-031384e8ce.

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
EV = ROOT / "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722"
UNIT = "p_derivative-031384e8ce"
NAME = "RHPhaseParity.P_derivative"
PAGE = ROOT / "proofs/xi-phase-p-derivative.html"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl"
OUT = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
REVIEW = ROOT / "data/proof-atlas/review/xi-phase-p-derivative.md"
DELTA_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-p-derivative-delta.md"
PENDING_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-p-derivative-pending.md"
GOLD = ROOT / "data/proof-atlas/review/xi-phase-p-derivative-principles.csv"
TURN1_PAGE_SHA = "81c66049d90a04d85caff48a5e20c1dc74011302b0d013e434a325a44bdf2324"
THEME_REPORT = ROOT / "data/proof-atlas/qa/theme-portal-p-derivative-full-01/report.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def artifact(path):
    return {"path": path.relative_to(ROOT).as_posix(), "sha256": sha(path), "bytes": path.stat().st_size}


def records(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verified", action="store_true")
    parser.add_argument("--allow-missing-qa", action="store_true")
    parser.add_argument("--qa-report", default="data/proof-atlas/qa/xi-phase-p-derivative-local-preliminary/report.json")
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

    theme_report = json.loads(THEME_REPORT.read_text(encoding="utf-8")) if THEME_REPORT.is_file() else None
    verified = args.verified
    if verified:
        assert REVIEW.is_file() and DELTA_REVIEW.is_file() and PENDING_REVIEW.is_file() and GOLD.is_file(), \
            "verified mode requires turn-1 review, delta review, preserved pending placeholder and P01-P08 goldset"
        review_text = REVIEW.read_text(encoding="utf-8")
        delta_text = DELTA_REVIEW.read_text(encoding="utf-8")
        pending_text = PENDING_REVIEW.read_text(encoding="utf-8")
        assert "Verdict: PENDING" in pending_text, "honest pending placeholder not preserved"
        assert "Verdict: LOCAL_L0_PASS" in review_text and "derivationVerified: true" in review_text
        assert TURN1_PAGE_SHA in review_text and sha(PIN) in review_text and sha(run1_path) in review_text, \
            "turn-1 review hash binding incomplete"
        assert "derivationVerified: true" in delta_text and sha(PAGE) in delta_text, \
            "delta review does not bind the current page revision"
        import csv
        with GOLD.open(encoding="utf-8", newline="") as handle:
            gold_rows = list(csv.DictReader(handle))
        assert len(gold_rows) == 8 and {row["claim-id"] for row in gold_rows} == {f"P{i:02d}" for i in range(1, 9)}, \
            "goldset P01-P08 invalid"
        assert all(row["status"] in {"PASS", "JUDGMENT"} for row in gold_rows), "negative goldset verdict"
        assert all(row["evidence-level"] in {"L0", "L1"} for row in gold_rows), "goldset evidence below L1"
        assert all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in gold_rows), "open P0/P1"
        p05 = next(row for row in gold_rows if row["claim-id"] == "P05")
        assert p05["status"] == "JUDGMENT" and p05["resolution"] == "not-applicable", "P05 not not-applicable"
        theme_report = json.loads(THEME_REPORT.read_text(encoding="utf-8"))
        assert theme_report["ok"] and theme_report["pageCount"] == 74
        assert theme_report["checkCount"] == sum(len(row["checks"]) for row in theme_report["pages"]) and theme_report["checkCount"] >= 984
        assert not theme_report["failedChecks"] and not theme_report["failedContrasts"] and not theme_report["responseErrors"]
        assert len(theme_report["consoleErrors"]) == 90 and len(theme_report["pageErrors"]) == 2
    qa_path = ROOT / args.qa_report
    qa = None
    if args.allow_missing_qa and not verified:
        assert not qa_path.exists(), "bootstrap requires a genuinely missing QA report"
    else:
        qa = json.loads(qa_path.read_text(encoding="utf-8"))
        assert qa["ok"] is True and qa.get("localPageSha256") == sha(PAGE) and qa.get("servedPageSha256") == sha(PAGE)
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    derivation = [
        "Produktform: P(x,t)=Re(X'(x+it)·conj X(x+it)) wird als Realteil von F(u)·G(u) mit F(u)=X'(u+it) und G(u)=conj X(u+it) geschrieben; keine Division durch X ist nötig.",
        "Einbettung hl: hasDerivAt_id', .add_const (t*I) und .comp_ofReal liefern für u↦u+it die Tangente 1.",
        "Erster Faktor hd: X_entire.deriv liefert die Differenzierbarkeit von deriv X; Komposition mit hl und rw [mul_one] ergeben F'=X''(x+it).",
        "Zweiter Faktor und Produktregel: X_horizontal liefert die Ableitung von X(u+it), .star überträgt sie auf den Konjugierten; hd.mul erzeugt X''·conj X + X'·conj X'.",
        "Realprojektion: reCLM.hasFDerivAt.comp_hasDerivAt nimmt den Realteil; Complex.mul_conj und Complex.normSq_eq_norm_sq identifizieren Re(X'·conj X') mit ‖X'‖² und erzeugen genau die Zielsumme.",
        "Folgerung und Grenzen: .deriv liefert die Gleichheit für deriv (fun u => P u t) x. laguerre_boundary ist direkter Konsument, laguerre_limit nur indirekt; beide sowie A_derivative/A_second und RH-Zielaussagen fehlen in den Ziel-proofDeps. Kein RH-, Vorzeichen-, M1/T09- oder SSZ-Abschluss.",
    ]
    record = {
        "id": UNIT, "fullName": NAME,
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "sourceHash": "504484e0c0bbc3bd",
        "fullSourceSha256": "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6",
        "detailPage": {"path": "proofs/xi-phase-p-derivative.html", "anchor": "theorem-detail"},
        "proofPlayer": {"path": "proofs/xi-phase-p-derivative.html", "anchor": "proof-player"},
        "visualization": {"path": "proofs/xi-phase-p-derivative.html", "anchor": "visualization"},
        "explanation": "P_derivative beweist für alle reellen x,t die Produktregel für P(x,t)=Re(X'(x+it)·conj X(x+it)): die Ableitung nach x ist Re(X''(z)·conj X(z))+‖X'(z)‖². Die individuelle Seite erklärt Einbettung, Kettenregel für deriv X, X_horizontal/star, die Produktregel und die Identifikation des zweiten Terms als Normquadrat. Ein interaktives Labor variiert x,t,h und vergleicht den ersten zentralen Quotienten mit beiden Produktregeltermen samt Residuum; alle Browserwerte sind Approximationen, keine Beweise.",
        "derivation": derivation,
        "derivationVerified": verified,
        "derivationVerifiedScope": "Nur die sechs autorisierten Schritte zur HasDerivAt-Produktregel und ihre tatsächliche Lean-Bindung. Ausdrücklich ausgeschlossen: numerische Browserapproximationen als Beweise, der 20-Modul-Cache als Frisch-Build, ein neuer Nanoda-Replay, externe Drittprüfung sowie RH-, Sign-Gate-, M1/T09-, SSZ-, physikalische oder empirische Abschlüsse.",
        "review": {
            "schemaVersion": 2,
            "status": "verified" if verified else "pending",
            "evidence": "data/proof-atlas/review/xi-phase-p-derivative.md",
            "deltaEvidence": "data/proof-atlas/review/xi-phase-p-derivative-delta.md" if verified else None,
            "pendingPlaceholder": "data/proof-atlas/review/xi-phase-p-derivative-pending.md",
            "reviewer": "p-derivative-independent-review (Explore, strikt read-only), Turn 1 LOCAL_L0_PASS und Turn 2 Delta mit bestaftigtem Fortbestand fuer die aktuelle Seitenrevision; finale Hashbindung und QA durch Coordinator" if verified else "pending-independent-read-only-review",
        },
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified" if verified else "pending",
            "auditor": "p-derivative-independent-review (Turn 1 + Turn 2 Delta) plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung" if verified else "pending-independent-integrity-review",
            "checkedAt": now, "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "data/proof-atlas/review/xi-phase-p-derivative.md",
            "reproduction": "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/integrity-reproduction.json",
            "goldSet": "data/proof-atlas/review/xi-phase-p-derivative-principles.csv",
        },
        "kernelEvidence": {
            "path": "data/proof-atlas/kernel-exports/xi_phase_p_derivative.jsonl",
            "recordName": NAME, "sha256": sha(PIN), "trustLevel": 0,
            "fullExportPath": "data/proof-atlas/evidence/p_derivative-031384e8ce_0bf3722/official-run1/kernel-export.raw.log",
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
            "browserQA": artifact(qa_path) if qa is not None else None,
        },
        "themeEvidence": {
            "status": "VERIFIED_LOCAL_L0_PUBLIC_REBINDING_PENDING" if verified else "pending",
            "portalReport": artifact(THEME_REPORT) if THEME_REPORT.is_file() else None,
            "portalPages": theme_report["pageCount"] if THEME_REPORT.is_file() else 74, "portalChecks": theme_report["checkCount"] if THEME_REPORT.is_file() else 0,
            "sharedCssChanged": False, "changedLegacyPages": 0, "affectedLegacyCurationRecords": 0,
            "mathematicalPageSha256": sha(PAGE),
            "residualDiagnostics": "90 CSP console diagnostics and two atlas.html page errors remain separate; eight library samplePageErrors remain after the earlier metric title fix.",
        },
        "dependencyCacheEvidence": {
            "role": "HASH_PINNED_DEPENDENCY_CACHE_NOT_FRESHLY_REBUILT_NOT_NEW_NANODA",
            "quittungSha256": "6c34e772cd4261e9196633a200c56e699bbb40d778ddf2a3af7fe33ac0dcc9ca",
            "closureCount": 20, "freshModules": ["XiCenter", "XiTransverse", "XiPhase"],
        },
        "publicEvidence": None,
        "scopeNote": "Nur RHPhaseParity.P_derivative an Commit 0bf3722. Kein RH-Beweis, kein geschlossenes Vorzeichentor, kein M1/T09-/SSZ-Ergebnis. X_horizontal und X_entire.deriv sind tatsächliche Vorgängerdependenzen; A_derivative/A_second und die Konsumenten laguerre_boundary/laguerre_limit werden nicht als Dependenzen oder eigene Kuration übertragen. Sister-Evidenz und die numerische Engine der XiPhase-Seiten werden nicht als eigene Review- oder Public-Evidenz übernommen. Generische Quell-Stepper und Visualisierungsvorschläge zählen nicht als Kuration.",
        "recordBuiltAt": now,
    }
    OUT.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CURATION", "VERIFIED_PENDING_PUBLIC" if verified else "PENDING_REVIEW", OUT)
    print("CURATION_SHA256", sha(OUT))
    print("INTEGRITY_REPRODUCTION_SHA256", sha(normalized_path))
    print("PAGE_SHA256", sha(PAGE))


if __name__ == "__main__":
    main()
