#!/usr/bin/env python3
"""Build pending/verified schema-2 curation for laguerre_boundary-476ac6558f.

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
EV = ROOT / "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722"
UNIT = "laguerre_boundary-476ac6558f"
NAME = "RHPhaseParity.laguerre_boundary"
PAGE = ROOT / "proofs/xi-phase-laguerre-boundary.html"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl"
OUT = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-boundary.md"
DELTA_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-boundary-delta.md"
PENDING_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-boundary-pending.md"
GOLD = ROOT / "data/proof-atlas/review/xi-phase-laguerre-boundary-principles.csv"
TURN1_PAGE_SHA = "be9f4bd138aad607a6d35c718806a5a17de1cec922399c9a7522f9a13e4a47fe"
THEME_REPORT = ROOT / "data/proof-atlas/qa/theme-portal-laguerre-boundary-full-01/report.json"
THEME_PAGE_COUNT = "__FILL_AFTER_THEME_QA__"
THEME_MIN_CHECKS = "__FILL_AFTER_THEME_QA__"
THEME_CONSOLE_ERRORS = "__FILL_AFTER_THEME_QA__"
THEME_PAGE_ERRORS = "__FILL_AFTER_THEME_QA__"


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
    parser.add_argument("--qa-report", default="data/proof-atlas/qa/xi-phase-laguerre-boundary-local-preliminary/report.json")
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
        assert theme_report["ok"] and theme_report["pageCount"] == THEME_PAGE_COUNT
        assert theme_report["checkCount"] == sum(len(row["checks"]) for row in theme_report["pages"]) and theme_report["checkCount"] >= THEME_MIN_CHECKS
        assert not theme_report["failedChecks"] and not theme_report["failedContrasts"] and not theme_report["responseErrors"]
        assert len(theme_report["consoleErrors"]) == THEME_CONSOLE_ERRORS and len(theme_report["pageErrors"]) == THEME_PAGE_ERRORS
    qa_path = ROOT / args.qa_report
    qa = None
    if args.allow_missing_qa and not verified:
        assert not qa_path.exists(), "bootstrap requires a genuinely missing QA report"
    else:
        qa = json.loads(qa_path.read_text(encoding="utf-8"))
        assert qa["ok"] is True and qa.get("localPageSha256") == sha(PAGE) and qa.get("servedPageSha256") == sha(PAGE)
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    derivation = [
        "Achsenrealität him: A_real liefert X(it)=(A t : ℂ), also ist Im X(it)=0; genau dieses Lemma eliminiert am Ende die Imaginärterme.",
        "Reduktion convert P_derivative 0 t using 1: Die transversale Produktregel an der Stelle x=0 lautet Re(X''(it)·conj X(it))+‖X'(it)‖²; convert reduziert das Ziel auf die Gleichheit mit A'(t)²−A(t)·A''(t).",
        "Achsenableitungen: (A_derivative t).deriv schreibt A'(t)=−Im X'(it) um, (A_second t).deriv schreibt A''(t)=−Re X''(it) um.",
        "Ausmultiplizieren: ofReal_zero und zero_add kollabieren 0+t·I zu t·I; Complex.sq_norm und normSq_apply zerlegen ‖X'(it)‖² in Re²+Im²; mul_re, conj_re, conj_im zerlegen Re(X''·conj X) in Re X''·Re X + Im X''·Im X.",
        "Achsensymmetrie und ring: X_deriv_axis setzt Re X'(it)=0, him setzt Im X(it)=0, A entfaltet A(t)=Re X(it); beide Seiten reduzieren sich auf (Im X'(it))²+Re X(it)·Re X''(it), und ring schließt die polynomielle Identität.",
        "Konsument und Grenzen: laguerre_limit verwendet (laguerre_boundary t).tendsto_slope_zero für P(u,t)/u bei u→0. Umgekehrt fehlen laguerre_limit, Selbstreferenz, RH-Zielaussagen und sorryAx in den eigenen Zielabhängigkeiten; der einzige direkte Kernel-Konsument ist laguerre_limit. Kein RH-, Vorzeichen-, Laguerre-Ungleichungs-, M1/T09- oder SSZ-Abschluss.",
    ]
    record = {
        "id": UNIT, "fullName": NAME,
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "sourceHash": "504484e0c0bbc3bd",
        "fullSourceSha256": "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6",
        "detailPage": {"path": "proofs/xi-phase-laguerre-boundary.html", "anchor": "theorem-detail"},
        "proofPlayer": {"path": "proofs/xi-phase-laguerre-boundary.html", "anchor": "proof-player"},
        "visualization": {"path": "proofs/xi-phase-laguerre-boundary.html", "anchor": "visualization"},
        "explanation": "laguerre_boundary beweist für alle reellen t die exakte transversale Ableitung von P an der Symmetrieachse: ∂ₓP(0,t)=A'(t)²−A(t)·A''(t) mit A(t)=Re X(it). Die individuelle Seite erklärt die Achsenrealität (A_real), die Reduktion auf P_derivative 0 t, die Achsenableitungen A_derivative/A_second, das Ausmultiplizieren mit sq_norm/normSq_apply/mul_re/conj_re/conj_im, die Achsensymmetrie X_deriv_axis und den ring-Abschluss. Ein interaktives Labor variiert t,h und vergleicht den ersten zentralen Quotienten von P an der Achse mit dem Zielwert A'²−A·A'' samt Residuum und P_derivative-Form-Gegenprobe; alle Browserwerte sind Approximationen, keine Beweise.",
        "derivation": derivation,
        "derivationVerified": verified,
        "derivationVerifiedScope": "Nur die sechs autorisierten Schritte zur HasDerivAt-Achsenidentität und ihre tatsächliche Lean-Bindung. Ausdrücklich ausgeschlossen: numerische Browserapproximationen als Beweise, der 20-Modul-Cache als Frisch-Build, ein neuer Nanoda-Replay, externe Drittprüfung sowie RH-, Sign-Gate-, Laguerre-Ungleichungs-, M1/T09-, SSZ-, physikalische oder empirische Abschlüsse.",
        "review": {
            "schemaVersion": 2,
            "status": "verified" if verified else "pending",
            "evidence": "data/proof-atlas/review/xi-phase-laguerre-boundary.md",
            "deltaEvidence": "data/proof-atlas/review/xi-phase-laguerre-boundary-delta.md" if verified else None,
            "pendingPlaceholder": "data/proof-atlas/review/xi-phase-laguerre-boundary-pending.md",
            "reviewer": "laguerre-boundary-independent-review (Explore, strikt read-only), Turn 1 LOCAL_L0_PASS und Delta mit bestätigtem Fortbestand für die aktuelle Seitenrevision; finale Hashbindung und QA durch Coordinator" if verified else "pending-independent-read-only-review",
        },
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified" if verified else "pending",
            "auditor": "laguerre-boundary-independent-review (Turn 1 + Delta) plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung" if verified else "pending-independent-integrity-review",
            "checkedAt": now, "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "data/proof-atlas/review/xi-phase-laguerre-boundary.md",
            "reproduction": "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/integrity-reproduction.json",
            "goldSet": "data/proof-atlas/review/xi-phase-laguerre-boundary-principles.csv",
        },
        "kernelEvidence": {
            "path": "data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl",
            "recordName": NAME, "sha256": sha(PIN), "trustLevel": 0,
            "fullExportPath": "data/proof-atlas/evidence/laguerre_boundary-476ac6558f_0bf3722/official-run1/kernel-export.raw.log",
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
            "portalPages": theme_report["pageCount"] if THEME_REPORT.is_file() else 0, "portalChecks": theme_report["checkCount"] if THEME_REPORT.is_file() else 0,
            "sharedCssChanged": False, "changedLegacyPages": 0, "affectedLegacyCurationRecords": 0,
            "mathematicalPageSha256": sha(PAGE),
            "residualDiagnostics": "CSP-Console-Diagnosen und Atlas-Seitenfehler bleiben separat ausgewiesen; Details stehen im Theme-Report.",
        },
        "dependencyCacheEvidence": {
            "role": "HASH_PINNED_DEPENDENCY_CACHE_NOT_FRESHLY_REBUILT_NOT_NEW_NANODA",
            "quittungSha256": "6c34e772cd4261e9196633a200c56e699bbb40d778ddf2a3af7fe33ac0dcc9ca",
            "closureCount": 20, "freshModules": ["XiCenter", "XiTransverse", "XiPhase"],
        },
        "publicEvidence": None,
        "scopeNote": "Nur RHPhaseParity.laguerre_boundary an Commit 0bf3722. Kein RH-Beweis, kein geschlossenes Vorzeichentor, keine Laguerre-Ungleichung, kein M1/T09-/SSZ-Ergebnis. P_derivative, A_derivative, A_second, A_real und X_deriv_axis sind tatsächliche Vorgängerdependenzen; der Konsument laguerre_limit wird nicht als eigene Kuration übertragen. Sister-Evidenz und die numerische Engine der XiPhase-Seiten werden nicht als eigene Review- oder Public-Evidenz übernommen. Generische Quell-Stepper und Visualisierungsvorschläge zählen nicht als Kuration.",
        "recordBuiltAt": now,
    }
    OUT.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CURATION", "VERIFIED_PENDING_PUBLIC" if verified else "PENDING_REVIEW", OUT)
    print("CURATION_SHA256", sha(OUT))
    print("INTEGRITY_REPRODUCTION_SHA256", sha(normalized_path))
    print("PAGE_SHA256", sha(PAGE))


if __name__ == "__main__":
    main()
