#!/usr/bin/env python3
"""Build pending/verified schema-2 curation for a_ramp-6b7a7389f5.

Derives the normalized integrity reproduction fail-closed from the two
byte-identical official target runs and two official control runs.
"""
import argparse
import csv
import datetime as dt
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EV = ROOT / "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722"
UNIT = "a_ramp-6b7a7389f5"
NAME = "RH.ChebyshevRamp.A_ramp"
PAGE = ROOT / "proofs/chebyshev-ramp-a-ramp.html"
PIN = ROOT / "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl"
OUT = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
REVIEW = ROOT / "data/proof-atlas/review/chebyshev-ramp-a-ramp.md"
DELTA_REVIEW = ROOT / "data/proof-atlas/review/chebyshev-ramp-a-ramp-delta.md"
PENDING_REVIEW = ROOT / "data/proof-atlas/review/chebyshev-ramp-a-ramp-pending.md"
GOLD = ROOT / "data/proof-atlas/review/chebyshev-ramp-a-ramp-principles.csv"
TURN1_PAGE_SHA = "2f94dbcc597c550fbcbb5f783a5767eb681b8dfc0dd912fcf52c7b524eeb37ed"
THEME_REPORT = ROOT / "data/proof-atlas/qa/theme-portal-a-ramp-full-01/report.json"
THEME_PAGE_COUNT = 77
THEME_MIN_CHECKS = 1040
THEME_CONSOLE_ERRORS = 90
THEME_PAGE_ERRORS = 2


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def artifact(path):
    return {"path": path.relative_to(ROOT).as_posix(), "sha256": sha(path), "bytes": path.stat().st_size}


def records(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.startswith("{")]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verified", action="store_true")
    parser.add_argument("--qa-report", default="data/proof-atlas/qa/chebyshev-ramp-a-ramp-local-run-01/report.json")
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
    assert fresh_exit == {"compileChebyshevRamp": 0}
    assert run1["exitCodes"]["kernelExport"] == run1["exitCodes"]["axiomProbe"] == 0
    normalized = {
        "schemaVersion": 1, "unit": UNIT, "declaration": NAME, "ok": True,
        "recordEqualsPin": True, "noSorryAx": True,
        "exitCodes": {"compile": 0, "kernelExport": 0, "axiomProbe": 0},
        "exitCodeSemantics": "compile=0 means ChebyshevRamp compiled 100% fresh with warningAsError=true (zero project module imports).",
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
            "verified mode requires preserved turn-1 review, delta review, pending placeholder and P01-P08 goldset"
        review_text = REVIEW.read_text(encoding="utf-8")
        delta_text = DELTA_REVIEW.read_text(encoding="utf-8")
        pending_text = PENDING_REVIEW.read_text(encoding="utf-8")
        assert "Verdict: PENDING" in pending_text
        assert "LOCAL_L0_FAIL" in review_text and TURN1_PAGE_SHA in review_text
        assert "LOCAL_L0_PASS_DELTA_CONFIRMED" in delta_text and "derivationVerified: true" in delta_text
        assert TURN1_PAGE_SHA in delta_text and sha(PIN) in delta_text and sha(run1_path) in delta_text and sha(PAGE) in delta_text
        with GOLD.open(encoding="utf-8", newline="") as handle:
            gold_rows = list(csv.DictReader(handle))
        assert len(gold_rows) == 8 and {row["claim-id"] for row in gold_rows} == {f"P{i:02d}" for i in range(1, 9)}
        assert all(row["status"] in {"PASS", "JUDGMENT"} for row in gold_rows)
        assert all(row["evidence-level"] in {"L0", "L1"} for row in gold_rows)
        assert all(not (row["resolution"] == "open" and row["severity"] in {"P0", "P1"}) for row in gold_rows)
        p05 = next(row for row in gold_rows if row["claim-id"] == "P05")
        assert p05["status"] == "JUDGMENT" and p05["resolution"] == "not-applicable"
        theme_report = json.loads(THEME_REPORT.read_text(encoding="utf-8"))
        assert theme_report["ok"] and theme_report["pageCount"] == THEME_PAGE_COUNT
        assert theme_report["checkCount"] == sum(len(row["checks"]) for row in theme_report["pages"]) and theme_report["checkCount"] >= THEME_MIN_CHECKS
        assert not theme_report["failedChecks"] and not theme_report["failedContrasts"] and not theme_report["responseErrors"]
        assert len(theme_report["consoleErrors"]) == THEME_CONSOLE_ERRORS and len(theme_report["pageErrors"]) == THEME_PAGE_ERRORS

    qa_path = ROOT / args.qa_report
    qa = json.loads(qa_path.read_text(encoding="utf-8"))
    assert qa["ok"] is True and qa.get("localPageSha256") == sha(PAGE) and qa.get("servedPageSha256") == sha(PAGE)
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    derivation = [
        "Exakte Definition: RH.ChebyshevRamp.A_ramp (X : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X).",
        "Randfall und erste Sprungstelle: Für X ≤ 1 gilt A_ramp X = 0 (leere Summe bzw. Λ(1)=0); bei X=2 tilgt der Rampenfaktor 1/2 − 1/2 = 0 den Beitrag von Λ(2)=ln 2.",
        "Nichttrivialer Wert und Vorzeichen: Bei X=3 bleibt exakt Λ(2)·(1/2 − 1/3) = ln(2)/6; für alle X > 0 ist jeder Summand nichtnegativ (target_nonneg).",
        "Modulkontext (Konsumenten): A_ramp_eq_integral_psi beweist A_ramp X = ∫_1^X ψ(t)/t² dt für X ≥ 1; hasDerivAt_A_ramp_of_not_nat beweist A'(X) = ψ(X)/X² für nicht-ganzzahlige X > 1; R_cheb c₀ X := A_ramp X − log X − c₀.",
        "Antizirkularität: 1 typeDep (Real), 35 proofDeps (nur Mathlib/Std); keine Selbstreferenz, keine Modultheoreme, kein R_cheb, kein RiemannHypothesis, kein sorryAx. Axiome exakt Classical.choice, Quot.sound, propext.",
        "Frische Kompilierung & Grenzen: 0 Projektimporte, 100 % frisch kompiliert (Olean 109157ad… byte-identisch zum Eintrag in Quittung 6c34e772…), kein neuer Nanoda-Replay, kein PNT-/Mertens-/RH-/M1/T09-/SSZ-Abschluss.",
    ]
    record = {
        "id": UNIT, "fullName": NAME,
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "sourceHash": "119d01d22fe7bae8",
        "fullSourceSha256": "119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d",
        "detailPage": {"path": "proofs/chebyshev-ramp-a-ramp.html", "anchor": "theorem-detail"},
        "proofPlayer": {"path": "proofs/chebyshev-ramp-a-ramp.html", "anchor": "proof-player"},
        "visualization": {"path": "proofs/chebyshev-ramp-a-ramp.html", "anchor": "visualization"},
        "explanation": "RH.ChebyshevRamp.A_ramp definiert die geglättete Chebyshev-Rampe A(X) = ∑_{1 ≤ n ≤ ⌊X⌋} Λ(n)·(1/n − 1/X) als stetige Summe über Primzahlpotenzen. Im selben Modul folgen die Integraldarstellung A(X) = ∫₁ˣ ψ(t)/t² dt (X ≥ 1) und die Ableitung A'(X) = ψ(X)/X² außerhalb ganzzahliger Sprungstellen. Die individuelle Seite dokumentiert Definition, exakte Spezialwerte (A(X)=0 für X≤1, A(2)=0, A(3)=ln 2/6), ein interaktives Labor mit zwei Plots (A_ramp vs. ln X + c₀ sowie R_cheb um 0), 60-dps-Referenz- und Sprungstellen-Tabellen sowie alle formalen Grenzen (kein PNT, kein Mertens, kein RH-Beweis).",
        "derivation": derivation,
        "derivationVerified": verified,
        "derivationVerifiedScope": "Nur die tatsächliche Lean-Definition RH.ChebyshevRamp.A_ramp, ihre Abhängigkeiten (1 typeDep, 35 proofDeps) und ihre Kontrollen (inkl. isolierter IndependentChain). Ausgeschlossen: numerische Browserwerte als Beweise, neuer Nanoda-Replay, externe Drittprüfung sowie PNT-, Mertens-, R_cheb-Asymptotik-, RH-, M1/T09- oder SSZ-Abschlüsse.",
        "review": {
            "schemaVersion": 2,
            "status": "verified" if verified else "pending",
            "evidence": "data/proof-atlas/review/chebyshev-ramp-a-ramp.md",
            "deltaEvidence": "data/proof-atlas/review/chebyshev-ramp-a-ramp-delta.md" if (verified and DELTA_REVIEW.is_file()) else None,
            "pendingPlaceholder": "data/proof-atlas/review/chebyshev-ramp-a-ramp-pending.md",
            "reviewer": "chebyshev-ramp-a-ramp-independent-review (research, strikt read-only), Turn 1 LOCAL_L0_FAIL (preserved) + Delta-Turn 2 LOCAL_L0_PASS_DELTA_CONFIRMED; finale Hashbindung und QA durch Coordinator" if verified else "pending-independent-read-only-review",
        },
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified" if verified else "pending",
            "auditor": "chebyshev-ramp-a-ramp-independent-review plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung" if verified else "pending-independent-integrity-review",
            "checkedAt": now, "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "data/proof-atlas/review/chebyshev-ramp-a-ramp.md",
            "reproduction": "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/integrity-reproduction.json",
            "goldSet": "data/proof-atlas/review/chebyshev-ramp-a-ramp-principles.csv",
        },
        "kernelEvidence": {
            "path": "data/proof-atlas/kernel-exports/chebyshev_ramp_a_ramp.jsonl",
            "recordName": NAME, "sha256": sha(PIN), "trustLevel": 0,
            "fullExportPath": "data/proof-atlas/evidence/a_ramp-6b7a7389f5_0bf3722/official-run1/kernel-export.raw.log",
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
            "portalReport": artifact(THEME_REPORT) if THEME_REPORT.is_file() else None,
            "portalPages": theme_report["pageCount"] if theme_report is not None else 0,
            "portalChecks": theme_report["checkCount"] if theme_report is not None else 0,
            "sharedCssChanged": False, "changedLegacyPages": 0, "affectedLegacyCurationRecords": 0,
            "mathematicalPageSha256": sha(PAGE),
            "residualDiagnostics": "CSP-Console-Diagnosen und Atlas-Seitenfehler bleiben separat ausgewiesen; Details stehen im Theme-Report.",
        },
        "dependencyCacheEvidence": {
            "role": "RECEIPT_COMPARISON_ONLY_MODULE_COMPILED_100_PERCENT_FRESH",
            "quittungSha256": "6c34e772cd4261e9196633a200c56e699bbb40d778ddf2a3af7fe33ac0dcc9ca",
            "closureCount": 1, "freshModules": ["ChebyshevRamp"],
        },
        "publicEvidence": None,
        "scopeNote": "Nur RH.ChebyshevRamp.A_ramp an Commit 0bf3722. Kein PNT-, Mertens-, R_cheb-Asymptotik-, RH-, M1/T09- oder SSZ-Ergebnis. ChebyshevRamp importiert nur Mathlib (0 Projektimporte) und kompiliert 100 % frisch. Vier In-Modul-Konsumenten (A_ramp_eq_integral_psi, R_cheb, hasDerivAt_A_ramp_of_not_nat, hasDerivAt_R_cheb_of_not_nat), 0 externe Lean-Konsumenten.",
        "recordBuiltAt": now,
    }
    OUT.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CURATION", "VERIFIED_PENDING_PUBLIC" if verified else "PENDING_REVIEW", OUT)
    print("CURATION_SHA256", sha(OUT))


if __name__ == "__main__":
    main()
