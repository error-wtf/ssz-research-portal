#!/usr/bin/env python3
"""Build pending/verified schema-2 curation for laguerre_limit-c24fe88703.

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
EV = ROOT / "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722"
UNIT = "laguerre_limit-c24fe88703"
NAME = "RHPhaseParity.laguerre_limit"
PAGE = ROOT / "proofs/xi-phase-laguerre-limit.html"
PIN = ROOT / "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl"
OUT = ROOT / "data/proof-atlas/curation" / f"{UNIT}.json"
REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-limit.md"
DELTA_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-limit-delta.md"
PENDING_REVIEW = ROOT / "data/proof-atlas/review/xi-phase-laguerre-limit-pending.md"
GOLD = ROOT / "data/proof-atlas/review/xi-phase-laguerre-limit-principles.csv"
TURN1_PAGE_SHA = "ef2fcc845b92f27854dfcfe8965e5a8f2bfb5235032e6ba79aac6952dcc404a3"
THEME_REPORT = ROOT / "data/proof-atlas/qa/theme-portal-laguerre-limit-full-01/report.json"
# Theme constants are filled from the actual portal-wide theme QA run of this
# unit (see process-incidents.md) before any --verified build; the assertions
# below fail closed if they do not match the real report.
THEME_PAGE_COUNT = 76
THEME_MIN_CHECKS = 1012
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
    parser.add_argument("--allow-missing-qa", action="store_true")
    parser.add_argument("--qa-report", default="data/proof-atlas/qa/xi-phase-laguerre-limit-local-run-06/report.json")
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
        "Zielaussage: laguerre_limit beweist für alle reellen t den Grenzwert Tendsto (fun u => P u t / u) (𝓝[≠] 0) (𝓝 (deriv A t ^ 2 - A t * deriv (deriv A) t)); der Quotient P(u,t)/u konvergiert also für u→0, u≠0, gegen A'(t)²−A(t)·A''(t).",
        "Vorgänger: (laguerre_boundary t).tendsto_slope_zero ist genau die Tendsto-Aussage für den Steigungsquotienten von P in x an der Achse; laguerre_boundary ist ein unabhängig bewiesener, bereits formal verifizierter Vorgänger (in proofDeps enthalten).",
        "Achsen-Nullstelle: P_axis beweist P 0 t = 0; dadurch ist P u t / u identisch mit dem Differenzenquotienten (P u t − P 0 t)/u, und zero_add sowie sub_zero normalisieren die entsprechenden Terme.",
        "simpa-Normalform: smul_eq_mul und div_eq_inv_mul bringen Ziel- und Vorgängerform auf dieselbe Normalform; using! schließt den Beweis mit der Tendsto-Aussage des Vorgängers.",
        "Antizirkularität: proofDeps/typeDeps enthalten laguerre_boundary, aber nicht laguerre_limit selbst, keine RiemannHypothesis-/rh_of_P_region-Zielaussagen und kein sorryAx; Axiome genau Classical.choice, Quot.sound, propext. Umgekehrt referenziert laguerre_boundary laguerre_limit in keiner seiner Abhängigkeiten (beide Richtungen maschinell geprüft).",
        "Konsumenten und Grenzen: laguerre_limit hat im 15-Record-Export keine direkten Kernel-Konsumenten und keine externen qualifizierten Referenzen; XiKernel importiert nur das Modul. Kein RH-, Vorzeichen-, Laguerre-Ungleichungs-, M1/T09- oder SSZ-Abschluss; die numerischen Browserwerte des Labors sind Approximationen, keine Beweise.",
    ]
    record = {
        "id": UNIT, "fullName": NAME,
        "sourceCommit": "0bf3722a4e9bb07344f3b615fa00cf148182b36c",
        "sourceHash": "504484e0c0bbc3bd",
        "fullSourceSha256": "504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6",
        "detailPage": {"path": "proofs/xi-phase-laguerre-limit.html", "anchor": "theorem-detail"},
        "proofPlayer": {"path": "proofs/xi-phase-laguerre-limit.html", "anchor": "proof-player"},
        "visualization": {"path": "proofs/xi-phase-laguerre-limit.html", "anchor": "visualization"},
        "explanation": "laguerre_limit beweist für alle reellen t, dass der Quotient P(u,t)/u für u→0 (u≠0) gegen A'(t)²−A(t)·A''(t) konvergiert, mit A(t)=Re X(it) und P(x,t)=Re(X'(x+it)·conj(X(x+it))). Der Beweis ist eine direkte Folgerung aus dem bereits formal verifizierten Vorgänger laguerre_boundary (tendsto_slope_zero) zusammen mit P_axis (P 0 t = 0), das P(u,t)/u als Differenzenquotienten ausweist. Die individuelle Seite erklärt die Grenzaussage, die Achsen-Nullstelle, die simpa-Normalform und die Antizirkularität in beide Richtungen. Ein interaktives Labor variiert t und u (zweiseitig, Vorzeichen umschaltbar) und vergleicht den Quotienten Q(u,t)=P(u,t)/u mit dem Zielwert T(t)=A'²−A·A'' samt Residuum, P-Derivative-Form-Gegenprobe und Achsenwerten; alle Browserwerte sind Approximationen, keine Beweise.",
        "derivation": derivation,
        "derivationVerified": verified,
        "derivationVerifiedScope": "Nur die tatsächliche Lean-Bindung des simpa-Beweises (laguerre_boundary.tendsto_slope_zero + P_axis + Normalform) und ihre echten Abhängigkeiten. Ausdrücklich ausgeschlossen: numerische Browserapproximationen als Beweise, der 20-Modul-Cache als Frisch-Build, ein neuer Nanoda-Replay, externe Drittprüfung sowie RH-, Sign-Gate-, Laguerre-Ungleichungs-, M1/T09-, SSZ-, physikalische oder empirische Abschlüsse.",
        "review": {
            "schemaVersion": 2,
            "status": "verified" if verified else "pending",
            "evidence": "data/proof-atlas/review/xi-phase-laguerre-limit.md",
            "deltaEvidence": "data/proof-atlas/review/xi-phase-laguerre-limit-delta.md" if verified else None,
            "pendingPlaceholder": "data/proof-atlas/review/xi-phase-laguerre-limit-pending.md",
            "reviewer": "laguerre-limit-independent-review (Explore, strikt read-only), Turn 1 LOCAL_L0_PASS und Delta mit bestätigtem Fortbestand für die aktuelle Seitenrevision; finale Hashbindung und QA durch Coordinator" if verified else "pending-independent-read-only-review",
        },
        "integrityAudit": {
            "schemaVersion": 1, "status": "verified" if verified else "pending",
            "auditor": "laguerre-limit-independent-review (Turn 1 + Delta) plus Coordinator-QA und Schema-2-Validator; keine externe Drittprüfung" if verified else "pending-independent-integrity-review",
            "checkedAt": now, "openFindings": [],
            "policy": "docs/SCIENTIFIC_INTEGRITY.md",
            "report": "data/proof-atlas/review/xi-phase-laguerre-limit.md",
            "reproduction": "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/integrity-reproduction.json",
            "goldSet": "data/proof-atlas/review/xi-phase-laguerre-limit-principles.csv",
        },
        "kernelEvidence": {
            "path": "data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl",
            "recordName": NAME, "sha256": sha(PIN), "trustLevel": 0,
            "fullExportPath": "data/proof-atlas/evidence/laguerre_limit-c24fe88703_0bf3722/official-run1/kernel-export.raw.log",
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
            "portalPages": theme_report["pageCount"] if theme_report is not None else 0, "portalChecks": theme_report["checkCount"] if theme_report is not None else 0,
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
        "scopeNote": "Nur RHPhaseParity.laguerre_limit an Commit 0bf3722. Kein RH-Beweis, kein geschlossenes Vorzeichentor, keine Laguerre-Ungleichung, kein M1/T09-/SSZ-Ergebnis. laguerre_boundary ist tatsächliche Vorgängerdependenz (bereits formal verifiziert und öffentlich publiziert); laguerre_limit hat im 15-Record-Export keine direkten Kernel-Konsumenten und keine externen qualifizierten Referenzen. Sister-Evidenz und die numerische Engine der XiPhase-Seiten werden nicht als eigene Review- oder Public-Evidenz übernommen. Generische Quell-Stepper und Visualisierungsvorschläge zählen nicht als Kuration.",
        "recordBuiltAt": now,
    }
    OUT.write_text(json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("CURATION", "VERIFIED_PENDING_PUBLIC" if verified else "PENDING_REVIEW", OUT)
    print("CURATION_SHA256", sha(OUT))
    print("INTEGRITY_REPRODUCTION_SHA256", sha(normalized_path))
    print("PAGE_SHA256", sha(PAGE))


if __name__ == "__main__":
    main()
