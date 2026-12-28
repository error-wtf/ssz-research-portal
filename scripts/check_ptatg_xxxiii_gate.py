#!/usr/bin/env python3
"""Automated CI gate for PTATG XXXIII (exact signed delay equation + MeasureTheory integral bounds)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_ptatg_xxxiii(root: Path = ROOT) -> dict:
    ddir = root / "data" / "ptatg-xxxiii"
    require(ddir.is_dir(), "Missing data/ptatg-xxxiii")
    require(not list(ddir.rglob("*.pdf")), "Forbidden PDF inside data/ptatg-xxxiii")

    sums = ddir / "PTATG_XXXIII_SHA256SUMS"
    require(sums.is_file(), "Missing PTATG_XXXIII_SHA256SUMS")
    checked = 0
    for line in sums.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        exp, name = line.split(None, 1)
        fp = ddir / name.strip()
        require(fp.is_file(), f"Missing hashed file {name}")
        require(hashlib.sha256(fp.read_bytes()).hexdigest() == exp, f"SHA-256 mismatch for {name}")
        checked += 1
    require(checked >= 6, f"Too few hashed files: {checked}")

    res = json.loads((ddir / "PTATG_XXXIII_DELAY_RESULTS.json").read_text(encoding="utf-8"))
    st = res["status_ledger"]
    require(st["unconditional_delay_stability_producer"] == "OPEN", "Delay stability producer must remain OPEN")
    require(st["standalone_casu_casu_ptatg_rh"] == "OPEN", "Standalone PTATG RH must remain OPEN")
    require(res["max_delay_residual"] < 1e-11, "Delay equation residual too large")
    require(max(r["abs_diff"] for r in res["characteristic_eq_50dps"]) < 1e-30, "50-dps char eq drift")
    require(res["stability_diagnostics_signed_vs_unsigned"][-1]["ratio_majorant_to_signed"] > 12.0, "Expected majorant growth")

    rep = json.loads((ddir / "PTATG_XXXIII_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(rep["status"] == "PASS_BOTH_NANODA_BINARIES", "Nanoda status must be PASS_BOTH_NANODA_BINARIES")
    require(rep["nanoda_stdout_identical"] is True, "Dual Nanoda stdout mismatch")
    require(set(rep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Unpermitted axiom")
    require(rep["theorem_count"] == 8 and rep["module_count"] == 1, "Unexpected PTATG XXXIII theorem/module count")

    page = (root / "ptatg-xxxiii.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "Missing human authorship on ptatg-xxxiii.html")
    require("STRICTLY OPEN" in page, "Missing OPEN declaration on ptatg-xxxiii.html")
    return {"files": checked, "theorems": rep["theorem_count"], "delay_err": res["max_delay_residual"]}


if __name__ == "__main__":
    s = verify_ptatg_xxxiii(ROOT)
    print(f"PTATG_XXXIII_GATE_OK files={s['files']} theorems={s['theorems']} delay_err={s['delay_err']:.2e}")
