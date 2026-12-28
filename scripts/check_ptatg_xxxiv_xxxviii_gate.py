#!/usr/bin/env python3
"""Automated CI gate for PTATG XXXIV-XXXVIII (complete PTATG I-XXXVIII formulation)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_ptatg_xxxiv_xxxviii(root: Path = ROOT) -> dict:
    ddir = root / "data" / "ptatg-xxxiv-xxxviii"
    require(ddir.is_dir(), "Missing data/ptatg-xxxiv-xxxviii")
    require(not list(ddir.rglob("*.pdf")), "Forbidden PDF inside data/ptatg-xxxiv-xxxviii")
    require(not list(ddir.rglob("*.olean")) and not list(ddir.rglob("*.export")), "Forbidden binary artifact")

    sums = ddir / "PTATG_XXXIV_XXXVIII_SHA256SUMS"
    require(sums.is_file(), "Missing PTATG_XXXIV_XXXVIII_SHA256SUMS")
    checked = 0
    for line in sums.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        exp, name = line.split(None, 1)
        fp = ddir / name.strip()
        require(fp.is_file(), f"Missing hashed file {name}")
        require(hashlib.sha256(fp.read_bytes()).hexdigest() == exp, f"SHA-256 mismatch for {name}")
        checked += 1
    require(checked >= 9, f"Too few hashed files: {checked}")

    res = json.loads((ddir / "PTATG_XXXIV_XXXVIII_RESULTS.json").read_text(encoding="utf-8"))
    st = res["status_ledger"]
    require(st["ptatg_architecture_I_to_XXXVIII"] == "COMPLETE_FORMULATION", "Architecture must be COMPLETE_FORMULATION")
    require(st["unconditional_boundary_producer"] == "OPEN", "Boundary producer must remain OPEN")
    require(st["standalone_casu_casu_ptatg_rh"] == "OPEN", "Standalone PTATG RH must remain OPEN")
    require(st["hybrid_rh_55e7c15"] == "SEPARATE_EXTERNAL_BOUND_NOT_STANDALONE", "Hybrid RH must remain separate")

    ren = res["ptatg_xxxiv_renewal_majorant"]
    require(abs(ren["r_float"] - 0.7286472389981836) < 1e-12, "Unexpected renewal root r")
    require(ren["fitted_parameters"] == 0, "Zero fitted parameters required")
    require(ren["rel_diff_at_U7"] < 0.05, "Key Renewal asymptotic drift at U=7")

    pair = res["ptatg_xxxvi_pair_operator"]
    require(pair["ftc_pair_max_err"] < 1e-10, "FTC pair residual too large")
    require(max(x["L1_diff_50dps"] for x in pair["L1_norm_and_low_band_T_crit"]) < 1e-40, "50-dps L1 norm drift")

    tr = res["ptatg_xxxvii_truncation_and_instability"]
    require(tr["max_commutator_err"] < 1e-11, "Commutator identity error too large")
    require(tr["max_causal_support_err_t_le_U"] < 1e-11, "Causal support error too large")

    rep = json.loads((ddir / "PTATG_XXXIV_XXXVIII_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(rep["status"] == "PASS_BOTH_NANODA_BINARIES", "Nanoda status must be PASS_BOTH_NANODA_BINARIES")
    require(rep["nanoda_stdout_identical"] is True, "Dual Nanoda stdout mismatch")
    require(set(rep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Unpermitted axiom")
    require(rep["module_count"] == 4 and rep["theorem_count"] == 19, "Unexpected module/theorem count")

    page = (root / "ptatg-xxxiv-xxxviii.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "Missing human authorship")
    require("STRICTLY OPEN" in page and "COMPLETE FORMULATION" in page, "Missing honesty banner")
    return {"files": checked, "modules": rep["module_count"], "theorems": rep["theorem_count"], "r": ren["r_float"]}


if __name__ == "__main__":
    s = verify_ptatg_xxxiv_xxxviii(ROOT)
    print(f"PTATG_XXXIV_XXXVIII_GATE_OK files={s['files']} modules={s['modules']} theorems={s['theorems']} r={s['r']:.9f}")
