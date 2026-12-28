#!/usr/bin/env python3
"""Automated CI gate for Unified A11-DIRECT x B1-B14 x PTATG I-XXXVIII bridge."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_ptatg_unified(root: Path = ROOT) -> dict:
    ddir = root / "data" / "ptatg-unified"
    require(ddir.is_dir(), "Missing data/ptatg-unified")
    require(not list(ddir.rglob("*.pdf")), "Forbidden PDF inside data/ptatg-unified")
    require(not list(ddir.rglob("*.olean")) and not list(ddir.rglob("*.export")), "Forbidden binary artifact")

    sums = ddir / "PTATG_UNIFIED_SHA256SUMS"
    require(sums.is_file(), "Missing PTATG_UNIFIED_SHA256SUMS")
    checked = 0
    for line in sums.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        exp, name = line.split(None, 1)
        fp = ddir / name.strip()
        require(fp.is_file(), f"Missing hashed file {name}")
        require(hashlib.sha256(fp.read_bytes()).hexdigest() == exp, f"SHA-256 mismatch for {name}")
        checked += 1
    require(checked >= 29, f"Too few hashed files: {checked}")

    res = json.loads((ddir / "PTATG_UNIFIED_RESULTS.json").read_text(encoding="utf-8"))
    st = res["status_ledger"]
    require(st["unconditional_a11_core_pair_producer"] == "OPEN", "A11 core-pair producer must remain OPEN")
    require(st["unconditional_boundary_producer"] == "OPEN", "Boundary producer must remain OPEN")
    require(st["standalone_casu_casu_ptatg_rh"] == "OPEN", "Standalone PTATG RH must remain OPEN")
    require(st["hybrid_rh_55e7c15"] == "SEPARATE_EXTERNAL_BOUND_NOT_STANDALONE", "Hybrid RH must remain separate")

    pa = res["part_a_a11_vaughan_bridge"]
    require(pa["Var_G_star"] == 3.0, "Var(G_*) must equal 3.0")
    require(max(r["abs_err"] for r in pa["vaughan_checks"]) < 1e-12, "Vaughan exact identity error too large")
    require(pa["max_abs_K_over_h_tested"] <= 3.0, "|K_*(h)|/h exceeded 3.0")

    pb = res["part_b_bspline_two_box_reconstruction"]
    require(pb["coefficients"] == [1, 2, 3, 4, 3, 2, 1], "Unexpected reconstruction coefficients")
    require(pb["max_reconstruction_err"] < 1e-12, "Reconstruction error too large")

    pc = res["part_c_mertens_conv_and_boundary"]
    require(pc["max_mertens_conv_err"] < 1e-11, "Mertens convolution error too large")

    pe = res["part_e_parity_compensation"]
    require(abs(pe["constant_background_integral"]) < 1e-10, "Constant background did not vanish")
    require(max(r["diff_orig_vs_ibp"] for r in pe["parity_ibp_checks"]) < 1e-10, "Parity IBP diff too large")

    rep = json.loads((ddir / "PTATG_UNIFIED_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(rep["status"] == "PASS_BOTH_NANODA_BINARIES", "Nanoda status must be PASS_BOTH_NANODA_BINARIES")
    require(rep["nanoda_stdout_identical"] is True, "Dual Nanoda stdout mismatch")
    require(set(rep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Unpermitted axiom")
    require(rep["module_count"] == 10 and rep["theorem_count"] == 36, "Unexpected unified module/theorem count")

    page = (root / "ptatg-unified-closure.html").read_text(encoding="utf-8")
    require("Carmen Casu" in page and "Lino Philipp Casu" in page, "Missing human authorship")
    require("STRICTLY OPEN" in page and "4db0b5a" in page, "Missing OPEN declaration or beweise commit ref")
    lrep = json.loads((ddir / "PTATG_LIOUVILLE_PARITY_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(lrep["status"] == "PASS_BOTH_NANODA_BINARIES", "Liouville Nanoda status must be PASS_BOTH_NANODA_BINARIES")
    require(lrep["nanoda_stdout_identical"] is True, "Liouville Dual Nanoda stdout mismatch")
    require(set(lrep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Liouville unpermitted axiom")
    require(lrep["module_count"] == 1 and lrep["theorem_count"] == 19, "Unexpected Liouville module/theorem count")

    lt = json.loads((ddir / "PTATG_LIOUVILLE_PARITY_TENSOR_RESULTS.json").read_text(encoding="utf-8"))
    require(lt["standalone_ptatg_rh_status"] == "STRICTLY_OPEN", "Liouville results must keep standalone RH STRICTLY_OPEN")
    require(lt["fitted_parameters"] == 0, "Zero fitted parameters required")
    require(lt["pointwise_identity_check"]["exact_failures"] == 0, "Pointwise identity failures detected")
    for row in lt["monotonicity_tower"]["rows"]:
        require(row["abs_S_X"] <= row["P_D"]["L"] + 1e-12 <= row["L0"] + 1e-12, "Lattice monotonicity violated")
    require("liouville-parity-tensor" in page and "PTATGLiouvilleParityTensor.lean" in page, "Missing Section 6")

    crep = json.loads((ddir / "PTATG_COUPLED_PAIR_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(crep["status"] == "PASS_BOTH_NANODA_BINARIES", "Coupled-pair Nanoda status failed")
    require(crep["nanoda_stdout_identical"] is True, "Coupled-pair Dual Nanoda stdout mismatch")
    require(set(crep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Coupled-pair unpermitted axiom")
    require(crep["module_count"] == 1 and crep["theorem_count"] == 12, "Unexpected coupled-pair module/theorem count")

    cm = json.loads((ddir / "PTATG_COUPLED_PAIR_MELLIN_RESULTS.json").read_text(encoding="utf-8"))
    require(cm["standalone_ptatg_rh_status"] == "STRICTLY_OPEN", "Coupled-pair results must keep RH STRICTLY_OPEN")
    require(cm["fitted_parameters"] == 0, "Zero fitted parameters required")
    require(cm["k_star_plateaus"]["exact_failures"] == 0, "K_* plateau failures detected")
    require(all(r["violations"] == 0 for r in cm["multiplicity_dominance_D2_le_D1"]), "D_2 <= D_1 violation")

    krep = json.loads((ddir / "PTATG_KERNEL_BRIDGE_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(krep["status"] == "PASS_BOTH_NANODA_BINARIES", "Kernel-bridge Nanoda status failed")
    require(krep["nanoda_stdout_identical"] is True, "Kernel-bridge Dual Nanoda stdout mismatch")
    require(set(krep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Kernel-bridge unpermitted axiom")
    require(krep["module_count"] == 1 and krep["theorem_count"] == 18, "Unexpected kernel-bridge module/theorem count")

    lprep = json.loads((ddir / "PTATG_LITTLEWOOD_PERRON_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(lprep["status"] == "PASS_BOTH_NANODA_BINARIES", "Littlewood-Perron Nanoda status failed")
    require(lprep["nanoda_stdout_identical"] is True, "Littlewood-Perron Dual Nanoda stdout mismatch")
    require(set(lprep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Littlewood-Perron unpermitted axiom")
    require(lprep["module_count"] == 1 and lprep["theorem_count"] == 13, "Unexpected Littlewood-Perron module/theorem count")

    ptzrep = json.loads((ddir / "PTATG_PERRON_ZETALOG_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(ptzrep["status"] == "PASS_BOTH_NANODA_BINARIES", "Perron-ZetaLog Nanoda status failed")
    require(ptzrep["nanoda_stdout_identical"] is True, "Perron-ZetaLog Dual Nanoda stdout mismatch")
    require(set(ptzrep["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Perron-ZetaLog unpermitted axiom")
    require(ptzrep["module_count"] == 1 and ptzrep["theorem_count"] == 14, "Unexpected Perron-ZetaLog module/theorem count")

    pcreps = json.loads((ddir / "PTATG_PERRON_CLOSURE_NANODA_REPORT.json").read_text(encoding="utf-8"))
    require(pcreps["status"] == "PASS_BOTH_NANODA_BINARIES", "Perron-Closure Nanoda status failed")
    require(pcreps["nanoda_stdout_identical"] is True, "Perron-Closure Dual Nanoda stdout mismatch")
    require(set(pcreps["permitted_axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}, "Perron-Closure unpermitted axiom")
    require(pcreps["module_count"] == 1 and pcreps["theorem_count"] == 7, "Unexpected Perron-Closure module/theorem count")

    return {
        "files": checked,
        "modules": rep["module_count"] + lrep["module_count"] + crep["module_count"] + krep["module_count"] + lprep["module_count"] + ptzrep["module_count"] + pcreps["module_count"],
        "theorems": rep["theorem_count"] + lrep["theorem_count"] + crep["theorem_count"] + krep["theorem_count"] + lprep["theorem_count"] + ptzrep["theorem_count"] + pcreps["theorem_count"],
    }


if __name__ == "__main__":
    s = verify_ptatg_unified(ROOT)
    print(f"PTATG_UNIFIED_GATE_OK files={s['files']} modules={s['modules']} theorems={s['theorems']}")
