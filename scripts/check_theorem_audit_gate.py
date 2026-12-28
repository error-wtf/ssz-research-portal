#!/usr/bin/env python3
"""Automated CI gate verifying the 186-theorem A-F semantic audit, tests.html 66/67 banner, and Boonserm 2018 citations."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_theorem_audit(root: Path = ROOT) -> dict:
    adir = root / "data" / "theorem-audit"
    sums = adir / "THEOREM_AUDIT_SHA256SUMS"
    require(sums.is_file(), "Missing THEOREM_AUDIT_SHA256SUMS")
    for line in sums.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        exp, name = line.split(None, 1)
        fp = adir / name.strip()
        require(fp.is_file(), f"Missing audit artifact {name}")
        require(hashlib.sha256(fp.read_bytes()).hexdigest() == exp, f"SHA-256 mismatch for {name}")

    d = json.loads((adir / "SEMANTIC_THEOREM_AUDIT_186.json").read_text(encoding="utf-8"))
    require(d["total_modules"] == 76, f"Expected 76 modules, got {d['total_modules']}")
    require(d["total_theorems"] == 332, f"Expected 332 theorems, got {d['total_theorems']}")
    require(d["rh_equivalent_imports_found"] == [], "Forbidden RH-equivalent imports detected")
    by_name = {r["theorem"]: r for r in d["theorems"]}

    # Anti-inflation locks (external review 2026-12-28 + PTATG XXXIV-XXXVIII + Unified Bridge)
    require(by_name["SSZ.V56.Constraints.nec_violation_does_not_imply_ghost"]["class"] == "D", "nec_violation_does_not_imply_ghost must be Class D")
    require(by_name["SSZ.V59.Identifiability.nicer_elongated_indistinguishable"]["class"] == "D", "nicer_elongated_indistinguishable must be Class D")
    require(by_name["SSZ.V56.Causal.kessence_concavity_nogo"]["class"] == "C", "kessence_concavity_nogo must be Class C")
    require(by_name["PTATG.EtaCausalVolterra.ptatg_xi_xxxii_standalone_rh_remains_open"]["class"] == "E", "PTATG open invariant must be Class E")
    require(by_name["PTATG.EtaCausalVolterra.eta_dirichlet_conv_eq"]["class"] == "A", "eta_dirichlet_conv_eq must be Class A")
    require(by_name["PTATG.RenewalAndPair.ln2_div_ln3_irrational"]["class"] == "A", "ln2_div_ln3_irrational must be Class A")
    require(by_name["PTATG.ContinuousPairAndBand.continuous_pair_ftc_exact"]["class"] == "A", "continuous_pair_ftc_exact must be Class A")
    require(by_name["PTATG.BoundaryClosure.quantitative_boundary_instability_integral"]["class"] == "F", "quantitative_boundary_instability_integral must be Class F")
    require(by_name["PTATG.BoundaryClosure.ptatg_i_xxxviii_standalone_rh_remains_open"]["class"] == "E", "ptatg_i_xxxviii_standalone_rh_remains_open must be Class E")
    require(by_name["PTATG.ExactVolterraConvolution.exact_volterra_convolution_eq_h"]["class"] == "A", "exact_volterra_convolution_eq_h must be Class A")
    require(by_name["PTATG.ExplicitBoundaryBound.parityOsc_zero_mean_period2"]["class"] == "A", "parityOsc_zero_mean_period2 must be Class A")
    require(by_name["PTATG.StandaloneRH.standalone_rh_of_a11_core_pair_bound"]["class"] == "F", "standalone_rh_of_a11_core_pair_bound must be Class F")
    require(by_name["PTATG.StandaloneRH.unified_standalone_rh_remains_open"]["class"] == "E", "unified_standalone_rh_remains_open must be Class E")
    require(by_name["PTATGLiouvilleParityTensor.moebius_mul_eq_sq_mul_liouville"]["class"] == "A", "moebius_mul_eq_sq_mul_liouville must be Class A")
    require(by_name["PTATGLiouvilleParityTensor.primeSetMajorant_tower_of_subset"]["class"] == "A", "primeSetMajorant_tower_of_subset must be Class A")
    require(by_name["PTATGCoupledPairAndPlateaus.pairMult_prime_sq_le_pairMult_prime"]["class"] == "A", "pairMult_prime_sq_le_pairMult_prime must be Class A")
    require(by_name["PTATGCoupledPairAndPlateaus.prime_pair_isolated_lower_bound_LD"]["class"] == "A", "prime_pair_isolated_lower_bound_LD must be Class A")
    require(by_name["PTATGKernelAndHybridBridge.elemKStar_abs_le_three_halves_mul"]["class"] == "A", "elemKStar_abs_le_three_halves_mul must be Class A")
    require(by_name["PTATGKernelAndHybridBridge.ptatg_producer_of_hybrid_zero_free"]["class"] == "F", "Hybrid-PTATG bridge must stay Class F (conditional)")
    require(by_name["PTATGKernelAndHybridBridge.riemannHypothesis_of_hybrid_zero_free_via_ptatg"]["class"] == "F", "Hybrid-PTATG RH composition must stay Class F (conditional)")
    require(by_name["PTATGLittlewoodPerron.hadamard_three_circles"]["class"] == "A", "hadamard_three_circles must be Class A")
    require(by_name["PTATGLittlewoodPerron.littlewood_inv_zeta_of_log_disk"]["class"] == "A", "littlewood_inv_zeta_of_log_disk must be Class A")
    require(by_name["PTATGPerronAndZetaLog.exists_holomorphic_log_zeta_on_disk"]["class"] == "A", "exists_holomorphic_log_zeta_on_disk must be Class A")
    require(by_name["PTATGPerronAndZetaLog.invZetaCont_differentiableOn"]["class"] == "A", "invZetaCont_differentiableOn must be Class A")
    require(by_name["PTATGPerronClosure.mertens_bound_of_zero_free"]["class"] == "A", "mertens_bound_of_zero_free must be Class A")
    require(by_name["PTATGPerronClosure.riemannZeta_EM_bound"]["class"] == "A", "riemannZeta_EM_bound must be Class A")

    # Portal regression locks: tests.html 66/67 banner & Boonserm 2018 citations
    tests_html = (root / "tests.html").read_text(encoding="utf-8")
    mp_pos = tests_html.find('id="mass-projection"')
    require(mp_pos >= 0, "Missing #mass-projection in tests.html")
    mp_slice = tests_html[mp_pos : mp_pos + 1600]
    require("CONTAMINATED — RETIRED AS EMPIRICAL VALIDATION" in mp_slice, "tests.html #mass-projection must carry inline CONTAMINATED banner")

    for page_name in ("metric.html", "ssz-v34.html", "theory.html"):
        txt = (root / page_name).read_text(encoding="utf-8")
        require("Boonserm" in txt and "1805.03781" in txt, f"{page_name} missing Boonserm et al. (2018) arXiv:1805.03781 citation")

    return {"modules": d["total_modules"], "theorems": d["total_theorems"], "counts": d["class_counts_total"]}


if __name__ == "__main__":
    s = verify_theorem_audit(ROOT)
    print(f"THEOREM_AUDIT_GATE_OK modules={s['modules']} theorems={s['theorems']} counts={s['counts']}")
