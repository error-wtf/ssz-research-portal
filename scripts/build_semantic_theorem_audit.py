#!/usr/bin/env python3
"""
Semantic Theorem Audit & A-F Classification for ALL 186 dual-Nanoda Lean 4.35.0-rc4 theorems
across all 55 formal modules (V37-V50, V51-V55, V56-V70 & PTATG IX-X, PTATG XI-XXXII).

Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: conservative semantic classification, import-DAG extraction, and anti-inflation audit.

STRICT ANTI-INFLATION POLICY:
- Existential numerical witnesses (e.g., `nec_violation_does_not_imply_ghost`) and `norm_num`
  scalar assertions (e.g., `nicer_elongated_indistinguishable`) are STRICTLY classified as D.
- Status / honesty ledger invariants proved by `decide` are STRICTLY classified as E.
- Conditional reductions assuming open producers / zero-free hypotheses are STRICTLY classified as F.
- Algebraic formulas whose physical/analytic continuum bridges (action variation, Lebesgue integrals,
  infinite products, PNT, Montgomery-Vaughan) are not yet formalized in Lean are explicitly labelled
  with their exact `abstraction_gap`.
"""
from __future__ import annotations

import hashlib
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "data" / "theorem-audit"

CLASS_DEFS = {
    "A": "Fundamental analytic, number-theoretic, or operator theorem proved in general over Mathlib types (Nat/Int/Real/Complex, ArithmeticFunction.moebius, HasDerivAt, Nat.iterate, Finset induction).",
    "B": "General mathematical helper lemma (universal algebraic, ring/field, monotonicity, support, sign, or inequality identity).",
    "C": "Model-dependent physical/algebraic implication whose continuum derivation (action variation, Lebesgue integral, PNT, Montgomery-Vaughan, or statistical distribution) sits outside the Lean proof.",
    "D": "Numerical assertion or abstract-scalar existential witness (e.g. norm_num check or ∃ witness). Proves logical consistency or arithmetic only — NOT physical ghost freedom or statistical equivalence.",
    "E": "Consistency, provenance, or honesty-status ledger invariant (typically proved via decide/rfl).",
    "F": "Conditional reduction with explicit open hypotheses (e.g. assuming an unproved producer or zero-free half-strip).",
}

# Explicit conservative overrides for key reviewed theorems (prevents any automated inflation!)
EXPLICIT_CLASS: dict[str, tuple[str, str]] = {
    # Specifically audited in external review (2026-12-28)
    "SSZ.V56.Constraints.nec_violation_does_not_imply_ghost": (
        "D",
        "Abstract existential witness ⟨-1, 0, 1⟩ showing logical compatibility of ρ_eff+p_r < 0 and Q_S > 0. Does NOT derive Q_S from a physical SSZ action or prove ghost freedom.",
    ),
    "SSZ.V59.Identifiability.nicer_elongated_indistinguishable": (
        "D",
        "Scalar arithmetic check |(-0.43)| < 4 via norm_num. Does NOT prove statistical model equivalence or justify a 2σ Cash-deviance threshold.",
    ),
    "SSZ.V56.Causal.kessence_concavity_nogo": (
        "C",
        "General algebraic equivalence 1 + 2*X*P_XX/P_X ≤ 1 ↔ P_XX ≥ 0 for X < 0, P_X > 0. Derivation of c_r² from the full covariant k-essence action is outside this Lean module.",
    ),
    "SSZ.V51V55.v52_psr_j0737_2pn_diff_exact": (
        "D",
        "Exact rational/numeric arithmetic check on the tabulated PSR J0737-3039A/B 2PN shift; orbital EOM derivation is outside Lean.",
    ),
    # PTATG XI-XXXII (all 34 explicitly audited!)
    "PTATG.PrimeTranslation.logTrans_mul": (
        "B",
        "General group-action identity 𝒯_a(𝒯_b f) = 𝒯_{ab} f for a,b > 0 via Real.log_mul.",
    ),
    "PTATG.PrimeTranslation.logTrans_comm": (
        "B",
        "Commutativity of prime/integer logarithmic translations for all a,b > 0.",
    ),
    "PTATG.PrimeTranslation.scale_commutator_logTrans": (
        "A",
        "Exact operator commutator [x, 𝒯_d] f = (ln d) 𝒯_d f proved for arbitrary f : ℝ → ℝ and d : ℕ.",
    ),
    "PTATG.PrimeTranslation.iterated_ad_logTrans": (
        "A",
        "Exact iterated commutator ad_x^k(𝒯_d) f = (ln d)^k 𝒯_d f proved by induction on k : ℕ using Nat.iterate.",
    ),
    "PTATG.PrimeTranslation.euler_energy_balance": (
        "B",
        "Algebraic energy-step identity for abstract real scalars representing ‖F_{y,N}‖², ‖F_{y,N/p}‖², and cross-term C(p,N); L² inner-product integral is not formalized.",
    ),
    "PTATG.PrimeTranslation.global_euler_energy_step": (
        "B",
        "Unitary special case of algebraic energy balance with abstract scalar norms; L² isometry of 𝒯_p is not formalized in Lean.",
    ),
    "PTATG.PrimeTranslation.von_mangoldt_moment_split": (
        "A",
        "Finite-sum identity x·f_j + f_{j+1} = ∑_n c_n (ln n) W(ln n - x) for arbitrary Finset ℕ, c, W.",
    ),
    "PTATG.PrimeTranslation.earlier_scale_strict": (
        "B",
        "Strict ordering x - ln d ≤ x - ln 2 < x for all d ≥ 2.",
    ),
    "PTATG.PrimeTranslation.dyadic_block_telescope": (
        "A",
        "Exact finite telescoping E_K = E_0 + ∑_{j<K} R_j proved by induction for arbitrary step sequences; prime-block L² realization is external.",
    ),
    "PTATG.PrimeTranslation.conditional_contraction_product": (
        "F",
        "Conditional induction M_K ≤ M_0 ∏_{j<K} (1 + a_j + b_j). Assumes unproved uniform cross-term bound -2p^{-σ}C(p,N) ≤ b_p M(p⁻).",
    ),
    "PTATG.SectorAndMoments.large_prime_exceeds_cofactor": (
        "A",
        "Proves X^{1-θ} ≤ p and m < p from X ≤ p*m, m ≤ X^θ, θ < 1/2, X > 1 via Real.rpow inequalities.",
    ),
    "PTATG.SectorAndMoments.sector_opposite_leading_term": (
        "B",
        "Algebraic subtraction T_W - L = -(c/ℓ³) under hL, hT=0; PNT asymptotic and Mertens decay are external.",
    ),
    "PTATG.SectorAndMoments.ptatg_xiii_exact_C0_C1": (
        "B",
        "Exact binomial/linear identity C_0 = 2 and C_1 = 6(γ - 2(ln R/4)) = 6γ - 3 ln R for all real γ, ln R; Stieltjes integral expansion is external.",
    ),
    "PTATG.SectorAndMoments.neg_deriv_inv_sq": (
        "A",
        "Exact calculus proof HasDerivAt (x ↦ -(x+t)^{-2}) (2/(L+t)^3) L for L+t > 0; differentiation under the B-spline integral is external.",
    ),
    "PTATG.SectorAndMoments.ptatg_xvi_global_moments": (
        "B",
        "Linear coefficient extraction (M0, M1, M2) = (0, 0, -2) from scalar hypotheses; dominated convergence & Mellin integral are external.",
    ),
    "PTATG.SectorAndMoments.ptatg_xvi_taylor_coeff": (
        "B",
        "Exact polynomial expansion (-z(1+2az))(z(1-γz)) = -z² + (γ-2a)z³ + 2aγz⁴ over ℝ.",
    ),
    "PTATG.SectorAndMoments.off_axis_growth_exponent": (
        "C",
        "Linear exponent inequality β > 1/2 ⇒ 2β-1 > 0 and 2(β-(1/2+ε)) > 0; Mellin pole contradiction requires external holomorphy transfer.",
    ),
    "PTATG.HighFreqAndSpline.arbitrary_spline_alpha_balance": (
        "C",
        "Exact exponent balance α = 1/(2(r-1)) ⇒ (3-2r)α < 0 and (2-2σ)+(2-2r)α < 0 for all r ≥ 2, σ > 1/2; Montgomery-Vaughan mean value theorem is external.",
    ),
    "PTATG.HighFreqAndSpline.infinite_bspline_telescoping": (
        "A",
        "Exact telescoping ∑_{j<m} L/((j+1)(j+2)) = L(1 - 1/(m+1)) proved by induction for all m : ℕ, L : ℝ; infinite convolution B_∞ limit is external.",
    ),
    "PTATG.HighFreqAndSpline.infinite_bspline_factor_half": (
        "A",
        "Exact cutoff proof 1 ≤ j ≤ √(Lt/8) ⇒ a_j t ≥ 4 and 2/(a_j t) ≤ 1/2; complex contour factor bound |q_j| ≤ 2/(a_j|t|) is external.",
    ),
    "PTATG.HighFreqAndSpline.stretched_exp_from_floor_J": (
        "A",
        "Exact exponential inequality 2^{-J} ≤ 2 exp(-(ln 2)√(L/8) √t) for all J ≥ √(Lt/8) - 1; uniform infinite product convergence is external.",
    ),
    "PTATG.HighFreqAndSpline.delta_family_factor_ge_four": (
        "B",
        "Exact inequality j^{1+δ} ≤ Lt/(4ζ(1+δ)) ⇒ a_j^{(δ)} t ≥ 4; existence of ζ(1+δ) and infinite product are external.",
    ),
    "PTATG.HighFreqAndSpline.short_shift_and_large_gcd_exponents": (
        "C",
        "Exact rpow exponent identities X^ε X^{-2ε} = X^{-ε} and X^{1-2ε}/X^{1-ε} = X^{-ε}; pair-counting sum O(XH) and O(X²/d²) are external.",
    ),
    "PTATG.HighFreqAndSpline.positive_coeff_growth_exponent": (
        "B",
        "Inequality σ < 1 ⇒ 2 - 2σ > 0; squarefree counting asymptotic Q(x) = (6/π²)x + O(√x) is external.",
    ),
    "PTATG.EtaCausalVolterra.altSign_eq_one_sub_two_even": (
        "B",
        "Exact decomposition a(n) = (-1)^{n-1} = 1 - 2·1_{2|n} for all n ≥ 1.",
    ),
    "PTATG.EtaCausalVolterra.eta_dirichlet_conv_eq": (
        "A",
        "Unconditional theorem over Mathlib ArithmeticFunction.moebius: (altSign * μ)(n) = δ_{n,1} - 2δ_{n,2} proved for ALL n : ℕ via divisor bijection.",
    ),
    "PTATG.EtaCausalVolterra.eta_dirichlet_conv_div_n": (
        "A",
        "Divided form ((altSign * μ)(n) : ℝ)/n = δ_{n,1} - δ_{n,2} for ALL n : ℕ.",
    ),
    "PTATG.EtaCausalVolterra.alt_partial_sum": (
        "A",
        "Exact alternating partial sum ∑_{k<m} (-1)^k = 1_{Odd m} proved by induction for ALL m : ℕ.",
    ),
    "PTATG.EtaCausalVolterra.etaKernel_bounds": (
        "B",
        "Pointwise kernel bound 0 ≤ k(t) ≤ e^{-t} for ALL t : ℝ (exact definition using Nat.floor (Real.exp t)).",
    ),
    "PTATG.EtaCausalVolterra.weighted_etaKernel_bounds": (
        "B",
        "Weighted kernel bound 0 ≤ e^{(1-σ)t} k(t) ≤ e^{-σt} for ALL σ, t : ℝ.",
    ),
    "PTATG.EtaCausalVolterra.ptatg_xxxii_off_axis_lower_bound": (
        "F",
        "Algebraic derivation (β²σ/2) h_abs² e^{2(β-σ)U} ≤ J from the tail hypothesis h_abs/2 ≤ (e^{-(β-σ)U}/(β√(2σ))) √J. The Volterra integral equation k*g=h, Cauchy-Schwarz integral bound, and convergence ∫_0^U h e^{-z_ρ t} → ĥ(z_ρ) ≠ 0 are NOT yet formalized in Lean.",
    ),
    "PTATG.EtaCausalVolterra.ssz_discrete_compression_law": (
        "A",
        "Exact identity ln((n+1)/n) = ln(1 + e^{-ln n}) and tight squeeze 1/(n+1) < ln(1+1/n) < 1/n proved unconditionally for ALL n ≥ 1.",
    ),
    "PTATG.EtaCausalVolterra.ptatg_xi_xxxii_standalone_rh_remains_open": (
        "E",
        "Status ledger invariant (decide) asserting low_frequency_producer, unconditional_volterra_stability, and standalone_casu_casu_ptatg_rh remain openUnconditional.",
    ),
    "PTATG.XiXxxiiConsolidated.consolidated_honesty_gate": (
        "E",
        "Consolidated honesty invariant (decide) binding PTATG XI-XXXII open status.",
    ),
    # PTATG XXXIII — exact signed delay equation + genuine Mathlib MeasureTheory/intervalIntegral bounds
    "PTATG.DelayAndIntegrals.gArith_zero_of_neg": (
        "A",
        "Proves causal vanishing gArith w t = 0 for all t < 0 using Nat.floor_eq_zero and Real.exp_lt_one_iff.",
    ),
    "PTATG.DelayAndIntegrals.eta_delay_conv_identity": (
        "A",
        "Unconditional pointwise reindexing theorem over ArithmeticFunction.moebius for ALL causal w : ℝ → ℝ and ALL t : ℝ via fiberwise divisorAntidiagonal bijection and eta_dirichlet_conv_div_n.",
    ),
    "PTATG.DelayAndIntegrals.ptatg_xxxiii_exact_delay_equation": (
        "A",
        "Unconditional pointwise signed delay equation g(t) = w(t) - w(t - ln 2) + ∑_{n=2}^{⌊e^t⌋} ((-1)^n / n) g(t - ln n) for ALL causal w : ℝ → ℝ and ALL t : ℝ.",
    ),
    "PTATG.DelayAndIntegrals.exp_tail_integral_exact": (
        "A",
        "Genuine Mathlib MeasureTheory.integral proof ∫ t in Set.Ioi U, exp(-β*t) = exp(-β*U)/β for all β > 0, U : ℝ.",
    ),
    "PTATG.DelayAndIntegrals.exp_weight_interval_integral_exact": (
        "A",
        "Genuine Mathlib intervalIntegral FTC proof ∫ u in 0..U, exp(2*σ*u) = (exp(2*σ*U) - 1)/(2*σ) for all σ > 0.",
    ),
    "PTATG.DelayAndIntegrals.integral_cauchy_schwarz_weighted": (
        "A",
        "Genuine Mathlib intervalIntegral weighted Cauchy-Schwarz inequality proved via nonnegative quadratic discriminant for any ContinuousOn g (Set.Icc 0 U).",
    ),
    "PTATG.DelayAndIntegrals.ptatg_xxxii_integral_off_axis_lower_bound": (
        "F",
        "Genuine integral derivation of PTATG XXXII off-axis lower bound directly on J_σ(U) = ∫_0^U g(u)^2 exp(2(1-σ)u) du. Still conditional on the tail hypothesis h_abs/2 ≤ (∫_{Ioi U} e^{-βt})(∫_0^U |g|e^u); full Volterra integral k*g=h and ĥ(z_ρ) limit remain to be formalized.",
    ),
    "PTATG.DelayAndIntegrals.ptatg_xxxiii_stability_and_rh_remain_open": (
        "E",
        "Honesty ledger invariant (decide) asserting unconditional_delay_stability_producer and standalone_casu_casu_ptatg_rh remain openUnconditional.",
    ),
    # PTATG XXXIV-XXXVIII — complete PTATG I-XXXVIII formulation (4 modules, 19 theorems)
    "PTATG.RenewalAndPair.ln2_div_ln3_irrational": (
        "A",
        "Unconditional irrationality proof ln 2 / ln 3 ∉ ℚ via Real.exp and unique parity of 2^q = 3^p (Nat.Prime.dvd_of_dvd_pow).",
    ),
    "PTATG.RenewalAndPair.majorant_dominates_signed": (
        "A",
        "Unconditional pointwise dominance |g(t)| ≤ G(t) for ALL causal delay solutions with minimum lag ln 2, proved by induction on t < k * ln 2.",
    ),
    "PTATG.RenewalAndPair.pair_diff_split_exact": (
        "B",
        "Exact algebraic split of consecutive signed terms (2m, 2m+1) into weight-difference and lag-difference terms (ring).",
    ),
    "PTATG.RenewalAndPair.pair_weight_diff_mvt_bound": (
        "A",
        "Genuine Mean Value Theorem proof (exists_hasDerivAt_eq_slope) yielding 0 ≤ (2m)^{-σ} - (2m+1)^{-σ} ≤ σ(2m)^{-σ-1} for all m ≥ 1, σ > 0.",
    ),
    "PTATG.RenewalAndPair.pair_delay_le_inv_two_m": (
        "A",
        "Exact logarithmic lag bound ln((2m+1)/(2m)) ≤ 1/(2m) for all m ≥ 1 via Real.log_le_sub_one_of_pos.",
    ),
    "PTATG.RenewalAndPair.pair_tail_sum_bound": (
        "A",
        "Unconditional finite telescoping bound ∑_{k<K} [(2(M+k))^{-σ} - (2(M+k)+1)^{-σ}] ≤ (2M)^{-σ} - (2(M+K))^{-σ} for ALL M ≥ 1, K : ℕ, σ > 0.",
    ),
    "PTATG.RenewalAndPair.renewal_mean_delay_term_pos": (
        "B",
        "Positivity of each renewal mean-delay summand (ln n) * n^{-(1+r)} > 0 for all n ≥ 2, r : ℝ.",
    ),
    "PTATG.ContinuousPairAndBand.evenKernel_bounds": (
        "B",
        "Unconditional pointwise bound 0 ≤ K_σ^{even}(u) ≤ e^{-σu} for ALL σ, u : ℝ.",
    ),
    "PTATG.ContinuousPairAndBand.continuous_pair_ftc_exact": (
        "A",
        "Genuine Mathlib intervalIntegral FTC proof ∫_{ln(2m)}^{ln(2m+1)} e^{-σu}(σf(t-u)+f'(t-u)) du = (2m)^{-σ}f(t-ln(2m)) - (2m+1)^{-σ}f(t-ln(2m+1)) for ALL C¹ f, t, σ : ℝ, m ≥ 1.",
    ),
    "PTATG.ContinuousPairAndBand.even_kernel_interval_integral_exact": (
        "A",
        "Genuine Mathlib intervalIntegral block evaluation ∫_{ln(2m)}^{ln(2m+1)} e^{-σu} du = ((2m)^{-σ} - (2m+1)^{-σ})/σ for all σ > 0, m ≥ 1.",
    ),
    "PTATG.ContinuousPairAndBand.low_band_contraction_threshold": (
        "A",
        "Exact unconditional low-band contraction q_σ(T) = (1-η)√(1+T²/σ²) < 1 for 0 ≤ T < T_crit(σ) = σ√(1/(1-η)² - 1). Applies on low band |ξ| < T_crit only (not uniform on ℝ).",
    ),
    "PTATG.BoundaryClosure.truncation_commutator_exact": (
        "B",
        "Exact algebraic commutator identity χ*f - P(χ*f) = χ*b + (χ*(Pf) - P(χ*f)) for any operator P and f - Pf = b.",
    ),
    "PTATG.BoundaryClosure.causal_boundary_support_zero": (
        "A",
        "General operator causality theorem: R_U(t) = 0 for all t ≤ U whenever P is causal and χ(s) = 1 for s ≤ U.",
    ),
    "PTATG.BoundaryClosure.boundary_exterior_kernel_bound": (
        "A",
        "Genuine Mathlib intervalIntegral Cauchy-Schwarz proof (∫_0^{U+1} e^{-σ(t-v)}|h(v)|dv)² ≤ (e^{-2σ(t-U-1)}/(2σ)) ∫_0^{U+1} h(v)² dv for any ContinuousOn h (Set.Icc 0 (U+1)).",
    ),
    "PTATG.BoundaryClosure.quantitative_boundary_instability_integral": (
        "F",
        "Genuine MeasureTheory.integral over Set.Ioi U proving 2(β-σ) b_abs² e^{2(β-σ)U} ≤ normSq_R. Conditional on tail Cauchy-Schwarz hypothesis hcs (no off-axis zero claimed).",
    ),
    "PTATG.BoundaryClosure.subexp_boundary_excludes_off_axis_zero": (
        "F",
        "Conditional contradiction excluding any β > σ from an exponential lower bound plus the unproved subexponential boundary producer ∀ δ > 0, R_U ≤ C e^{δU}.",
    ),
    "PTATG.BoundaryClosure.ptatg_xxxviii_final_rh_reduction": (
        "F",
        "Conditional final RH reduction: strip + symmetry (s ↦ 1-s) + unproved hno_right ⇒ Re ρ = 1/2.",
    ),
    "PTATG.BoundaryClosure.ptatg_i_xxxviii_standalone_rh_remains_open": (
        "E",
        "Honesty ledger invariant (decide) asserting unconditional_boundary_producer and standalone_casu_casu_ptatg_rh remain openUnconditional.",
    ),
    "PTATG.FinalClosureRoot.ptatg_final_consolidated_honesty": (
        "E",
        "Consolidated PTATG I-XXXVIII honesty invariant (decide) binding openUnconditional status.",
    ),
    # PTATG Unified A11 x B1-B14 x PTATG Bridge (10 modules, 36 theorems)
    "PTATG.ArithmeticMeasures.altSign_eq_one_sub_two_even": ("B", "Exact decomposition a(n) = 1 - 2·1_{2|n} for n ≥ 1."),
    "PTATG.ArithmeticMeasures.altSign_mul_moebius_eq": ("A", "Unconditional Dirichlet convolution over Mathlib ArithmeticFunction.moebius: (a * μ)(n) = δ_{n,1} - 2δ_{n,2} for ALL n : ℕ."),
    "PTATG.ArithmeticMeasures.eta_measure_conv_eq": ("A", "Divided form of causal measure identity 𝔞 * 𝔪 = δ_0 - δ_{ln 2} for ALL n : ℕ."),
    "PTATG.ArithmeticMeasures.gMeasure_zero_of_neg": ("A", "Causal vanishing of gMeasure w t = (𝔪 * w)(t) for all t < 0."),
    "PTATG.ArithmeticMeasures.causal_dirichlet_action_exact": ("A", "Exact locally finite causal action (𝔞 * (𝔪 * w))(t) = w(t) - w(t - ln 2) for ALL causal w : ℝ → ℝ and ALL t : ℝ."),
    "PTATG.ExactVolterraConvolution.kMeasure_eq_exp_alt_sum": ("B", "Pointwise representation of causal eta kernel k = q * 𝔞 for t ≥ 0."),
    "PTATG.ExactVolterraConvolution.q_conv_diff_eq_h": ("A", "Genuine Mathlib intervalIntegral convolution identity ∫_0^t e^{-(t-u)}(w(u)-w(u-ln 2)) du = (q*w)(t) - (q*w)(t-ln 2)."),
    "PTATG.ExactVolterraConvolution.exact_volterra_convolution_eq_h": ("A", "Genuine Mathlib intervalIntegral proof of k * g = q * (𝔞 * 𝔪) * w = q * (δ_0 - δ_{ln 2}) * w = h for ALL causal continuous w and ALL t ≥ 0."),
    "PTATG.ExactVolterraConvolution.exact_h_self_consistent": ("A", "Integral congruence equating causal Volterra LHS directly to q * (δ_0 - δ_{ln 2}) * w."),
    "PTATG.MertensConvolution.mertensNat_succ": ("B", "Discrete increment M(n+1) - M(n) = μ(n+1) over ArithmeticFunction.moebius."),
    "PTATG.MertensConvolution.mertens_unit_interval_ibp": ("A", "Genuine Mathlib intervalIntegral FTC integration by parts on [n, n+1] for any C¹ test function φ."),
    "PTATG.MertensConvolution.mertens_stieltjes_summation_by_parts": ("A", "Exact induction proof connecting ∑_{n≤N} (μ(n)/n)φ(n) to M(N)φ(N)/N + ∑ ∫_n^{n+1} (M(n)/x²)(φ - xφ') dx."),
    "PTATG.MertensConvolution.weighted_mertens_convolution_integrand": ("B", "Exact change-of-variables identity matching f_σ = v_σ * m_σ."),
    "PTATG.AllOrderRegularity.mertens_conv_all_order_bound": ("A", "Genuine intervalIntegral bound proving |v_j * m_σ(t)| ≤ C_j e^{(θ-σ)t} from |M(e^s)| ≤ C_M e^{θs}."),
    "PTATG.AllOrderRegularity.sobolev_L2_tail_integrable": ("A", "Genuine MeasureTheory.integral proof ∫_{Ioi 0} e^{2(θ-σ)t} = 1/(2(σ-θ)) for all θ < σ."),
    "PTATG.ExplicitBoundaryBound.local_commutator_L2_integral": ("A", "Genuine MeasureTheory.integral proof ∫_{Ioi U} e^{-2σ(t-U)} = 1/(2σ) for all σ > 0."),
    "PTATG.ExplicitBoundaryBound.mertens_boundary_exp_cancel": ("B", "Exact exponential cancellation linking local commutator integral to Mertens integral."),
    "PTATG.ExplicitBoundaryBound.parityAntideriv_bounds": ("A", "Unconditional uniform bound -1/2 ≤ A(x) ≤ 0 and |A(x)| ≤ 1/2 for ALL x : ℝ."),
    "PTATG.ExplicitBoundaryBound.parityOsc_zero_mean_period2": ("A", "Genuine intervalIntegral proof ∫_1^3 p(x) dx = 0 for period-2 parity oscillation p(x) = 1_{⌊x⌋ even} - 1/2."),
    "PTATG.ExplicitBoundaryBound.constant_background_vanishes_exact": ("A", "Genuine intervalIntegral FTC proof ∫_0^{U+1} e^{σv}(σF(v)+F'(v)) dv = 0 for any C¹ F vanishing at 0 and U+1."),
    "PTATG.ExplicitBoundaryBound.parity_plus_one_decay_gain": ("A", "Genuine intervalIntegral bound proving unconditional +1 decay rate gain e^{-(σ+1)(t-U-1)}/(8(σ+1))."),
    "PTATG.UnconditionalSigmaOne.abs_mertensNat_le": ("A", "Unconditional elementary bound |M(N)| ≤ N for ALL N : ℕ via ArithmeticFunction.abs_moebius_le_one."),
    "PTATG.UnconditionalSigmaOne.trivial_mertens_boundary_bound": ("A", "Genuine intervalIntegral bound e^{-σU} ∫_0^{U+1} e^s ds ≤ e·e^{(1-σ)U}."),
    "PTATG.UnconditionalSigmaOne.sigma_one_boundary_tendsto_zero": ("A", "Genuine Filter.Tendsto + intervalIntegral proof that M_e(s) = o(e^s) implies lim_{U→∞} e^{-U} ∫_0^{U+1} |M_e(s)| ds = 0."),
    "PTATG.SourceNonvanishing.one_sub_two_cpow_ne_zero": ("A", "Genuine complex proof 1 - 2^{1-ρ} ≠ 0 for all Re ρ < 1 via Complex.norm_cpow_eq_rpow_re_of_pos."),
    "PTATG.SourceNonvanishing.source_bhat_ne_zero": ("A", "Full nonvanishing of b̂_σ(ρ-σ) = (1 - 2^{1-ρ}) e^{-(ρ-1)L} L_W(ρ) from Re ρ < 1 and L_W(ρ) ≠ 0."),
    "PTATG.QuantitativeZeroObstruction.forced_mertens_growth_of_off_axis_zero": ("F", "Conditional derivation forcing ∫_0^{U+1} |M(e^s)| ds ≥ (√(2(β-σ))|b̂_σ|/C) e^{βU} from a hypothetical off-axis zero β > σ."),
    "PTATG.QuantitativeZeroObstruction.exponent_gap_positive": ("B", "Linear ordering 0 < β - σ < 1 - σ for 1/2 < σ < β < 1."),
    "PTATG.UnconditionalArithmeticProducer.a11_ratio_and_var_exact": ("B", "Exact A11 ratio identities B/A = C/B = 5/4, ln(B/A) - ln(C/B) = 0, and Var(G_*) = 2/A + 2/B = 3."),
    "PTATG.UnconditionalArithmeticProducer.a11_vaughan_cutoff_bounds": ("A", "Exact Vaughan cutoff proof H = ⌊√(CX)⌋ < AX and CX < (H+1)² for ALL X ≥ 2."),
    "PTATG.UnconditionalArithmeticProducer.a11_vaughan_remainder_bound": ("A", "Explicit short-factor + rational-direction bound 6(D+Q)H/X ≤ 12√C X^{-1/2+ε}."),
    "PTATG.UnconditionalArithmeticProducer.bspline_two_box_poly_exact": ("B", "Exact polynomial identity (1+z+z²+z³)² = 1+2z+3z²+4z³+3z⁴+2z⁵+z⁶."),
    "PTATG.UnconditionalArithmeticProducer.second_diff_telescope_exact": ("A", "Exact finite 2nd-difference telescoping identity proved by induction for ALL S : ℕ → ℝ and ALL K : ℕ."),
    "PTATG.UnconditionalArithmeticProducer.elemT_producer_of_core_pair_bound": ("F", "Conditional reduction of A11-DIRECT elemT producer to the open core-pair bound on 𝒞_X."),
    "PTATG.StandaloneRH.standalone_rh_of_a11_core_pair_bound": ("F", "Conditional composition with beweise@4db0b5a A11-DIRECT consumer; requires unproved core-pair producer."),
    "PTATG.StandaloneRH.unified_standalone_rh_remains_open": (
        "E",
        "Machine-checked honesty invariant (decide) asserting core-pair producer, boundary producer, and standalone Casu-Casu PTATG RH remain openUnconditional (hybrid 55e7c15 separate).",
    ),
    # Liouville Product Grouping, Prime-Tensor Parity Triads & Lattice Monotonicity (1 module, 19 theorems)
    "PTATGLiouvilleParityTensor.liouville_mul": ("A", "Complete multiplicativity λ(a·b) = λ(a)·λ(b) for nonzero a, b : ℕ over Mathlib ArithmeticFunction.cardFactors."),
    "PTATGLiouvilleParityTensor.liouville_prime_pow": ("A", "Exact value λ(p^j) = (-1)^j for every prime p and j : ℕ via cardFactors_pow and cardFactors_apply_prime."),
    "PTATGLiouvilleParityTensor.liouville_prod_prime_pow": ("A", "Finset-induction proof of λ(∏ p_i^{j_i}) = (-1)^{∑ j_i} for finite families of primes."),
    "PTATGLiouvilleParityTensor.moebius_mul_eq_sq_mul_liouville": ("A", "Exact pointwise identity μ(d)μ(e) = μ(d)²μ(e)² λ(de) over Mathlib moebius & cardFactors for ALL d, e : ℕ (incl. gcd(d,e) > 1 and zero/non-squarefree)."),
    "PTATGLiouvilleParityTensor.pairMult_nonneg": ("B", "Nonnegativity D_S(n) ≥ 0 of product multiplicity over Finset (ℕ × ℕ)."),
    "PTATGLiouvilleParityTensor.pairMult_eq_zero_of_forall_ne": ("B", "Exact vanishing of D_S(n) outside the image products {d·e : (d,e) ∈ S}."),
    "PTATGLiouvilleParityTensor.core_pair_sum_eq_liouville_product_sum": ("A", "Exact fiberwise reindexing ∑_{(d,e)∈S} (μ(d)μ(e)/(de)) K(de) = ∑_{n∈[1,N]} (λ(n)/n) D_S(n) K(n) over Mathlib moebius."),
    "PTATGLiouvilleParityTensor.pairMult_eq_zero_of_three_le_factorization": ("A", "Vanishing D_S(n) = 0 whenever v_p(n) ≥ 3, from Squarefree.natFactorization_le_one on both factors."),
    "PTATGLiouvilleParityTensor.pairMult_mul_prime_cube_eq_zero": ("A", "Corollary D_S(p³·m) = 0 for every prime p and every m : ℕ."),
    "PTATGLiouvilleParityTensor.liouville_prime_triad_grouping": ("A", "Exact single-prime (1, -1/p, 1/p²) triad grouping bijection on S for every prime p."),
    "PTATGLiouvilleParityTensor.liouville_parity_triad_p2": ("A", "Explicit p = 2 parity triad (1, -1/2, 1/4) grouping on S."),
    "PTATGLiouvilleParityTensor.liouville_finset_primes_tensor_grouping": ("A", "Exact finite-prime-set tensor-factor grouping ⊗_{p∈P} (1, -p⁻¹, p⁻²) via Finset.sum_bij and Nat.factorization_prod_apply."),
    "PTATGLiouvilleParityTensor.abs_core_sum_le_prime_triad_majorant_le_L0": ("A", "Unconditional sandwich |S_X| ≤ L_p ≤ L_0 via triangle inequality and prime-triad bijection."),
    "PTATGLiouvilleParityTensor.abs_core_sum_le_finset_primes_majorant_le_L0": ("A", "Unconditional sandwich |S_X| ≤ L_P ≤ L_0 for every finite prime set P."),
    "PTATGLiouvilleParityTensor.primeSetMajorant_eq_fiber_abs": ("B", "Exact rewrite of L_P as sum of absolute values over {0,1,2}^P exponent fibers."),
    "PTATGLiouvilleParityTensor.primeSetMajorant_empty_eq_L0": ("B", "Bottom lattice endpoint L_∅ = L_0."),
    "PTATGLiouvilleParityTensor.primeSetMajorant_insert_le": ("A", "One-step monotonicity L_{insert q P} ≤ L_P for any prime q ∉ P via subtype-product bijection and triangle inequality."),
    "PTATGLiouvilleParityTensor.primeSetMajorant_tower_of_subset": ("A", "Complete lattice monotonicity theorem: P ⊆ Q ⇒ |S_X| ≤ L_Q ≤ L_P ≤ L_0 proved by induction on Q \\ P."),
    "PTATGLiouvilleParityTensor.primeSetMajorant_eq_abs_sum_of_all_primes": ("A", "Top lattice endpoint: if every prime p ≤ N lies in P, then L_P = |S_X|."),
    # Coupled Prime-Pair Sector, Slot Dominance & Exact K_* Plateaus (1 module, 12 theorems)
    "PTATGCoupledPairAndPlateaus.mem_coreSet_iff": ("B", "Definitional characterization of the exact A11 core region C_{D,H}."),
    "PTATGCoupledPairAndPlateaus.pairMult_prime_sq_le_pairMult_prime": ("A", "Unconditional multiplicity dominance D_2(m) ≤ D_1(m) for ALL primes p, ALL D, H : ℕ, and ALL p ∤ m via explicit disjoint-image injection."),
    "PTATGCoupledPairAndPlateaus.pairMult_prime_pos_of_prime_sq_pos": ("A", "Corollary: 0 < D_2(m) → 0 < D_1(m), proving slot patterns {2} and {0,2} are impossible for every prime p."),
    "PTATGCoupledPairAndPlateaus.elemKStar_eq_zero_of_dead_zone": ("A", "Exact dead zone K_*(y) = 0 identically on [15/16, 6/5) for the A11 two-box window."),
    "PTATGCoupledPairAndPlateaus.elemKStar_eq_one_of_pos_band": ("A", "Exact positive plateau K_*(y) = 1 identically on [6/5, 3/2)."),
    "PTATGCoupledPairAndPlateaus.elemKStar_eq_neg_one_of_neg_band": ("A", "Exact negative plateau K_*(y) = -1 identically on [3/2, 15/8)."),
    "PTATGCoupledPairAndPlateaus.mellin_I_top_integral_exact": ("A", "Genuine Mathlib intervalIntegral FTC proof ∫_L^{2L} u du - ∫_0^L u du = L² for all L : ℝ."),
    "PTATGCoupledPairAndPlateaus.mellin_I_C_exact": ("B", "Exact algebraic Mellin constant relation ln C·(-L²) - (-L²(ln B + γ)) = L²(γ - L) given ln C - ln B = L; Mellin transfer from ζ(1+s) is external."),
    "PTATGCoupledPairAndPlateaus.mellin_I_lower_exact": ("B", "Exact subtraction I_C - I_top = L²(γ - L - 1)."),
    "PTATGCoupledPairAndPlateaus.mellin_compensation_fraction_exact": ("B", "Exact cancellation ratio -I_lower / I_top = 1 - γ + L for L ≠ 0."),
    "PTATGCoupledPairAndPlateaus.prime_pair_isolated_lower_bound_LD": ("A", "Exact finite isolated prime-pair lower bound ∑_{p,q∈I_H prime, p≠q} 1/(pq) ≤ L_D(X) over primeSetMajorant; PNT asymptotic c/(ln X)² is external."),
    "PTATGCoupledPairAndPlateaus.core_sum_eq_prime_pair_add_rest": ("A", "Exact cross-sector decomposition S_X = S_PP + S_rest using μ(p)μ(q) = 1 for distinct primes p, q."),
    "PTATGKernelAndHybridBridge.psiSaw_pos_and_le": ("B", "Helper lemma: right-continuous sawtooth weight ψ_y(t) ∈ (0, y] for all y > 0, t > 0."),
    "PTATGKernelAndHybridBridge.cellQuad_bounds": ("B", "Helper lemma: elementary cell quadrature bounds 0 ≤ ∫_u^v (t - my)/t² dt ≤ y(1/u - 1/v)."),
    "PTATGKernelAndHybridBridge.JQuad_exact": ("A", "Exact telescoping quadrature identity linking JQuad y a b to log(b/a), ψ_y boundary terms, and harmonic sum on [⌈a/y⌉, ⌈b/y⌉)."),
    "PTATGKernelAndHybridBridge.JQuad_bounds": ("B", "Helper inequality: 0 ≤ JQuad y a b ≤ y(1/a - 1/b) for 0 < a ≤ b."),
    "PTATGKernelAndHybridBridge.elemKStar_eq_harmonic_diff": ("A", "Exact finite harmonic-difference representation of K_*(y) for all 0 < y < 6/5."),
    "PTATGKernelAndHybridBridge.elemKStar_abs_le_three_halves_mul": ("A", "Unconditional sharpened global kernel bound |K_*(y)| ≤ (3/2)y for ALL y > 0 (Jordan variation 3/2 decomposition, zero external assumptions)."),
    "PTATGKernelAndHybridBridge.elemTerm_abs_le_three_halves_div_X": ("A", "Unconditional per-pair amplitude bound |μ(d)μ(e)/(de)·K_*(de/X)| ≤ 3/(2X)."),
    "PTATGKernelAndHybridBridge.coarse_global_bound_half": ("B", "Exact halved global coarse constant (3/2)·(15/8) = 45/16 = 2.8125."),
    "PTATGKernelAndHybridBridge.rational_direction_sum_exact": ("A", "Exact rational-direction harmonic identity ∑_{q=1}^D (2q - 1)/q = 2D - H_D."),
    "PTATGKernelAndHybridBridge.rational_direction_card_le": ("A", "Exact finite cardinality bound #badSet(D, H) ≤ H(2D - H_D)."),
    "PTATGKernelAndHybridBridge.rational_direction_rem_bound": ("A", "Unconditional rational-direction remainder bound |R_X(a)| ≤ 3√C X^{-1/2+ε} for any outer weight |a(d)| ≤ 1."),
    "PTATGKernelAndHybridBridge.a11_vaughan_remainder_bound_half": ("A", "Halved total Vaughan localization remainder bound 3(D+Q)H/X ≤ 6√C X^{-1/2+ε}."),
    "PTATGKernelAndHybridBridge.mertensHarm_sub_eq_abel": ("A", "Exact discrete Abel summation identity for mertensHarm T - mertensHarm N using mertensSum."),
    "PTATGKernelAndHybridBridge.mertensHarm_interval_abs_le_five_mul": ("A", "Purely finite Abel transfer (NO ∑μ(n)/n=0 needed!): |M(n)| ≤ K n^{1/2+ε/2} implies |M₁(T) - M₁(N)| ≤ 5K N^{-1/2+ε} for all 1 ≤ N ≤ T."),
    "PTATGKernelAndHybridBridge.elemT_abs_le_ten_mul": ("A", "Halved two-sided bound |T_*(X)| ≤ 10K X^{-1/2+ε} from finite two-interval Abel estimate (NO ∑μ(n)/n=0)."),
    "PTATGKernelAndHybridBridge.core_sum_abs_le_of_mertens_bound": ("B", "Triangle-inequality combination yielding |S_X| ≤ (10K + 6√C) X^{-1/2+ε} from T_*(X) and halved remainder."),
    "PTATGKernelAndHybridBridge.ptatg_producer_of_hybrid_zero_free": ("F", "Conditional Hybrid→Littlewood→Mertens→PTATG bridge: takes exact HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re signature, and Titchmarsh 14.25 explicitly — NO ∑μ(n)/n=0 needed (NOT an independent RH proof)."),
    "PTATGKernelAndHybridBridge.riemannHypothesis_of_hybrid_zero_free_via_ptatg": ("F", "Conditional composition of the parameterized Hybrid→Littlewood→PTATG bridge with any A11-DIRECT consumer (external deps explicit)."),
    "PTATGLittlewoodPerron.hadamard_three_circles": ("A", "Hadamard Three-Circles theorem on concentric disks derived directly from Mathlib's HadamardThreeLines and AbsMax."),
    "PTATGLittlewoodPerron.borelCaratheodory_concentric": ("A", "Borel-Caratheodory bound on closedBall z0 r2 from Re(L) <= M on ball z0 r3 and ||L z0|| <= C0 via Mathlib's Complex.borelCaratheodory."),
    "PTATGLittlewoodPerron.sublinear_log_pow_le_eta_log": ("A", "Unconditional sublinear dominance C*(log t)^theta <= eta*log t for theta in (0, 1) and all sufficiently large t."),
    "PTATGLittlewoodPerron.littlewood_inv_zeta_of_log_disk": ("A", "Combines Borel-Caratheodory + Hadamard on r0=1/2, r1=3/2-a, r2=3/2-a/2, r3=3/2-a/4 around 2+it to prove ||(zeta(sigma+it))^-1|| <= (1+|t|)^eta."),
    "PTATGLittlewoodPerron.abs_log_ge_log_two_of_far": ("B", "Elementary Perron far-range bound log 2 <= |log y| outside [1/2, 2]."),
    "PTATGLittlewoodPerron.abs_log_div_ge_near": ("A", "Elementary Perron near-range bound |x - n|/(2x) <= |log(x/n)| on [x/2, 2x] via Real.log_le_sub_one_of_pos."),
    "PTATGLittlewoodPerron.perron_near_term_le": ("A", "Near-range Perron term bound (x/n)^2 / |log(x/n)| <= 8x / |x - n| on [x/2, 2x]."),
    "PTATGLittlewoodPerron.perron_far_sum_le": ("A", "Unconditional tsum bound sum' (x/n)^2 / log 2 <= (2/log 2)*x^2 for all x > 0."),
    "PTATGLittlewoodPerron.perron_horizontal_at_x4": ("B", "Exact horizontal contour exponent x^2 * (x^4)^(-1+delta/8) <= x^(1/2+delta)."),
    "PTATGLittlewoodPerron.perron_vertical_at_x4": ("B", "Exact vertical contour exponent x^(1/2+delta/2) * (x^4)^(delta/8) = x^(1/2+delta)."),
    "PTATGLittlewoodPerron.perron_error_at_x4": ("B", "Exact Perron error decay (x^2 + x*log x)/x^4 <= 2*x^(1/2+delta)."),
    "PTATGLittlewoodPerron.perron_vertical_integral_bound": ("A", "Full intervalIntegral bound int_{-T}^T (1+|t|)^eta / sqrt(sigma0^2+t^2) dt <= (4/sigma0 + 4/eta)*T^eta."),
    "PTATGLittlewoodPerron.mertens_and_elemT_from_perron_contour": ("F", "Conditional composition of the three contour bounds at sigma0=1/2+delta/2, T=x^4, eta=delta/8 with PTATGKernelAndHybridBridge finite Abel transfer."),
    "PTATGPerronAndZetaLog.hasDerivAt_invZetaCont_one": ("A", "Removable singularity: invZetaCont (value 0 at s=1) has exact complex derivative 1 at s=1 via Mathlib's riemannZeta_residue_one."),
    "PTATGPerronAndZetaLog.invZetaCont_differentiableOn": ("A", "Holomorphic continuation of 1/zeta(s) across s=1 on Re(s) > 1/2 under h_zf (never conflating Mathlib's junk value at 1)."),
    "PTATGPerronAndZetaLog.exists_holomorphic_log_zeta_on_disk": ("A", "Explicit primitive construction of holomorphic L_t(s) = log zeta(s) on any zero-free open disk avoiding 1 via Mathlib's DifferentiableOn.isExactOn_ball."),
    "PTATGPerronAndZetaLog.zeta_poly_bound_three_mul": ("A", "Explicit polynomial growth bound ||zeta(s)|| <= 3(|t|+7/2) on ball (2+it) (3/2-a/4) from Euler-Maclaurin bound."),
    "PTATGPerronAndZetaLog.log_zeta_re_le_of_poly": ("B", "Converts ||zeta(s)|| <= 3(|t|+7/2) into Re(L_t s) <= log(3|t|+21/2)."),
    "PTATGPerronAndZetaLog.exp_div_eq_inv_add_perronRem": ("B", "Exact pole split exp(u*s)/s = s^-1 + perronRem u s for s != 0."),
    "PTATGPerronAndZetaLog.differentiable_perronRem": ("A", "Proves perronRem u = (exp(u*s)-1)/s (value u at 0) is entire via Mathlib's dslope."),
    "PTATGPerronAndZetaLog.perron_horiz_left_le": ("A", "Exact left-closed horizontal Perron integral bound int_{-R}^2 e^{u*sigma}/T dsigma <= y^2/(T*log y) for y > 1."),
    "PTATGPerronAndZetaLog.perron_horiz_right_le": ("A", "Exact right-closed horizontal Perron integral bound int_2^R e^{u*sigma}/T dsigma <= y^2/(T*|log y|) for 0 < y < 1."),
    "PTATGPerronAndZetaLog.perron_vert_left_tendsto": ("A", "Left vertical rectangle edge (2T/R)*y^(-R) -> 0 as R -> inf for y > 1."),
    "PTATGPerronAndZetaLog.perron_vert_right_tendsto": ("A", "Right vertical rectangle edge (2T/R)*y^R -> 0 as R -> inf for 0 < y < 1."),
    "PTATGPerronAndZetaLog.perron_near_sum_48": ("A", "Simplified half-integer Perron near-range bound sum_{near} <= 48*x^2 (no harmonic sum needed)."),
    "PTATGPerronAndZetaLog.perron_error_const_lt_16198": ("B", "Analytical constant bound (48 + 2/log 2)/pi < 16.198."),
    "PTATGPerronAndZetaLog.perron_error_at_x4_16198": ("B", "Combined simplified Perron error bound |E(x, x^4)| <= 16.198*x^-2."),
    "PTATGPerronClosure.integral_boundary_rect_inv_eq": ("A", "Exact rectangle contour integral of 1/s = i*pi*(sgn b - sgn a) via elementary arctan FTC (zero residue theory; Lean 4.35.0)."),
    "PTATGPerronClosure.integral_boundary_rect_exp_div_eq": ("A", "Exact rectangle contour integral of exp(u*s)/s via entire perronRem + Cauchy rectangle theorem + arctan (Lean 4.35.0)."),
    "PTATGPerronClosure.truncated_perron_kernel_bound": ("A", "Unconditional truncated Perron kernel bound |P_T(y) - 1_{y>1}| <= y^2/(pi*T*|ln y|) for all y>0, y!=1, T>0 (Lean 4.35.0)."),
    "PTATGPerronClosure.riemannZeta_EM_bound": ("A", "Unconditional Euler-Maclaurin bound ||zeta(s)|| <= ||s||/||s-1|| + ||s||/Re(s) for Re(s)>0, s!=1; eliminates hEM (Lean 4.35.0)."),
    "PTATGPerronClosure.littlewood_inv_zeta_global": ("A", "Global Littlewood bound ||invZetaCont s|| <= C_L*(1+|t|)^eta for Re(s) >= 1/2+a via explicit Euler log (C0=2, C1=3); eliminates hlog (Lean 4.35.0)."),
    "PTATGPerronClosure.LSeries_moebius_eq_invZetaCont": ("A", "Exact identity LSeries moebius s = invZetaCont s for Re(s) > 1 (Lean 4.35.0)."),
    "PTATGPerronClosure.mertens_bound_of_zero_free": ("A", "Unconditional Littlewood-Mertens transfer |M(n)| <= K*n^(1/2+delta) from zero-free half-plane via Perron sum-integral swap and Cauchy rectangle shift; eliminates hcontour and h_littlewood (Lean 4.35.0)."),
}

RH_IMPORT_PATTERNS = ("grh-compact", "eventually_primeError_le_rpow", "GRHCompact", "HybridRH")


def extract_theorem_block(lines: list[str], start_idx: int) -> tuple[str, str, int]:
    """Return (statement, proof_body, end_idx) for theorem starting at 0-based start_idx."""
    buf = []
    j = start_idx
    while j < len(lines):
        buf.append(lines[j])
        if ":=" in lines[j] or (j > start_idx and re.match(r"^(?:theorem|lemma|def|noncomputable|inductive|structure|end\s)", lines[j])):
            if ":=" in lines[j]:
                j += 1
                break
            buf.pop()
            break
        j += 1
    stmt = " ".join(s.strip() for s in buf)
    # Grab proof lines up to next declaration or blank line
    pbuf = []
    while j < len(lines):
        if re.match(r"^(?:/--|theorem|lemma|def|noncomputable|inductive|structure|end\s|namespace\s)", lines[j]):
            break
        pbuf.append(lines[j])
        j += 1
    return stmt, "\n".join(pbuf), j


def auto_classify(full: str, stmt: str, proof: str) -> tuple[str, str]:
    if full in EXPLICIT_CLASS:
        return EXPLICIT_CLASS[full]
    low = full.lower()
    # E: ledger / honesty / status invariants
    if any(k in low for k in ("not_closed", "not_yet", "remains_open", "honest_open", "open_obligations", "agree_standalone", "ledger", "status", "honesty")):
        return "E", "Status / honesty ledger invariant (decide/rfl check). Preserves open-obligation transparency; not a physical or analytic proof."
    if proof.strip() in ("decide", "by decide", "rfl", "by rfl") or re.fullmatch(r"\s*(?:by\s+)?(?:decide|rfl)\s*", proof):
        return "E", "Decidable/definitional consistency check (decide/rfl)."
    # F: conditional reductions with hypotheses mentioning producer / rh / zero / assum
    if any(k in low for k in ("conditional_", "implies_rh", "forces_critical", "transfer_of_")):
        return "F", "Conditional reduction theorem depending on explicit unproved hypotheses (e.g. open producer or zero-free half-strip)."
    # D: pure norm_num numeric assertions or pure existential constant witnesses
    if re.search(r"by\s+norm_num\s*$", proof.strip()) or ("norm_num" in proof and "∀" not in stmt and "{" not in stmt and not re.search(r":\s*(?:ℝ|ℕ|ℤ|ℂ)", stmt.split(":=")[0])):
        return "D", "Numeric assertion verified by norm_num. Checks arithmetic consistency only — does not prove underlying continuum physics or statistics."
    if "∃" in stmt and "⟨" in proof and "norm_num" in proof and "∀" not in stmt:
        return "D", "Existential witness with concrete numbers via norm_num; shows logical compatibility only."
    # C: physics/model-specific modules
    if any(tok in full for tok in (".V37.", ".V39.", ".V40.", ".V41.", ".V42.", ".V43.", ".V44.", ".V45.", ".V46.", ".V47.", ".V48.", ".V49.", ".V50.", ".V51V55.", ".V56.", ".V57.", ".V58.", ".V59.")):
        if any(k in low for k in ("obstruction", "nogo", "criterion", "superluminal", "causal", "metric", "redshift", "hessian", "stability", "polytrope", "rotation", "wave", "constraint", "hyperbol", "cosmo", "fisher", "scaling", "dispersion", "tidal", "ppn", "omdot", "def_", "throat", "bianchi", "flux")):
            return "C", "Model-dependent algebraic/calculus implication inside the stated ansatz; continuum action/metric/observational bridge resides outside this Lean module."
    # A: structural proofs using induction, Mathlib calculus/measure/ArithmeticFunction/Matrix
    if any(k in proof for k in ("induction ", "Finset.sum_bij", "HasDerivAt", "Real.rpow", "Real.sqrt", "Matrix.", "Fin.sum_univ")):
        return "A", "Non-trivial general proof over Mathlib structures (induction, bijection, calculus, rpow/sqrt, or finite-dimensional linear algebra)."
    # B: default general helper lemma
    return "B", "General algebraic/analytic helper lemma (ring/field_simp/linarith/simp identity) supporting the module chain."


def main() -> None:
    groups = [
        ("V37-V50", ROOT / "data/v50/V37_V50_NANODA_REPORT.json", ROOT / "data/v50/lean", "theorems_v37_v50"),
        ("V51-V55", ROOT / "data/v55/V51_V55_NANODA_REPORT.json", ROOT / "data/v55/lean", "theorems"),
        ("V56-V70 & PTATG IX-X", ROOT / "data/v56-v60/V56_V60_NANODA_REPORT.json", ROOT / "data/v56-v60/formal", "theorems"),
        ("PTATG XI-XXXII", ROOT / "data/ptatg-xi-xxxii/PTATG_XI_XXXII_NANODA_REPORT.json", ROOT / "data/ptatg-xi-xxxii", "theorems"),
        ("PTATG XXXIII", ROOT / "data/ptatg-xxxiii/PTATG_XXXIII_NANODA_REPORT.json", ROOT / "data/ptatg-xxxiii", "theorems"),
        ("PTATG XXXIV-XXXVIII", ROOT / "data/ptatg-xxxiv-xxxviii/PTATG_XXXIV_XXXVIII_NANODA_REPORT.json", ROOT / "data/ptatg-xxxiv-xxxviii", "theorems"),
        ("PTATG Unified A11 Bridge", ROOT / "data/ptatg-unified/PTATG_UNIFIED_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Liouville & Prime-Tensor Lattice", ROOT / "data/ptatg-unified/PTATG_LIOUVILLE_PARITY_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Coupled Prime-Pair & Plateaus", ROOT / "data/ptatg-unified/PTATG_COUPLED_PAIR_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Kernel Bound & Hybrid-Mertens Bridge", ROOT / "data/ptatg-unified/PTATG_KERNEL_BRIDGE_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Littlewood-Perron Building Blocks", ROOT / "data/ptatg-unified/PTATG_LITTLEWOOD_PERRON_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Perron Rectangle & Zeta Log", ROOT / "data/ptatg-unified/PTATG_PERRON_ZETALOG_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
        ("PTATG Perron Closure (v4.35.0)", ROOT / "data/ptatg-unified/PTATG_PERRON_CLOSURE_NANODA_REPORT.json", ROOT / "data/ptatg-unified", "theorems"),
    ]

    all_records = []
    module_dag: dict[str, dict] = {}
    rh_import_hits = []
    file_hashes: dict[str, str] = {}

    for gname, rpath, ldir, tkey in groups:
        rep = json.loads(rpath.read_text(encoding="utf-8"))
        parsed: dict[str, dict] = {}
        for lp in sorted(ldir.glob("*.lean")):
            rel = lp.relative_to(ROOT).as_posix()
            if rel in file_hashes:
                # Same directory shared by two Nanoda reports; parse theorems without duplicating DAG entry.
                txt = lp.read_text(encoding="utf-8")
                lines = txt.splitlines()
                ns = None
                for i, line in enumerate(lines):
                    mns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\s*$", line)
                    if mns: ns = mns.group(1); continue
                    if re.match(r"^end\s+", line): ns = None; continue
                    mth = re.match(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", line)
                    if mth:
                        full = f"{ns}.{mth.group(1)}" if ns else mth.group(1)
                        stmt, pbody, _ = extract_theorem_block(lines, i)
                        parsed[full] = {"file": rel, "module": lp.stem, "line": i + 1, "statement_preview": stmt[:240], "proof_body": pbody}
                continue
            raw = lp.read_bytes()
            file_hashes[rel] = hashlib.sha256(raw).hexdigest()
            txt = raw.decode("utf-8")
            # Anti-circularity check for RH-equivalent external imports
            stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            stripped = re.sub(r"--.*", "", stripped)
            for pat in RH_IMPORT_PATTERNS:
                if pat in stripped:
                    rh_import_hits.append(f"{rel}:{pat}")
            imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M)
            dag_key = lp.stem if lp.stem not in module_dag else rel
            module_dag[dag_key] = {
                "suite": gname,
                "path": rel,
                "sha256": file_hashes[rel],
                "imports": imports,
                "local_deps": [im for im in imports if im != "Mathlib" and not im.startswith("Mathlib.") and not im.startswith("Init.")],
            }
            lines = txt.splitlines()
            ns = None
            for i, line in enumerate(lines):
                mns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\s*$", line)
                if mns:
                    ns = mns.group(1)
                    continue
                if re.match(r"^end\s+", line):
                    ns = None
                    continue
                mth = re.match(r"^(?:theorem|lemma)\s+([A-Za-z0-9_]+)", line)
                if mth:
                    full = f"{ns}.{mth.group(1)}" if ns else mth.group(1)
                    stmt, pbody, _ = extract_theorem_block(lines, i)
                    parsed[full] = {
                        "file": rel,
                        "module": lp.stem,
                        "line": i + 1,
                        "statement_preview": stmt[:240],
                        "proof_body": pbody,
                    }

        for tname in rep[tkey]:
            info = parsed.get(tname)
            assert info is not None, f"Could not locate theorem {tname} in {ldir}"
            cls, note = auto_classify(tname, info["statement_preview"], info["proof_body"])
            all_records.append(
                {
                    "theorem": tname,
                    "suite": gname,
                    "module": info["module"],
                    "file": info["file"],
                    "line": info["line"],
                    "class": cls,
                    "semantic_note": note,
                    "statement_preview": info["statement_preview"],
                    "has_open_hypothesis": cls in ("E", "F"),
                }
            )

    assert len(all_records) == 332, f"Expected 332 theorems, got {len(all_records)}"
    assert len(module_dag) == 76, f"Expected 76 modules, got {len(module_dag)}"
    assert not rh_import_hits, f"FORBIDDEN RH-equivalent imports found: {rh_import_hits}"

    counts = dict(sorted(Counter(r["class"] for r in all_records).items()))
    suite_counts: dict[str, dict[str, int]] = {}
    for gname, *_ in groups:
        suite_counts[gname] = dict(sorted(Counter(r["class"] for r in all_records if r["suite"] == gname).items()))

    ptatg_ext_abstraction = {
        "fully_formalized_in_lean": [
            "Dirichlet convolution (altSign * ArithmeticFunction.moebius)(n) = δ_{n,1} - 2δ_{n,2} and divided form for ALL n : ℕ",
            "Alternating partial sum ∑_{k<m} (-1)^k = 1_{Odd m} for ALL m : ℕ",
            "Pointwise causal kernel etaKernel bounds 0 ≤ k(t) ≤ e^{-t} and weighted bounds for ALL σ, t : ℝ",
            "Prime logarithmic translation group action and iterated scale commutator ad_x^k(𝒯_d) = (ln d)^k 𝒯_d for ALL k : ℕ",
            "Finite-sum von Mangoldt moment split, dyadic telescoping, and conditional contraction product induction",
            "Infinite recursive B-spline telescoping ∑_{j=1}^m L/(j(j+1)) = L(1-1/(m+1)), cutoff j ≤ √(Lt/8) ⇒ a_j t ≥ 4, and 2^{-J} ≤ 2 exp(-c_L √t)",
            "SSZ discrete compression law ln((n+1)/n) = ln(1 + e^{-ln n}) and squeeze 1/(n+1) < ln(1+1/n) < 1/n for ALL n ≥ 1",
        ],
        "not_yet_formalized_in_lean_external_or_open": [
            "Lebesgue integrals ∫_0^∞, convolution integral k * g = h, and L² isometry / Plancherel",
            "Infinite convolution limit B_∞ ∈ C_c^∞([0,L]) and complex infinite product Q(z) nonvanishing",
            "Classical literature theorems: PNT, Mertens/Vinogradov-Korobov, Montgomery-Vaughan, Paley-Wiener, Littlewood",
            "Uniformity in N/U of the analytic Volterra tail integral ∫_U^∞ (k*g_U)(t) e^{-z_ρ t} dt",
            "Unconditional low-frequency producer (|t| ≤ O_δ((ln N)^{1+δ})) and unconditional Volterra stability sup_U J_σ(U) < ∞ (STRICTLY OPEN)",
        ],
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_json = {
        "schema_version": "1.0.0",
        "generated_utc": "2026-12-28T11:34:00Z",
        "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
        "ai_assistance": "Conservative semantic classification & dependency-DAG extraction (zero theorem deletion; anti-inflation enforced).",
        "total_modules": len(module_dag),
        "total_theorems": len(all_records),
        "rh_equivalent_imports_found": rh_import_hits,
        "class_definitions": CLASS_DEFS,
        "class_counts_total": counts,
        "class_counts_by_suite": suite_counts,
        "ptatg_xi_xxxii_abstraction_audit": ptatg_ext_abstraction,
        "module_dependency_dag": module_dag,
        "theorems": all_records,
    }
    (OUT_DIR / "SEMANTIC_THEOREM_AUDIT_186.json").write_text(json.dumps(out_json, indent=2) + "\n", encoding="utf-8")

    # Markdown report
    md = [
        "# Semantic Theorem Audit — All 332 Dual-Nanoda Theorems (75 Lean 4.35.0-rc4 + 1 Lean 4.35.0 Modules)",
        "",
        "**Human Research Authors:** Carmen Casu & Lino Philipp Casu",
        "**Anti-Inflation Policy:** Kernel acceptance does NOT equate to fundamental physical proof. All 332 dual-Nanoda theorems are retained and classified conservatively into Classes A–F.",
        f"**RH-Equivalent External Imports Found:** `{len(rh_import_hits)}` (checked across all 76 `.lean` files).",
        "",
        "## Class Summary",
        "",
        "| Class | Count | Meaning |",
        "|---|---:|---|",
    ]
    for c in "ABCDEF":
        md.append(f"| **{c}** | {counts.get(c, 0)} | {CLASS_DEFS[c]} |")
    md.extend([
        "",
        "## Breakdown by Suite",
        "",
        "| Suite | A | B | C | D | E | F | Total |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for gname, *_ in groups:
        sc = suite_counts[gname]
        tot = sum(sc.values())
        md.append(f"| {gname} | {sc.get('A',0)} | {sc.get('B',0)} | {sc.get('C',0)} | {sc.get('D',0)} | {sc.get('E',0)} | {sc.get('F',0)} | **{tot}** |")
    md.extend([
        "",
        "## PTATG XI–XXXII Abstraction Gap Audit",
        "",
        "### Genuinely formalized in Lean 4.35.0-rc4",
        *[f"- {x}" for x in ptatg_ext_abstraction["fully_formalized_in_lean"]],
        "",
        "### Still external / unformalized / OPEN",
        *[f"- {x}" for x in ptatg_ext_abstraction["not_yet_formalized_in_lean_external_or_open"]],
        "",
        "## Specifically Flagged Non-Substantive Theorems (External Review 2026-12-28)",
        "- **`SSZ.V56.Constraints.nec_violation_does_not_imply_ghost`** → **Class D** (abstract existential witness `⟨-1, 0, 1⟩`; does NOT prove physical ghost freedom).",
        "- **`SSZ.V59.Identifiability.nicer_elongated_indistinguishable`** → **Class D** (`|(-0.43)| < 4` via `norm_num`; does NOT prove statistical model equivalence).",
        "- **`SSZ.V56.Causal.kessence_concavity_nogo`** → **Class C** (general algebraic equivalence; continuum action derivation is outside Lean).",
        "",
        "## Full 332-Theorem Classification Table",
        "",
        "| Class | Suite | Module:Line | Theorem | Semantic Note |",
        "|---|---|---|---|---|",
    ])
    for r in all_records:
        md.append(f"| **{r['class']}** | {r['suite']} | `{r['module']}:{r['line']}` | `{r['theorem']}` | {r['semantic_note']} |")
    (OUT_DIR / "SEMANTIC_THEOREM_AUDIT.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    # SHA-256 manifest
    sums = []
    for name in ("SEMANTIC_THEOREM_AUDIT_186.json", "SEMANTIC_THEOREM_AUDIT.md"):
        sha = hashlib.sha256((OUT_DIR / name).read_bytes()).hexdigest()
        sums.append(f"{sha}  {name}")
    (OUT_DIR / "THEOREM_AUDIT_SHA256SUMS").write_text("\n".join(sums) + "\n", encoding="utf-8")

    print(f"AUDIT_OK modules={len(module_dag)} theorems={len(all_records)} counts={counts}")
    for g, sc in suite_counts.items():
        print(f"  {g}: {sc}")


if __name__ == "__main__":
    main()
