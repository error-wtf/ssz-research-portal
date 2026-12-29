import Mathlib
import ClassicalMertensDVP
import FareyA11MellinObstruction
import A11RegularDoubleCancellation

/-!
# B14WeightedEnergyRH — Exact Weighted `L²` Energy Equivalence for `RiemannHypothesis`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `ClassicalMertensDVP`
+ `FareyA11MellinObstruction` + `A11RegularDoubleCancellation` (and transitive pure-Mathlib
dependencies).
Status label: `EQUIVALENCE` (0 Hybrid imports, 0 `riemannZeta_two`, 0 `hasSum_zeta_two`,
0 `sorry`, 0 extra axioms; **standalone `RiemannHypothesis` remains `STRICTLY OPEN`**).

This module proves the exact mathematical equivalence (B14.12):
`RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤`,
where
`weightedEnergyTfLocal ε := ∫⁻ X in Set.Ioi (0 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)`.

Contents:
1. **Forward direction (`weightedEnergyTf_lt_top_imp_RH`, `EQUIVALENCE`):**
   Finiteness of `weightedEnergyTfLocal ε` for every `ε > 0` implies analytic continuation
   of the Mellin transform of `elemTf` to `{s : ℂ | -1/2 + ε < s.re, s ≠ 0}`, contradicting
   any hypothetical zero `ρ` of `riemannZeta` with `1/2 < ρ.re < 1` (and by the functional
   equation `riemannZeta_one_sub`, any nontrivial zero off the critical line).
2. **Backward direction (`RH_imp_weightedEnergyTf_lt_top`, `EQUIVALENCE`):**
   - Radial primitive of `deriv riemannZeta / riemannZeta` on balls avoiding `s = 1` and zeros,
     matched to the Dirichlet series logarithm `logZetaDirichlet` on `{Re s > 1}`.
   - Elementary `k = 1` Hadamard three-circles theorem on an annulus via maximum modulus
     (`Complex.norm_le_of_forall_mem_frontier_norm_le`).
   - Lindelöf-type bound `‖invZetaCont s‖ ≤ C * (|s.im| + 4) ^ η` for `s.re ≥ σ₀ > 1/2` under RH
     (combining `ClassicalMertensDVP.riemannZeta_EM_bound`,
     `ClassicalMertensDVP.borelCaratheodory_concentric`, and Hadamard three-circles).
   - Truncated Perron formula contour shift to `σ₀ = 1/2 + δ/2` at height `T = x`, yielding
     `|M(y)| ≤ C_M * y ^ (1/2 + δ)` under RH for every `δ ∈ (0, 1/2)`.
   - Transfer through `fareyFSum`, `fareyFLt`, `elemPf`, and `elemQf` to obtain
     `|elemTf X| ≤ C_T * X ^ (-1/2 + δ)` for `X ≥ 1`, hence `weightedEnergyTfLocal ε < ⊤`.
3. **Main equivalence (`riemannHypothesis_iff_weightedEnergyTf_lt_top`, `EQUIVALENCE`):**
   `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤`.
-/

open scoped BigOperators Topology ArithmeticFunction.Moebius
open Finset Real MeasureTheory Filter

set_option autoImplicit false

namespace CasuCasu.B14WeightedEnergyRH

open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11MellinObstruction
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.B13DoubleTailCancellation
open CasuCasu.A11RegularDoubleCancellation
open CasuCasu.ClassicalMertensDVP
open RH.A11.Elem

/-- Weighted `L²` energy of the elementary A11 transfer function `elemTf`:
`I_ε := ∫⁻ X in (0, ∞), X ^ (-2 * ε) * elemTf(X)^2`.
Matches `weightedCollectiveEnergy` identically without importing `B14CollectiveMellinEnergy`. -/
noncomputable abbrev weightedEnergyTfLocal (ε : ℝ) : ENNReal :=
  ∫⁻ X in Set.Ioi (0 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)

/-! ## Section 0: Elementary Analytic & Summability Helpers -/

private lemma abs_moebius_le_one_r (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma norm_moebius_le_one_c (k : ℕ) : ‖((μ k : ℤ) : ℂ)‖ ≤ 1 := by
  rw [show ((μ k : ℤ) : ℂ) = ((μ k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  exact abs_moebius_le_one_r k

private lemma summable_nat_add_two_rpow' {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-σ)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    (Real.summable_nat_rpow_inv.mpr hσ).congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) σ).symm
  exact (summable_nat_add_iff 2).mpr h

private lemma tsum_nat_add_two_rpow_le' {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
  have hsum := summable_nat_add_two_rpow' hσ
  have hstep : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
    intro n
    have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
      rw [Set.uIcc_of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))] at hu
      exact ne_of_gt (lt_of_lt_of_le ha hu.1)
    have hprim : ∀ u ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -(t ^ (1 - σ) / (σ - 1))) (u ^ (-σ)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hu_pos.ne')).div_const (σ - 1)).neg
      refine hd.congr_deriv ?_
      have hne : σ - 1 ≠ 0 := by linarith
      rw [show 1 - σ - 1 = -σ by ring]
      field_simp [hne]; ring
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont.intervalIntegrable
    have hle_int : ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ) := by
      calc ((n + 2 : ℕ) : ℝ) ^ (-σ)
          = ∫ _ in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
            rw [this, one_mul]
        _ ≤ ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), u ^ (-σ) :=
            intervalIntegral.integral_mono_on (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))
              intervalIntegrable_const hcont.intervalIntegrable fun u hu =>
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hu.1) hu.2 (by linarith)
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
    intro N
    have htele : ∑ n ∈ Finset.range N,
        (((n + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1)) =
        (1 : ℝ) ^ (1 - σ) / (σ - 1) - ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) :=
      div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    calc ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℝ) ^ (-σ)
        ≤ ∑ n ∈ Finset.range N,
            (((n + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((n + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1)) :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = 1 / (σ - 1) - ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by rw [htele, Real.one_rpow]
      _ ≤ 1 / (σ - 1) := by linarith
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

private lemma summable_nat_add_one_rpow' {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    (Real.summable_nat_rpow_inv.mpr hσ).congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) σ).symm
  exact (summable_nat_add_iff 1).mpr h

private lemma tsum_nat_add_one_rpow_le' {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  rw [(summable_nat_add_one_rpow' hσ).tsum_eq_zero_add]
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-σ) = 1 := by norm_num
  rw [h0]
  linarith [tsum_nat_add_two_rpow_le' hσ]

private lemma aestronglyMeasurable_ofReal_cpow_on {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : ∀ x ∈ s, 0 < x) (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ w) (volume.restrict s) := by
  have hcont : ContinuousOn (fun x : ℝ => Complex.exp (w * (Real.log x : ℂ))) s := by
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx => (hpos x hx).ne')
  refine (hcont.aestronglyMeasurable hs).congr ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hpos x hx).ne'),
      ← Complex.ofReal_log (hpos x hx).le, mul_comm]

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)]
  rw [Real.log_rpow hx] at h1
  rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith

/-! ## Section 1: Forward Direction (`weightedEnergyTf_lt_top_imp_RH`, `EQUIVALENCE`) -/

private lemma nontrivial_zero_re_mem_Ioo {s : ℂ} (hζ : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hs1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    by_cases hs0 : s = 0
    · subst hs0; rw [riemannZeta_zero] at hζ; norm_num at hζ
    · set w : ℂ := 1 - s
      have hw_re : 1 ≤ w.re := by simp [w]; linarith
      have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
        intro n h
        have := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hw_ne_one : w ≠ 1 := fun h => hs0 (by linear_combination -h)
      have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one
      rw [show (1 : ℂ) - w = s by dsimp [w]; ring, hζ] at hfe
      have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
      have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero
          (by exact_mod_cast Real.pi_pos.ne')))
      have hG_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
      have hζw_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
      have hcos0 : Complex.cos ((Real.pi : ℂ) * w / 2) = 0 := by
        have h1 : (2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            Complex.cos ((Real.pi : ℂ) * w / 2)) * riemannZeta w = 0 := hfe.symm
        have h2 := (mul_eq_zero.mp h1).resolve_right hζw_ne
        have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero h2_ne hpow_ne) hG_ne)
        exact h3
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hw_eq : w = 2 * (k : ℂ) + 1 := by
        have : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
          linear_combination 2 * hk
        exact mul_left_cancel₀ hpi_ne this
      have hs_eq : s = -2 * (k : ℂ) := by dsimp [w] at hw_eq; linear_combination -hw_eq
      have hk_re : (0 : ℝ) ≤ (k : ℝ) := by
        have := congrArg Complex.re hs_eq
        simp [Complex.mul_re] at this
        linarith
      have hk_nonneg : (0 : ℤ) ≤ k := by exact_mod_cast hk_re
      have hk_ne0 : k ≠ 0 := fun h => hs0 (by rw [hs_eq, h]; simp)
      have hk_ge1 : (1 : ℤ) ≤ k := by omega
      refine htriv ⟨(k - 1).toNat, ?_⟩
      have hk_nat : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hk_c : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
        exact_mod_cast hk_nat
      rw [hk_c, hs_eq]; ring
  · by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hζ

private lemma nontrivial_zero_reflect {s : ℂ} (hζ : riemannZeta s = 0)
    (hlo : 0 < s.re) (hhi : s.re < 1) : riemannZeta (1 - s) = 0 := by
  have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hhi; linarith
  rw [riemannZeta_one_sub hne_neg hne1, hζ, mul_zero]

private lemma weightedEnergyTf_tail_integrableOn {ε : ℝ} (hε : weightedEnergyTfLocal ε < ⊤) :
    IntegrableOn (fun x : ℝ => x ^ (-2 * ε) * elemTf x ^ 2) (Set.Ioi (1 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ => x ^ (-2 * ε) * elemTf x ^ 2) :=
    (measurable_id.pow_const (-2 * ε)).mul (elemTf_measurable.pow_const 2)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _) (sq_nonneg _))]
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)) hε

private lemma mellin_elemTf_tail_weighted_integrable {ε : ℝ}
    (hI : IntegrableOn (fun x : ℝ => x ^ (-2 * ε) * elemTf x ^ 2) (Set.Ioi (1 : ℝ)) volume)
    {s : ℂ} (hs : -(1 / 2 : ℝ) + ε < s.re) :
    IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) volume := by
  have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-(2 * (s.re - ε) + 2))) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_on measurableSet_Ioi
        (fun _ h => lt_trans zero_lt_one h) (-s - 1))
  refine Integrable.mono' ((hI.const_mul (1 / 2)).add (hrpow_int.const_mul (1 / 2))) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
  set a : ℝ := x ^ (-ε) * |elemTf x|
  set b : ℝ := x ^ (-(s.re - ε) - 1)
  have hprod : a * b = |elemTf x| * x ^ (-s.re - 1) := by
    dsimp [a, b]
    rw [mul_comm (x ^ (-ε)), mul_assoc, ← Real.rpow_add hx_pos]
    congr 2; ring
  have ha2 : a ^ 2 = x ^ (-2 * ε) * elemTf x ^ 2 := by
    dsimp [a]; rw [mul_pow, sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 2; ring
  have hb2 : b ^ 2 = x ^ (-(2 * (s.re - ε) + 2)) := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  dsimp only [Pi.add_apply]
  rw [← hprod, ← ha2, ← hb2]
  nlinarith [sq_nonneg (a - b)]

private lemma mellin_elemTf_tail_weighted_differentiableOn {ε : ℝ}
    (hI : IntegrableOn (fun x : ℝ => x ^ (-2 * ε) * elemTf x ^ 2) (Set.Ioi (1 : ℝ)) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | -(1 / 2 : ℝ) + ε < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : -(1 / 2 : ℝ) + ε < s₀.re := hs₀
  set δ : ℝ := (s₀.re + 1 / 2 - ε) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgt : -(1 / 2 : ℝ) + ε < (((s₀.re - 2 * δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; dsimp [δ]; linarith
  let bound : ℝ → ℝ := fun x =>
    (1 / δ) * ‖(elemTf x : ℂ) * (x : ℂ) ^ (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1)‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((mellin_elemTf_tail_weighted_integrable hI hgt).norm).const_mul (1 / δ)
  let Φ : ℂ → ℝ → ℂ := fun s x => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s x => -((Real.log x : ℂ) * ((elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)))
  have hF_deriv : HasDerivAt (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), Φ s x)
      (∫ x in Set.Ioi (1 : ℝ), Φ' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun s => ?_
      exact (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_on measurableSet_Ioi
          (fun _ h => lt_trans zero_lt_one h) (-s - 1))
    · exact mellin_elemTf_tail_weighted_integrable hI hs₀_gt
    · have hm_tf : AEStronglyMeasurable (fun x : ℝ => (elemTf x : ℂ)) (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable
      have hm_log : AEStronglyMeasurable (fun x : ℝ => (Real.log x : ℂ)) (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
      exact (hm_log.mul (hm_tf.mul
        (aestronglyMeasurable_ofReal_cpow_on measurableSet_Ioi
          (fun _ h => lt_trans zero_lt_one h) (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs_ball
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hs_re : s₀.re - δ < s.re := by
        have hd : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
        simp only [Complex.sub_re] at this; linarith [(abs_lt.mp this).1]
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := log_le_inv_mul_rpow hx_pos hδ
      dsimp only [Φ', bound]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          show (-s - 1).re = -s.re - 1 by simp,
          show (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1).re = -(s₀.re - 2 * δ) - 1 by simp]
      calc Real.log x * (|elemTf x| * x ^ (-s.re - 1))
          ≤ ((1 / δ) * x ^ δ) * (|elemTf x| * x ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_right hlog_le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx_pos.le _))
        _ = (1 / δ) * (|elemTf x| * x ^ (δ - s.re - 1)) := by
            have hxpow : x ^ δ * x ^ (-s.re - 1) = x ^ (δ - s.re - 1) := by
              rw [← Real.rpow_add hx_pos]; ring_nf
            rw [mul_assoc, mul_left_comm (x ^ δ), hxpow]
        _ ≤ (1 / δ) * (|elemTf x| * x ^ (-(s₀.re - 2 * δ) - 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 := h1.const_cpow (Or.inl (show (x : ℂ) ≠ 0 by exact_mod_cast hx_pos.ne'))
      have h3 := h2.const_mul (elemTf x : ℂ)
      rw [← Complex.ofReal_log hx_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hF_deriv.differentiableAt.differentiableWithinAt

private lemma false_of_weightedEnergyTf_lt_top_of_zero_gt_half
    {ρ : ℂ} (hρ_lo : 1 / 2 < ρ.re) (hρ_hi : ρ.re < 1) (hζρ : riemannZeta ρ = 0)
    (hE : ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤) : False := by
  set ε : ℝ := (ρ.re - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 1 / 2 := by dsimp [ε]; linarith
  have hI := weightedEnergyTf_tail_integrableOn (hE ε hε_pos)
  let U : Set ℂ := {w : ℂ | -(1 / 2 : ℝ) + ε < w.re} \ {0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    have hmem_path : ∀ z ∈ U, JoinedIn U z (1 : ℂ) := by
      intro z ⟨hz_re, hz_ne⟩
      have hz_re' : -(1 / 2 : ℝ) + ε < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 0 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U z w := by
          have hpc := (convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩
          exact (hpc.joinedIn z (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun p hp => by
            rcases hp with ⟨a, b, _, _, hab, rfl⟩
            have hp_re : (a • z + b • w).re = z.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]
              linear_combination z.re * hab
            exact ⟨by change -(1 / 2 : ℝ) + ε < (a • z + b • w).re; linarith,
              fun h => hre_ne (by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
                rwa [hp_re, Complex.zero_re] at this)⟩
        have h2 : JoinedIn U w (1 : ℂ) := by
          have hpc := (convex_segment w (1 : ℂ)).isPathConnected ⟨w, left_mem_segment ℝ w 1⟩
          exact (hpc.joinedIn w (left_mem_segment ℝ w 1) 1 (right_mem_segment ℝ w 1)).mono fun p hp => by
            rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
            have hp_re : (a • w + b • (1 : ℂ)).re = a * z.re + b * 1 := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]; norm_num
            have hp_im : (a • w + b • (1 : ℂ)).im = a := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, w]; norm_num
            refine ⟨?_, ?_⟩
            · change -(1 / 2 : ℝ) + ε < (a • w + b • (1 : ℂ)).re; rw [hp_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · nlinarith
            · intro h
              have hre0 : a * z.re + b * 1 = 0 := by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
                rwa [hp_re, Complex.zero_re] at this
              have him0 : a = 0 := by
                have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
                rwa [hp_im, Complex.zero_im] at this
              rw [him0, show b = 1 by linarith] at hre0; norm_num at hre0
        exact h1.trans h2
      · have hpc := (convex_segment z (1 : ℂ)).isPathConnected ⟨z, left_mem_segment ℝ z 1⟩
        exact (hpc.joinedIn z (left_mem_segment ℝ z 1) 1 (right_mem_segment ℝ z 1)).mono fun p hp => by
          rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
          have hp_re : (a • z + b • (1 : ℂ)).re = a * z.re + b * 1 := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]; norm_num
          have hp_im : (a • z + b • (1 : ℂ)).im = a * z.im := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; norm_num
          refine ⟨?_, ?_⟩
          · change -(1 / 2 : ℝ) + ε < (a • z + b • (1 : ℂ)).re; rw [hp_re]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have : a = 1 := by linarith
              subst this; linarith
            · nlinarith
          · intro h
            have hre0 : a * z.re + b * 1 = 0 := by
              have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
              rwa [hp_re, Complex.zero_re] at this
            have him0 : a * z.im = 0 := by
              have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
              rwa [hp_im, Complex.zero_im] at this
            have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
            rw [ha0, show b = 1 by linarith] at hre0; norm_num at hre0
    have h1in : (1 : ℂ) ∈ U := ⟨by show -(1 / 2 : ℝ) + ε < (1 : ℂ).re; simp; linarith, by norm_num⟩
    exact (show IsPathConnected U from ⟨1, h1in, fun {y} hy => (hmem_path y hy).symm⟩).isConnected.isPreconnected
  let F : ℂ → ℂ := fun w => ∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1)
  let L : ℂ → ℂ := fun w => (F w + mellinElemW w) * riemannZeta (w + 1)
  let R : ℂ → ℂ := fun w => mellinElemW w * riemannZeta (w + 2)
  have hM_diff : DifferentiableOn ℂ mellinElemW {w : ℂ | w ≠ 0} := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    have hcp : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℂ (fun u : ℂ => (r : ℂ) ^ u) w := fun hr =>
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne'))
    have hnum : DifferentiableAt ℂ (fun u : ℂ => 2 * (eB : ℂ) ^ u - (eA : ℂ) ^ u - (eC : ℂ) ^ u) w :=
      (((hcp eB_pos).const_mul 2).sub (hcp eA_pos)).sub (hcp eC_pos)
    exact (hnum.div differentiableAt_id hw0).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hF_d := (mellin_elemTf_tail_weighted_differentiableOn hI).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1)
    have hM_d := hM_diff.differentiableAt (isOpen_ne.mem_nhds hw.2)
    have hw1 : w + 1 ≠ 1 := fun h => hw.2 (Set.mem_singleton_iff.mpr (by linear_combination h))
    have hz_d : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + 1)) w :=
      (differentiableAt_riemannZeta hw1).comp w (differentiableAt_id.add_const 1)
    exact ((hF_d.add hM_d).mul hz_d).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hM_d := hM_diff.differentiableAt (isOpen_ne.mem_nhds hw.2)
    have hw2 : w + 2 ≠ 1 := fun h => by
      have : w = -1 := by linear_combination h
      have hr : -(1 / 2 : ℝ) + ε < w.re := hw.1
      rw [this, Complex.neg_re, Complex.one_re] at hr; linarith
    have hz_d : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + 2)) w :=
      (differentiableAt_riemannZeta hw2).comp w (differentiableAt_id.add_const 2)
    exact (hM_d.mul hz_d).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ U := ⟨by show -(1 / 2 : ℝ) + ε < (1 : ℂ).re; simp; linarith, by norm_num⟩
  have hev : L =ᶠ[𝓝 (1 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re : 0 < w.re := by
      have hd : ‖w - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - 1)).trans_lt hd
      simp only [Complex.sub_re, Complex.one_re] at this; linarith [(abs_lt.mp this).1]
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
    have hzw : riemannZeta (w + 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have hsplit_int :
        (∫ x in Set.Ioi (0 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1)) =
          mellinElemW w + F w := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      have hi1 : IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
          (Set.Ioc (0 : ℝ) 1) volume := by
        have hcongr : Set.EqOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
            (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1)) (Set.Ioc 0 1) :=
          fun x hx => by dsimp only; rw [elemTf_eq_elemW_inv_on_Ioc hx.1 hx.2]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
        have hsupp : Set.EqOn (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            ((Set.Ioc (1 / eC) (1 / eA)).indicator
              (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1)))
            (Set.Ioc 0 1) := by
          intro x hx
          by_cases hm : x ∈ Set.Ioc (1 / eC) (1 / eA)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]
            have hnot : 1 / x ∉ Set.Ico eA eC := fun hmem => hm
              ⟨(div_lt_iff₀ eC_pos).mpr (by have := (div_lt_iff₀ hx.1).mp hmem.2; linarith),
               (le_div_iff₀ eA_pos).mpr (by have := (le_div_iff₀ hx.1).mp hmem.1; linarith)⟩
            dsimp only; rw [elemW_eq_zero_of_not_mem hnot]; simp
        refine IntegrableOn.congr_fun ?_ hsupp.symm measurableSet_Ioc
        have hbound_I : IntegrableOn (fun _ : ℝ => eC ^ (w.re + 1)) (Set.Ioc (1 / eC) (1 / eA)) volume :=
          integrableOn_const (by simp [Real.volume_Ioc])
        have hmeas_I : AEStronglyMeasurable
            (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            (volume.restrict (Set.Ioc (1 / eC) (1 / eA))) :=
          (Complex.continuous_ofReal.measurable.comp
            (elemW_measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
            (aestronglyMeasurable_ofReal_cpow_on measurableSet_Ioc
              (fun _ ht => lt_trans (div_pos one_pos eC_pos) ht.1) (-w - 1))
        have hdom : IntegrableOn (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            (Set.Ioc (1 / eC) (1 / eA)) volume := by
          refine Integrable.mono' hbound_I hmeas_I ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx_pos : 0 < x := lt_trans (div_pos one_pos eC_pos) hx.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-w - 1).re = -w.re - 1 by simp]
          have hpow : x ^ (-w.re - 1) ≤ (1 / eC) ^ (-w.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos one_pos eC_pos) hx.1.le (by linarith)
          have heq : (1 / eC) ^ (-w.re - 1) = eC ^ (w.re + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, show -w.re - 1 = -(w.re + 1) by ring,
                Real.rpow_neg eC_pos.le, inv_inv]
          calc |elemW (1 / x)| * x ^ (-w.re - 1)
              ≤ 1 * (1 / eC) ^ (-w.re - 1) :=
                mul_le_mul (elemW_abs_le_one _) hpow (Real.rpow_nonneg hx_pos.le _) zero_le_one
            _ = eC ^ (w.re + 1) := by rw [one_mul, heq]
        exact (hdom.integrable_indicator measurableSet_Ioc).integrableOn
      have hi2 : IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
          (Set.Ioi (1 : ℝ)) volume :=
        mellin_elemTf_tail_weighted_integrable hI (by linarith)
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hi1 hi2,
          mellin_elemTf_Ioc_eq_mellinElemW hw0]
    have hmid := mellin_elemTf_eq_mellinElemW_mul_zeta hw_re
    rw [hsplit_int] at hmid
    dsimp only [L, R]
    rw [add_comm (F w) (mellinElemW w), hmid]
    field_simp [hzw]
  have heq_U : Set.EqOn L R U := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h1_mem hev
  -- Direct evaluation at s₀ = ρ - 1 ∈ U yields immediate contradiction!
  set s₀ : ℂ := ρ - 1
  have hs₀_re_gt : -(1 / 2 : ℝ) + ε < s₀.re := by simp [s₀, ε]; linarith
  have hs₀_re_lt : s₀.re < 0 := by simp [s₀]; linarith
  have hs₀_mem : s₀ ∈ U := ⟨hs₀_re_gt, fun h => by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith⟩
  have hL0 : L s₀ = 0 := by
    dsimp [L, s₀]; rw [sub_add_cancel, hζρ, mul_zero]
  have hR_ne : R s₀ ≠ 0 :=
    mul_ne_zero (mellinElemW_ne_zero_of_re_ne_zero hs₀_re_lt.ne)
      (riemannZeta_ne_zero_of_one_le_re (by simp [s₀]; linarith))
  exact hR_ne (by rw [← heq_U hs₀_mem, hL0])

/-- **Forward direction (`EQUIVALENCE`, B14.12 ⇒):**
If `weightedEnergyTfLocal ε < ⊤` for every `ε > 0`, then `RiemannHypothesis` holds.
(Standalone `RiemannHypothesis` remains `STRICTLY OPEN`.) -/
theorem weightedEnergyTf_lt_top_imp_RH
    (hE : ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤) :
    RiemannHypothesis := by
  intro s hζ htriv hs1
  obtain ⟨hlo, hhi⟩ := nontrivial_zero_re_mem_Ioo hζ htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact false_of_weightedEnergyTf_lt_top_of_zero_gt_half (ρ := 1 - s)
      (by simp; linarith) (by simp; linarith) (nontrivial_zero_reflect hζ hlo hhi) hE
  · exact false_of_weightedEnergyTf_lt_top_of_zero_gt_half hgt hhi hζ hE

/-! ## Section 2: Complex-Analytic Tools (Hadamard Three-Circles, Radial Primitive, `log ζ`) -/

/-- **Hadamard three-circles inequality (`k = 1` annulus version)** via maximum modulus on
`{z | r₁ < ‖z - c‖ < r₃}` applied to `f z / (z - c) ^ m` with `m = ⌈log(M₃/M₁) / log(r₃/r₁)⌉₊`. -/
private theorem hadamard_three_circles_annulus {f : ℂ → ℂ} {c : ℂ}
    {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hM₁ : 0 < M₁) (hM₁₃ : M₁ ≤ M₃)
    (hf : DifferentiableOn ℂ f {z : ℂ | r₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₃})
    (hb₁ : ∀ z : ℂ, ‖z - c‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z : ℂ, ‖z - c‖ = r₃ → ‖f z‖ ≤ M₃) :
    let θ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    ∀ z : ℂ, ‖z - c‖ = r₂ → ‖f z‖ ≤ (r₂ / r₁) * M₁ ^ (1 - θ) * M₃ ^ θ := by
  intro θ z hz
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
  have hlog31 : 0 < Real.log (r₃ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr (lt_trans hr₁₂ hr₂₃))
  have hlog21 : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hlogM : 0 ≤ Real.log (M₃ / M₁) := Real.log_nonneg ((one_le_div hM₁).mpr hM₁₃)
  set α : ℝ := Real.log (M₃ / M₁) / Real.log (r₃ / r₁)
  have hα_nn : 0 ≤ α := div_nonneg hlogM hlog31.le
  set m : ℕ := ⌈α⌉₊
  have hm_ge : α ≤ (m : ℝ) := Nat.le_ceil α
  have hm_lt : (m : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_nn
  let A : Set ℂ := {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₃}
  have hA_bdd : Bornology.IsBounded A := by
    refine (Metric.isBounded_ball (x := c) (r := r₃)).subset fun w hw => ?_
    simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hcl_sub : closure A ⊆ {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₃} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
  have hfr_sub : frontier A ⊆ {w : ℂ | ‖w - c‖ = r₁ ∨ ‖w - c‖ = r₃} := by
    intro w hw
    have hcl := hcl_sub hw.1
    have hnot_int : w ∉ interior A := hw.2
    rw [hA_open.interior_eq] at hnot_int
    by_contra hneither
    rcases not_or.mp hneither with ⟨h1, h2⟩
    exact hnot_int ⟨lt_of_le_of_ne hcl.1 (Ne.symm h1), lt_of_le_of_ne hcl.2 h2⟩
  let g : ℂ → ℂ := fun w => f w / (w - c) ^ m
  have hg_diff : DifferentiableOn ℂ g (closure A) := by
    refine (hf.mono hcl_sub).div ((differentiableOn_id.sub (differentiableOn_const c)).pow m) ?_
    intro w hw
    have hw_norm : r₁ ≤ ‖w - c‖ := (hcl_sub hw).1
    exact pow_ne_zero m (norm_pos_iff.mp (lt_of_lt_of_le hr₁ hw_norm))
  have hg_dc : DiffContOnCl ℂ g A :=
    ⟨hg_diff.mono subset_closure, hg_diff.continuousOn⟩
  have hM3_le : M₃ / r₃ ^ m ≤ M₁ / r₁ ^ m := by
    have hlog_ineq : Real.log (M₃ / M₁) ≤ Real.log ((r₃ / r₁) ^ m) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog31).mp hm_ge
    have hpow_ge : M₃ / M₁ ≤ (r₃ / r₁) ^ m := by
      have := Real.exp_le_exp.mpr hlog_ineq
      rwa [Real.exp_log (div_pos (lt_of_lt_of_le hM₁ hM₁₃) hM₁),
           Real.exp_log (pow_pos (div_pos hr₃ hr₁) m)] at this
    rw [div_pow] at hpow_ge
    have h1 : M₃ * r₁ ^ m ≤ M₁ * r₃ ^ m := by
      have := (div_le_div_iff₀ hM₁ (pow_pos hr₁ m)).mp hpow_ge
      linarith
    exact (div_le_div_iff₀ (pow_pos hr₃ m) (pow_pos hr₁ m)).mpr h1
  have hfr_bd : ∀ w ∈ frontier A, ‖g w‖ ≤ M₁ / r₁ ^ m := by
    intro w hw
    dsimp [g]; rw [norm_div, norm_pow]
    rcases hfr_sub hw with h1 | h3
    · rw [h1]; exact div_le_div_of_nonneg_right (hb₁ w h1) (pow_nonneg hr₁.le m)
    · rw [h3]; exact (div_le_div_of_nonneg_right (hb₃ w h3) (pow_nonneg hr₃.le m)).trans hM3_le
  have hz_cl : z ∈ closure A := subset_closure ⟨by rw [hz]; exact hr₁₂, by rw [hz]; exact hr₂₃⟩
  have hgz := Complex.norm_le_of_forall_mem_frontier_norm_le hA_bdd hg_dc hfr_bd hz_cl
  dsimp [g] at hgz
  rw [norm_div, norm_pow, hz] at hgz
  have hfz : ‖f z‖ ≤ M₁ * (r₂ / r₁) ^ m := by
    have h1 := (div_le_iff₀ (pow_pos hr₂ m)).mp hgz
    rw [div_pow]
    have h2 : M₁ / r₁ ^ m * r₂ ^ m = M₁ * (r₂ ^ m / r₁ ^ m) := by ring
    linarith
  have hpow_bd : (r₂ / r₁) ^ m ≤ (r₂ / r₁) * (r₂ / r₁) ^ α := by
    rw [← Real.rpow_natCast (r₂ / r₁) m]
    calc (r₂ / r₁) ^ (m : ℝ) ≤ (r₂ / r₁) ^ (α + 1) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt ((one_lt_div hr₁).mpr hr₁₂)) hm_lt.le
      _ = (r₂ / r₁) * (r₂ / r₁) ^ α := by
          rw [Real.rpow_add (div_pos hr₂ hr₁), Real.rpow_one, mul_comm]
  have hcross : (r₂ / r₁) ^ α = (M₃ / M₁) ^ θ := by
    rw [Real.rpow_def_of_pos (div_pos hr₂ hr₁),
        Real.rpow_def_of_pos (div_pos (lt_of_lt_of_le hM₁ hM₁₃) hM₁)]
    congr 1; dsimp [α, θ]; ring
  have hM_comb : M₁ * (M₃ / M₁) ^ θ = M₁ ^ (1 - θ) * M₃ ^ θ := by
    rw [Real.div_rpow (lt_of_lt_of_le hM₁ hM₁₃).le hM₁.le,
        Real.rpow_sub hM₁, Real.rpow_one]
    ring
  calc ‖f z‖ ≤ M₁ * (r₂ / r₁) ^ m := hfz
    _ ≤ M₁ * ((r₂ / r₁) * (r₂ / r₁) ^ α) := mul_le_mul_of_nonneg_left hpow_bd hM₁.le
    _ = (r₂ / r₁) * (M₁ * (M₃ / M₁) ^ θ) := by rw [hcross]; ring
    _ = (r₂ / r₁) * M₁ ^ (1 - θ) * M₃ ^ θ := by rw [hM_comb]; ring

/-- Radial primitive of a holomorphic function `g` on an open disk `Metric.ball c R`:
`L(s) := ∫ u in 0..1, (s - c) * g (c + u * (s - c))` satisfies `HasDerivAt L (g s) s` and `L c = 0`. -/
private theorem hasDerivAt_radial_primitive_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball c R)) :
    let L : ℂ → ℂ := fun s => ∫ u in (0 : ℝ)..1, (s - c) * g (c + (u : ℂ) * (s - c))
    L c = 0 ∧ ∀ s ∈ Metric.ball c R, HasDerivAt L (g s) s := by
  intro L
  refine ⟨by simp [L], ?_⟩
  intro s₀ hs₀
  have hs₀_dist : ‖s₀ - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs₀
  set δ : ℝ := (R - ‖s₀ - c‖) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set ρ : ℝ := ‖s₀ - c‖ + δ
  have hρ_lt : ρ < R := by dsimp [ρ, δ]; linarith
  have hcb_sub : Metric.closedBall c ρ ⊆ Metric.ball c R := fun w hw => by
    rw [Metric.mem_ball]; exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hρ_lt
  have hdg : DifferentiableOn ℂ (deriv g) (Metric.ball c R) := hg.deriv Metric.isOpen_ball
  have hcomp_cb : IsCompact (Metric.closedBall c ρ) := isCompact_closedBall c ρ
  obtain ⟨B₁, hB₁⟩ := hcomp_cb.exists_bound_of_continuousOn (hg.continuousOn.mono hcb_sub)
  obtain ⟨B₂, hB₂⟩ := hcomp_cb.exists_bound_of_continuousOn (hdg.continuousOn.mono hcb_sub)
  set B : ℝ := max (max B₁ B₂) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hg_bd : ∀ w ∈ Metric.closedBall c ρ, ‖g w‖ ≤ B := fun w hw =>
    (hB₁ w hw).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdg_bd : ∀ w ∈ Metric.closedBall c ρ, ‖deriv g w‖ ≤ B := fun w hw =>
    (hB₂ w hw).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmem_cb : ∀ s ∈ Metric.ball s₀ δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      c + (u : ℂ) * (s - c) ∈ Metric.closedBall c ρ := by
    intro s hs u hu
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hu.1]
    have hsc : ‖s - c‖ ≤ ρ := by
      have hss : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have htri : ‖s - c‖ ≤ ‖s - s₀‖ + ‖s₀ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (s - s₀) (s₀ - c)
      dsimp [ρ]; linarith
    calc u * ‖s - c‖ ≤ 1 * ρ := mul_le_mul hu.2 hsc (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  let Φ : ℂ → ℝ → ℂ := fun s u => (s - c) * g (c + (u : ℂ) * (s - c))
  let Φ' : ℂ → ℝ → ℂ := fun s u =>
    g (c + (u : ℂ) * (s - c)) + (s - c) * (u : ℂ) * deriv g (c + (u : ℂ) * (s - c))
  have hcont_Φ : ∀ s ∈ Metric.ball s₀ δ, ContinuousOn (Φ s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hlin : Continuous (fun u : ℝ => c + (u : ℂ) * (s - c)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact continuousOn_const.mul ((hg.continuousOn.mono hcb_sub).comp hlin.continuousOn
      fun u hu => hmem_cb s hs u hu)
  have hcont_Φ' : ContinuousOn (Φ' s₀) (Set.Icc (0 : ℝ) 1) := by
    have hlin : Continuous (fun u : ℝ => c + (u : ℂ) * (s₀ - c)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 := (hg.continuousOn.mono hcb_sub).comp hlin.continuousOn
      fun u hu => hmem_cb s₀ (Metric.mem_ball_self hδ) u hu
    have h2 := (hdg.continuousOn.mono hcb_sub).comp hlin.continuousOn
      fun u hu => hmem_cb s₀ (Metric.mem_ball_self hδ) u hu
    exact h1.add ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul h2)
  have hderiv_int : HasDerivAt (fun s : ℂ => ∫ u in Set.Ioc (0 : ℝ) 1, Φ s u)
      (∫ u in Set.Ioc (0 : ℝ) 1, Φ' s₀ u) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := fun _ => (1 + R) * B) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
      exact ((hcont_Φ s hs).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
      exact (hcont_Φ s₀ (Metric.mem_ball_self hδ)).integrableOn_Icc
    · exact (hcont_Φ'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s hs
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
      have hw := hmem_cb s hs u huI
      have hsc_le : ‖s - c‖ ≤ R := by
        have hss : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have htri : ‖s - c‖ ≤ ‖s - s₀‖ + ‖s₀ - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (s - s₀) (s₀ - c)
        have hρ_lt' : ‖s₀ - c‖ + δ < R := hρ_lt
        linarith
      dsimp only [Φ']
      calc ‖g (c + (u : ℂ) * (s - c)) + (s - c) * (u : ℂ) * deriv g (c + (u : ℂ) * (s - c))‖
          ≤ ‖g (c + (u : ℂ) * (s - c))‖ + ‖(s - c) * (u : ℂ) * deriv g (c + (u : ℂ) * (s - c))‖ :=
            norm_add_le _ _
        _ = ‖g (c + (u : ℂ) * (s - c))‖ + ‖s - c‖ * u * ‖deriv g (c + (u : ℂ) * (s - c))‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg huI.1]
        _ ≤ B + R * 1 * B :=
            add_le_add (hg_bd _ hw)
              (mul_le_mul (mul_le_mul hsc_le huI.2 huI.1 hR.le) (hdg_bd _ hw)
                (norm_nonneg _) (by positivity))
        _ = (1 + R) * B := by ring
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s hs
      have hw_open : c + (u : ℂ) * (s - c) ∈ Metric.ball c R :=
        hcb_sub (hmem_cb s hs u (Set.Ioc_subset_Icc_self hu))
      have hd_arg : HasDerivAt (fun w : ℂ => c + (u : ℂ) * (w - c)) (u : ℂ) s := by
        simpa using (((hasDerivAt_id s).sub_const c).const_mul (u : ℂ)).const_add c
      have hd_g : HasDerivAt (fun w : ℂ => g (c + (u : ℂ) * (w - c)))
          (deriv g (c + (u : ℂ) * (s - c)) * (u : ℂ)) s :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw_open)).hasDerivAt.comp s hd_arg
      have hd_prod := ((hasDerivAt_id s).sub_const c).mul hd_g
      dsimp only [Φ, Φ']
      refine hd_prod.congr_deriv ?_
      dsimp only [id_eq]; ring
  have hftc : ∫ u in Set.Ioc (0 : ℝ) 1, Φ' s₀ u = g s₀ := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hprim : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * g (c + (t : ℂ) * (s₀ - c))) (Φ' s₀ u) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hw_open : c + (u : ℂ) * (s₀ - c) ∈ Metric.ball c R :=
        hcb_sub (hmem_cb s₀ (Metric.mem_ball_self hδ) u hu)
      have hd_t : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      have hd_arg : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (s₀ - c)) (s₀ - c) u := by
        simpa using (hd_t.mul_const (s₀ - c)).const_add c
      have hd_g : HasDerivAt (fun t : ℝ => g (c + (t : ℂ) * (s₀ - c)))
          (deriv g (c + (u : ℂ) * (s₀ - c)) * (s₀ - c)) u :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw_open)).hasDerivAt.comp u hd_arg
      have hd_prod := hd_t.mul hd_g
      dsimp only [Φ']
      refine hd_prod.congr_deriv ?_; ring
    have hint_Φ' : IntervalIntegrable (Φ' s₀) volume 0 1 :=
      (by rwa [Set.uIcc_of_le zero_le_one] : ContinuousOn (Φ' s₀) (Set.uIcc 0 1)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_Φ']
    simp
  rw [hftc] at hderiv_int
  have hL_eq : L = fun s => ∫ u in Set.Ioc (0 : ℝ) 1, Φ s u := by
    ext s; exact intervalIntegral.integral_of_le zero_le_one
  rwa [hL_eq]

/-- Dirichlet series logarithm of `riemannZeta` on `{Re s > 1}`:
`logZetaDirichlet s = ∑_{n ≥ 2} (Λ(n) / log n) * n^(-s)`. -/
private noncomputable def logZetaDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n ≤ 1 then 0 else
    ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)

private lemma norm_logZetaDirichlet_term_le {n : ℕ} {s : ℂ} :
    ‖(if n ≤ 1 then (0 : ℂ) else
      ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
      if n ≤ 1 then 0 else (n : ℝ) ^ (-s.re) := by
  by_cases hn : n ≤ 1
  · simp [hn]
  · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hcoef_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    have hcoef_le : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
    rw [abs_of_nonneg hcoef_nn, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) hcoef_le

private lemma summable_logZetaDirichlet {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => if n ≤ 1 then (0 : ℂ) else
      ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded ?_ (fun _ => norm_logZetaDirichlet_term_le)
  rw [← summable_nat_add_iff 2]
  exact (summable_nat_add_two_rpow' hs).congr fun n => by
    have : ¬(n + 2 ≤ 1) := by omega
    simp [this]

private lemma norm_logZetaDirichlet_le {s : ℂ} (hs : 1 < s.re) :
    ‖logZetaDirichlet s‖ ≤ 1 / (s.re - 1) := by
  have hsum_dom : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
    rw [← summable_nat_add_iff 2]
    exact (summable_nat_add_two_rpow' hs).congr fun n => by
      have : ¬(n + 2 ≤ 1) := by omega
      simp [this]
  have hsum_n := hsum_dom.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_logZetaDirichlet_term_le)
  calc ‖logZetaDirichlet s‖
      ≤ ∑' n : ℕ, ‖if n ≤ 1 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
        norm_tsum_le_tsum_norm hsum_n
    _ ≤ ∑' n : ℕ, if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-s.re) :=
        hsum_n.tsum_le_tsum (fun _ => norm_logZetaDirichlet_term_le) hsum_dom
    _ = ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s.re) := by
        rw [hsum_dom.tsum_eq_zero_add]
        simp only [show (0 : ℕ) ≤ 1 by omega, ↓reduceIte, zero_add]
        have hs1 := (summable_nat_add_iff 1).mpr hsum_dom
        rw [hs1.tsum_eq_zero_add]
        simp only [show (0 + 1 : ℕ) ≤ 1 by omega, ↓reduceIte, zero_add]
        exact tsum_congr fun n => by
          have : ¬(n + 1 + 1 ≤ 1) := by omega
          simp [this, add_assoc]
    _ ≤ 1 / (s.re - 1) := tsum_nat_add_two_rpow_le' hs

private lemma hasDerivAt_logZetaDirichlet {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt logZetaDirichlet (deriv riemannZeta s / riemannZeta s) s := by
  set δ : ℝ := (s.re - 1) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t : Set ℂ := {w : ℂ | s.re - δ < w.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have ht_conn : IsPreconnected t :=
    (convex_halfSpace_re_gt (s.re - δ)).isPreconnected
  let g : ℕ → ℂ → ℂ := fun n w => if n ≤ 1 then 0 else
    ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-w)
  let g' : ℕ → ℂ → ℂ := fun n w => if n ≤ 1 then 0 else
    -((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-w)
  let u : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (1 / δ) * (n : ℝ) ^ (-(s.re - 2 * δ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 2]
    exact ((summable_nat_add_two_rpow' (σ := s.re - 2 * δ) (by dsimp [δ]; linarith)).mul_left (1 / δ)).congr
      fun n => by
        have : ¬(n + 2 ≤ 1) := by omega
        simp [u, this]
  have hd_term : ∀ n : ℕ, ∀ w ∈ t, HasDerivAt (g n) (g' n w) w := by
    intro n w _
    by_cases hn : n ≤ 1
    · simp only [g, g', hn, ↓reduceIte]; exact hasDerivAt_const w 0
    · simp only [g, g', hn, ↓reduceIte]
      have hn_gt0 : 0 < n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_gt0
      have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      have hd := ((hasDerivAt_id w).neg.const_cpow (Or.inl (show (n : ℂ) ≠ 0 by exact_mod_cast hn_gt0.ne'))).const_mul
        ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)
      have hlog_c : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      refine hd.congr_deriv ?_
      rw [hlog_c, Complex.ofReal_div]
      change ↑(ArithmeticFunction.vonMangoldt n) / ↑(Real.log ↑n) * ((n : ℂ) ^ (-w) * ↑(Real.log ↑n) * -1) =
        -(↑(ArithmeticFunction.vonMangoldt n)) * (n : ℂ) ^ (-w)
      field_simp [hlog_ne]
  have hbd_term : ∀ n : ℕ, ∀ w ∈ t, ‖g' n w‖ ≤ u n := by
    intro n w hw
    by_cases hn : n ≤ 1
    · simp [g', u, hn]
    · have hn_gt0 : 0 < n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_gt0
      simp only [g', u, hn, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      rw [Complex.norm_natCast_cpow_of_pos hn_gt0, Complex.neg_re]
      have hlog_le : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := log_le_inv_mul_rpow hn_pos hδ
      have hw_re : s.re - δ < w.re := hw
      calc ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-w.re)
          ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-w.re) :=
            mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (Real.rpow_nonneg hn_pos.le _)
        _ ≤ ((1 / δ) * (n : ℝ) ^ δ) * (n : ℝ) ^ (-w.re) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / δ) * (n : ℝ) ^ (δ - w.re) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, sub_eq_add_neg]
        _ ≤ (1 / δ) * (n : ℝ) ^ (-(s.re - 2 * δ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith))
              (by positivity)
  have hs_mem : s ∈ t := by change s.re - δ < s.re; linarith
  have hhd := hasDerivAt_tsum_of_isPreconnected hu_sum ht_open ht_conn hd_term hbd_term
    hs_mem (summable_logZetaDirichlet hs) hs_mem
  have hval : ∑' n : ℕ, g' n s = deriv riemannZeta s / riemannZeta s := by
    have hrew : (fun n : ℕ => g' n s) = fun n : ℕ => -LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) s n := by
      ext n
      by_cases h0 : n = 0
      · simp [g', LSeries.term, h0]
      · by_cases h1 : n = 1
        · simp [g', LSeries.term, h1, ArithmeticFunction.vonMangoldt_apply_one]
        · have hn : ¬(n ≤ 1) := by omega
          simp only [g', LSeries.term, hn, h0, ↓reduceIte, Complex.cpow_neg]
          ring
    rw [hrew, tsum_neg, show (∑' n : ℕ, LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) s n) =
        LSeries (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) s from rfl,
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    ring
  exact hhd.congr_deriv hval

private lemma exp_logZetaDirichlet_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (logZetaDirichlet s) = riemannZeta s := by
  let H : Set ℂ := {w : ℂ | 1 < w.re}
  let h : ℂ → ℂ := fun w => Complex.exp (-logZetaDirichlet w) * riemannZeta w
  have hh_deriv : ∀ w ∈ H, HasDerivAt h 0 w := by
    intro w hw
    have hw1 : w ≠ 1 := fun heq => by change 1 < w.re at hw; rw [heq, Complex.one_re] at hw; linarith
    have hζ_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hw)
    have hL := (hasDerivAt_logZetaDirichlet hw).neg.cexp
    have hZ := (differentiableAt_riemannZeta hw1).hasDerivAt
    refine (hL.mul hZ).congr_deriv ?_
    field_simp [hζ_ne]; ring
  have hconst : ∀ w ∈ H, h w = h s := by
    intro w hw
    exact (convex_halfSpace_re_gt (1 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hh_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hd := (hh_deriv u hu).hasFDerivAt.hasFDerivWithinAt (s := H)
        rw [hd.fderivWithin ((isOpen_lt continuous_const Complex.continuous_re).uniqueDiffWithinAt hu)]
        simp)
      hw hs
  have htend_L : Tendsto (fun σ : ℝ => Complex.exp (-logZetaDirichlet (σ : ℂ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun σ : ℝ => -logZetaDirichlet (σ : ℂ)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hinv : Tendsto (fun σ : ℝ => (1 : ℝ) / (σ + (-1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
      rw [norm_neg]
      simpa [sub_eq_add_neg] using norm_logZetaDirichlet_le (s := (σ : ℂ)) (by simpa using hσ)
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp h0
  have htend_Z : Tendsto (fun σ : ℝ => riemannZeta (σ : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun σ : ℝ => riemannZeta (σ : ℂ) - 1) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hinv : Tendsto (fun σ : ℝ => (1 : ℝ) / (σ + (-1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hinv
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
      have hre : 1 < (σ : ℂ).re := by simpa using hσ
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
      have hsum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (σ : ℂ)) := by
        refine Summable.of_norm_bounded (summable_nat_add_one_rpow' hσ) fun n => ?_
        rw [norm_div, norm_one, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
            one_div, Real.rpow_neg (by positivity)]
      rw [hsum.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, add_sub_cancel_left]
      have hsum2 := (summable_nat_add_iff 1).mpr hsum
      have hdom2 := summable_nat_add_two_rpow' hσ
      have hbd2 : ∀ n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ (σ : ℂ)‖ ≤ ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
        intro n
        rw [norm_div, norm_one, show ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast_cpow_of_pos (by omega), Complex.ofReal_re,
            one_div, Real.rpow_neg (by positivity)]
      have hsn := hdom2.of_nonneg_of_le (fun _ => norm_nonneg _) hbd2
      calc ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ (σ : ℂ)‖
          ≤ ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ (σ : ℂ)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) := hsn.tsum_le_tsum hbd2 hdom2
        _ ≤ 1 / (σ - 1) := tsum_nat_add_two_rpow_le' hσ
        _ = 1 / (σ + -1) := by ring
    simpa using h0.add (tendsto_const_nhds (x := (1 : ℂ)))
  have htend_h : Tendsto (fun σ : ℝ => h (σ : ℂ)) atTop (𝓝 1) := by
    simpa [h] using htend_L.mul htend_Z
  have htend_const : Tendsto (fun σ : ℝ => h (σ : ℂ)) atTop (𝓝 (h s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
      exact (hconst (σ : ℂ) (by simpa [H] using hσ)).symm)
  have hhs : h s = 1 := tendsto_nhds_unique htend_const htend_h
  dsimp [h] at hhs
  have hexp := congrArg (Complex.exp (logZetaDirichlet s) * ·) hhs
  rw [mul_one, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hexp
  exact hexp.symm

/-! ## Section 3: Lindelöf-Type Bound on `1/ζ` Under `RiemannHypothesis` -/

/-- **Conditional Lindelöf-type bound on `invZetaCont` (Titchmarsh Thm 14.2):**
Assuming `RiemannHypothesis`, for any `σ₀ ∈ (1/2, 1)` and `η > 0`, there exists `C > 0` such that
`‖invZetaCont s‖ ≤ C * (|s.im| + 4) ^ η` for all `s : ℂ` with `σ₀ ≤ s.re`. -/
private theorem norm_invZetaCont_le_rpow_of_RH (hRH : RiemannHypothesis)
    {σ₀ η : ℝ} (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖invZetaCont s‖ ≤ C * (|s.im| + 4) ^ η := by
  have hnz_half : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1 hζ
    have hntriv : ¬∃ n : ℕ, w = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      simp [Complex.mul_re] at hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hRH w hζ hntriv hw1]
  -- Compact box [σ₀, 5/4] × [-4, 4]
  let K : Set ℂ := Set.Icc σ₀ (5 / 4 : ℝ) ×ℂ Set.Icc (-4 : ℝ) 4
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hinv_diff : DifferentiableOn ℂ invZetaCont {w : ℂ | 1 / 2 < w.re} :=
    invZetaCont_differentiableOn_of_ne_zero (isOpen_lt continuous_const Complex.continuous_re) hnz_half
  have hK_sub : K ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => lt_of_lt_of_le hσ₀_lo hw.1.1
  obtain ⟨C_cpt, hC_cpt⟩ := hK_comp.exists_bound_of_continuousOn (hinv_diff.continuousOn.mono hK_sub)
  -- Fixed geometric parameters independent of t
  set δ₀ : ℝ := (σ₀ - 1 / 2) / 3
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  set σ₁ : ℝ := 1 / 2 + 2 * δ₀
  set R : ℝ := 3 / 2 - δ₀
  set r₁ : ℝ := 3 / 4
  set r₂ : ℝ := 2 - σ₀
  set r₃ : ℝ := 2 - σ₁
  have hr₁_pos : 0 < r₁ := by norm_num [r₁]
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂₃ : r₂ < r₃ := by dsimp [r₂, r₃, σ₁, δ₀]; linarith
  have hr₃R : r₃ < R := by dsimp [r₃, R, σ₁, δ₀]; linarith
  have hR_pos : 0 < R := by dsimp [R, δ₀]; linarith
  have hR_sub : R - r₃ = δ₀ := by dsimp [R, r₃, σ₁, δ₀]; ring
  set C₁ : ℝ := (5 * r₃ + R) / δ₀
  have hr₃_pos : 0 < r₃ := lt_trans (lt_trans hr₁_pos hr₁₂) hr₂₃
  have hC₁_pos : 0 < C₁ := div_pos (by linarith) hδ₀
  set θ₂ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  have hlog31 : 0 < Real.log (r₃ / r₁) := Real.log_pos ((one_lt_div hr₁_pos).mpr (lt_trans hr₁₂ hr₂₃))
  have hlog21 : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁_pos).mpr hr₁₂)
  have hθ₂_pos : 0 < θ₂ := div_pos hlog21 hlog31
  have hθ₂_lt1 : θ₂ < 1 := (div_lt_one hlog31).mpr
    (Real.log_lt_log (div_pos (lt_trans hr₁_pos hr₁₂) hr₁_pos)
      (div_lt_div_of_pos_right hr₂₃ hr₁_pos))
  set A : ℝ := (r₂ / r₁) * (4 : ℝ) ^ (1 - θ₂) * (max 4 C₁) ^ θ₂
  have hA_pos : 0 < A := by positivity
  set u₀ : ℝ := (A / η) ^ (1 / (1 - θ₂))
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (div_pos hA_pos hη) _
  set B : ℝ := A * u₀ ^ θ₂
  have hB_nn : 0 ≤ B := by positivity
  have hA_young : ∀ u : ℝ, 0 ≤ u → A * u ^ θ₂ ≤ B + η * u := by
    intro u hu
    rcases le_or_gt u u₀ with hle | hgt
    · have : A * u ^ θ₂ ≤ B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hle hθ₂_pos.le) hA_pos.le
      linarith [mul_nonneg hη.le hu]
    · have hu_pos : 0 < u := lt_trans hu₀_pos hgt
      have h1 : A / η ≤ u ^ (1 - θ₂) := by
        have := Real.rpow_le_rpow hu₀_pos.le hgt.le (by linarith : 0 ≤ 1 - θ₂)
        dsimp [u₀] at this
        rwa [← Real.rpow_mul (div_pos hA_pos hη).le,
             one_div_mul_cancel (by linarith : 1 - θ₂ ≠ 0), Real.rpow_one] at this
      have h2 : A ≤ η * u ^ (1 - θ₂) := (div_le_iff₀' hη).mp h1
      have h3 : A * u ^ θ₂ ≤ η * u := by
        calc A * u ^ θ₂ ≤ (η * u ^ (1 - θ₂)) * u ^ θ₂ :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu _)
          _ = η * (u ^ (1 - θ₂) * u ^ θ₂) := by ring
          _ = η * u := by rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
      linarith
  set C : ℝ := max 5 (max (max C_cpt 0) (Real.exp B))
  refine ⟨C, by positivity, ?_⟩
  intro s hs_re
  have hbase_ge1 : 1 ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
  have hpow_ge1 : 1 ≤ (|s.im| + 4) ^ η := Real.one_le_rpow hbase_ge1 hη.le
  by_cases hre_hi : 5 / 4 ≤ s.re
  · have hb := norm_invZetaCont_le_of_re_gt_one (s := s) (by linarith)
    have hinv5 : 1 + 1 / (s.re - 1) ≤ 5 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4)
        (by linarith : (1 / 4 : ℝ) ≤ s.re - 1)
      linarith
    calc ‖invZetaCont s‖ ≤ 5 := hb.trans hinv5
      _ ≤ 5 * (|s.im| + 4) ^ η := le_mul_of_one_le_right (by norm_num) hpow_ge1
      _ ≤ C * (|s.im| + 4) ^ η := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hre_hi
    by_cases him_le : |s.im| ≤ 4
    · have hsK : s ∈ K := ⟨⟨hs_re, hre_hi.le⟩, abs_le.mp him_le⟩
      have hb : ‖invZetaCont s‖ ≤ max C_cpt 0 := (hC_cpt s hsK).trans (le_max_left _ _)
      calc ‖invZetaCont s‖ ≤ max C_cpt 0 := hb
        _ ≤ max C_cpt 0 * (|s.im| + 4) ^ η := le_mul_of_one_le_right (le_max_right _ _) hpow_ge1
        _ ≤ C * (|s.im| + 4) ^ η :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
    · push Not at him_le
      set t : ℝ := s.im
      set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
      have hball_re : ∀ w ∈ Metric.ball c R, 1 / 2 + δ₀ < w.re := by
        intro w hw
        have hd : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := (Complex.abs_re_le_norm (w - c)).trans_lt hd
        simp only [c, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_self, add_zero] at this
        dsimp [R] at this; linarith [(abs_lt.mp this).1]
      have hball_im : ∀ w ∈ Metric.ball c R, 2 < |w.im| := by
        intro w hw
        have hd : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := (Complex.abs_im_le_norm (w - c)).trans_lt hd
        simp only [c, Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          add_zero, zero_add] at this
        have htri : |t| - |w.im| ≤ |w.im - t| := by
          have := abs_sub_abs_le_abs_sub t w.im
          rwa [abs_sub_comm] at this
        dsimp [R] at this; linarith
      have hball_ne1 : ∀ w ∈ Metric.ball c R, w ≠ 1 := fun w hw heq => by
        have := hball_im w hw; rw [heq, Complex.one_im, abs_zero] at this; norm_num at this
      have hball_nz : ∀ w ∈ Metric.ball c R, riemannZeta w ≠ 0 := fun w hw =>
        hnz_half w (by linarith [hball_re w hw]) (hball_ne1 w hw)
      let g : ℂ → ℂ := fun w => deriv riemannZeta w / riemannZeta w
      have hg_diff : DifferentiableOn ℂ g (Metric.ball c R) := by
        intro w hw
        have hzd := (differentiableAt_riemannZeta (hball_ne1 w hw))
        have hdzd := ((show DifferentiableOn ℂ riemannZeta (Metric.ball c R) from
          fun u hu => (differentiableAt_riemannZeta (hball_ne1 u hu)).differentiableWithinAt).deriv
          Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
        exact (hdzd.div hzd (hball_nz w hw)).differentiableWithinAt
      obtain ⟨hP0, hP_deriv⟩ := hasDerivAt_radial_primitive_ball hR_pos hg_diff
      let L : ℂ → ℂ := fun w => logZetaDirichlet c +
        ∫ u in (0 : ℝ)..1, (w - c) * g (c + (u : ℂ) * (w - c))
      have hL_deriv : ∀ w ∈ Metric.ball c R, HasDerivAt L (g w) w := fun w hw => by
        simpa [L] using (hP_deriv w hw).const_add (logZetaDirichlet c)
      have hL_diff : DifferentiableOn ℂ L (Metric.ball c R) := fun w hw =>
        (hL_deriv w hw).differentiableAt.differentiableWithinAt
      have hLc : L c = logZetaDirichlet c := by simp [L]
      -- exp(L w) = riemannZeta w on ball c R
      have hexpL : ∀ w ∈ Metric.ball c R, Complex.exp (L w) = riemannZeta w := by
        let q : ℂ → ℂ := fun w => Complex.exp (-L w) * riemannZeta w
        have hq_d : ∀ w ∈ Metric.ball c R, HasDerivAt q 0 w := fun w hw => by
          have hd1 := (hL_deriv w hw).neg.cexp
          have hd2 := (differentiableAt_riemannZeta (hball_ne1 w hw)).hasDerivAt
          refine (hd1.mul hd2).congr_deriv ?_
          dsimp [g]; field_simp [hball_nz w hw]; ring
        have hqc : q c = 1 := by
          dsimp [q]; rw [hLc, ← exp_logZetaDirichlet_eq_zeta (s := c) (by simp [c]),
            ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        intro w hw
        have hqw : q w = q c :=
          (convex_ball c R).is_const_of_fderivWithin_eq_zero
            (fun u hu => (hq_d u hu).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              have hd := (hq_d u hu).hasFDerivAt.hasFDerivWithinAt (s := Metric.ball c R)
              rw [hd.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hu)]; simp)
            hw (Metric.mem_ball_self hR_pos)
        rw [hqc] at hqw; dsimp [q] at hqw
        have := congrArg (Complex.exp (L w) * ·) hqw
        rw [mul_one, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at this
        exact this.symm
      -- L w = logZetaDirichlet w on ball c R ∩ {Re w > 1}
      have hL_eq_dir : ∀ w ∈ Metric.ball c R, 1 < w.re → L w = logZetaDirichlet w := by
        let V : Set ℂ := Metric.ball c R ∩ {w : ℂ | 1 < w.re}
        have hV_open : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hV_conv : Convex ℝ V := (convex_ball c R).inter (convex_halfSpace_re_gt 1)
        let d : ℂ → ℂ := fun w => L w - logZetaDirichlet w
        have hd_d : ∀ w ∈ V, HasDerivAt d 0 w := fun w hw => by
          refine ((hL_deriv w hw.1).sub (hasDerivAt_logZetaDirichlet hw.2)).congr_deriv ?_
          dsimp [g]; ring
        have hcV : c ∈ V := ⟨Metric.mem_ball_self hR_pos, by simp [c]⟩
        intro w hw hre
        have hdw : d w = d c :=
          hV_conv.is_const_of_fderivWithin_eq_zero
            (fun u hu => (hd_d u hu).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              have hd := (hd_d u hu).hasFDerivAt.hasFDerivWithinAt (s := V)
              rw [hd.fderivWithin (hV_open.uniqueDiffWithinAt hu)]; simp)
            ⟨hw, hre⟩ hcV
        dsimp [d] at hdw; rw [hLc, sub_self] at hdw
        exact sub_eq_zero.mp hdw
      -- Upper bound on Re (L w) on ball c R
      have hlog_ge1 : 1 ≤ Real.log (|t| + 4) := by
        have h8 : Real.exp 1 ≤ |t| + 4 := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (|t| + 4) := Real.log_le_log (Real.exp_pos 1) h8
      have hre_bd : ∀ w ∈ Metric.ball c R, (L w).re ≤ 2 * Real.log (|t| + 4) := by
        intro w hw
        have hw_re : 1 / 2 < w.re := by linarith [hball_re w hw]
        have hw_norm : ‖w‖ ≤ |t| + 4 := by
          have hd : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hcn : ‖c‖ ≤ 2 + |t| := by
            calc ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = 2 + |t| := by simp [Real.norm_eq_abs]
          have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (w - c) c
          dsimp [R] at hd; linarith
        have hw1_norm : 2 ≤ ‖w - 1‖ :=
          le_trans (hball_im w hw).le (by simpa using Complex.abs_im_le_norm (w - 1))
        have hζ_bd : ‖riemannZeta w‖ ≤ (|t| + 4) ^ 2 := by
          have hem := riemannZeta_EM_bound (by linarith : 0 < w.re) (hball_ne1 w hw)
          have h1 : ‖w‖ / ‖w - 1‖ ≤ (|t| + 4) / 2 :=
            div_le_div₀ (by linarith) hw_norm (by norm_num) hw1_norm
          have h2 : ‖w‖ / w.re ≤ (|t| + 4) / (1 / 2) :=
            div_le_div₀ (by linarith) hw_norm (by norm_num) hw_re.le
          nlinarith
        have hre_eq : (L w).re = Real.log ‖riemannZeta w‖ := by
          rw [← hexpL w hw, Complex.norm_exp, Real.log_exp]
        rw [hre_eq]
        calc Real.log ‖riemannZeta w‖
            ≤ Real.log ((|t| + 4) ^ 2) := Real.log_le_log (norm_pos_iff.mpr (hball_nz w hw)) hζ_bd
          _ = 2 * Real.log (|t| + 4) := by rw [Real.log_pow]; ring
      -- Borel–Carathéodory on closedBall c r₃
      have hLc_bd : ‖L c‖ ≤ 1 := by
        rw [hLc]
        have hc_re : 1 < c.re := by simp [c]
        have h := norm_logZetaDirichlet_le hc_re
        have hcr : c.re = 2 := by simp [c]
        rw [hcr] at h; linarith
      have hbc : ∀ w ∈ Metric.closedBall c r₃, ‖L w‖ ≤ C₁ * Real.log (|t| + 4) := by
        intro w hw
        have h0 := borelCaratheodory_concentric (lt_trans (lt_trans hr₁_pos hr₁₂) hr₂₃) hr₃R
          (by linarith : 0 < 2 * Real.log (|t| + 4)) hL_diff hre_bd hLc_bd w hw
        rw [hR_sub] at h0
        calc ‖L w‖ ≤ 2 * r₃ / δ₀ * (2 * Real.log (|t| + 4)) + (R + r₃) / δ₀ * 1 := h0
          _ ≤ 2 * r₃ / δ₀ * (2 * Real.log (|t| + 4)) + (R + r₃) / δ₀ * Real.log (|t| + 4) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hlog_ge1 (div_nonneg (by linarith) hδ₀.le)) _
          _ = C₁ * Real.log (|t| + 4) := by dsimp [C₁]; ring
      -- Hadamard three-circles on annulus r₁ ≤ ‖w - c‖ ≤ r₃
      set M₃ : ℝ := max 4 (C₁ * Real.log (|t| + 4))
      have hb₁ : ∀ w : ℂ, ‖w - c‖ = r₁ → ‖L w‖ ≤ 4 := by
        intro w hw
        have hw_ball : w ∈ Metric.ball c R := by
          rw [Metric.mem_ball, dist_eq_norm, hw]; exact lt_trans (lt_trans hr₁₂ hr₂₃) hr₃R
        have hw_re : 5 / 4 ≤ w.re := by
          have := (Complex.abs_re_le_norm (w - c)).trans_eq hw
          simp only [c, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_self, add_zero] at this
          dsimp [r₁] at this; linarith [(abs_le.mp this).1]
        rw [hL_eq_dir w hw_ball (by linarith)]
        exact (norm_logZetaDirichlet_le (by linarith)).trans (by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) ≤ w.re - 1)
          linarith)
      have hb₃ : ∀ w : ℂ, ‖w - c‖ = r₃ → ‖L w‖ ≤ M₃ := fun w hw =>
        (hbc w (by rw [Metric.mem_closedBall, dist_eq_norm, hw])).trans (le_max_right _ _)
      have hsc_norm : ‖s - c‖ = 2 - s.re := by
        have : s - c = ((s.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [c, t]
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
      set r : ℝ := 2 - s.re
      have hr₁r : r₁ < r := by dsimp [r₁, r]; linarith
      have hrr₂ : r ≤ r₂ := by dsimp [r, r₂]; linarith
      have hrr₃ : r < r₃ := lt_of_le_of_lt hrr₂ hr₂₃
      have hL_ann : DifferentiableOn ℂ L {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₃} :=
        hL_diff.mono fun w hw => by
          rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hw.2 hr₃R
      have hhtc := hadamard_three_circles_annulus hr₁_pos hr₁r hrr₃
        (by norm_num : (0 : ℝ) < 4) (le_max_left _ _) hL_ann hb₁ hb₃ s hsc_norm
      set θ : ℝ := Real.log (r / r₁) / Real.log (r₃ / r₁)
      have hθ_le : θ ≤ θ₂ :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (lt_trans hr₁_pos hr₁r) hr₁_pos)
            (div_le_div_of_nonneg_right hrr₂ hr₁_pos.le))
          hlog31.le
      have hθ_nn : 0 ≤ θ := div_nonneg (Real.log_nonneg ((one_le_div hr₁_pos).mpr hr₁r.le)) hlog31.le
      have hM₃_le : M₃ ≤ max 4 C₁ * Real.log (|t| + 4) := by
        dsimp [M₃]
        refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        exact le_trans (le_max_left _ _) (le_mul_of_one_le_right (by positivity) hlog_ge1)
      have hLs_bd : ‖L s‖ ≤ B + η * Real.log (|t| + 4) := by
        calc ‖L s‖ ≤ (r / r₁) * (4 : ℝ) ^ (1 - θ) * M₃ ^ θ := hhtc
          _ = (r / r₁) * 4 * (M₃ / 4) ^ θ := by
              rw [Real.div_rpow (by linarith [le_max_left 4 (C₁ * Real.log (|t| + 4))]) (by norm_num),
                  Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]; ring
          _ ≤ (r₂ / r₁) * 4 * (M₃ / 4) ^ θ₂ := by
              have hq_ge1 : 1 ≤ M₃ / 4 := (one_le_div (by norm_num)).mpr (le_max_left _ _)
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrr₂ hr₁_pos.le) (by norm_num))
                (Real.rpow_le_rpow_of_exponent_le hq_ge1 hθ_le) (by positivity) (by positivity)
          _ = (r₂ / r₁) * (4 : ℝ) ^ (1 - θ₂) * M₃ ^ θ₂ := by
              rw [Real.div_rpow (by linarith [le_max_left 4 (C₁ * Real.log (|t| + 4))]) (by norm_num),
                  Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]; ring
          _ ≤ (r₂ / r₁) * (4 : ℝ) ^ (1 - θ₂) * (max 4 C₁ * Real.log (|t| + 4)) ^ θ₂ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith [le_max_left 4 (C₁ * Real.log (|t| + 4))]) hM₃_le hθ₂_pos.le)
                (by positivity)
          _ = A * (Real.log (|t| + 4)) ^ θ₂ := by
              rw [Real.mul_rpow (by positivity) (by linarith)]; dsimp [A]; ring
          _ ≤ B + η * Real.log (|t| + 4) := hA_young _ (by linarith)
      have hs_ball : s ∈ Metric.ball c R := by
        rw [Metric.mem_ball, dist_eq_norm, hsc_norm]; exact lt_of_le_of_lt hrr₂ (lt_trans hr₂₃ hr₃R)
      have hs_ne1 : s ≠ 1 := hball_ne1 s hs_ball
      have hinv_eq : ‖invZetaCont s‖ = Real.exp (-(L s).re) := by
        rw [invZetaCont, ite_eq_right hs_ne1, norm_inv, ← hexpL s hs_ball, Complex.norm_exp, Real.exp_neg]
      calc ‖invZetaCont s‖ = Real.exp (-(L s).re) := hinv_eq
        _ ≤ Real.exp ‖L s‖ := Real.exp_le_exp.mpr (by linarith [neg_le_abs (L s).re, Complex.abs_re_le_norm (L s)])
        _ ≤ Real.exp (B + η * Real.log (|t| + 4)) := Real.exp_le_exp.mpr hLs_bd
        _ = Real.exp B * (|t| + 4) ^ η := by
            rw [Real.exp_add, mul_comm η, ← Real.rpow_def_of_pos (by linarith : 0 < |t| + 4)]
        _ ≤ C * (|t| + 4) ^ η :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)

/-! ## Section 4: Truncated Perron Formula Under `RiemannHypothesis` (`M(y) = O_δ(y^{1/2+δ})`) -/

private lemma harmonic_sum_le_log : ∀ M : ℕ, 1 ≤ M →
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsplit : ∑ j ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) + 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; ring
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
        rw [Real.log_div hk_pos.ne' (by positivity)] at h
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      rw [hsplit]; linarith [ih hk1]

private lemma abs_log_ge_log_two_of_far' {y : ℝ} (hy : 0 < y) (hfar : y < 1 / 2 ∨ 2 < y) :
    Real.log 2 ≤ |Real.log y| := by
  rcases hfar with hlo | hhi
  · rw [abs_of_neg (Real.log_neg hy (by linarith))]
    have := Real.log_le_log hy hlo.le
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at this; linarith
  · rw [abs_of_pos (Real.log_pos (by linarith))]
    exact Real.log_le_log (by norm_num) hhi.le

private lemma abs_log_div_ge_near' {x n : ℝ} (hx : 0 < x) (hlo : x / 2 ≤ n) (hhi : n ≤ 2 * x) :
    |x - n| / (2 * x) ≤ |Real.log (x / n)| := by
  have hn : 0 < n := by linarith
  rcases le_or_gt n x with hle | hgt
  · have h1 : 1 ≤ x / n := (one_le_div hn).mpr hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (Real.log_nonneg h1)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn hx)
    nth_rw 1 [show n / x = (x / n)⁻¹ by field_simp] at hlog
    rw [Real.log_inv] at hlog
    have hstep : (x - n) / x ≤ Real.log (x / n) := by
      have heq : 1 - n / x = (x - n) / x := by field_simp [hx.ne']
      rw [← heq]; linarith [hlog]
    calc (x - n) / (2 * x) ≤ (x - n) / x :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hx (by linarith)
      _ ≤ Real.log (x / n) := hstep
  · have h1 : x / n < 1 := (div_lt_one hn).mpr hgt
    rw [abs_of_neg (sub_neg.mpr hgt), abs_of_neg (Real.log_neg (div_pos hx hn) h1)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hn)
    have hstep : (n - x) / n ≤ -Real.log (x / n) := by
      have : 1 - x / n = (n - x) / n := by field_simp [hn.ne']
      linarith
    calc -(x - n) / (2 * x) = (n - x) / (2 * x) := by ring
      _ ≤ (n - x) / n := div_le_div_of_nonneg_left (by linarith) hn hhi
      _ ≤ -Real.log (x / n) := hstep

private lemma perron_near_sum_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter
      (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
    ∑ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| ≤ 96 * x * (1 + Real.log x) := by
  intro x near
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_ge : (3 : ℝ) / 2 ≤ x := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [x]; linarith
  have hterm : ∀ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| ≤ 8 * x / |x - (n : ℝ)| := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [hmem.1]
    have hgap_pos : 0 < |x - (n : ℝ)| := by
      rcases le_or_gt n N with hle | hgt
      · have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by dsimp [x]; linarith)]; dsimp [x]; linarith
      · have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by dsimp [x]; linarith)]; dsimp [x]; linarith
    have hpow : (x / (n : ℝ)) ^ c ≤ 4 := by
      have hdiv_le2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith [hmem.1])
      calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
            Real.rpow_le_rpow (div_pos hx_pos hn_pos).le hdiv_le2 (by linarith)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
        _ = 4 := by norm_num
    have hlog := abs_log_div_ge_near' hx_pos hmem.1 hmem.2
    calc (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))|
        ≤ 4 / (|x - (n : ℝ)| / (2 * x)) :=
          div_le_div₀ (by norm_num) hpow (div_pos hgap_pos (by positivity)) hlog
      _ = 8 * x / |x - (n : ℝ)| := by field_simp [hx_pos.ne', hgap_pos.ne']; ring
  have hlow : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 / ((N + 1 - n : ℕ) : ℝ) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have h1 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      rw [abs_of_nonneg (by dsimp [x]; linarith)]
      have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hden : ((N : ℝ) + 1 - (n : ℝ)) / 2 ≤ x - (n : ℝ) := by dsimp [x]; linarith
      calc (1 : ℝ) / (x - (n : ℝ)) ≤ 1 / (((N : ℝ) + 1 - (n : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
        _ = 2 / ((N : ℝ) + 1 - (n : ℝ)) := by field_simp
    have hbij : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N + 1 - n : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) :=
      Finset.sum_nbij' (fun n => N + 1 - n) (fun j => N + 1 - j)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun n hn => by simp only [Finset.mem_Icc] at hn; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
        (fun _ _ => rfl)
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 N, 2 / ((N + 1 - n : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N + 1 - n : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by rw [hbij]
      _ ≤ 2 * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log N hN) (by norm_num)
      _ ≤ 2 * (1 + Real.log x) := by
          linarith [Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith : (N : ℝ) ≤ x)]
  have hhigh : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 4 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 2 / ((n - N : ℕ) : ℝ) := by
      intro n hn
      have hnlo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnlo
      rw [abs_of_nonpos (by dsimp [x]; linarith)]
      have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hcast]
      have hden : ((n : ℝ) - (N : ℝ)) / 2 ≤ -(x - (n : ℝ)) := by dsimp [x]; linarith
      calc (1 : ℝ) / -(x - (n : ℝ)) ≤ 1 / (((n : ℝ) - (N : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
        _ = 2 / ((n : ℝ) - (N : ℝ)) := by field_simp
    have hbij : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / ((n - N : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (j : ℝ) :=
      Finset.sum_nbij' (fun n => n - N) (fun j => j + N)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun n hn => by simp only [Finset.mem_Icc] at hn; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
        (fun _ _ => rfl)
    have hlog_N1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 1 + Real.log x := by
      calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) :=
            Real.log_le_log (by positivity) (by push_cast; dsimp [x]; linarith)
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
        _ ≤ 1 + Real.log x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), 2 / ((n - N : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / ((n - N : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * ∑ j ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (j : ℝ) := by rw [hbij]
      _ ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log (N + 1) (by omega)) (by norm_num)
      _ ≤ 4 * (1 + Real.log x) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have hsum_all : ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 6 * (1 + Real.log x) := by
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hun : Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) = Finset.Icc 1 (2 * N + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hun, Finset.sum_union hdisj]; linarith
  calc ∑ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))|
      ≤ ∑ n ∈ near, 8 * x / |x - (n : ℝ)| := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N + 1), 8 * x / |x - (n : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = 8 * x * ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 8 * x * (6 * (1 + Real.log x)) := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ ≤ 96 * x * (1 + Real.log x) := by
        have : 0 ≤ x * (1 + Real.log x) := mul_nonneg hx_pos.le (by linarith [Real.log_nonneg (by linarith : 1 ≤ x)])
        linarith

private lemma vert_log_integral_le' {σ₀ T : ℝ} (hσ : 0 < σ₀) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ ≤ 2 / σ₀ + 2 * Real.log T := by
  have hcont : Continuous (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun t h => by
      rw [norm_eq_zero] at h
      have := congrArg Complex.re h; simp at this; exact hσ.ne' this
  have hpos_int : ∫ t in (0 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ ≤ 1 / σ₀ + Real.log T := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (0 : ℝ) 1) (hcont.intervalIntegrable (1 : ℝ) T)]
    have h1 : ∫ t in (0 : ℝ)..1, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ ≤ 1 / σ₀ := by
      calc ∫ t in (0 : ℝ)..1, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹
          ≤ ∫ _ in (0 : ℝ)..1, σ₀⁻¹ :=
            intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ =>
              inv_anti₀ hσ (by
                calc σ₀ = |((σ₀ : ℂ) + (t : ℂ) * Complex.I).re| := by simp [abs_of_pos hσ]
                  _ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
        _ = 1 / σ₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]; simp [one_div]
    have h2 : ∫ t in (1 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ ≤ Real.log T := by
      have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 T) :=
        continuousOn_inv₀.mono fun t ht => by
          rw [Set.uIcc_of_le hT] at ht; exact ne_of_gt (by linarith [ht.1])
      calc ∫ t in (1 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹
          ≤ ∫ t in (1 : ℝ)..T, t⁻¹ :=
            intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
              hinv_cont.intervalIntegrable fun t ht =>
              inv_anti₀ (by linarith [ht.1]) (by
                have ht0 : 0 ≤ t := by linarith [ht.1]
                calc t = |((σ₀ : ℂ) + (t : ℂ) * Complex.I).im| := by simp [abs_of_nonneg ht0]
                  _ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _)
        _ = Real.log T := by rw [integral_inv_of_pos (by norm_num) (by linarith), div_one]
    linarith
  have heven : ∫ t in (-T)..(0 : ℝ), ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ =
      ∫ t in (0 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹)
    simp only [neg_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    have : (σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = starRingEnd ℂ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_conj]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T), heven]
  have h2σ : 2 / σ₀ = 2 * (1 / σ₀) := by ring
  linarith

private lemma perron_moebius_swap {c x T : ℝ} (hc : 1 < c) (hx : 0 < x) (hT : 0 < T) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (Complex.I * ∫ t in (-T)..T, invZetaCont ((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) /
          ((c : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c (x / (n : ℝ)) T := by
  have hc_pos : 0 < c := by linarith
  have hsumm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (summable_nat_add_one_rpow' hc)
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hmu : |((μ (n + 1) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one_r (n + 1)
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (-c)]
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      ((μ n : ℤ) : ℂ) * (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) /
        ((c : ℂ) + (t : ℂ) * Complex.I))
  have hrew : ∀ t : ℝ,
      invZetaCont ((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) /
          ((c : ℂ) + (t : ℂ) * Complex.I) = ∑' n : ℕ, F n t := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    rw [← LSeries_moebius_eq_invZetaCont (by simp [s, hc])]
    unfold LSeries
    rw [mul_div_assoc, tsum_mul_right.symm]
    refine tsum_congr fun n => ?_
    by_cases h0 : n = 0
    · simp [LSeries.term, F, h0]
    · simp only [LSeries.term, F, h0, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog : (Real.log (x / (n : ℝ)) : ℂ) * s = (Real.log x : ℂ) * s - (Real.log (n : ℝ) : ℂ) * s := by
        rw [Real.log_div hx.ne' hn_pos.ne']; push_cast; ring
      have hnp : ((n : ℕ) : ℂ) ^ s = Complex.exp ((Real.log (n : ℝ) : ℂ) * s) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h0), ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le]
      rw [hlog, Complex.exp_sub, hnp]; ring
  have hF_bd : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ ≤ if n = 0 then 0 else (x ^ c / c) * (|((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c)) := by
    intro n t; dsimp only [F]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_mul, norm_div, Complex.norm_exp]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hre : ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)).re =
          Real.log (x / (n : ℝ)) * c := by simp
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
        calc c = |((c : ℂ) + (t : ℂ) * Complex.I).re| := by simp [abs_of_pos hc_pos]
          _ ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      have hexp : Real.exp (Real.log (x / (n : ℝ)) * c) = x ^ c * (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_def_of_pos (div_pos hx hn_pos), Real.div_rpow hx.le hn_pos.le,
            Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      have hnorm_mu : ‖((μ n : ℤ) : ℂ)‖ = |((μ n : ℤ) : ℝ)| := by
        rw [show ((μ n : ℤ) : ℂ) = ((μ n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      rw [hre, hexp, hnorm_mu]
      calc |((μ n : ℤ) : ℝ)| * (x ^ c * (n : ℝ) ^ (-c) / ‖(c : ℂ) + (t : ℂ) * Complex.I‖)
          ≤ |((μ n : ℤ) : ℝ)| * (x ^ c * (n : ℝ) ^ (-c) / c) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hc_pos hden) (abs_nonneg _)
        _ = (x ^ c / c) * (|((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c)) := by ring
  let mI : Measure ℝ := volume.restrict (Set.Ioc (-T) T)
  have hF_int : ∀ n : ℕ, Integrable (F n) mI := by
    intro n
    by_cases h0 : n = 0
    · have : F n = fun _ => 0 := by ext t; simp [F, h0]
      rw [this]; exact integrable_zero _ _ _
    · refine Integrable.of_bound ?_ ((x ^ c / c) * (|((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c)))
        (Eventually.of_forall fun t => by simpa [h0] using hF_bd n t)
      have hFn : F n = fun t : ℝ => ((μ n : ℤ) : ℂ) *
          (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) /
            ((c : ℂ) + (t : ℂ) * Complex.I)) := by ext t; simp [F, h0]
      rw [hFn]
      exact (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; simp at this; exact hc_pos.ne' this)).aestronglyMeasurable
  have hF_sum : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂mI) := by
    have hvol : (mI Set.univ).toReal = 2 * T := by
      dsimp [mI]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, show T - (-T) = 2 * T by ring,
          ENNReal.toReal_ofReal (by linarith)]
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hsumm.mul_left (2 * T * (x ^ c / c)))
    calc ∫ t, ‖F n t‖ ∂mI
        ≤ ∫ _, (if n = 0 then (0 : ℝ) else (x ^ c / c) * (|((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c))) ∂mI :=
          integral_mono (hF_int n).norm (integrable_const _) (fun t => hF_bd n t)
      _ = (2 * T) * (if n = 0 then (0 : ℝ) else (x ^ c / c) * (|((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c))) := by
          rw [integral_const, smul_eq_mul, Measure.real, hvol]
      _ = (2 * T * (x ^ c / c)) * (if n = 0 then (0 : ℝ) else |((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c)) := by
          split_ifs <;> ring
  have hswap : ∫ t in (-T)..T, (∑' n : ℕ, F n t) = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  simp_rw [hrew]
  rw [hswap, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h0 : n = 0
  · simp [F, h0]
  · simp only [F, h0, ↓reduceIte, perronKernelC]
    rw [intervalIntegral.integral_const_mul]; ring

set_option maxHeartbeats 400000 in
/-- **Conditional Mertens bound under `RiemannHypothesis`:**
For any `δ ∈ (0, 1/2)`, there exists `C_M > 0` such that
`|∑_{1 ≤ m ≤ ⌊y⌋} μ(m)| ≤ C_M * y ^ (1/2 + δ)` for all `y ≥ 1`. -/
private theorem exists_mertens_RH_bound (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ y : ℝ, 1 ≤ y →
      |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ C_M * y ^ (1 / 2 + δ) := by
  set σ₀ : ℝ := 1 / 2 + δ / 2
  set η : ℝ := δ / 4
  have hσ₀_lo : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_hi : σ₀ < 1 := by dsimp [σ₀]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨C_inv, hC_inv_pos, hinv_bd⟩ := norm_invZetaCont_le_rpow_of_RH hRH hσ₀_lo hσ₀_hi hη_pos
  have hnz_half : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1 hζ
    have hntriv : ¬∃ n : ℕ, w = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      simp [Complex.mul_re] at hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hRH w hζ hntriv hw1]
  set C_left : ℝ := C_inv * 3 * (4 + 8 / δ)
  set C_horiz : ℝ := 36 * C_inv
  set C_err : ℝ := 66 * (4 / δ)
  set C_big : ℝ := (C_left + C_horiz + C_err) * (4 / 3 : ℝ) ^ (1 / 2 + δ)
  set C_M : ℝ := max 3 C_big
  refine ⟨C_M, by positivity, fun y hy => ?_⟩
  by_cases hy3 : y < 3
  · have hsum_le : |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ y := by
      calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)|
          ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => abs_moebius_le_one_r m
        _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ y := Nat.floor_le (by linarith)
    calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ 3 := by linarith
      _ ≤ 3 * y ^ (1 / 2 + δ) := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hy (by linarith))
      _ ≤ C_M * y ^ (1 / 2 + δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hy3
    set N : ℕ := ⌊y⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN1 : 1 ≤ N := by omega
    set x : ℝ := (N : ℝ) + 1 / 2
    have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hx_ge3 : 3 ≤ x := by dsimp [x]; linarith
    have hx_le : x ≤ (4 / 3) * y := by dsimp [x]; linarith
    have hx_pos : 0 < x := by linarith
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have hge : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hge
    have hlogx_rpow : Real.log x ≤ (4 / δ) * x ^ η := by
      simpa [η, one_div_div] using log_le_inv_mul_rpow hx_pos hη_pos
    set c_line : ℝ := 1 + 1 / Real.log x
    have hc1 : 1 < c_line := by dsimp [c_line]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
    have hc2 : c_line ≤ 2 := by dsimp [c_line]; linarith [div_le_one_of_le₀ hlogx_ge1 (by linarith)]
    have hxc : x ^ c_line ≤ 3 * x := by
      dsimp [c_line]
      rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
          mul_one_div, div_self (by linarith : Real.log x ≠ 0)]
      nlinarith [Real.exp_one_lt_d9]
    set T : ℝ := x
    have hT_pos : 0 < T := hx_pos
    have hT4_le : (T + 4) ^ η ≤ 3 * x ^ η := by
      have h1 : T + 4 ≤ 3 * x := by dsimp [T]; linarith
      calc (T + 4) ^ η ≤ (3 * x) ^ η := Real.rpow_le_rpow (by linarith) h1 hη_pos.le
        _ = (3 : ℝ) ^ η * x ^ η := Real.mul_rpow (by norm_num) hx_pos.le
        _ ≤ 3 * x ^ η := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by dsimp [η]; linarith : η ≤ 1))
            (by positivity)
    -- Step 1: contour integral shift from c_line to σ₀ at height T = x
    let g_int : ℂ → ℂ := fun s => invZetaCont s * Complex.exp ((Real.log x : ℂ) * s) / s
    have hrect_zero :
        ((∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
         (∫ σ in σ₀..c_line, g_int ((σ : ℂ) + (T : ℂ) * Complex.I)) +
         Complex.I * ∫ t in (-T)..T, g_int ((c_line : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * ∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      have hdiff_rect : DifferentiableOn ℂ g_int
          (Set.uIcc σ₀ c_line ×ℂ Set.uIcc (-T) T) := by
        have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hsub : Set.uIcc σ₀ c_line ×ℂ Set.uIcc (-T) T ⊆ {s : ℂ | 1 / 2 < s.re} := by
          intro s hs
          have hre := hs.1
          rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c_line)] at hre
          exact lt_of_lt_of_le hσ₀_lo hre.1
        refine ((invZetaCont_differentiableOn_of_ne_zero hopen hnz_half).mono hsub).mul ?_ |>.div
          differentiableOn_id ?_
        · exact (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
        · intro s hs h0; have h' : 1 / 2 < s.re := hsub hs; rw [h0, Complex.zero_re] at h'; norm_num at h'
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g_int
        ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((c_line : ℂ) + (T : ℂ) * Complex.I)
      have hz_re : ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ₀ := by simp
      have hz_im : ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
      have hw_re : ((c_line : ℂ) + (T : ℂ) * Complex.I).re = c_line := by simp
      have hw_im : ((c_line : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
      rw [hz_re, hz_im, hw_re, hw_im] at h
      simpa [smul_eq_mul] using h hdiff_rect
    have hshift_eq :
        Complex.I * ∫ t in (-T)..T, g_int ((c_line : ℂ) + (t : ℂ) * Complex.I) =
        (Complex.I * ∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ σ in σ₀..c_line, g_int ((σ : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hrect_zero
    have hg_cont_line : ∀ {U : Set ℂ}, U ⊆ {s : ℂ | σ₀ ≤ s.re} → ContinuousOn g_int U := by
      intro U hU
      have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hd := invZetaCont_differentiableOn_of_ne_zero hopen hnz_half
      exact ((hd.continuousOn.mono fun s hs => lt_of_lt_of_le hσ₀_lo (hU hs)).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
        continuousOn_id fun s hs h0 => by have h' : σ₀ ≤ s.re := hU hs; rw [h0, Complex.zero_re] at h'; linarith
    -- Left vertical bound
    have hleft_bd : ‖∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_left * x ^ (1 / 2 + δ) := by
      have hcont_t : Continuous (fun t : ℝ => g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) :=
        (hg_cont_line (fun s hs => by
          rcases hs with ⟨t, rfl⟩; simp)).comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (fun t => Set.mem_range_self t)
      have hcont_inv : Continuous (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun t h => by
          rw [norm_eq_zero] at h; have := congrArg Complex.re h; simp at this; linarith
      have hpt : ∀ t ∈ Set.Icc (-T) T, ‖g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (C_inv * (T + 4) ^ η * x ^ σ₀) * ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ := by
        intro t ht
        dsimp [g_int]; rw [norm_div, norm_mul, Complex.norm_exp]
        have hre : ((Real.log x : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = Real.log x * σ₀ := by simp
        rw [hre, ← Real.rpow_def_of_pos hx_pos, div_eq_mul_inv]
        have h1 := hinv_bd ((σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simp)
        have h2 : (|((σ₀ : ℂ) + (t : ℂ) * Complex.I).im| + 4) ^ η ≤ (T + 4) ^ η :=
          Real.rpow_le_rpow (by positivity) (by simp; linarith [abs_le.mpr ht]) hη_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hC_inv_pos.le)) (by positivity))
          (inv_nonneg.mpr (norm_nonneg _))
      have hint_v := vert_log_integral_le' (by linarith : 0 < σ₀) (by dsimp [T]; linarith : 1 ≤ T)
      have hlog_v : 2 / σ₀ + 2 * Real.log T ≤ (4 + 8 / δ) * x ^ η := by
        have h2σ : 2 / σ₀ ≤ 4 := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
            hσ₀_lo.le
          linarith
        have hxη_ge1 : 1 ≤ x ^ η := Real.one_le_rpow (by linarith) hη_pos.le
        calc 2 / σ₀ + 2 * Real.log T ≤ 4 + 2 * ((4 / δ) * x ^ η) := by dsimp [T]; linarith [hlogx_rpow]
          _ ≤ 4 * x ^ η + (8 / δ) * x ^ η := by
              have h8_eq : 2 * (4 / δ) = 8 / δ := by ring
              nlinarith
          _ = (4 + 8 / δ) * x ^ η := by ring
      calc ‖∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ ∫ t in (-T)..T, ‖g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T)..T, (C_inv * (T + 4) ^ η * x ^ σ₀) * ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_t.norm.intervalIntegrable _ _)
              ((hcont_inv.const_mul _).intervalIntegrable _ _) hpt
        _ = (C_inv * (T + 4) ^ η * x ^ σ₀) * ∫ t in (-T)..T, ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C_inv * (3 * x ^ η) * x ^ σ₀) * ((4 + 8 / δ) * x ^ η) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT4_le hC_inv_pos.le) (by positivity))
              (hint_v.trans hlog_v)
              (intervalIntegral.integral_nonneg (by linarith) fun _ _ => inv_nonneg.mpr (norm_nonneg _))
              (by positivity)
        _ = C_left * (x ^ σ₀ * x ^ η * x ^ η) := by dsimp [C_left]; ring
        _ = C_left * x ^ (1 / 2 + δ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; dsimp [σ₀, η]; ring
    -- Horizontal segment bounds (for sign = ±1)
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          18 * C_inv * x ^ (1 / 2 + δ) := by
      intro sgn hsgn
      calc ‖∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
          ≤ (9 * C_inv * x ^ η) * |c_line - σ₀| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
            rw [Set.uIoc_of_le (by linarith : σ₀ ≤ c_line)] at hσ
            dsimp [g_int]; rw [norm_div, norm_mul, Complex.norm_exp]
            have hre : ((Real.log x : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)).re =
                Real.log x * σ := by simp
            rw [hre, ← Real.rpow_def_of_pos hx_pos]
            have hden : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
              calc T = |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
                _ = |((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im| := by simp
                _ ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
            have hinv_s : ‖invZetaCont ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
                C_inv * (T + 4) ^ η := by
              have h1 := hinv_bd ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) (by simp [hσ.1.le])
              simpa [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] using h1
            have hxp : x ^ σ ≤ 3 * x :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans hxc
            calc ‖invZetaCont _‖ * x ^ σ / ‖_‖
                ≤ (C_inv * (3 * x ^ η)) * (3 * x) / T :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul (hinv_s.trans (mul_le_mul_of_nonneg_left hT4_le hC_inv_pos.le))
                      hxp (by positivity) (by positivity))
                    hT_pos hden
              _ = 9 * C_inv * x ^ η := by
                dsimp [T]
                rw [show C_inv * (3 * x ^ η) * (3 * x) / x = 9 * C_inv * x ^ η * (x / x) by ring,
                    div_self hx_pos.ne', mul_one]
        _ ≤ (9 * C_inv * x ^ η) * 2 :=
            mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity)
        _ = 18 * C_inv * x ^ η := by ring
        _ ≤ 18 * C_inv * x ^ (1 / 2 + δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [η]; linarith)) (by positivity)
    -- Bound on the contour integral along Re s = c_line
    have hP_bd : ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T‖ ≤
        (C_left + C_horiz) * x ^ (1 / 2 + δ) := by
      rw [← perron_moebius_swap hc1 hx_pos hT_pos, norm_mul, hshift_eq]
      have h2pi_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
        simp [abs_of_pos Real.pi_pos]
        rw [← mul_inv_rev]
        have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        exact inv_le_one_of_one_le₀ this
      have htop := hhoriz_bd 1 (by norm_num)
      have hbot := hhoriz_bd (-1) (by norm_num)
      simp only [one_mul, neg_mul] at htop hbot
      have hsum_bd : ‖(Complex.I * ∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ σ in σ₀..c_line, g_int ((σ : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖ ≤
          (C_left + C_horiz) * x ^ (1 / 2 + δ) := by
        let I_L : ℂ := Complex.I * ∫ t in (-T)..T, g_int ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        let I_T : ℂ := ∫ σ in σ₀..c_line, g_int ((σ : ℂ) + (T : ℂ) * Complex.I)
        let I_B : ℂ := ∫ σ in σ₀..c_line, g_int ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        have hIL : ‖I_L‖ ≤ C_left * x ^ (1 / 2 + δ) := by
          dsimp [I_L]; rw [norm_mul, Complex.norm_I, one_mul]; exact hleft_bd
        have hIT : ‖I_T‖ ≤ 18 * C_inv * x ^ (1 / 2 + δ) := htop
        have hIB : ‖I_B‖ ≤ 18 * C_inv * x ^ (1 / 2 + δ) := by
          dsimp [I_B]; simpa [Complex.ofReal_neg] using hbot
        calc ‖I_L + I_T - I_B‖
            ≤ ‖I_L + I_T‖ + ‖I_B‖ := norm_sub_le _ _
          _ ≤ ‖I_L‖ + ‖I_T‖ + ‖I_B‖ := add_le_add_left (norm_add_le _ _) _
          _ ≤ C_left * x ^ (1 / 2 + δ) + 18 * C_inv * x ^ (1 / 2 + δ) + 18 * C_inv * x ^ (1 / 2 + δ) := by
              linarith
          _ = (C_left + C_horiz) * x ^ (1 / 2 + δ) := by dsimp [C_horiz]; ring
      exact (mul_le_mul h2pi_le hsum_bd (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    -- Step 2: truncated Perron kernel error bound (identical near/far split)
    have hM_eq : (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) := by
      have hfin : (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          fun n : ℕ => if n ∈ Finset.Icc 1 N then ((μ n : ℤ) : ℂ) else 0 := by
        ext n; by_cases h0 : n = 0
        · simp [h0]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hiff : 1 < x / (n : ℝ) ↔ n ∈ Finset.Icc 1 N := by
            rw [one_lt_div hn_pos, Finset.mem_Icc]
            constructor
            · intro hlt; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
              by_contra hgt; push Not at hgt
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              dsimp [x] at hlt; linarith
            · rintro ⟨_, hle⟩
              have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
              dsimp [x]; linarith
          by_cases hm : n ∈ Finset.Icc 1 N
          · simp [h0, hm, hiff.mpr hm]
          · simp [h0, hm, mt hiff.mp hm]
      rw [hfin, tsum_eq_sum fun n hn => ite_eq_right hn,
          Finset.sum_congr rfl fun n hn => ite_eq_left hn]
      push_cast; rfl
    have hsumm_err : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) := by
      have hmaj := (summable_nat_add_one_rpow' hc1).mul_left (x ^ c_line / (Real.pi * T * Real.log 2))
      rw [← summable_nat_add_iff (2 * N + 2)]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        ((summable_nat_add_iff (2 * N + 1)).mpr hmaj)
      set n : ℕ := k + (2 * N + 2)
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have hn_gt : 2 * x < (n : ℝ) := by
        have : (2 * N + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * N + 2 ≤ n by omega)
        dsimp [x]; linarith
      have hfar : Real.log 2 ≤ |Real.log (x / (n : ℝ))| :=
        abs_log_ge_log_two_of_far' (div_pos hx_pos (by positivity))
          (Or.inl (by rw [div_lt_iff₀ (by positivity)]; linarith))
      rw [Real.div_rpow hx_pos.le (by positivity)]
      calc (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * |Real.log (x / (n : ℝ))|)
          ≤ (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * Real.log 2) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos Real.pi_pos hT_pos) (Real.log_pos (by norm_num)))
              (mul_le_mul_of_nonneg_left hfar (mul_pos Real.pi_pos hT_pos).le)
        _ = (x ^ c_line / (Real.pi * T * Real.log 2)) * ((k + (2 * N + 1) + 1 : ℕ) : ℝ) ^ (-c_line) := by
            rw [show k + (2 * N + 1) + 1 = n by omega, Real.rpow_neg (by positivity)]; ring
    have hpt_err : ∀ n : ℕ,
        ‖(if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
         (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))‖ ≤
        if n = 0 then (0 : ℝ) else
          (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|) := by
      intro n; by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, ← mul_sub, norm_mul]
        have hne1 : x / (n : ℝ) ≠ 1 := by
          intro h; have heq : x = (n : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
          have : (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (N : ℝ) + 1 := by dsimp [x] at heq; constructor <;> linarith
          have : N < n ∧ n < N + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
        calc ‖((μ n : ℤ) : ℂ)‖ * ‖perronKernelC c_line (x / (n : ℝ)) T -
                (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)‖
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (norm_moebius_le_one_c n) (norm_nonneg _)
          _ = _ := one_mul _
          _ ≤ _ := truncated_perron_kernel_bound_c (by linarith) (div_pos hx_pos (by positivity)) hne1 hT_pos
    have herr_sum_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
        (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
        C_err * x ^ (1 / 2 + δ) := by
      let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter
        (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
      let e : ℕ → ℝ := fun n => if n = 0 then 0 else (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|
      have hfactor : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) =
          (Real.pi * T)⁻¹ * ∑' n : ℕ, e n := by
        rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
        dsimp [e]; split_ifs <;> ring
      have he_summ : Summable e := (hsumm_err.mul_left (Real.pi * T)).congr fun n => by
        dsimp [e]; split_ifs
        · simp
        · field_simp [Real.pi_pos.ne', hT_pos.ne']
      have hsplit : ∑' n : ℕ, e n = (∑ n ∈ near, e n) + ∑' n : ℕ, (if n ∈ near then 0 else e n) := by
        have h1 : ∀ n : ℕ, e n = (if n ∈ near then e n else 0) + (if n ∈ near then 0 else e n) :=
          fun n => by split_ifs <;> ring
        have hs1 : Summable (fun n : ℕ => if n ∈ near then e n else 0) :=
          summable_of_ne_finset_zero (s := near) fun n hn => ite_eq_right hn
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          he_summ.of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity)
            (fun n => by dsimp [e]; split_ifs <;> first | exact le_rfl | positivity)
        rw [tsum_congr h1, hs1.tsum_add hs2, tsum_eq_sum fun n hn => ite_eq_right hn]
        congr 1; exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      have hnear_bd : ∑ n ∈ near, e n ≤ 96 * x * (1 + Real.log x) := by
        have heq : ∑ n ∈ near, e n = ∑ n ∈ near, (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))| :=
          Finset.sum_congr rfl fun n hn => ite_eq_right (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
        rw [heq]; exact perron_near_sum_le hN1 hc1 hc2
      have hfar_bd : ∑' n : ℕ, (if n ∈ near then 0 else e n) ≤ 5 * x * (1 + Real.log x) := by
        have hmaj : Summable (fun n : ℕ =>
            (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line))) := by
          refine Summable.mul_left _ ?_
          rw [← summable_nat_add_iff 1]
          exact (summable_nat_add_one_rpow' hc1).congr fun n => by simp
        have hle_pt : ∀ n : ℕ, (if n ∈ near then 0 else e n) ≤
            (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) := by
          intro n; by_cases h0 : n = 0
          · simp [e, h0]
          · by_cases hm : n ∈ near
            · simp [hm]; positivity
            · simp only [hm, ↓reduceIte, e, h0]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hfar_c : x / (n : ℝ) < 1 / 2 ∨ 2 < x / (n : ℝ) := by
                by_contra h; push Not at h
                apply hm; refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, ?_⟩, ?_, ?_⟩
                · have hle_2x : (n : ℝ) ≤ 2 * x := by have := (le_div_iff₀ hn_pos).mp h.1; linarith
                  exact_mod_cast (by dsimp [x] at hle_2x; linarith : (n : ℝ) ≤ (2 * N + 1 : ℝ))
                · linarith [(div_le_iff₀ hn_pos).mp h.2]
                · linarith [(le_div_iff₀ hn_pos).mp h.1]
              have hl2 := abs_log_ge_log_two_of_far' (div_pos hx_pos hn_pos) hfar_c
              rw [Real.div_rpow hx_pos.le hn_pos.le]
              calc (x ^ c_line / (n : ℝ) ^ c_line) / |Real.log (x / (n : ℝ))|
                  ≤ (x ^ c_line / (n : ℝ) ^ c_line) / Real.log 2 :=
                    div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hl2
                _ = (x ^ c_line / Real.log 2) * (n : ℝ) ^ (-c_line) := by
                    rw [Real.rpow_neg hn_pos.le]; ring
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          hmaj.of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity) hle_pt
        have hzeta_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) ≤ 1 + Real.log x := by
          have hs_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) := by
            rw [← summable_nat_add_iff 1]
            exact (summable_nat_add_one_rpow' hc1).congr fun n => by simp
          rw [hs_z.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
          have hs1 : ∑' n : ℕ, (if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-c_line)) =
              ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-c_line) := tsum_congr fun n => by simp
          rw [hs1]
          have hsub : 1 / (c_line - 1) = Real.log x := by
            dsimp [c_line]; field_simp [(by linarith : Real.log x ≠ 0)]; ring
          linarith [tsum_nat_add_one_rpow_le' hc1]
        have hlog2_gt : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        calc ∑' n : ℕ, (if n ∈ near then 0 else e n)
            ≤ ∑' n : ℕ, (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) :=
              hs2.tsum_le_tsum hle_pt hmaj
          _ = (x ^ c_line / Real.log 2) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) :=
              tsum_mul_left
          _ ≤ (3 * x / 0.6) * (1 + Real.log x) :=
              mul_le_mul (div_le_div₀ (by positivity) hxc (by norm_num) hlog2_gt.le) hzeta_le
                (tsum_nonneg fun n => by split_ifs <;> positivity) (by positivity)
          _ = 5 * x * (1 + Real.log x) := by ring
      have htot : ∑' n : ℕ, e n ≤ 202 * x * Real.log x := by rw [hsplit]; nlinarith
      have hpi_gt : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      rw [hfactor]
      have he_nn : 0 ≤ ∑' n : ℕ, e n := tsum_nonneg fun n => by
        dsimp [e]; split_ifs
        · exact le_rfl
        · exact div_nonneg (Real.rpow_nonneg (div_nonneg hx_pos.le (Nat.cast_nonneg n)) _) (abs_nonneg _)
      have h31_pos : 0 < 3.1 * x := by linarith
      have hpi_x : 3.1 * x ≤ Real.pi * T := by
        dsimp [T]; exact mul_le_mul_of_nonneg_right hpi_gt.le hx_pos.le
      have htot_nn : 0 ≤ 202 * x * Real.log x :=
        mul_nonneg (by linarith) (by linarith)
      calc (Real.pi * T)⁻¹ * ∑' n : ℕ, e n
          ≤ (3.1 * x)⁻¹ * (202 * x * Real.log x) :=
            mul_le_mul (inv_anti₀ h31_pos hpi_x) htot he_nn (inv_nonneg.mpr h31_pos.le)
        _ = (202 / 3.1) * Real.log x := by
            rw [show (3.1 * x)⁻¹ * (202 * x * Real.log x) = (202 / 3.1) * Real.log x * (x / x) by ring,
                div_self hx_pos.ne', mul_one]
        _ ≤ 66 * Real.log x := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
        _ ≤ C_err * x ^ η := by
            dsimp [C_err]
            rw [show 66 * (4 / δ) * x ^ η = 66 * ((4 / δ) * x ^ η) by ring]
            exact mul_le_mul_of_nonneg_left hlogx_rpow (by norm_num)
        _ ≤ C_err * x ^ (1 / 2 + δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [η]; linarith))
              (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hδ0.le))
    -- Combine contour bound + truncated Perron error
    have hcast : |∑ m ∈ Finset.Icc 1 N, (μ m : ℝ)| = ‖(∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    have herr_norm :
        ‖(∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
          (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)‖ ≤ C_err * x ^ (1 / 2 + δ) := by
      rw [hM_eq]
      have hs_m : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) := by
        refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
        by_cases h0 : n = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hnot : ¬(1 < x / (n : ℝ)) := by
            rw [one_lt_div (by positivity : (0 : ℝ) < (n : ℝ))]; intro hlt
            apply hn; rw [Finset.mem_Icc]; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
            by_contra hgt; push Not at hgt
            have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
            dsimp [x] at hlt; linarith
          simp [hnot]
      have hs_diff : Summable (fun n : ℕ =>
          (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
          (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))) :=
        Summable.of_norm_bounded hsumm_err hpt_err
      rw [show (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          ∑' n : ℕ, ((if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))) from
        (((hs_diff.add hs_m).congr fun n => sub_add_cancel _ _).tsum_sub hs_m).symm]
      have hsn := hsumm_err.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_err
      exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hpt_err hsumm_err).trans herr_sum_le)
    have htri := norm_le_norm_sub_add
      (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T)
    rw [norm_sub_rev] at htri
    calc |∑ m ∈ Finset.Icc 1 N, (μ m : ℝ)|
        ≤ (C_left + C_horiz + C_err) * x ^ (1 / 2 + δ) := by rw [hcast]; linarith
      _ ≤ (C_left + C_horiz + C_err) * ((4 / 3) * y) ^ (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hx_le (by linarith)) (by positivity)
      _ = C_big * y ^ (1 / 2 + δ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; dsimp [C_big]; ring
      _ ≤ C_M * y ^ (1 / 2 + δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 5: Transfer from `M(y)` to `elemTf(X)` and Backward Direction (`EQUIVALENCE`) -/

private lemma fareyFLt_RH_bound (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ v : ℝ, 0 < v → |fareyFLt v| ≤ C_F * v ^ (1 / 2 + δ) := by
  obtain ⟨C_M, hC_M_pos, hM⟩ := exists_mertens_RH_bound hRH hδ0 hδ1
  refine ⟨3 * C_M + 1, by positivity, fun v hv => ?_⟩
  by_cases hv1 : v ≤ 1
  · rw [fareyFLt_eq_zero_of_le_one hv1, abs_zero]; positivity
  · push Not at hv1
    have hsum_d : ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) ≤ 3 := by
      have hdom := summable_nat_add_one_rpow' (σ := 3 / 2 + δ) (by linarith)
      have hle_sum : ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) ≤
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 + δ)) := by
        have hbij : ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) =
            ∑ n ∈ Finset.range ⌊v⌋₊, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 + δ)) :=
          Finset.sum_nbij' (fun d => d - 1) (fun n => n + 1)
            (fun d hd => by simp only [Finset.mem_Icc] at hd; simp only [Finset.mem_range]; omega)
            (fun n hn => by simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega)
            (fun d hd => by simp only [Finset.mem_Icc] at hd; omega)
            (fun _ _ => rfl)
            (fun d hd => by
              simp only [Finset.mem_Icc] at hd
              rw [show d - 1 + 1 = d by omega]; congr 1; ring)
        rw [hbij]
        exact hdom.sum_le_tsum (Finset.range ⌊v⌋₊) (fun _ _ => by positivity)
      have hts := tsum_nat_add_one_rpow_le' (σ := 3 / 2 + δ) (by linarith)
      have hinv : 1 / (3 / 2 + δ - 1) ≤ 2 := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith : (1 / 2 : ℝ) ≤ 3 / 2 + δ - 1)
        linarith
      linarith
    have hFsum : |fareyFSum v| ≤ 3 * C_M * v ^ (1 / 2 + δ) := by
      rw [fareyFSum_eq_sum_mertens hv.le]
      calc |∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊v / (d : ℝ)⌋₊, (μ m : ℝ)|
          ≤ ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, |(1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊v / (d : ℝ)⌋₊, (μ m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (C_M * v ^ (1 / 2 + δ)) * (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have hvd_ge1 : 1 ≤ v / (d : ℝ) := (one_le_div hd_pos).mpr
              ((by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (⌊v⌋₊ : ℝ)).trans (Nat.floor_le hv.le))
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))]
            calc (1 / (d : ℝ)) * |∑ m ∈ Finset.Icc 1 ⌊v / (d : ℝ)⌋₊, (μ m : ℝ)|
                ≤ (1 / (d : ℝ)) * (C_M * (v / (d : ℝ)) ^ (1 / 2 + δ)) :=
                  mul_le_mul_of_nonneg_left (hM (v / (d : ℝ)) hvd_ge1) (by positivity)
              _ = (C_M * v ^ (1 / 2 + δ)) * ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-(1 / 2 + δ))) := by
                  rw [Real.div_rpow hv.le hd_pos.le, Real.rpow_neg_one, Real.rpow_neg hd_pos.le]; ring
              _ = (C_M * v ^ (1 / 2 + δ)) * (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) := by
                  rw [← Real.rpow_add hd_pos]; congr 2; ring
        _ = (C_M * v ^ (1 / 2 + δ)) * ∑ d ∈ Finset.Icc 1 ⌊v⌋₊, (d : ℝ) ^ (-(3 / 2 : ℝ) - δ) := by
            rw [Finset.mul_sum]
        _ ≤ (C_M * v ^ (1 / 2 + δ)) * 3 := mul_le_mul_of_nonneg_left hsum_d (by positivity)
        _ = 3 * C_M * v ^ (1 / 2 + δ) := by ring
    have hdiff := abs_fareyFLt_sub_fareyFSum_le_one hv.le
    have h1_le : 1 ≤ v ^ (1 / 2 + δ) := Real.one_le_rpow hv1.le (by linarith)
    have htri := abs_add_le (fareyFSum v) (fareyFLt v - fareyFSum v)
    simp only [add_sub_cancel] at htri
    linarith

private lemma abs_elemTf_le_rpow_of_RH (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ X : ℝ, 1 ≤ X → |elemTf X| ≤ C_T * X ^ (-(1 / 2 : ℝ) + δ) := by
  obtain ⟨C_F, hC_F_pos, hF⟩ := fareyFLt_RH_bound hRH hδ0 hδ1
  refine ⟨6 * C_F, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hratio : ∀ α : ℝ, 1 ≤ α → |fareyFLt (α * X) / (α * X)| ≤ C_F * X ^ (-(1 / 2 : ℝ) + δ) := by
    intro α hα
    have hα_pos : 0 < α := by linarith
    have hαX_pos : 0 < α * X := mul_pos hα_pos hX_pos
    rw [abs_div, abs_of_pos hαX_pos]
    calc |fareyFLt (α * X)| / (α * X)
        ≤ (C_F * (α * X) ^ (1 / 2 + δ)) / (α * X) :=
          div_le_div_of_nonneg_right (hF (α * X) hαX_pos) hαX_pos.le
      _ = C_F * (α * X) ^ (-(1 / 2 : ℝ) + δ) := by
          rw [mul_div_assoc]; congr 1
          rw [show (α * X) ^ (1 / 2 + δ) / (α * X) = (α * X) ^ (1 / 2 + δ) / (α * X) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hαX_pos]; congr 1; ring
      _ = C_F * (α ^ (-(1 / 2 : ℝ) + δ) * X ^ (-(1 / 2 : ℝ) + δ)) := by
          rw [Real.mul_rpow hα_pos.le hX_pos.le]
      _ ≤ C_F * (1 * X ^ (-(1 / 2 : ℝ) + δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_one_of_one_le_of_nonpos hα (by linarith)) (by positivity))
            hC_F_pos.le
      _ = C_F * X ^ (-(1 / 2 : ℝ) + δ) := by ring
  have hPf : |elemPf X| ≤ 4 * C_F * X ^ (-(1 / 2 : ℝ) + δ) := by
    unfold elemPf; rw [ite_eq_right (not_le_of_gt hX_pos)]
    have hA := hratio eA elem_order.1.le
    have hB := hratio eB (lt_trans elem_order.1 elem_order.2.1).le
    have hC := hratio eC (lt_trans elem_order.1 (lt_trans elem_order.2.1 elem_order.2.2.1)).le
    have htri1 := abs_sub (2 * (fareyFLt (eB * X) / (eB * X)) - fareyFLt (eA * X) / (eA * X))
      (fareyFLt (eC * X) / (eC * X))
    have htri2 := abs_sub (2 * (fareyFLt (eB * X) / (eB * X))) (fareyFLt (eA * X) / (eA * X))
    have h2 : |2 * (fareyFLt (eB * X) / (eB * X))| = 2 * |fareyFLt (eB * X) / (eB * X)| := by
      rw [abs_mul, abs_of_pos two_pos]
    rw [show 2 * fareyFLt (eB * X) / (eB * X) = 2 * (fareyFLt (eB * X) / (eB * X)) by ring]
    linarith
  have hQf : |elemQf X| ≤ 2 * C_F * X ^ (-(1 / 2 : ℝ) + δ) := by
    rw [elemQf_eq_integral_fareyFLt hX_pos]
    have hbd_val : ∀ v ∈ Set.Ioc (0 : ℝ) (eC * X),
        |(fareyFLt v / v ^ 2) * elemW (v / X)| ≤ C_F * (eA * X) ^ (-(3 / 2 : ℝ) + δ) := by
      intro v hv
      by_cases hm : v / X ∈ Set.Ico eA eC
      · have hv_lo : eA * X ≤ v := (le_div_iff₀ hX_pos).mp hm.1
        rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hv.1)]
        calc (|fareyFLt v| / v ^ 2) * |elemW (v / X)|
            ≤ (C_F * v ^ (1 / 2 + δ) / v ^ 2) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right (hF v hv.1) (sq_nonneg v))
                (elemW_abs_le_one _) (abs_nonneg _)
                (div_nonneg (mul_nonneg hC_F_pos.le (Real.rpow_nonneg hv.1.le _)) (sq_nonneg v))
          _ = C_F * v ^ (-(3 / 2 : ℝ) + δ) := by
              rw [mul_one, mul_div_assoc]; congr 1
              rw [show v ^ 2 = v ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
                  ← Real.rpow_sub hv.1]; congr 1; ring
          _ ≤ C_F * (eA * X) ^ (-(3 / 2 : ℝ) + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (mul_pos eA_pos hX_pos) hv_lo (by linarith))
                hC_F_pos.le
      · rw [elemW_eq_zero_of_not_mem hm, mul_zero, abs_zero]
        exact mul_nonneg hC_F_pos.le (Real.rpow_nonneg (mul_pos eA_pos hX_pos).le _)
    have hlen : |eC * X - 0| = eC * X := by rw [sub_zero, abs_of_pos (mul_pos eC_pos hX_pos)]
    have hraw : |∫ v in (0 : ℝ)..(eC * X), (fareyFLt v / v ^ 2) * elemW (v / X)| ≤
        (C_F * (eA * X) ^ (-(3 / 2 : ℝ) + δ)) * (eC * X) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (v / X))
        (a := (0 : ℝ)) (b := eC * X) (C := C_F * (eA * X) ^ (-(3 / 2 : ℝ) + δ)) fun v hv => by
          rw [Set.uIoc_of_le (mul_pos eC_pos hX_pos).le] at hv
          simpa only [Real.norm_eq_abs] using hbd_val v hv
      simpa only [Real.norm_eq_abs, hlen] using h
    have heA_le1 : eA ^ (-(3 / 2 : ℝ) + δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos elem_order.1.le (by linarith)
    calc |∫ v in (0 : ℝ)..(eC * X), (fareyFLt v / v ^ 2) * elemW (v / X)|
        ≤ C_F * eC * (eA ^ (-(3 / 2 : ℝ) + δ) * (X ^ (-(3 / 2 : ℝ) + δ) * X)) := by
          rw [Real.mul_rpow eA_pos.le hX_pos.le] at hraw; linarith
      _ = C_F * eC * (eA ^ (-(3 / 2 : ℝ) + δ) * X ^ (-(1 / 2 : ℝ) + δ)) := by
          congr 2
          rw [show X ^ (-(3 / 2 : ℝ) + δ) * X = X ^ (-(3 / 2 : ℝ) + δ) * X ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ C_F * 2 * (1 * X ^ (-(1 / 2 : ℝ) + δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left elem_order.2.2.2.le hC_F_pos.le)
            (mul_le_mul_of_nonneg_right heA_le1 (Real.rpow_nonneg hX_pos.le _))
            (mul_nonneg (Real.rpow_nonneg eA_pos.le _) (Real.rpow_nonneg hX_pos.le _))
            (by positivity)
      _ = 2 * C_F * X ^ (-(1 / 2 : ℝ) + δ) := by ring
  rw [elemTf_eq_elemPf_add_elemQf hX_pos]
  linarith [abs_add_le (elemPf X) (elemQf X)]

/-- **Backward direction (`EQUIVALENCE`, B14.12 ⇐):**
`RiemannHypothesis` implies `weightedEnergyTfLocal ε < ⊤` for every `ε > 0`.
(Standalone `RiemannHypothesis` remains `STRICTLY OPEN`.) -/
theorem RH_imp_weightedEnergyTf_lt_top (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤ := by
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  obtain ⟨C_T, hC_T_pos, hT⟩ := abs_elemTf_le_rpow_of_RH hRH hδ0 hδ1
  unfold weightedEnergyTfLocal
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) from
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      MeasureTheory.lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Near region (0, 1]: supported on (1 / eC, 1] and uniformly bounded
    have hbd1 : ∫⁻ X in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2) ≤
        ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (eC ^ (2 * ε)) := by
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun X hX => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hle : X ≤ 1 / eC
      · rw [FareyA11MellinObstruction.elemTf_eq_zero_of_le hle]; simp [Real.rpow_nonneg eC_pos.le]
      · push Not at hle
        rw [elemTf_eq_elemW_inv_on_Ioc hX.1 hX.2]
        have hW2 : elemW (1 / X) ^ 2 ≤ 1 := by
          have := elemW_abs_le_one (1 / X)
          nlinarith [sq_abs (elemW (1 / X)), abs_nonneg (elemW (1 / X))]
        have hXp : X ^ (-2 * ε) ≤ eC ^ (2 * ε) := by
          calc X ^ (-2 * ε) ≤ (1 / eC) ^ (-2 * ε) :=
                Real.rpow_le_rpow_of_nonpos (div_pos one_pos eC_pos) hle.le (by linarith)
            _ = eC ^ (2 * ε) := by
                rw [one_div, Real.inv_rpow eC_pos.le, show -2 * ε = -(2 * ε) by ring,
                    Real.rpow_neg eC_pos.le, inv_inv]
        calc X ^ (-2 * ε) * elemW (1 / X) ^ 2
            ≤ eC ^ (2 * ε) * 1 := mul_le_mul hXp hW2 (sq_nonneg _) (Real.rpow_nonneg eC_pos.le _)
          _ = eC ^ (2 * ε) := mul_one _
    refine lt_of_le_of_lt hbd1 ?_
    rw [MeasureTheory.setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
  · -- Tail region (1, ∞): dominated by C_T^2 * X^(-1 - 2*(ε - δ))
    have hexp_lt : -1 - 2 * (ε - δ) < -1 := by linarith
    have hint_rpow : IntegrableOn (fun X : ℝ => C_T ^ 2 * X ^ (-1 - 2 * (ε - δ)))
        (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul (C_T ^ 2)
    have hfin_rpow : ∫⁻ X in Set.Ioi (1 : ℝ), ENNReal.ofReal (C_T ^ 2 * X ^ (-1 - 2 * (ε - δ))) < ⊤ := by
      have := hint_rpow.hasFiniteIntegral
      rwa [hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        exact mul_nonneg (sq_nonneg C_T) (Real.rpow_nonneg (lt_trans zero_lt_one hX).le _))] at this
    refine lt_of_le_of_lt (MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun X hX => ?_) hfin_rpow
    have hX_pos : 0 < X := lt_trans zero_lt_one hX
    refine ENNReal.ofReal_le_ofReal ?_
    have htf2 : elemTf X ^ 2 ≤ C_T ^ 2 * X ^ (-1 + 2 * δ) := by
      have h1 := hT X hX.le
      calc elemTf X ^ 2 = |elemTf X| ^ 2 := (sq_abs _).symm
        _ ≤ (C_T * X ^ (-(1 / 2 : ℝ) + δ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C_T ^ 2 * (X ^ (-(1 / 2 : ℝ) + δ)) ^ 2 := mul_pow _ _ 2
        _ = C_T ^ 2 * X ^ (-1 + 2 * δ) := by
            rw [← Real.rpow_natCast (X ^ (-(1 / 2 : ℝ) + δ)) 2, ← Real.rpow_mul hX_pos.le]; congr 2; ring
    calc X ^ (-2 * ε) * elemTf X ^ 2
        ≤ X ^ (-2 * ε) * (C_T ^ 2 * X ^ (-1 + 2 * δ)) :=
          mul_le_mul_of_nonneg_left htf2 (Real.rpow_nonneg hX_pos.le _)
      _ = C_T ^ 2 * (X ^ (-2 * ε) * X ^ (-1 + 2 * δ)) := by ring
      _ = C_T ^ 2 * X ^ (-1 - 2 * (ε - δ)) := by
          rw [← Real.rpow_add hX_pos]; congr 2; ring

/-! ## Section 6: Main Equivalence Theorem (`EQUIVALENCE`, B14.12) -/

/-- **Main B14.12 equivalence (`EQUIVALENCE`):**
`RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∫⁻ X in (0, ∞), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2) < ⊤`.
This is a pure-Mathlib logical equivalence; standalone `RiemannHypothesis` remains `STRICTLY OPEN`. -/
theorem riemannHypothesis_iff_weightedEnergyTf_lt_top :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → weightedEnergyTfLocal ε < ⊤ :=
  ⟨RH_imp_weightedEnergyTf_lt_top, weightedEnergyTf_lt_top_imp_RH⟩

end CasuCasu.B14WeightedEnergyRH
