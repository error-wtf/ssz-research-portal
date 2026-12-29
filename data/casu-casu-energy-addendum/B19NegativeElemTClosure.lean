import Mathlib
import A11DirectClosure
import FareyA11MellinObstruction
import B16NegativeBoundaryClosure

/-!
# B19NegativeElemTClosure — Direct Negative Dyadic Mellin–Landau Closure for `elemT` (B19.20)

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib (`56a00585`) + `A11DirectClosure`
+ `FareyA11MellinObstruction` + `B16NegativeBoundaryClosure`.
Status label: `CONDITIONAL_TRANSFER` (`NegativeElemTBudget`, B19.28, and standalone
`RiemannHypothesis` remain **`STRICTLY OPEN`**).

Formalizes B19.20 — the direct negative dyadic Mellin–Landau closure for
`RH.A11.Dirichlet.elemT` itself, reusing the finite Taylor continuation pattern of
`B16NegativeBoundaryClosure`. Because the Mellin transform of `elemT` is
`mellinElemW s / riemannZeta (s + 1)` without the extra `s / (s + 1)` factor, the
meromorphic continuation function simplifies to `Q(s) = (s * elemMellinClosed s) / zetaJ s
- I₀(s) + F_-(s)` with no `(s + 1)` denominator factor.

Defines and proves:
1. `NegativeElemTBudget`: the open dyadic `L¹` hypothesis on `max 0 (-elemT X)` at
   exponent `1 / 2 + ε`.
2. `elemT_neg_mellin_integrableOn`: under `NegativeElemTBudget`, for every `σ > -1 / 2`,
   `IntegrableOn (fun X => max 0 (-elemT X) * X ^ (-σ - 1)) (Set.Ioi 0) volume`.
3. `elemT_neg_mellin_complex_integrableOn`: the complex Mellin integrand of
   `max 0 (-elemT X)` is integrable on `Set.Ioi 0` for `-1 / 2 < s.re`.
4. `elemT_neg_mellin_differentiableOn`: under `NegativeElemTBudget`,
   `s ↦ ∫ X in Set.Ioi 0, ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1)` is
   holomorphic on `{s : ℂ | -(1 : ℝ) / 2 < s.re}`.
5. `elemT_mellin_no_zero_cancellation`: for any zero `ρ` of `riemannZeta` with
   `1 / 2 < ρ.re < 1`, `s₀ = ρ - 1` satisfies
   `-(1 : ℝ) / 2 < s₀.re ∧ s₀.re < 0 ∧ mellinElemW s₀ ≠ 0 ∧ riemannZeta (s₀ + 1) = 0`.
6. `rh_of_negative_elemT_budget : NegativeElemTBudget → RiemannHypothesis`
   (`CONDITIONAL_TRANSFER` only).
7. `negativeElemTBudget_of_high_mid_pos_budget` and `rh_of_b19_high_mid_pos_budget`:
   conditional transfer from the B19.19 reduction inequality
   `∫_Y^{2Y} max 0 (-elemT X) ≤ ∫_Y^{2Y} max 0 (C_Y X) + O(√Y (1 + log Y)^4)`
   (passed explicitly as `hred` without importing `B19TwoThirdSectorClosure`) together
   with a dyadic `Y^(1/2 + ε)` positive-part budget on `C_Y`.

**Honesty note:** Every theorem yielding `RiemannHypothesis` takes an open arithmetic
hypothesis (`NegativeElemTBudget`, or the B19.19 reduction together with the positive-part
budget on `C_Y`) explicitly. `NegativeElemTBudget`, B19.28, and standalone
`RiemannHypothesis` remain **`STRICTLY OPEN`**.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal Topology Nat
open Finset Real Complex MeasureTheory Filter Set Metric intervalIntegral

namespace CasuCasu.B19NegativeElemTClosure

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11MellinObstruction
open CasuCasu.B16NegativeBoundaryClosure
open RH.A11 RH.A11.Elem RH.A11.Dirichlet RH.A11.Zeta
open RH.A11.EtaExt RH.A11.Swap RH.A11.Continuation RH.A11.Closure

noncomputable section

/-! ### 1. Open Dyadic Negative-Part Hypothesis -/

/-- **Open arithmetic hypothesis (B19.20 / B19.28):** dyadic `L¹` budget for the negative
part of `RH.A11.Dirichlet.elemT` at exponent `1 / 2 + ε`. This proposition remains
**`STRICTLY OPEN`**. -/
def NegativeElemTBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
    ∫ X in Y..(2 * Y), max 0 (-RH.A11.Dirichlet.elemT X) ≤ C * Y ^ (1 / 2 + ε)

/-! ### 2. Elementary Measurability, Support, and Mellin–Laplace Helpers -/

private lemma ofReal_cpow_eq_exp_b19 {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

private lemma aestronglyMeasurable_ofReal_cpow_b19 {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioi (0 : ℝ)) (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w) (volume.restrict S) := by
  have hm : Measurable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hSm] with t ht
  exact (ofReal_cpow_eq_exp_b19 (hS ht) w).symm

private lemma measurable_elemT_neg : Measurable (fun X : ℝ => max 0 (-elemT X)) :=
  measurable_const.max elemT_measurable.neg

private lemma elemT_neg_eq_zero_of_le {X : ℝ} (hX : X ≤ 1 / eC) :
    max 0 (-elemT X) = 0 := by
  rw [elemT_eq_zero_of_le hX]
  simp

private lemma abs_elemT_neg_le (X : ℝ) :
    |max 0 (-elemT X)| ≤ 1 + Real.log (25 / 16) := by
  rw [abs_of_nonneg (le_max_left _ _)]
  have hB : 0 ≤ 1 + Real.log (25 / 16) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  exact max_le hB (le_trans (neg_le_abs _) (abs_elemT_le X))

private lemma Ioi_zero_eq_union : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
  ext x
  simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  constructor
  · intro hx
    by_cases h : x ≤ 1
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (lt_of_not_ge h)
  · rintro (⟨hx, _⟩ | hx)
    · exact hx
    · linarith

private lemma disjoint_Ioc_Ioi_one : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact not_lt_of_ge h1.2 h2

/-- Mellin–Laplace integral substitution `X = exp u` on `Ioi 1` for complex integrands. -/
private lemma mellin_Ioi_one_eq_laplace_b19 (f : ℝ → ℝ) (s : ℂ) :
    (∫ X in Set.Ioi (1 : ℝ), (f X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      laplaceC (fun u => f (Real.exp u)) s := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext X
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr hu
    · intro hX
      exact ⟨Real.log X, Real.log_pos hX, Real.exp_log (by linarith)⟩
  rw [← himg]
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt Real.exp (Real.exp u) (Set.Ioi (0 : ℝ)) u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    Real.exp_injective.injOn]
  unfold laplaceC
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have he : 0 < Real.exp u := Real.exp_pos u
  rw [abs_of_pos he, Complex.real_smul, ofReal_cpow_eq_exp_b19 he, Real.log_exp,
      Complex.ofReal_exp]
  calc Complex.exp (u : ℂ) * ((f (Real.exp u) : ℂ) * Complex.exp ((-s - 1) * (u : ℂ)))
      = (f (Real.exp u) : ℂ) *
          (Complex.exp (u : ℂ) * Complex.exp ((-s - 1) * (u : ℂ))) := by ring
    _ = (f (Real.exp u) : ℂ) * Complex.exp ((u : ℂ) + (-s - 1) * (u : ℂ)) := by
          rw [← Complex.exp_add]
    _ = (f (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) := by congr 2; ring

/-- Entirety of the compactly supported low-end Mellin integral
`s ↦ ∫ X in Ioc 0 1, (f X : ℂ) * X^(-s-1)` for any measurable bounded `f` vanishing on `≤ 1 / eC`. -/
private lemma low_end_mellin_differentiable_of_bound {f : ℝ → ℝ} {M : ℝ}
    (hf_m : Measurable f) (hM_nn : 0 ≤ M)
    (hf_zero : ∀ X : ℝ, X ≤ 1 / eC → f X = 0)
    (hf_bd : ∀ X : ℝ, |f X| ≤ M) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ X in Set.Ioc (0 : ℝ) 1, (f X : ℂ) * (X : ℂ) ^ (-s - 1)) := by
  have hIoc_eq : ∀ s : ℂ,
      (∫ X in Set.Ioc (0 : ℝ) 1, (f X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      ∫ X in Set.Ioc (1 / eC) 1, (f X : ℂ) * (X : ℂ) ^ (-s - 1) := by
    intro s
    have hsub : Set.Ioc (1 / eC) 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun x hx => ⟨lt_trans (by positivity [eC_pos]) hx.1, hx.2⟩
    rw [← Set.inter_eq_self_of_subset_right hsub,
        ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    by_cases hgt : 1 / eC < X
    · rw [Set.indicator_of_mem (show X ∈ Set.Ioc (1 / eC) 1 from ⟨hgt, hX.2⟩)]
    · rw [Set.indicator_of_notMem (fun hm => hgt hm.1),
          hf_zero X (le_of_not_gt hgt), Complex.ofReal_zero, zero_mul]
  have hrew : (fun s : ℂ =>
        ∫ X in Set.Ioc (0 : ℝ) 1, (f X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      fun s : ℂ => ∫ X in Set.Ioc (1 / eC) 1, (f X : ℂ) * (X : ℂ) ^ (-s - 1) :=
    funext hIoc_eq
  rw [hrew]
  intro s₀
  let Φ : ℂ → ℝ → ℂ := fun s X => (f X : ℂ) * (X : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s X => -((Real.log X : ℂ) * ((f X : ℂ) * (X : ℂ) ^ (-s - 1)))
  set B : ℝ := Real.log eC * (M * eC ^ (|s₀.re| + 2))
  have hbound_int : IntegrableOn (fun _ : ℝ => B) (Set.Ioc (1 / eC) 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hX_pow_bd : ∀ X ∈ Set.Ioc (1 / eC) 1, ∀ s ∈ Metric.ball s₀ 1,
      X ^ (-s.re - 1) ≤ eC ^ (|s₀.re| + 2) := by
    intro X hX s hs
    have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
    have hs_re : s.re ≤ |s₀.re| + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
      simp only [Complex.sub_re] at h
      linarith [(abs_lt.mp h).2, le_abs_self s₀.re]
    have heC_ge1 : (1 : ℝ) ≤ eC := by unfold eC; norm_num
    by_cases hexp : -s.re - 1 ≤ 0
    · calc X ^ (-s.re - 1)
          ≤ (1 / eC) ^ (-s.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos zero_lt_one eC_pos) hX.1.le hexp
        _ = eC ^ (s.re + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, ← Real.rpow_neg eC_pos.le]
            congr 1; ring
        _ ≤ eC ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le heC_ge1 (by linarith)
    · push Not at hexp
      calc X ^ (-s.re - 1)
          ≤ (1 : ℝ) ^ (-s.re - 1) := Real.rpow_le_rpow hX_pos.le hX.2 hexp.le
        _ = 1 := Real.one_rpow _
        _ ≤ eC ^ (|s₀.re| + 2) := Real.one_le_rpow heC_ge1 (by linarith [abs_nonneg s₀.re])
  have hderiv : HasDerivAt (fun s : ℂ => ∫ X in Set.Ioc (1 / eC) 1, Φ s X)
      (∫ X in Set.Ioc (1 / eC) 1, Φ' s₀ X) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := fun _ => B) (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        (Complex.continuous_ofReal.measurable.comp hf_m).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_b19 measurableSet_Ioc
            (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s - 1))
    · refine (integrableOn_const (C := M * eC ^ (|s₀.re| + 2))
        (hs := measure_Ioc_lt_top.ne)).mono'
        ((Complex.continuous_ofReal.measurable.comp hf_m).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_b19 measurableSet_Ioc
            (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s₀ - 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s₀ - 1).re = -s₀.re - 1 by simp]
      exact mul_le_mul (hf_bd X)
        (hX_pow_bd X hX s₀ (Metric.mem_ball_self zero_lt_one))
        (Real.rpow_nonneg hX_pos.le _) hM_nn
    · have hm_f : AEStronglyMeasurable (fun X : ℝ => (f X : ℂ))
          (volume.restrict (Set.Ioc (1 / eC) 1)) :=
        (Complex.continuous_ofReal.measurable.comp hf_m).aestronglyMeasurable
      have hm_l : AEStronglyMeasurable (fun X : ℝ => (Real.log X : ℂ))
          (volume.restrict (Set.Ioc (1 / eC) 1)) :=
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
      exact (hm_l.mul (hm_f.mul (aestronglyMeasurable_ofReal_cpow_b19 measurableSet_Ioc
        (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX s hs
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      have hlog_bd : |Real.log X| ≤ Real.log eC := by
        rw [abs_of_nonpos (Real.log_nonpos hX_pos.le hX.2)]
        have h1 : Real.log (1 / eC) ≤ Real.log X :=
          Real.log_le_log (by positivity [eC_pos]) hX.1.le
        rw [one_div, Real.log_inv] at h1
        linarith
      dsimp only [Φ', B]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp]
      exact mul_le_mul hlog_bd
        (mul_le_mul (hf_bd X) (hX_pow_bd X hX s hs)
          (Real.rpow_nonneg hX_pos.le _) hM_nn)
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        (Real.log_nonneg (by unfold eC; norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX s _
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 := h1.const_cpow (Or.inl (show (X : ℂ) ≠ 0 by exact_mod_cast hX_pos.ne'))
      have h3 := h2.const_mul (f X : ℂ)
      rw [← Complex.ofReal_log hX_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hderiv.differentiableAt

/-! ### 3. Negative-Part Mellin Integrability and Holomorphy -/

/-- **Negative-part Mellin integrability on `(0, ∞)`:** under `NegativeElemTBudget`,
`X ↦ max 0 (-elemT X) * X^(-σ-1)` is integrable on `Set.Ioi 0` for every `σ > -1 / 2`. -/
theorem elemT_neg_mellin_integrableOn (hbud : NegativeElemTBudget) {σ : ℝ}
    (hσ : -(1 : ℝ) / 2 < σ) :
    IntegrableOn (fun X : ℝ => max 0 (-elemT X) * X ^ (-σ - 1)) (Set.Ioi (0 : ℝ)) volume := by
  rw [Ioi_zero_eq_union]
  refine IntegrableOn.union ?_ ?_
  · set M : ℝ := 1 + Real.log (25 / 16)
    have hM_nn : 0 ≤ M := by dsimp [M]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
    set B : ℝ := M * max 1 (eC ^ (σ + 1))
    have hm : AEStronglyMeasurable (fun X : ℝ => max 0 (-elemT X) * X ^ (-σ - 1))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (measurable_elemT_neg.mul (measurable_id.pow_const (-σ - 1))).aestronglyMeasurable
    refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
    by_cases hle : X ≤ 1 / eC
    · rw [elemT_neg_eq_zero_of_le hle, zero_mul, norm_zero]
      dsimp [B]
      exact mul_nonneg hM_nn (le_trans zero_le_one (le_max_left _ _))
    · push Not at hle
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX.1.le _))]
      have hpow : X ^ (-σ - 1) ≤ max 1 (eC ^ (σ + 1)) := by
        by_cases hexp : -σ - 1 ≤ 0
        · refine le_trans ?_ (le_max_right _ _)
          have h1 := Real.rpow_le_rpow_of_nonpos (div_pos zero_lt_one eC_pos) hle.le hexp
          have hval : (1 / eC) ^ (-σ - 1) = eC ^ (σ + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, ← Real.rpow_neg eC_pos.le]
            congr 1; ring
          rwa [hval] at h1
        · push Not at hexp
          refine le_trans ?_ (le_max_left _ _)
          calc X ^ (-σ - 1)
              ≤ (1 : ℝ) ^ (-σ - 1) := Real.rpow_le_rpow hX.1.le hX.2 hexp.le
            _ = 1 := Real.one_rpow _
      have hf : max 0 (-elemT X) ≤ M := by
        simpa [abs_of_nonneg (le_max_left (0 : ℝ) (-elemT X))] using abs_elemT_neg_le X
      exact mul_le_mul hf hpow (Real.rpow_nonneg hX.1.le _) hM_nn
  · set ε : ℝ := (σ + 1 / 2) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC_nn, hC_bd⟩ := hbud ε hε_pos
    have hm_pow : Measurable (fun X : ℝ => max 0 (-elemT X) * X ^ (-σ - 1)) :=
      measurable_elemT_neg.mul (measurable_id.pow_const (-σ - 1))
    refine ⟨hm_pow.aestronglyMeasurable, ?_⟩
    have hcov : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
      ext X
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hX
        have hpos : 0 < Real.log X / Real.log 2 :=
          div_pos (Real.log_pos hX) (Real.log_pos (by norm_num))
        set n : ℕ := ⌈Real.log X / Real.log 2⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈Real.log X / Real.log 2⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (fun h0 => by linarith [Nat.ceil_eq_zero.mp h0])
        refine ⟨n, ?_, ?_⟩
        · have hlt : (n : ℝ) < Real.log X / Real.log 2 :=
            Nat.lt_ceil.mp (by omega : n < ⌈Real.log X / Real.log 2⌉₊)
          have hlog : (n : ℝ) * Real.log 2 < Real.log X :=
            (lt_div_iff₀ (Real.log_pos (by norm_num))).mp hlt
          have := Real.exp_lt_exp.mpr hlog
          rwa [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
        · have hle : Real.log X / Real.log 2 ≤ ((n + 1 : ℕ) : ℝ) := by
            rw [show n + 1 = ⌈Real.log X / Real.log 2⌉₊ by omega]
            exact Nat.le_ceil _
          have hlog : Real.log X ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 :=
            (div_le_iff₀ (Real.log_pos (by norm_num))).mp hle
          have := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
      · rintro ⟨n, h1, _⟩
        exact lt_of_le_of_lt (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) h1
    have hsum_r : Summable (fun n : ℕ => C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      have hlt : (2 : ℝ) ^ (-ε) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt).mul_left C
    have hdyad : ∀ n : ℕ,
        (∫⁻ X in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      intro n
      set Y : ℝ := (2 : ℝ) ^ n
      have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hY_pos : 0 < Y := by linarith
      have h2Y : (2 : ℝ) ^ (n + 1) = 2 * Y := by dsimp [Y]; ring
      rw [h2Y]
      have hle_pt : ∀ X ∈ Set.Ioc Y (2 * Y),
          ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ ≤
          ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (max 0 (-elemT X)) := by
        intro X hX
        have hX_pos : 0 < X := lt_trans hY_pos hX.1
        have hnn : 0 ≤ max 0 (-elemT X) * X ^ (-σ - 1) :=
          mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)
        rw [← ofReal_norm, Real.norm_of_nonneg hnn, mul_comm,
            ENNReal.ofReal_mul (Real.rpow_nonneg hX_pos.le _)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hY_pos hX.1.le (by linarith))
      have hint_Y : IntegrableOn (fun X : ℝ => max 0 (-elemT X)) (Set.Ioc Y (2 * Y)) volume := by
        refine (integrableOn_const (C := 1 + Real.log (25 / 16))
          (hs := measure_Ioc_lt_top.ne)).mono' measurable_elemT_neg.aestronglyMeasurable ?_
        filter_upwards with X
        rw [Real.norm_eq_abs]
        exact abs_elemT_neg_le X
      calc ∫⁻ X in Set.Ioc Y (2 * Y), ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ
          ≤ ∫⁻ X in Set.Ioc Y (2 * Y),
              ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (max 0 (-elemT X)) :=
            setLIntegral_mono' measurableSet_Ioc hle_pt
        _ = ENNReal.ofReal (Y ^ (-σ - 1)) *
              ∫⁻ X in Set.Ioc Y (2 * Y), ENNReal.ofReal (max 0 (-elemT X)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Y ^ (-σ - 1)) *
              ENNReal.ofReal (∫ X in Y..(2 * Y), max 0 (-elemT X)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_Y
                  (Filter.Eventually.of_forall fun _ => le_max_left _ _),
                ← intervalIntegral.integral_of_le (by linarith : Y ≤ 2 * Y)]
        _ ≤ ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (C * Y ^ (1 / 2 + ε)) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hC_bd Y hY1)) zero_le
        _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hY_pos.le _)]
            congr 1
            have hexp : Y ^ (-σ - 1) * Y ^ (1 / 2 + ε) = ((2 : ℝ) ^ (-ε)) ^ n := by
              rw [← Real.rpow_add hY_pos,
                  show (-σ - 1) + (1 / 2 + ε) = -ε by dsimp [ε]; ring]
              dsimp [Y]
              rw [← Real.rpow_natCast (2 : ℝ) n,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) n,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            calc Y ^ (-σ - 1) * (C * Y ^ (1 / 2 + ε))
                = C * (Y ^ (-σ - 1) * Y ^ (1 / 2 + ε)) := by ring
              _ = C * ((2 : ℝ) ^ (-ε)) ^ n := by rw [hexp]
    have hle_tot : (∫⁻ X in Set.Ioi (1 : ℝ), ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      rw [hcov]
      calc ∫⁻ X in ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
              ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ
          ≤ ∑' n : ℕ, ∫⁻ X in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
              ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) :=
            ENNReal.tsum_le_tsum hdyad
        _ = ENNReal.ofReal (∑' n : ℕ, C * ((2 : ℝ) ^ (-ε)) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_r).symm
    exact lt_of_le_of_lt hle_tot ENNReal.ofReal_lt_top

/-- Complex Mellin integrand of `max 0 (-elemT X)` is integrable on `Set.Ioi 0`
for every `s : ℂ` with `-1 / 2 < s.re`. -/
theorem elemT_neg_mellin_complex_integrableOn (hbud : NegativeElemTBudget) {s : ℂ}
    (hs : -(1 : ℝ) / 2 < s.re) :
    IntegrableOn (fun X : ℝ => ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      (Set.Ioi (0 : ℝ)) volume := by
  have hr := elemT_neg_mellin_integrableOn hbud hs
  have hm : AEStronglyMeasurable
      (fun X : ℝ => ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_elemT_neg).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_b19 measurableSet_Ioi (fun _ h => h) (-s - 1))
  refine hr.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
      Complex.norm_cpow_eq_rpow_re_of_pos hX, show (-s - 1).re = -s.re - 1 by simp]

private lemma elemT_neg_laplace_integrableOn (hbud : NegativeElemTBudget) {σ : ℝ}
    (hσ : -(1 : ℝ) / 2 < σ) :
    IntegrableOn (fun u : ℝ => max 0 (-elemT (Real.exp u)) * Real.exp (-σ * u))
      (Set.Ioi (0 : ℝ)) volume := by
  have hm : AEStronglyMeasurable
      (fun u : ℝ => max 0 (-elemT (Real.exp u)) * Real.exp (-σ * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((measurable_elemT_neg.comp Real.continuous_exp.measurable).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      |>.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hr := ((elemT_neg_mellin_integrableOn hbud hσ).mono_set
    (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) :
      Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ))).hasFiniteIntegral
  have hlint := RH.A11.mellin_lintegral_eq_laplace
    (fun u => ENNReal.ofReal (max 0 (-elemT (Real.exp u)))) σ
  have hlhs : (∫⁻ X in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (max 0 (-elemT (Real.exp (Real.log X)))) *
          ENNReal.ofReal (X ^ (-σ - 1))) =
      ∫⁻ X in Set.Ioi (1 : ℝ), ‖max 0 (-elemT X) * X ^ (-σ - 1)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    have hX_pos : 0 < X := lt_trans zero_lt_one hX
    rw [Real.exp_log hX_pos, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)),
        ENNReal.ofReal_mul (le_max_left _ _)]
  have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (max 0 (-elemT (Real.exp u))) *
          ENNReal.ofReal (Real.exp (-σ * u))) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ‖max 0 (-elemT (Real.exp u)) * Real.exp (-σ * u)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (le_max_left _ _)]
  change (∫⁻ u in Set.Ioi (0 : ℝ),
    ‖max 0 (-elemT (Real.exp u)) * Real.exp (-σ * u)‖ₑ) < ⊤
  rw [← hrhs, ← hlint, hlhs]
  exact hr

private lemma elemT_neg_laplace_differentiableOn (hbud : NegativeElemTBudget) :
    DifferentiableOn ℂ (laplaceC (fun u => max 0 (-elemT (Real.exp u))))
      {s : ℂ | -(1 : ℝ) / 2 < s.re} := by
  intro s hs
  set σ : ℝ := (-(1 : ℝ) / 2 + s.re) / 2
  have hσ_gt : -(1 : ℝ) / 2 < σ := by dsimp [σ]; linarith [show -(1 : ℝ) / 2 < s.re from hs]
  have hσ_lt : σ < s.re := by dsimp [σ]; linarith [show -(1 : ℝ) / 2 < s.re from hs]
  have hm_g : AEStronglyMeasurable (fun u : ℝ => max 0 (-elemT (Real.exp u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_elemT_neg.comp Real.continuous_exp.measurable).aestronglyMeasurable
  exact (laplaceC_differentiableAt hm_g (fun _ _ => le_max_left _ _)
    (elemT_neg_laplace_integrableOn hbud hσ_gt) hσ_lt).differentiableWithinAt

/-- **Holomorphy of the negative-part Mellin transform of `elemT`:** under
`NegativeElemTBudget`,
`s ↦ ∫ X in Set.Ioi 0, ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1)` is holomorphic
on `{s : ℂ | -(1 : ℝ) / 2 < s.re}`. -/
theorem elemT_neg_mellin_differentiableOn (hbud : NegativeElemTBudget) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ X in Set.Ioi (0 : ℝ),
        ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      {s : ℂ | -(1 : ℝ) / 2 < s.re} := by
  have hlow : Differentiable ℂ (fun s : ℂ =>
      ∫ X in Set.Ioc (0 : ℝ) 1, ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1)) :=
    low_end_mellin_differentiable_of_bound measurable_elemT_neg
      (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
      (fun _ hX => elemT_neg_eq_zero_of_le hX)
      abs_elemT_neg_le
  have htail := elemT_neg_laplace_differentiableOn hbud
  have hsum : DifferentiableOn ℂ
      (fun s : ℂ =>
        (∫ X in Set.Ioc (0 : ℝ) 1, ((max 0 (-elemT X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1)) +
        laplaceC (fun u => max 0 (-elemT (Real.exp u))) s)
      {s : ℂ | -(1 : ℝ) / 2 < s.re} :=
    (hlow.differentiableOn).add htail
  refine hsum.congr fun s hs => ?_
  have hint := elemT_neg_mellin_complex_integrableOn hbud hs
  rw [Ioi_zero_eq_union,
      MeasureTheory.setIntegral_union disjoint_Ioc_Ioi_one measurableSet_Ioi
        (hint.mono_set (fun _ hx => hx.1))
        (hint.mono_set (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))),
      mellin_Ioi_one_eq_laplace_b19 (fun X => max 0 (-elemT X)) s]

/-! ### 4. Non-Cancellation of Off-Line Zeros -/

/-- No zero `ρ` of `riemannZeta` with `1 / 2 < ρ.re < 1` is cancelled by `mellinElemW` at
`s₀ = ρ - 1`. -/
theorem elemT_mellin_no_zero_cancellation {ρ : ℂ}
    (hlo : 1 / 2 < ρ.re) (hhi : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    let s₀ := ρ - 1;
    -(1 : ℝ) / 2 < s₀.re ∧ s₀.re < 0 ∧ mellinElemW s₀ ≠ 0 ∧ riemannZeta (s₀ + 1) = 0 := by
  dsimp only
  set s₀ : ℂ := ρ - 1
  have hs0_lo : -(1 : ℝ) / 2 < s₀.re := by simp [s₀]; linarith
  have hs0_hi : s₀.re < 0 := by simp [s₀]; linarith
  have hM_ne : mellinElemW s₀ ≠ 0 := mellinElemW_ne_zero_of_re_ne_zero (ne_of_lt hs0_hi)
  have hz_eq : riemannZeta (s₀ + 1) = 0 := by
    rw [show s₀ + 1 = ρ by dsimp [s₀]; ring]
    exact hz
  exact ⟨hs0_lo, hs0_hi, hM_ne, hz_eq⟩

/-! ### 5. Conditional RH Transfer via Landau's Finite Taylor Continuation (B19.20) -/

private lemma riemannHypothesis_of_no_zero_right_strip_b19
    (hno : ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → riemannZeta ρ ≠ 0) :
    RiemannHypothesis := by
  intro ρ hz hnt hne1
  have ⟨hre_pos, hre_lt1⟩ := nontrivial_zero_mem_open_strip hz hnt hne1
  have hno_gt : ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → s.re ≤ 1 / 2 := by
    intro s hsz _
    by_contra hgt; push Not at hgt
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hsz
    exact hno s hgt hlt1 hsz
  have hle : ρ.re ≤ 1 / 2 := hno_gt ρ hz hne1
  have hge : 1 / 2 ≤ ρ.re := by
    set w := 1 - ρ
    have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n hn => by
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      have hw_pos : 0 < w.re := by dsimp [w]; simp; linarith
      linarith
    have hw_ne1 : w ≠ 1 := fun hw1 => by
      have : ρ = 0 := by dsimp [w] at hw1; linear_combination -hw1
      rw [this] at hre_pos; simp at hre_pos
    have hfe := riemannZeta_one_sub hw_neg hw_ne1
    rw [show 1 - w = ρ by dsimp [w]; ring, hz] at hfe
    have hgam_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_neg
    have hpi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
      exact Complex.exp_ne_zero _
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hw_eq : w = 2 * (k : ℂ) + 1 :=
        mul_left_cancel₀ hpi_c (by linear_combination 2 * hk)
      have hw_re_eq : w.re = 2 * (k : ℝ) + 1 := by rw [hw_eq]; simp
      have hw_in : 0 < w.re ∧ w.re < 1 := by dsimp [w]; simp; constructor <;> linarith
      have hk_gtZ : (-1 : ℤ) < k := by
        exact_mod_cast (by linarith [hw_re_eq, hw_in.1] : (-1 : ℝ) < (k : ℝ))
      have hk_ltZ : k < (0 : ℤ) := by
        exact_mod_cast (by linarith [hw_re_eq, hw_in.2] : (k : ℝ) < (0 : ℝ))
      omega
    have hw_z : riemannZeta w = 0 :=
      (mul_eq_zero.mp hfe.symm).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hgam_ne) hcos_ne)
    have hw_le : w.re ≤ 1 / 2 := hno_gt w hw_z hw_ne1
    dsimp [w] at hw_le; simp at hw_le; linarith
  linarith

/-- **Conditional RH transfer from `NegativeElemTBudget` (B19.20, `CONDITIONAL_TRANSFER`):**
under the **open** hypothesis `NegativeElemTBudget`, Mathlib's `RiemannHypothesis` follows
via Landau's finite Taylor continuation applied directly to `elemT`.

**Honesty status:** `NegativeElemTBudget`, B19.28, and standalone `RiemannHypothesis`
remain **`STRICTLY OPEN`**. -/
theorem rh_of_negative_elemT_budget (hbud : NegativeElemTBudget) : RiemannHypothesis := by
  let g : ℝ → ℝ := fun u => elemT (Real.exp u) + max 0 (-elemT (Real.exp u))
  have hg_m : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((elemT_measurable.add measurable_elemT_neg).comp
      Real.continuous_exp.measurable).aestronglyMeasurable
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u := fun u _ => by
    dsimp only [g]
    linarith [le_max_right (0 : ℝ) (-elemT (Real.exp u))]
  let I₀ : ℂ → ℂ := fun s =>
    ∫ X in Set.Ioc (0 : ℝ) 1, (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)
  have hI₀_diff : Differentiable ℂ I₀ :=
    low_end_mellin_differentiable_of_bound elemT_measurable
      (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
      (fun _ hX => elemT_eq_zero_of_le hX)
      abs_elemT_le
  let Fneg : ℂ → ℂ := laplaceC (fun u => max 0 (-elemT (Real.exp u)))
  have hFneg_diff : DifferentiableOn ℂ Fneg {s : ℂ | -(1 : ℝ) / 2 < s.re} :=
    elemT_neg_laplace_differentiableOn hbud
  let Q : ℂ → ℂ := fun s => (s * elemMellinClosed s) / zetaJ s - I₀ s + Fneg s
  have hQ_diffAt : ∀ {s : ℂ}, -(1 : ℝ) / 2 < s.re → zetaJ s ≠ 0 → DifferentiableAt ℂ Q s := by
    intro s hs hJ
    have hnum : DifferentiableAt ℂ (fun w : ℂ => w * elemMellinClosed w) s :=
      differentiableAt_id.mul (elemMellinClosed_differentiable s)
    have hF_d : DifferentiableAt ℂ Fneg s :=
      hFneg_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
    exact ((hnum.div (zetaJ_differentiable s) hJ).sub (hI₀_diff s)).add hF_d
  have hT_lap_int : ∀ {s : ℂ}, 0 < s.re →
      IntegrableOn (fun u : ℝ => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) volume := by
    intro s hs
    have hm : AEStronglyMeasurable
        (fun u : ℝ => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        (elemT_measurable.comp Real.continuous_exp.measurable)).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    have hr := ((elemT_mellin_integrableOn hs).mono_set
      (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) :
        Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ))).hasFiniteIntegral
    have hlint := RH.A11.mellin_lintegral_eq_laplace
      (fun u => ENNReal.ofReal |elemT (Real.exp u)|) s.re
    have hlhs : (∫⁻ X in Set.Ioi (1 : ℝ),
          ENNReal.ofReal |elemT (Real.exp (Real.log X))| *
            ENNReal.ofReal (X ^ (-s.re - 1))) =
        ∫⁻ X in Set.Ioi (1 : ℝ), ‖(elemT X : ℂ) * (X : ℂ) ^ (-s - 1)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      rw [Real.exp_log hX_pos, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp,
          ENNReal.ofReal_mul (abs_nonneg _)]
    have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |elemT (Real.exp u)| * ENNReal.ofReal (Real.exp (-s.re * u))) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ‖(elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (-s * (u : ℂ)).re = -s.re * u by simp, ENNReal.ofReal_mul (abs_nonneg _)]
    change (∫⁻ u in Set.Ioi (0 : ℝ),
      ‖(elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ) < ⊤
    rw [← hrhs, ← hlint, hlhs]
    exact hr
  have hFneg_int_pos : ∀ {s : ℂ}, -(1 : ℝ) / 2 < s.re →
      IntegrableOn (fun u : ℝ => ((max 0 (-elemT (Real.exp u)) : ℝ) : ℂ) *
        Complex.exp (-s * (u : ℂ))) (Set.Ioi (0 : ℝ)) volume := by
    intro s hs
    have hr := elemT_neg_laplace_integrableOn hbud hs
    have hm : AEStronglyMeasurable
        (fun u : ℝ => ((max 0 (-elemT (Real.exp u)) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_elemT_neg.comp Real.continuous_exp.measurable)).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    refine hr.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _), Complex.norm_exp,
        show (-s * (u : ℂ)).re = -s.re * u by simp]
  have hlap_eq_Q : ∀ {s : ℂ}, 0 < s.re → laplaceC g s = Q s := by
    intro s hs
    have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
    have hz_ne : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    unfold laplaceC
    have hsplit : (fun u : ℝ => (g u : ℂ) * Complex.exp (-s * (u : ℂ))) =
        fun u => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) +
          ((max 0 (-elemT (Real.exp u)) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
      funext u; dsimp only [g]; push_cast; ring
    rw [hsplit, MeasureTheory.integral_add (hT_lap_int hs) (hFneg_int_pos (by linarith))]
    have hT_tail : (∫ u in Set.Ioi (0 : ℝ),
          (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) =
        (∫ X in Set.Ioi (0 : ℝ), (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) - I₀ s := by
      have hint := elemT_mellin_integrableOn hs
      have hsum : (∫ X in Set.Ioi (0 : ℝ), (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
          I₀ s + ∫ X in Set.Ioi (1 : ℝ), (elemT X : ℂ) * (X : ℂ) ^ (-s - 1) := by
        rw [Ioi_zero_eq_union,
            MeasureTheory.setIntegral_union disjoint_Ioc_Ioi_one measurableSet_Ioi
              (hint.mono_set (fun _ hx => hx.1))
              (hint.mono_set (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))]
      rw [hsum, mellin_Ioi_one_eq_laplace_b19 elemT s]
      unfold laplaceC; ring
    rw [hT_tail, elemT_mellin_eq_ratio hs]
    dsimp only [Q, Fneg]; unfold laplaceC
    rw [zetaJ_of_ne_zero hs_ne, show 1 + s = s + 1 by ring, mellinElemW_eq_closed hs_ne]
    field_simp [hs_ne, hz_ne]
  have hint_all : ∀ σ : ℝ, -(1 : ℝ) / 2 < σ →
      IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) volume := by
    intro σ hσ
    by_cases hle1 : σ ≤ 1
    · let U : Set ℂ := {w : ℂ | -(1 : ℝ) / 2 < w.re ∧ zetaJ w ≠ 0}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_compl_singleton.preimage zetaJ_differentiable.continuous)
      have hsub : (fun x : ℝ => (x : ℂ)) '' Set.Icc σ 1 ⊆ U := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨by simp; linarith [hx.1],
          zetaJ_ne_zero_of_real_gt_neg_one_uncond (by linarith [hx.1])⟩
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := compact_interval_uniform_ball hU_open hsub
      set r : ℝ := min r₀ 1
      have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
      have hr_sub : ∀ b ∈ Set.Icc σ 1, Metric.ball (b : ℂ) r ⊆ U :=
        fun b hb => (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₀_sub b hb)
      have hstep_pos : 0 < r / 4 := by linarith
      let P : ℝ → Prop := fun b =>
        IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume ∧
        (∀ w ∈ Metric.ball (b : ℂ) (r / 4), laplaceC g w = Q w)
      have hP0 : P 1 := by
        have hpos_shift : 0 < 1 - r / 4 := by have : r ≤ 1 := min_le_right _ _; linarith
        set s0 : ℂ := ((1 - r / 4 : ℝ) : ℂ)
        have hT_r : IntegrableOn (fun u : ℝ => elemT (Real.exp u) *
            Real.exp (-(1 - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume := by
          refine (hT_lap_int (s := s0) (by simp [s0, hpos_shift])).re.congr_fun
            (fun u _ => ?_) measurableSet_Ioi
          change (((elemT (Real.exp u) : ℂ) * Complex.exp (-s0 * (u : ℂ))).re) = _
          have : Complex.exp (-s0 * (u : ℂ)) = ((Real.exp (-(1 - r / 4) * u) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; simp [s0]
          rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hN_r : IntegrableOn (fun u : ℝ => max 0 (-elemT (Real.exp u)) *
            Real.exp (-(1 - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume :=
          elemT_neg_laplace_integrableOn hbud (by linarith)
        refine ⟨(hT_r.add hN_r).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi, ?_⟩
        intro w hw
        have hw_re : 0 < w.re := by
          have hd : ‖w - 1‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have := (Complex.abs_re_le_norm (w - 1)).trans_lt hd
          simp only [Complex.sub_re, Complex.one_re] at this
          linarith [(abs_lt.mp this).1]
        exact hlap_eq_Q hw_re
      have hadv : ∀ b ∈ Set.Icc σ 1, P b → P (max σ (b - r / 4)) := by
        intro b hb ⟨hint_b, heq_b⟩
        have hQ_diff : DifferentiableOn ℂ Q (Metric.ball (b : ℂ) r) := fun w hw =>
          (hQ_diffAt (hr_sub b hb hw).1 (hr_sub b hb hw).2).differentiableWithinAt
        let R : NNReal := ⟨3 * r / 4, by linarith⟩
        have hR_pos : 0 < R := by exact_mod_cast (by linarith : 0 < 3 * r / 4)
        have hQ_ps : HasFPowerSeriesOnBall Q (cauchyPowerSeries Q (b : ℂ) R) (b : ℂ) R :=
          ((hQ_diff.mono (Metric.closedBall_subset_ball
            (by change 3 * r / 4 < r; linarith))).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall hR_pos
        have hF_ps : HasFPowerSeriesOnBall (laplaceC g)
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ)
            (ENNReal.ofReal (r / 4)) :=
          laplaceC_hasFPowerSeriesOnBall hg_m hg_nn hstep_pos hint_b
        have hQ_ps_eq : HasFPowerSeriesAt Q
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ) := by
          refine (hF_ps.congr ?_).hasFPowerSeriesAt
          intro w hw
          apply heq_b w
          rw [Metric.mem_eball, edist_dist] at hw
          rw [Metric.mem_ball]
          exact (ENNReal.ofReal_lt_ofReal_iff hstep_pos).mp hw
        have hseries_eq : cauchyPowerSeries Q (b : ℂ) R =
            FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b) :=
          hQ_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ_ps_eq
        have hz_mem : (-(r / 2) : ℂ) ∈ Metric.eball (0 : ℂ) R := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
          have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (3 * r / 4) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 3 * r / 4)]; rfl
          rw [hR_eq]
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
          rw [norm_neg, show ((r / 2 : ℂ)) = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        have hhasSum_half := hQ_ps.hasSum hz_mem
        rw [hseries_eq] at hhasSum_half
        have hsum_half : Summable (fun n : ℕ =>
            ((r / 2) ^ n / (n ! : ℝ)) *
              ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
          have hsum_c : Summable (fun n : ℕ =>
              (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ))) :=
            hhasSum_half.summable
          have hpos_eq : ∀ n : ℕ,
              (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ)) =
              ((((r / 2) ^ n / (n ! : ℝ)) *
                ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
            intro n
            simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, momentCoeff]
            have hcast : (∫ u in Set.Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
                ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) :=
              _root_.integral_ofReal
            rw [hcast]
            have hsign : (-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n = ((r / 2 : ℝ) : ℂ) ^ n := by
              rw [← mul_pow]; congr 1; push_cast; ring
            calc ((-1 : ℂ) ^ n / (n ! : ℂ) *
                  ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) *
                    (-(r / 2 : ℂ)) ^ n
                = (((-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n) / (n ! : ℂ)) *
                    ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by ring
              _ = (((r / 2 : ℝ) : ℂ) ^ n / (n ! : ℂ)) *
                    ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
                  rw [hsign]
              _ = ((((r / 2) ^ n / (n ! : ℝ)) *
                    ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
                  push_cast; rfl
          refine (Complex.reCLM.summable hsum_c).congr fun n => ?_
          change ((FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n
            (fun _ => (-(r / 2) : ℂ))).re = _
          rw [hpos_eq n, Complex.ofReal_re]
        have hm_int := moment_integrableOn_of_laplace_shift hg_m hg_nn hstep_pos hint_b
        have hint_halfC := laplace_step_left hg_m hg_nn (by linarith : 0 ≤ r / 2) hm_int hsum_half
        have hint_halfR : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 2) * u))
            (Set.Ioi (0 : ℝ)) volume := by
          refine hint_halfC.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
          change (((g u : ℂ) * Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ))).re) = _
          have : Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ)) =
              ((Real.exp (-(b - r / 2) * u) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
        set b' : ℝ := max σ (b - r / 4)
        have hb'_le : b - r / 2 ≤ b' - r / 4 := by linarith [le_max_right σ (b - r / 4)]
        have hint_b' : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b' - r / 4) * u))
            (Set.Ioi (0 : ℝ)) volume := by
          refine hint_halfR.mono'
            (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
        have heq_b' : ∀ w ∈ Metric.ball (b' : ℂ) (r / 4), laplaceC g w = Q w := by
          let V : Set ℂ := Metric.ball (b' : ℂ) (r / 4)
          have hV_sub_U : V ⊆ U := by
            intro w hw
            have hb'_mem : b' ∈ Set.Icc σ 1 :=
              ⟨le_max_left _ _, max_le (by linarith [hb.1]) (by linarith [hb.2])⟩
            exact hr_sub b' hb'_mem (Metric.ball_subset_ball (by linarith : r / 4 ≤ r) hw)
          have hF_diffV : DifferentiableOn ℂ (laplaceC g) V := fun w hw =>
            (laplaceC_differentiableAt hg_m hg_nn hint_b' (by
              have hd : ‖w - (b' : ℂ)‖ < r / 4 := by
                dsimp only [V] at hw; simpa [Metric.mem_ball, dist_eq_norm] using hw
              have h := (Complex.abs_re_le_norm (w - (b' : ℂ))).trans_lt hd
              simp only [Complex.sub_re, Complex.ofReal_re] at h
              linarith [(abs_lt.mp h).1])).differentiableWithinAt
          have hF_ana : AnalyticOnNhd ℂ (laplaceC g) V := hF_diffV.analyticOnNhd isOpen_ball
          have hQ_diffV : DifferentiableOn ℂ Q V := fun w hw =>
            (hQ_diffAt (hV_sub_U hw).1 (hV_sub_U hw).2).differentiableWithinAt
          have hQ_ana : AnalyticOnNhd ℂ Q V := hQ_diffV.analyticOnNhd isOpen_ball
          set m : ℝ := (b' + b) / 2
          have hb'_ge : b - r / 4 ≤ b' := le_max_right _ _
          have hb'_le_b : b' ≤ b := max_le hb.1 (by linarith)
          have hm_in_b' : (m : ℂ) ∈ V := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs, abs_lt]
            dsimp [m]; constructor <;> linarith
          have hm_in_b : (m : ℂ) ∈ Metric.ball (b : ℂ) (r / 4) := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs, abs_lt]
            dsimp [m]; constructor <;> linarith
          have hfreq : ∃ᶠ w in nhdsWithin (m : ℂ) {(m : ℂ)}ᶜ, laplaceC g w = Q w := by
            have hev : laplaceC g =ᶠ[nhds (m : ℂ)] Q := by
              filter_upwards [isOpen_ball.mem_nhds hm_in_b] with w hw
              exact heq_b w hw
            exact (hev.filter_mono nhdsWithin_le_nhds).frequently
          exact fun w hw => hF_ana.eqOn_of_preconnected_of_frequently_eq hQ_ana
            (convex_ball (b' : ℂ) (r / 4)).isPreconnected hm_in_b' hfreq hw
        exact ⟨hint_b', heq_b'⟩
      have hPσ : P σ := laplace_finite_continuation hstep_pos hle1 hP0 hadv
      refine hPσ.1.mono'
        (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
    · push Not at hle1
      have hT_r : IntegrableOn (fun u : ℝ => elemT (Real.exp u) * Real.exp (-1 * u))
          (Set.Ioi (0 : ℝ)) volume := by
        refine (hT_lap_int (s := (1 : ℂ)) (by norm_num)).re.congr_fun
          (fun u _ => ?_) measurableSet_Ioi
        change (((elemT (Real.exp u) : ℂ) * Complex.exp (-(1 : ℂ) * (u : ℂ))).re) = _
        have : Complex.exp (-(1 : ℂ) * (u : ℂ)) = ((Real.exp (-1 * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hN_r := elemT_neg_laplace_integrableOn hbud (by norm_num : -(1 : ℝ) / 2 < 1)
      have h1 : IntegrableOn (fun u : ℝ => g u * Real.exp (-1 * u)) (Set.Ioi (0 : ℝ)) volume :=
        (hT_r.add hN_r).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi
      refine h1.mono'
        (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
  -- Holomorphic product identity on H = {w : ℂ | -1 / 2 < w.re}
  let H : Set ℂ := {w : ℂ | -(1 : ℝ) / 2 < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := by
    refine Convex.isPreconnected fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => ?_
    change -(1 : ℝ) / 2 < (t₁ • x + t₂ • y).re
    rw [show (t₁ • x + t₂ • y).re = t₁ * x.re + t₂ * y.re by simp]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht2 : t₂ = 1 := by linarith
      subst ht2; linarith [show -(1 : ℝ) / 2 < y.re from hy]
    · nlinarith [show -(1 : ℝ) / 2 < x.re from hx, show -(1 : ℝ) / 2 < y.re from hy]
  let lhs : ℂ → ℂ := fun w => zetaJ w * (laplaceC g w + I₀ w - Fneg w)
  let rhs : ℂ → ℂ := fun w => w * elemMellinClosed w
  have hlhs_diff : DifferentiableOn ℂ lhs H := fun w hw => by
    have hw' : -(1 : ℝ) / 2 < w.re := hw
    set σ : ℝ := (-(1 : ℝ) / 2 + w.re) / 2
    have hL_d : DifferentiableAt ℂ (laplaceC g) w :=
      laplaceC_differentiableAt hg_m hg_nn (hint_all σ (by dsimp [σ]; linarith))
        (by dsimp [σ]; linarith)
    have hF_d : DifferentiableAt ℂ Fneg w := hFneg_diff.differentiableAt (hH_open.mem_nhds hw)
    exact ((zetaJ_differentiable w).mul ((hL_d.add (hI₀_diff w)).sub hF_d)).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs H := fun w _ =>
    (differentiableAt_id.mul (elemMellinClosed_differentiable w)).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ H := by change -(1 : ℝ) / 2 < (1 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, lhs w = rhs w := by
    have hev : lhs =ᶠ[nhds (1 : ℂ)] rhs := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : 0 < (1 : ℂ).re)] with w hw
      dsimp only [lhs, rhs]
      rw [hlap_eq_Q hw]
      dsimp only [Q]
      have hJ : zetaJ w ≠ 0 := zetaJ_ne_zero_of_re_nonneg hw.le
      field_simp [hJ]
      ring
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hid : ∀ w : ℂ, -(1 : ℝ) / 2 < w.re → lhs w = rhs w := fun w hw =>
    (hlhs_diff.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
      (hrhs_diff.analyticOnNhd hH_open) hH_conn h1_mem hfreq hw
  refine riemannHypothesis_of_no_zero_right_strip_b19 fun ρ hlo hhi hζ => ?_
  set s₀ : ℂ := ρ - 1
  have ⟨hs0_lo, hs0_hi, _, _⟩ := elemT_mellin_no_zero_cancellation hlo hhi hζ
  have hρ_ne1 : ρ ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hhi; linarith
  have hs0_ne : s₀ ≠ 0 := sub_ne_zero.mpr hρ_ne1
  have hJ0 : zetaJ s₀ = 0 := zetaJ_eq_zero_of_zeta_zero hζ hρ_ne1
  have heval := hid s₀ hs0_lo
  dsimp only [lhs, rhs] at heval
  rw [hJ0, zero_mul] at heval
  exact mul_ne_zero hs0_ne (elemMellinClosed_ne_zero_of_re_ne_zero (ne_of_lt hs0_hi)) heval.symm

/-! ### 6. Bridge from the B19.19 High–Mid Positive-Part Budget -/

private lemma sqrt_mul_one_add_log_pow_four_le {ε : ℝ} (hε : 0 < ε) {Y : ℝ} (hY : 1 ≤ Y) :
    Real.sqrt Y * (1 + Real.log Y) ^ 4 ≤ (1 + 4 / ε) ^ 4 * Y ^ (1 / 2 + ε) := by
  have hY_pos : 0 < Y := by linarith
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlog_le : Real.log Y ≤ (1 / δ) * Y ^ δ := by
    have h1 : Real.log (Y ^ δ) ≤ Y ^ δ := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos δ)]
    rw [Real.log_rpow hY_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have h1_le : (1 : ℝ) ≤ Y ^ δ := Real.one_le_rpow hY hδ.le
  have hbase : 1 + Real.log Y ≤ (1 + 4 / ε) * Y ^ δ := by
    have hinv : 1 / δ = 4 / ε := by dsimp [δ]; field_simp [hε.ne']
    rw [hinv] at hlog_le
    linarith
  have hpow4 : (1 + Real.log Y) ^ 4 ≤ (1 + 4 / ε) ^ 4 * Y ^ ε := by
    have h := pow_le_pow_left₀ (by linarith) hbase 4
    rw [mul_pow, ← Real.rpow_natCast (Y ^ δ) 4, ← Real.rpow_mul hY_pos.le,
        show δ * ((4 : ℕ) : ℝ) = ε by dsimp [δ]; ring] at h
    exact h
  calc Real.sqrt Y * (1 + Real.log Y) ^ 4
      ≤ Real.sqrt Y * ((1 + 4 / ε) ^ 4 * Y ^ ε) :=
        mul_le_mul_of_nonneg_left hpow4 (Real.sqrt_nonneg Y)
    _ = (1 + 4 / ε) ^ 4 * (Y ^ ((1 : ℝ) / 2) * Y ^ ε) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = (1 + 4 / ε) ^ 4 * Y ^ (1 / 2 + ε) := by
        rw [← Real.rpow_add hY_pos]

/-- Derives `NegativeElemTBudget` from a B19.19-style reduction inequality
`∫_Y^{2Y} max 0 (-elemT X) ≤ ∫_Y^{2Y} max 0 (C_Y X) + O(√Y (1 + log Y)^4)` together with
a dyadic `Y^(1/2 + ε)` positive-part budget on the family `C_Y`. -/
theorem negativeElemTBudget_of_high_mid_pos_budget
    {C_fam : ℝ → ℝ → ℝ}
    (hred : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ X in Y..(2 * Y), max 0 (-elemT X)) ≤
        (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) + K * Real.sqrt Y * (1 + Real.log Y) ^ 4)
    (hpos : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) ≤ C * Y ^ (1 / 2 + ε)) :
    NegativeElemTBudget := by
  obtain ⟨K, hK_nn, hK_bd⟩ := hred
  intro ε hε
  obtain ⟨C, hC_nn, hC_bd⟩ := hpos ε hε
  refine ⟨C + K * (1 + 4 / ε) ^ 4, by positivity, fun Y hY => ?_⟩
  have hlog_bd := sqrt_mul_one_add_log_pow_four_le hε hY
  calc ∫ X in Y..(2 * Y), max 0 (-elemT X)
      ≤ (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) + K * Real.sqrt Y * (1 + Real.log Y) ^ 4 :=
        hK_bd Y hY
    _ = (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) + K * (Real.sqrt Y * (1 + Real.log Y) ^ 4) := by
        ring
    _ ≤ C * Y ^ (1 / 2 + ε) + K * ((1 + 4 / ε) ^ 4 * Y ^ (1 / 2 + ε)) :=
        add_le_add (hC_bd Y hY) (mul_le_mul_of_nonneg_left hlog_bd hK_nn)
    _ = (C + K * (1 + 4 / ε) ^ 4) * Y ^ (1 / 2 + ε) := by ring

/-- **Conditional RH transfer from the B19.19 high–mid positive-part budget
(`CONDITIONAL_TRANSFER`):** takes the B19.19 inequality
`∫_Y^{2Y} max 0 (-elemT X) ≤ ∫_Y^{2Y} max 0 (C_Y X) + O(√Y (1 + log Y)^4)` as an explicit
parameter `hred` (without importing `B19TwoThirdSectorClosure`) together with the open
dyadic positive-part budget `hpos` on `C_Y`, and concludes Mathlib's `RiemannHypothesis`.

**Honesty status:** `NegativeElemTBudget`, `hpos`, B19.28, and standalone
`RiemannHypothesis` remain **`STRICTLY OPEN`**. -/
theorem rh_of_b19_high_mid_pos_budget
    {C_fam : ℝ → ℝ → ℝ}
    (hred : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ X in Y..(2 * Y), max 0 (-elemT X)) ≤
        (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) + K * Real.sqrt Y * (1 + Real.log Y) ^ 4)
    (hpos : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ X in Y..(2 * Y), max 0 (C_fam Y X)) ≤ C * Y ^ (1 / 2 + ε)) :
    RiemannHypothesis :=
  rh_of_negative_elemT_budget (negativeElemTBudget_of_high_mid_pos_budget hred hpos)

end

end CasuCasu.B19NegativeElemTClosure
