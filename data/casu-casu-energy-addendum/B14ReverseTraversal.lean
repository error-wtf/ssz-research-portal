import Mathlib
import A11BoundaryDecomposition
import A11RegularDoubleCancellation
import ClassicalMertensDVP

/-!
# B14ReverseTraversal — Unconditional Decay, Reverse-Traversal Formula & Power-Decay Equivalence

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`
+ `A11RegularDoubleCancellation` + `ClassicalMertensDVP`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms, ZERO `MertensExpBound` theorem parameters).

Formalizes:
- Unconditional de la Vallée Poussin decay bounds:
  `fareyFLt_exp_bound_uncond`, `elemPf_exp_bound_uncond`, `elemQf_exp_bound_uncond`,
  `elemTf_exp_bound_uncond`, and limits `elemTf_tendsto_zero_uncond`, `elemQf_tendsto_zero_uncond`,
  `elemPf_tendsto_zero_uncond`.
- Exact finite reverse-traversal identity (via Fubini, requiring no continuity hypotheses):
  `elemQf_sub_eq_integral_elemPf`: `elemQf b - elemQf a = ∫ t in a..b, elemPf t / t` for `0 < a ≤ b`.
- Integrability `elemPf_div_integrableOn_Ioi` (`0 < X`) and infinite reverse-traversal identities:
  `elemQf_eq_neg_integral_Ioi`: `elemQf X = - ∫ t in Ioi X, elemPf t / t` (`0 < X`),
  `elemTf_eq_elemPf_sub_integral_Ioi`: `elemTf X = elemPf X - ∫ t in Ioi X, elemPf t / t` (`0 < X`).
- Explicit forward/backward bounds and exact power-decay equivalence
  `elemPf_O_rpow_iff_elemTf_O_rpow` for every `0 < θ < 1`.

**Honesty note:** This establishes equivalence between power-saving decay of `elemPf` and `elemTf`;
it does NOT prove power decay for either function. Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real MeasureTheory intervalIntegral Filter

set_option autoImplicit false

namespace CasuCasu.B14ReverseTraversal

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.A11RegularDoubleCancellation
open CasuCasu.ClassicalMertensDVP
open RH.A11.Elem

/-- Unconditional exponential saving for the strict Farey prefix sum `fareyFLt`. -/
theorem fareyFLt_exp_bound_uncond :
    ∃ C_F c₂ : ℝ, 0 < C_F ∧ 0 < c₂ ∧ ∀ v : ℝ, 1 ≤ v →
      |fareyFLt v| ≤ C_F * v * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  obtain ⟨C_F, hCF, hbnd⟩ := fareyFLt_exp_bound hM (by linarith : 0 < c / 2) (by linarith : c / 2 < c)
  exact ⟨C_F, c / 2, hCF, by linarith, hbnd⟩

/-- Unconditional exponential saving for the boundary component `elemPf`. -/
theorem elemPf_exp_bound_uncond :
    ∃ C_P c₂ : ℝ, 0 < C_P ∧ 0 < c₂ ∧ ∀ X : ℝ, 1 ≤ X →
      |elemPf X| ≤ C_P * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
  obtain ⟨C_F, c₂, hCF, hc₂, hF⟩ := fareyFLt_exp_bound_uncond
  refine ⟨4 * C_F, c₂, by positivity, hc₂, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hterm : ∀ α : ℝ, 1 ≤ α →
      |fareyFLt (α * X) / (α * X)| ≤ C_F * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
    intro α hα
    have hαX_ge1 : 1 ≤ α * X := by nlinarith
    have hαX_pos : 0 < α * X := by linarith
    have hlog : Real.log X ≤ Real.log (α * X) := Real.log_le_log hX_pos (by nlinarith)
    have hexp : Real.exp (-c₂ * Real.sqrt (Real.log (α * X))) ≤
        Real.exp (-c₂ * Real.sqrt (Real.log X)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog])
    rw [abs_div, abs_of_pos hαX_pos]
    calc |fareyFLt (α * X)| / (α * X)
        ≤ (C_F * (α * X) * Real.exp (-c₂ * Real.sqrt (Real.log (α * X)))) / (α * X) :=
          div_le_div_of_nonneg_right (hF (α * X) hαX_ge1) hαX_pos.le
      _ = C_F * Real.exp (-c₂ * Real.sqrt (Real.log (α * X))) := by field_simp [hαX_pos.ne']
      _ ≤ C_F * Real.exp (-c₂ * Real.sqrt (Real.log X)) := mul_le_mul_of_nonneg_left hexp hCF.le
  have hA := hterm eA elem_order.1.le
  have hB := hterm eB (elem_order.1.le.trans elem_order.2.1.le)
  have hC := hterm eC (elem_order.1.le.trans (elem_order.2.1.le.trans elem_order.2.2.1.le))
  unfold elemPf
  rw [ite_eq_right (not_le_of_gt hX_pos)]
  have hB2 : |2 * fareyFLt (eB * X) / (eB * X)| = 2 * |fareyFLt (eB * X) / (eB * X)| := by
    rw [show 2 * fareyFLt (eB * X) / (eB * X) = 2 * (fareyFLt (eB * X) / (eB * X)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |2 * fareyFLt (eB * X) / (eB * X) - fareyFLt (eA * X) / (eA * X) -
      fareyFLt (eC * X) / (eC * X)| ≤
      |2 * fareyFLt (eB * X) / (eB * X)| + |fareyFLt (eA * X) / (eA * X)| +
      |fareyFLt (eC * X) / (eC * X)| := by
    have h1 := abs_sub (2 * fareyFLt (eB * X) / (eB * X) - fareyFLt (eA * X) / (eA * X))
      (fareyFLt (eC * X) / (eC * X))
    have h2 := abs_sub (2 * fareyFLt (eB * X) / (eB * X)) (fareyFLt (eA * X) / (eA * X))
    linarith
  linarith [htri, hB2, hA, hB, hC]

/-- Unconditional exponential saving for the smoothed-average component `elemQf`. -/
theorem elemQf_exp_bound_uncond :
    ∃ C_Q c₂ : ℝ, 0 < C_Q ∧ 0 < c₂ ∧ ∀ X : ℝ, 1 ≤ X →
      |elemQf X| ≤ C_Q * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
  obtain ⟨C_F, c₂, hCF, hc₂, hF⟩ := fareyFLt_exp_bound_uncond
  refine ⟨C_F * Real.log (25 / 16), c₂,
    mul_pos hCF (Real.log_pos (by norm_num)), hc₂, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hAX_pos : 0 < eA * X := mul_pos eA_pos hX_pos
  have hCX_pos : 0 < eC * X := mul_pos eC_pos hX_pos
  have hAC : eA * X ≤ eC * X :=
    mul_le_mul_of_nonneg_right (le_trans elem_order.2.1.le elem_order.2.2.1.le) hX_pos.le
  rw [elemQf_eq_integral_fareyFLt hX_pos]
  have hi_0C : IntervalIntegrable (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (v / X))
      volume 0 (eC * X) := by
    refine (intervalIntegrable_fareyFLt_div_sq hCX_pos.le).mono_fun ?_ ?_
    · exact ((measurable_fareyFLt.div (measurable_id.pow_const 2)).mul
        (elemW_measurable.comp (measurable_id.div_const X))).aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (elemW_abs_le_one _)
  have hi_0A := hi_0C.mono_set (by
    rw [Set.uIcc_of_le hAX_pos.le, Set.uIcc_of_le hCX_pos.le]
    intro v hv; exact ⟨hv.1, le_trans hv.2 hAC⟩)
  have hi_AC := hi_0C.mono_set (by
    rw [Set.uIcc_of_le hAC, Set.uIcc_of_le hCX_pos.le]
    intro v hv; exact ⟨le_trans hAX_pos.le hv.1, hv.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_0A hi_AC]
  have hz : (∫ v in (0 : ℝ)..(eA * X), (fareyFLt v / v ^ 2) * elemW (v / X)) = 0 := by
    have hc : (∫ v in (0 : ℝ)..(eA * X), (fareyFLt v / v ^ 2) * elemW (v / X)) =
        ∫ _v in (0 : ℝ)..(eA * X), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ v ∂volume, v ≠ eA * X := by simp [ae_iff]
      filter_upwards [hne] with v hvne hv
      rw [Set.uIoc_of_le hAX_pos.le] at hv
      have hnot : v / X ∉ Set.Ico eA eC := fun h => by
        have := (le_div_iff₀ hX_pos).mp h.1
        exact hvne (le_antisymm hv.2 this)
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  rw [hz, zero_add]
  have hcont_inv : ContinuousOn (fun v : ℝ => v⁻¹) (Set.uIcc (eA * X) (eC * X)) := by
    rw [Set.uIcc_of_le hAC]
    exact continuousOn_inv₀.mono fun v hv => (lt_of_lt_of_le hAX_pos hv.1).ne'
  set B : ℝ := C_F * Real.exp (-c₂ * Real.sqrt (Real.log X))
  calc |∫ v in (eA * X)..(eC * X), (fareyFLt v / v ^ 2) * elemW (v / X)|
      ≤ ∫ v in (eA * X)..(eC * X), |(fareyFLt v / v ^ 2) * elemW (v / X)| :=
        intervalIntegral.abs_integral_le_integral_abs hAC
    _ ≤ ∫ v in (eA * X)..(eC * X), B * v⁻¹ := by
        refine intervalIntegral.integral_mono_on hAC hi_AC.abs
          (hcont_inv.intervalIntegrable.const_mul B) fun v hv => ?_
        have hv_geX : X ≤ v := by nlinarith [hv.1, elem_order.1]
        have hv_ge1 : 1 ≤ v := le_trans hX hv_geX
        have hv_pos : 0 < v := by linarith
        have hlog : Real.log X ≤ Real.log v := Real.log_le_log hX_pos hv_geX
        have hexp : Real.exp (-c₂ * Real.sqrt (Real.log v)) ≤
            Real.exp (-c₂ * Real.sqrt (Real.log X)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog])
        rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg v)]
        calc |fareyFLt v| / v ^ 2 * |elemW (v / X)|
            ≤ (|fareyFLt v| / v ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (elemW_abs_le_one _) (by positivity)
          _ = |fareyFLt v| / v ^ 2 := mul_one _
          _ ≤ (C_F * v * Real.exp (-c₂ * Real.sqrt (Real.log v))) / v ^ 2 :=
              div_le_div_of_nonneg_right (hF v hv_ge1) (sq_nonneg v)
          _ = C_F * Real.exp (-c₂ * Real.sqrt (Real.log v)) * v⁻¹ := by field_simp [hv_pos.ne']
          _ ≤ B * v⁻¹ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hCF.le) (by positivity)
    _ = B * ∫ v in (eA * X)..(eC * X), v⁻¹ := intervalIntegral.integral_const_mul _ _
    _ = B * Real.log (eC * X / (eA * X)) := by rw [integral_inv_of_pos hAX_pos hCX_pos]
    _ = C_F * Real.log (25 / 16) * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
        rw [show eC * X / (eA * X) = 25 / 16 by unfold eC eA; field_simp [hX_pos.ne']; norm_num]
        dsimp only [B]; ring

/-- Unconditional exponential saving for `elemTf`. -/
theorem elemTf_exp_bound_uncond :
    ∃ C_T c₂ : ℝ, 0 < C_T ∧ 0 < c₂ ∧ ∀ X : ℝ, 1 ≤ X →
      |elemTf X| ≤ C_T * Real.exp (-c₂ * Real.sqrt (Real.log X)) := by
  obtain ⟨C_P, c₁, hCP, hc₁, hP⟩ := elemPf_exp_bound_uncond
  obtain ⟨C_Q, c₂, hCQ, hc₂, hQ⟩ := elemQf_exp_bound_uncond
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨C_P + C_Q, c, by positivity, hc, fun X hX => ?_⟩
  rw [elemTf_eq_elemPf_add_elemQf (by linarith : 0 < X)]
  have he1 : Real.exp (-c₁ * Real.sqrt (Real.log X)) ≤ Real.exp (-c * Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂, Real.sqrt_nonneg (Real.log X)])
  have he2 : Real.exp (-c₂ * Real.sqrt (Real.log X)) ≤ Real.exp (-c * Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂, Real.sqrt_nonneg (Real.log X)])
  calc |elemPf X + elemQf X|
      ≤ |elemPf X| + |elemQf X| := abs_add_le _ _
    _ ≤ C_P * Real.exp (-c₁ * Real.sqrt (Real.log X)) +
        C_Q * Real.exp (-c₂ * Real.sqrt (Real.log X)) := add_le_add (hP X hX) (hQ X hX)
    _ ≤ C_P * Real.exp (-c * Real.sqrt (Real.log X)) +
        C_Q * Real.exp (-c * Real.sqrt (Real.log X)) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hCP.le) (mul_le_mul_of_nonneg_left he2 hCQ.le)
    _ = (C_P + C_Q) * Real.exp (-c * Real.sqrt (Real.log X)) := by ring

private lemma tendsto_zero_of_exp_sqrt_log_bound {f : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (h : ∀ X : ℝ, 1 ≤ X → |f X| ≤ C * Real.exp (-c * Real.sqrt (Real.log X))) :
    Tendsto f atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℝ => -c * Real.sqrt (Real.log X)) atTop atBot := by
    have hsq : Tendsto (fun X : ℝ => Real.sqrt (Real.log X)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    exact (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hsq)
  have hrhs : Tendsto (fun X : ℝ => C * Real.exp (-c * Real.sqrt (Real.log X))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlog).const_mul C
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs]; exact h X hX

/-- Unconditional decay `elemPf X → 0` as `X → ∞`. -/
theorem elemPf_tendsto_zero_uncond : Tendsto elemPf atTop (𝓝 0) := by
  obtain ⟨C, c, _, hc, hb⟩ := elemPf_exp_bound_uncond
  exact tendsto_zero_of_exp_sqrt_log_bound hc hb

/-- Unconditional decay `elemQf X → 0` as `X → ∞`. -/
theorem elemQf_tendsto_zero_uncond : Tendsto elemQf atTop (𝓝 0) := by
  obtain ⟨C, c, _, hc, hb⟩ := elemQf_exp_bound_uncond
  exact tendsto_zero_of_exp_sqrt_log_bound hc hb

/-- Unconditional decay `elemTf X → 0` as `X → ∞`. -/
theorem elemTf_tendsto_zero_uncond : Tendsto elemTf atTop (𝓝 0) := by
  obtain ⟨C, c, _, hc, hb⟩ := elemTf_exp_bound_uncond
  exact tendsto_zero_of_exp_sqrt_log_bound hc hb

private lemma measurable_elemPf : Measurable elemPf := by
  unfold elemPf
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  have hterm : ∀ c : ℝ, Measurable (fun t : ℝ => fareyFLt (c * t) / (c * t)) := fun c =>
    (measurable_fareyFLt.comp (measurable_const.mul measurable_id)).div
      (measurable_const.mul measurable_id)
  have hBterm : Measurable (fun t : ℝ => 2 * fareyFLt (eB * t) / (eB * t)) :=
    (measurable_const.mul (measurable_fareyFLt.comp (measurable_const.mul measurable_id))).div
      (measurable_const.mul measurable_id)
  exact (hBterm.sub (hterm eA)).sub (hterm eC)

private lemma abs_elemQf_le_uncond (Y : ℝ) : |elemQf Y| ≤ 1 + Real.log (25 / 16) := by
  have hM_nn : 0 ≤ 1 + Real.log (25 / 16) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  unfold elemQf
  by_cases hY : Y ≤ 0
  · simp [hY, hM_nn]
  · push Not at hY
    rw [ite_eq_right (not_le_of_gt hY), abs_mul, abs_of_pos (one_div_pos.mpr hY)]
    have hbd : |∫ t in (0 : ℝ)..Y, elemTf t| ≤ (1 + Real.log (25 / 16)) * Y := by
      calc |∫ t in (0 : ℝ)..Y, elemTf t|
          ≤ ∫ t in (0 : ℝ)..Y, |elemTf t| := intervalIntegral.abs_integral_le_integral_abs hY.le
        _ ≤ ∫ _t in (0 : ℝ)..Y, (1 + Real.log (25 / 16)) :=
            intervalIntegral.integral_mono_on hY.le
              (intervalIntegrable_elemTf hY.le).abs intervalIntegrable_const fun t ht => by
              by_cases ht0 : t = 0
              · subst ht0; rw [elemTf_eq_zero_of_le (by positivity [eC_pos]), abs_zero]; exact hM_nn
              · exact abs_elemTf_le (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        _ = (1 + Real.log (25 / 16)) * Y := by simp; ring
    calc (1 / Y) * |∫ t in (0 : ℝ)..Y, elemTf t|
        ≤ (1 / Y) * ((1 + Real.log (25 / 16)) * Y) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 + Real.log (25 / 16) := by field_simp [hY.ne']

private lemma abs_elemPf_le_uncond {Y : ℝ} (hY : 0 < Y) :
    |elemPf Y| ≤ 2 * (1 + Real.log (25 / 16)) := by
  have h1 := elemTf_eq_elemPf_add_elemQf hY
  have htf := abs_elemTf_le hY
  have hqf := abs_elemQf_le_uncond Y
  have heq : elemPf Y = elemTf Y - elemQf Y := by linarith
  rw [heq]; linarith [abs_sub (elemTf Y) (elemQf Y)]

private lemma setIntegral_Ioc_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, (1 : ℝ) / t ^ 2) = 1 / a - 1 / b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hftc : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) (1 / v ^ 2) v := by
    intro v hv; rw [Set.uIcc_of_le hab] at hv
    have h := (hasDerivAt_inv (lt_of_lt_of_le ha hv.1).ne').fun_neg
    simpa [one_div] using h
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun v hv =>
      pow_ne_zero 2 (lt_of_lt_of_le ha hv.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont.intervalIntegrable]
  simp [one_div]; ring

/-- Exact finite reverse-traversal identity (proved by Fubini, no continuity assumption needed):
`elemQf b - elemQf a = ∫ t in a..b, elemPf t / t` for all `0 < a ≤ b`. -/
theorem elemQf_sub_eq_integral_elemPf {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    elemQf b - elemQf a = ∫ t in a..b, elemPf t / t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, elemTf u
  have hQ_eq : ∀ t : ℝ, 0 < t → elemQf t = S t / t := fun t ht => by
    unfold elemQf; rw [ite_eq_right (not_le_of_gt ht)]; dsimp only [S]; ring
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hT_int : Integrable elemTf ν := by
    have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) b := fun t ht => ⟨lt_trans ha ht.1, ht.2⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegrable_elemTf hb.le)).mono_set hsub
  have hinv_int : Integrable (fun t : ℝ => (1 : ℝ) / t ^ 2) ν := by
    refine (integrable_const (1 / a ^ 2 : ℝ)).mono'
      (measurable_const.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [ht.1])
  have hT_div_int : Integrable (fun t : ℝ => elemTf t / t) ν := by
    refine (hT_int.abs.const_mul (1 / a)).mono'
      (hT_int.aestronglyMeasurable.mul measurable_id.inv.aestronglyMeasurable |>.congr
        (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := lt_trans ha ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa [one_div] using inv_anti₀ ha ht.1.le) (abs_nonneg _)
  have hS_split : ∀ t ∈ Set.Icc a b, S t = S a + ∫ u in Set.Ioc a t, elemTf u := by
    intro t ht
    dsimp only [S]
    have h0b := intervalIntegrable_elemTf hb.le
    have h0a := h0b.mono_set (by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le hb.le]
      intro u hu; exact ⟨hu.1, le_trans hu.2 hab⟩)
    have hat := h0b.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hb.le]
      intro u hu; exact ⟨le_trans ha.le hu.1, le_trans hu.2 ht.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a hat,
        intervalIntegral.integral_of_le ht.1]
  have hS_aem : AEStronglyMeasurable S ν := by
    have hR_Icc : IntegrableOn elemTf (Set.uIcc (0 : ℝ) b) volume := by
      rw [Set.uIcc_of_le hb.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp (intervalIntegrable_elemTf hb.le)
    have hprim := intervalIntegral.continuousOn_primitive_interval hR_Icc
    rw [Set.uIcc_of_le hb.le] at hprim
    exact (hprim.mono fun t ht => ⟨(lt_trans ha ht.1).le, ht.2⟩).aestronglyMeasurable measurableSet_Ioc
  have hS_div_int : Integrable (fun t : ℝ => S t / t ^ 2) ν := by
    set M_S : ℝ := (1 + Real.log (25 / 16)) * b
    refine (integrable_const (M_S / a ^ 2)).mono'
      ((hS_aem.mul (measurable_id.pow_const 2).inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := lt_trans ha ht.1
    have hSt_bd : |S t| ≤ M_S := by
      have h1 := abs_elemQf_le_uncond t
      rw [hQ_eq t ht_pos, abs_div, abs_of_pos ht_pos] at h1
      have h2 : |S t| ≤ (1 + Real.log (25 / 16)) * t := (div_le_iff₀ ht_pos).mp h1
      have hM_nn : 0 ≤ 1 + Real.log (25 / 16) := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
      exact h2.trans (mul_le_mul_of_nonneg_left ht.2 hM_nn)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    exact div_le_div₀ (by positivity [show 0 ≤ M_S by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]])
      hSt_bd (by positivity) (by nlinarith [ht.1])
  -- Fubini on {(u, t) ∈ Ioc a b × Ioc a b | u < t}
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hD_m : MeasurableSet D := measurableSet_lt measurable_fst measurable_snd
  let g : ℝ × ℝ → ℝ := D.indicator fun p => elemTf p.1 / p.2 ^ 2
  have hg_int : Integrable g (ν.prod ν) := by
    have hbase : Integrable (fun p : ℝ × ℝ => elemTf p.1 * (1 / p.2 ^ 2)) (ν.prod ν) :=
      hT_int.mul_prod hinv_int
    exact (hbase.congr (Eventually.of_forall fun p => by ring)).indicator hD_m
  have hway1 : (∫ p : ℝ × ℝ, g p ∂(ν.prod ν)) =
      ∫ t in Set.Ioc a b, (∫ u in Set.Ioc a t, elemTf u) / t ^ 2 := by
    rw [MeasureTheory.integral_prod_symm g hg_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hrew : (fun u : ℝ => g (u, t)) = (Set.Iio t).indicator (fun u => (1 / t ^ 2) * elemTf u) := by
      ext u; dsimp only [g]
      by_cases h : u < t
      · have h1 : (u, t) ∈ D := h
        have h2 : u ∈ Set.Iio t := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring
      · have h1 : (u, t) ∉ D := h
        have h2 : u ∉ Set.Iio t := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hrew, MeasureTheory.integral_indicator measurableSet_Iio, MeasureTheory.integral_const_mul]
    have hIio : ν.restrict (Set.Iio t) = volume.restrict (Set.Ioo a t) := by
      dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
      congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le ht.2⟩⟩
    rw [hIio, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]; ring
  have hway2 : (∫ p : ℝ × ℝ, g p ∂(ν.prod ν)) =
      (∫ u in Set.Ioc a b, elemTf u / u) - (1 / b) * (∫ u in Set.Ioc a b, elemTf u) := by
    rw [MeasureTheory.integral_prod g hg_int]
    have hinner : ∀ u ∈ Set.Ioc a b,
        (∫ t, g (u, t) ∂ν) = elemTf u / u - (1 / b) * elemTf u := by
      intro u hu
      have hrew : (fun t : ℝ => g (u, t)) = (Set.Ioi u).indicator (fun t => elemTf u * (1 / t ^ 2)) := by
        ext t; dsimp only [g]
        by_cases h : u < t
        · have h1 : (u, t) ∈ D := h
          have h2 : t ∈ Set.Ioi u := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring
        · have h1 : (u, t) ∉ D := h
          have h2 : t ∉ Set.Ioi u := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul]
      have hIoi : ν.restrict (Set.Ioi u) = volume.restrict (Set.Ioc u b) := by
        dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
        congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, lt_trans hu.1 h1, h3⟩⟩
      rw [hIoi, setIntegral_Ioc_inv_sq (lt_trans ha hu.1) hu.2]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        MeasureTheory.integral_sub hT_div_int (hT_int.const_mul (1 / b)),
        MeasureTheory.integral_const_mul]
  have hS_int_eq : (∫ t in Set.Ioc a b, S t / t ^ 2) =
      S a * (1 / a - 1 / b) + ∫ t in Set.Ioc a b, (∫ u in Set.Ioc a t, elemTf u) / t ^ 2 := by
    have hrew : ∀ t ∈ Set.Ioc a b,
        S t / t ^ 2 = S a * (1 / t ^ 2) + (∫ u in Set.Ioc a t, elemTf u) / t ^ 2 := by
      intro t ht; rw [hS_split t ⟨ht.1.le, ht.2⟩]; ring
    have hi_part2 : Integrable (fun t : ℝ => (∫ u in Set.Ioc a t, elemTf u) / t ^ 2) ν :=
      (hS_div_int.sub (hinv_int.const_mul (S a))).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change S t / t ^ 2 - S a * (1 / t ^ 2) = (∫ u in Set.Ioc a t, elemTf u) / t ^ 2
        linarith [hrew t ht])
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hrew,
        MeasureTheory.integral_add (hinv_int.const_mul (S a)) hi_part2,
        MeasureTheory.integral_const_mul,
        setIntegral_Ioc_inv_sq ha hab]
  have hP_rew : ∀ t ∈ Set.Ioc a b, elemPf t / t = elemTf t / t - S t / t ^ 2 := fun t ht => by
    have ht_pos : 0 < t := lt_trans ha ht.1
    have h1 := elemTf_eq_elemPf_add_elemQf ht_pos
    rw [hQ_eq t ht_pos] at h1
    have h2 : elemPf t = elemTf t - S t / t := by linarith
    rw [h2]; ring
  rw [intervalIntegral.integral_of_le hab,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hP_rew,
      MeasureTheory.integral_sub hT_div_int hS_div_int,
      hS_int_eq, hway1.symm.trans hway2, hQ_eq b hb, hQ_eq a ha,
      hS_split b ⟨hab, le_rfl⟩]
  field_simp [ha.ne', hb.ne']
  ring

/-- `t ↦ exp (-c * √(log t)) / t` is integrable on `Ioi (exp 1)` for every `c > 0`. -/
private lemma integrableOn_exp_neg_sqrt_log_div_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / t) (Set.Ioi (Real.exp 1)) := by
  let G : ℝ → ℝ := fun t =>
    -(2 / c ^ 2) * (c * Real.sqrt (Real.log t) + 1) * Real.exp (-c * Real.sqrt (Real.log t))
  have hderiv : ∀ t ∈ Set.Ici (Real.exp 1),
      HasDerivAt G (Real.exp (-c * Real.sqrt (Real.log t)) / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
    have hlog_ge1 : 1 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) ht; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log t := by linarith
    have hsq_pos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hlog_pos
    have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (Real.log x))
        ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹) t :=
      ((Real.hasDerivAt_sqrt hlog_pos.ne').comp t (Real.hasDerivAt_log ht_pos.ne')).congr_deriv
        (by field_simp [ht_pos.ne', hsq_pos.ne'])
    have hd_lin : HasDerivAt (fun x : ℝ => -(2 / c ^ 2) * (c * Real.sqrt (Real.log x) + 1))
        (-(2 / c ^ 2) * (c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹))) t :=
      ((hd_sq.const_mul c).add_const 1).const_mul (-(2 / c ^ 2))
    have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x)))
        (Real.exp (-c * Real.sqrt (Real.log t)) *
          (-c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹))) t :=
      (hd_sq.const_mul (-c)).exp
    refine (hd_lin.mul hd_exp).congr_deriv ?_
    field_simp [hc.ne', ht_pos.ne', hsq_pos.ne']
    ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hsq_atTop : Tendsto (fun t : ℝ => c * Real.sqrt (Real.log t)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
    have hcore : Tendsto (fun u : ℝ => (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hadd := h1.add h2
      simpa [add_mul] using hadd
    have hcomp := (hcore.comp hsq_atTop).const_mul (-(2 / c ^ 2))
    rw [mul_zero] at hcomp
    refine hcomp.congr fun t => ?_
    dsimp only [G, Function.comp_apply]
    rw [show -(c * Real.sqrt (Real.log t)) = -c * Real.sqrt (Real.log t) by ring]
    ring
  refine integrableOn_Ioi_deriv_of_nonneg
    (g := G) (g' := fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / t)
    (a := Real.exp 1) (l := 0) ?_ ?_ ?_ htend
  · exact (hderiv (Real.exp 1) Set.self_mem_Ici).continuousAt.continuousWithinAt
  · exact fun t ht => hderiv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
  · exact fun t ht => div_nonneg (Real.exp_pos _).le (lt_trans (Real.exp_pos 1) (Set.mem_Ioi.mp ht)).le

/-- Unconditional integrability of `t ↦ elemPf t / t` on `Ioi X` for every `0 < X`. -/
theorem elemPf_div_integrableOn_Ioi {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun t : ℝ => elemPf t / t) (Set.Ioi X) volume := by
  obtain ⟨C_P, c₂, hCP, hc₂, hP⟩ := elemPf_exp_bound_uncond
  set A : ℝ := max X (Real.exp 1)
  have hXA : X ≤ A := le_max_left _ _
  have hAe : Real.exp 1 ≤ A := le_max_right _ _
  have hA_ge1 : 1 ≤ A := le_trans (Real.one_le_exp zero_le_one) hAe
  have hsplit : Set.Ioi X = Set.Ioc X A ∪ Set.Ioi A := (Set.Ioc_union_Ioi_eq_Ioi hXA).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc X A)) := ⟨by simp⟩
    refine (integrable_const (2 * (1 + Real.log (25 / 16)) / X)).mono'
      ((measurable_elemPf.div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := lt_trans hX ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    exact div_le_div₀ (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
      (abs_elemPf_le_uncond ht_pos) hX ht.1.le
  · have hdom : IntegrableOn (fun t : ℝ => C_P * (Real.exp (-c₂ * Real.sqrt (Real.log t)) / t))
        (Set.Ioi A) :=
      ((integrableOn_exp_neg_sqrt_log_div_Ioi hc₂).mono_set
        (fun t ht => lt_of_le_of_lt hAe ht)).const_mul C_P
    refine hdom.mono' ((measurable_elemPf.div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_ge1 : 1 ≤ t := le_trans hA_ge1 ht.le
    have ht_pos : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    calc |elemPf t| / t
        ≤ (C_P * Real.exp (-c₂ * Real.sqrt (Real.log t))) / t :=
          div_le_div_of_nonneg_right (hP t ht_ge1) ht_pos.le
      _ = C_P * (Real.exp (-c₂ * Real.sqrt (Real.log t)) / t) := by ring

/-- Exact infinite reverse-traversal identity (`0 < X`):
`elemQf X = - ∫ t in Ioi X, elemPf t / t`. -/
theorem elemQf_eq_neg_integral_Ioi {X : ℝ} (hX : 0 < X) :
    elemQf X = - ∫ t in Set.Ioi X, elemPf t / t := by
  have hint := elemPf_div_integrableOn_Ioi hX
  have h1 : Tendsto (fun b : ℝ => ∫ t in X..b, elemPf t / t) atTop
      (𝓝 (∫ t in Set.Ioi X, elemPf t / t)) :=
    intervalIntegral_tendsto_integral_Ioi X hint tendsto_id
  have h2 : Tendsto (fun b : ℝ => elemQf b - elemQf X) atTop (𝓝 (0 - elemQf X)) :=
    elemQf_tendsto_zero_uncond.sub tendsto_const_nhds
  have h3 : Tendsto (fun b : ℝ => ∫ t in X..b, elemPf t / t) atTop (𝓝 (-elemQf X)) := by
    rw [show -elemQf X = 0 - elemQf X by ring]
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop X] with b hb
    exact elemQf_sub_eq_integral_elemPf hX hb
  have heq := tendsto_nhds_unique h1 h3
  linarith

/-- Exact infinite reverse-traversal identity for `elemTf` (`0 < X`):
`elemTf X = elemPf X - ∫ t in Ioi X, elemPf t / t`. -/
theorem elemTf_eq_elemPf_sub_integral_Ioi {X : ℝ} (hX : 0 < X) :
    elemTf X = elemPf X - ∫ t in Set.Ioi X, elemPf t / t := by
  rw [elemTf_eq_elemPf_add_elemQf hX, elemQf_eq_neg_integral_Ioi hX]; ring

/-- Explicit forward power-decay bound (`0 < θ < 1`):
`|elemPf X| ≤ C * X ^ (-θ)` for all `X ≥ 1` implies
`|elemTf X| ≤ C * (1 + 1 / θ) * X ^ (-θ)` for all `X ≥ 1`. -/
theorem elemPf_O_rpow_imp_elemTf_O_rpow {θ C : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ < 1) (_hC : 0 ≤ C)
    (hP : ∀ X : ℝ, 1 ≤ X → |elemPf X| ≤ C * X ^ (-θ)) :
    ∀ X : ℝ, 1 ≤ X → |elemTf X| ≤ C * (1 + 1 / θ) * X ^ (-θ) := by
  intro X hX
  have hX_pos : 0 < X := by linarith
  have hdom_int : IntegrableOn (fun t : ℝ => C * t ^ (-θ - 1)) (Set.Ioi X) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) hX_pos).const_mul C
  have hQ_bd : |elemQf X| ≤ (C / θ) * X ^ (-θ) := by
    rw [elemQf_eq_neg_integral_Ioi hX_pos, abs_neg]
    calc |∫ t in Set.Ioi X, elemPf t / t|
        ≤ ∫ t in Set.Ioi X, |elemPf t / t| := by
          simp only [← Real.norm_eq_abs]
          exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi X, C * t ^ (-θ - 1) := by
          refine MeasureTheory.setIntegral_mono_on
            (elemPf_div_integrableOn_Ioi hX_pos).abs hdom_int measurableSet_Ioi fun t ht => ?_
          have ht_ge1 : 1 ≤ t := le_trans hX ht.le
          have ht_pos : 0 < t := by linarith
          rw [abs_div, abs_of_pos ht_pos]
          calc |elemPf t| / t
              ≤ (C * t ^ (-θ)) / t := div_le_div_of_nonneg_right (hP t ht_ge1) ht_pos.le
            _ = C * t ^ (-θ - 1) := by
                rw [show -θ - 1 = -θ + (-1) by ring, Real.rpow_add ht_pos, Real.rpow_neg_one]
                ring
      _ = C * ∫ t in Set.Ioi X, t ^ (-θ - 1) := MeasureTheory.integral_const_mul _ _
      _ = C * (-X ^ (-θ - 1 + 1) / (-θ - 1 + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) hX_pos]
      _ = (C / θ) * X ^ (-θ) := by
          rw [show -θ - 1 + 1 = -θ by ring]
          field_simp [hθ0.ne']
  rw [elemTf_eq_elemPf_add_elemQf hX_pos]
  calc |elemPf X + elemQf X|
      ≤ |elemPf X| + |elemQf X| := abs_add_le _ _
    _ ≤ C * X ^ (-θ) + (C / θ) * X ^ (-θ) := add_le_add (hP X hX) hQ_bd
    _ = C * (1 + 1 / θ) * X ^ (-θ) := by ring

/-- Explicit backward power-decay bound (`0 < θ < 1`):
`|elemTf X| ≤ C * X ^ (-θ)` for all `X ≥ 1` implies
`|elemPf X| ≤ (C * (1 + 1 / (1 - θ)) + (1 + log (25 / 16))) * X ^ (-θ)` for all `X ≥ 1`. -/
theorem elemTf_O_rpow_imp_elemPf_O_rpow {θ C : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hT : ∀ X : ℝ, 1 ≤ X → |elemTf X| ≤ C * X ^ (-θ)) :
    ∀ X : ℝ, 1 ≤ X →
      |elemPf X| ≤ (C * (1 + 1 / (1 - θ)) + (1 + Real.log (25 / 16))) * X ^ (-θ) := by
  intro X hX
  have hX_pos : 0 < X := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  set M_T : ℝ := 1 + Real.log (25 / 16)
  have hMT_nn : 0 ≤ M_T := by
    dsimp only [M_T]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have hi_0X := intervalIntegrable_elemTf hX_pos.le
  have hi_01 := hi_0X.mono_set (by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hX_pos.le]
    intro t ht; exact ⟨ht.1, le_trans ht.2 hX⟩)
  have hi_1X := hi_0X.mono_set (by
    rw [Set.uIcc_of_le hX, Set.uIcc_of_le hX_pos.le]
    intro t ht; exact ⟨le_trans zero_le_one ht.1, ht.2⟩)
  have hcont_rpow : ContinuousOn (fun t : ℝ => t ^ (-θ)) (Set.uIcc (1 : ℝ) X) := by
    rw [Set.uIcc_of_le hX]
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
  have hint_01 : (∫ t in (0 : ℝ)..1, |elemTf t|) ≤ M_T := by
    calc (∫ t in (0 : ℝ)..1, |elemTf t|)
        ≤ ∫ _t in (0 : ℝ)..1, M_T :=
          intervalIntegral.integral_mono_on zero_le_one hi_01.abs intervalIntegrable_const fun t ht => by
            by_cases ht0 : t = 0
            · subst ht0; rw [elemTf_eq_zero_of_le (by positivity [eC_pos]), abs_zero]; exact hMT_nn
            · exact abs_elemTf_le (lt_of_le_of_ne ht.1 (Ne.symm ht0))
      _ = M_T := by simp
  have hint_1X : (∫ t in (1 : ℝ)..X, |elemTf t|) ≤ (C / (1 - θ)) * X ^ (1 - θ) := by
    calc (∫ t in (1 : ℝ)..X, |elemTf t|)
        ≤ ∫ t in (1 : ℝ)..X, C * t ^ (-θ) :=
          intervalIntegral.integral_mono_on hX hi_1X.abs (hcont_rpow.intervalIntegrable.const_mul C)
            fun t ht => hT t ht.1
      _ = C * ∫ t in (1 : ℝ)..X, t ^ (-θ) := intervalIntegral.integral_const_mul _ _
      _ = C * ((X ^ (-θ + 1) - (1 : ℝ) ^ (-θ + 1)) / (-θ + 1)) := by
          rw [integral_rpow (Or.inr ⟨by linarith, by
            rw [Set.uIcc_of_le hX]; intro ⟨h0, _⟩; linarith⟩)]
      _ = C * ((X ^ (1 - θ) - 1) / (1 - θ)) := by
          rw [show -θ + 1 = 1 - θ by ring, Real.one_rpow]
      _ ≤ (C / (1 - θ)) * X ^ (1 - θ) := by
          rw [show (C / (1 - θ)) * X ^ (1 - θ) = C * (X ^ (1 - θ) / (1 - θ)) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact div_le_div_of_nonneg_right (by linarith) h1θ_pos.le
  have hQ_bd : |elemQf X| ≤ (C / (1 - θ) + M_T) * X ^ (-θ) := by
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt hX_pos), abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
    have hsplit_int : |∫ t in (0 : ℝ)..X, elemTf t| ≤ M_T + (C / (1 - θ)) * X ^ (1 - θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_01 hi_1X]
      have h1 : |∫ t in (0 : ℝ)..1, elemTf t| ≤ ∫ t in (0 : ℝ)..1, |elemTf t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      have h2 : |∫ t in (1 : ℝ)..X, elemTf t| ≤ ∫ t in (1 : ℝ)..X, |elemTf t| :=
        intervalIntegral.abs_integral_le_integral_abs hX
      linarith [abs_add_le (∫ t in (0 : ℝ)..1, elemTf t) (∫ t in (1 : ℝ)..X, elemTf t)]
    have hinv_le : 1 / X ≤ X ^ (-θ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hX1θ_div : (1 / X) * X ^ (1 - θ) = X ^ (-θ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]
      congr 1; ring
    calc (1 / X) * |∫ t in (0 : ℝ)..X, elemTf t|
        ≤ (1 / X) * (M_T + (C / (1 - θ)) * X ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hsplit_int (by positivity)
      _ = M_T * (1 / X) + (C / (1 - θ)) * ((1 / X) * X ^ (1 - θ)) := by ring
      _ ≤ M_T * X ^ (-θ) + (C / (1 - θ)) * X ^ (-θ) := by
          rw [hX1θ_div]
          exact add_le_add (mul_le_mul_of_nonneg_left hinv_le hMT_nn) le_rfl
      _ = (C / (1 - θ) + M_T) * X ^ (-θ) := by ring
  have hPf_eq : elemPf X = elemTf X - elemQf X := by
    linarith [elemTf_eq_elemPf_add_elemQf hX_pos]
  rw [hPf_eq]
  calc |elemTf X - elemQf X|
      ≤ |elemTf X| + |elemQf X| := abs_sub _ _
    _ ≤ C * X ^ (-θ) + (C / (1 - θ) + M_T) * X ^ (-θ) := add_le_add (hT X hX) hQ_bd
    _ = (C * (1 + 1 / (1 - θ)) + M_T) * X ^ (-θ) := by ring

/-- **Exact power-decay equivalence** for every `0 < θ < 1`:
`elemPf X = O(X ^ (-θ))` iff `elemTf X = O(X ^ (-θ))` on `X ≥ 1`. -/
theorem elemPf_O_rpow_iff_elemTf_O_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → |elemPf X| ≤ C * X ^ (-θ)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → |elemTf X| ≤ C * X ^ (-θ)) := by
  constructor
  · rintro ⟨C, hC, hP⟩
    exact ⟨C * (1 + 1 / θ), by positivity, elemPf_O_rpow_imp_elemTf_O_rpow hθ0 hθ1 hC hP⟩
  · rintro ⟨C, hC, hT⟩
    have hMT_nn : 0 ≤ 1 + Real.log (25 / 16) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    exact ⟨C * (1 + 1 / (1 - θ)) + (1 + Real.log (25 / 16)), by positivity,
      elemTf_O_rpow_imp_elemPf_O_rpow hθ0 hθ1 hC hT⟩

end CasuCasu.B14ReverseTraversal
