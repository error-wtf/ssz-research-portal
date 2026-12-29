import Mathlib
import A11BoundaryDecomposition
import FareyA11TailCancellation
import B13DoubleTailCancellation

/-!
# A11RegularDoubleCancellation — Double Exponential Cancellation for the Regular A11 Tail

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`
+ `FareyA11TailCancellation` + `B13DoubleTailCancellation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms; cancellation theorems take the
classical de la Vallée Poussin hypothesis `MertensExpBound` explicitly as a parameter).

Formalizes:
- `fareyFLt_exp_bound`: exponential saving for the strict prefix sum `fareyFLt v`
  from `MertensExpBound C_M c` for any `0 < c₂ < c` (via `|fareyFLt v - fareyFSum v| ≤ 1`
  and `B13DoubleTailCancellation.fareyFSum_exp_bound`).
- `integral_exp_neg_sqrt_log_le`: elementary upper bound
  `∫ v in 1..Y, exp (-c * √(log v)) ≤ C * Y * exp (-c * √(log Y))` for all `Y ≥ 1`.
- `fareyA11Tail_reg_eq_integral`: exact integral representation of `fareyA11Tail_reg K X`
  over `v ∈ [1, eC * X / K]`.
- `fareyA11Tail_reg_double_bound`: double exponential saving
  `|fareyA11Tail_reg K X| ≤ C_R * exp (-c₁ √(log K) - c₂ √(log (X / K))) / K`
  for `1 ≤ K ≤ X` (`0 < c₁ ≤ c`, `0 < c₂ < c`).
- `fareyA11Tail_reg_reduced_cutoff`: for `0 < a < (c₁ + c₂) / √2` and
  `K_X = ⌊√X * exp (-a * √(log X))⌋₊`, `|fareyA11Tail_reg K_X X| ≤ C_0 * X ^ (-1 / 2)`
  for all `X ≥ 1`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.A11RegularDoubleCancellation

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11TailCancellation
open CasuCasu.B13DoubleTailCancellation
open CasuCasu.A11BoundaryDecomposition
open RH.A11.Elem

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma intervalIntegrable_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- `|fareyFLt v - fareyFSum v| ≤ 1` for all `v ≥ 0`. -/
theorem abs_fareyFLt_sub_fareyFSum_le_one {v : ℝ} (hv : 0 ≤ v) :
    |fareyFLt v - fareyFSum v| ≤ 1 := by
  unfold fareyFLt fareyFSum
  have hsub : (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v) ⊆ Finset.Icc 1 ⌊v⌋₊ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hlt⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, Nat.le_floor hlt.le⟩
  have hdiff :
      (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, fareyF n) -
        (∑ n ∈ (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v), fareyF n) =
      ∑ n ∈ (Finset.Icc 1 ⌊v⌋₊) \ ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)), fareyF n :=
    (Finset.sum_sdiff_eq_sub hsub).symm
  rw [abs_sub_comm, hdiff]
  by_cases hfl : (⌊v⌋₊ : ℝ) = v
  · have hcard : ((Finset.Icc 1 ⌊v⌋₊) \ ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v))) ⊆ {⌊v⌋₊} := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨hnI, hnot⟩
      rw [Finset.mem_singleton]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hn_le : n ≤ ⌊v⌋₊ := (Finset.mem_Icc.mp hnI).2
      have hge : v ≤ (n : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_lt (Nat.lt_ceil.mpr hlt)⟩, hlt⟩)
      have hn_ge : ⌊v⌋₊ ≤ n := by exact_mod_cast (by linarith : (⌊v⌋₊ : ℝ) ≤ (n : ℝ))
      omega
    calc |∑ n ∈ (Finset.Icc 1 ⌊v⌋₊) \ ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)), fareyF n|
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊v⌋₊) \ ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)), |fareyF n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ ({⌊v⌋₊} : Finset ℕ), |fareyF n| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcard fun _ _ _ => abs_nonneg _
      _ = |fareyF ⌊v⌋₊| := by simp
      _ ≤ 1 := abs_fareyF_le_one _
  · have hlt_v : (⌊v⌋₊ : ℝ) < v := lt_of_le_of_ne (Nat.floor_le hv) hfl
    have hemp : (Finset.Icc 1 ⌊v⌋₊) \ ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)) = ∅ := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hn1, hn_le⟩ hnot
      have hlt : (n : ℝ) < v := lt_of_le_of_lt (by exact_mod_cast hn_le) hlt_v
      exact hnot ⟨hn1, Nat.le_of_lt (Nat.lt_ceil.mpr hlt)⟩ hlt
    rw [hemp, Finset.sum_empty, abs_zero]; exact zero_le_one

/-- Exponential saving for the strict prefix sum `fareyFLt v` from `MertensExpBound C_M c`,
for any `0 < c₂ < c`. -/
theorem fareyFLt_exp_bound {C_M c c₂ : ℝ} (hM : MertensExpBound C_M c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ v : ℝ, 1 ≤ v →
      |fareyFLt v| ≤ C_F * v * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fareyFSum_exp_bound hM hc₂0 hc₂c
  refine ⟨C₁ + Real.exp (c₂ ^ 2 / 4), by positivity, fun v hv => ?_⟩
  have h1 : 1 ≤ Real.exp (c₂ ^ 2 / 4) * v * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
    have hv_pos : 0 < v := by linarith
    have ht_sq : Real.sqrt (Real.log v) ^ 2 = Real.log v := Real.sq_sqrt (Real.log_nonneg hv)
    have hexp_eq : Real.exp (c₂ ^ 2 / 4) * v * Real.exp (-c₂ * Real.sqrt (Real.log v)) =
        Real.exp (c₂ ^ 2 / 4 + Real.log v - c₂ * Real.sqrt (Real.log v)) := by
      have hv_eq : v = Real.exp (Real.log v) := (Real.exp_log hv_pos).symm
      calc Real.exp (c₂ ^ 2 / 4) * v * Real.exp (-c₂ * Real.sqrt (Real.log v))
          = Real.exp (c₂ ^ 2 / 4) * Real.exp (Real.log v) * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
            rw [← hv_eq]
        _ = Real.exp (c₂ ^ 2 / 4 + Real.log v - c₂ * Real.sqrt (Real.log v)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_eq, Real.one_le_exp_iff]
    nlinarith [sq_nonneg (Real.sqrt (Real.log v) - c₂ / 2)]
  have htri : |fareyFLt v| ≤ |fareyFSum v| + |fareyFLt v - fareyFSum v| := by
    have := abs_add_le (fareyFSum v) (fareyFLt v - fareyFSum v)
    simpa [add_sub_cancel] using this
  have hdiff := abs_fareyFLt_sub_fareyFSum_le_one (by linarith : 0 ≤ v)
  have hfs := hC₁ v hv
  linarith

/-- Elementary integral bound: for any `c > 0`,
`∫ v in 1..Y, exp (-c * √(log v)) ≤ C * Y * exp (-c * √(log Y))` for all `Y ≥ 1`. -/
theorem integral_exp_neg_sqrt_log_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∫ v in (1 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log v))) ≤
        C * Y * Real.exp (-c * Real.sqrt (Real.log Y)) := by
  let g : ℝ → ℝ := fun v => v * Real.exp (-c * Real.sqrt (Real.log v))
  let v₀ : ℝ := Real.exp (c ^ 2)
  have hv₀_gt1 : 1 < v₀ := Real.one_lt_exp_iff.mpr (by positivity)
  have hcont_f : ContinuousOn (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v))) (Set.Ici 1) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    have hlog_at : ContinuousAt Real.log v := Real.continuousAt_log hv_pos.ne'
    have hsq_at : ContinuousAt (fun x : ℝ => Real.sqrt (Real.log x)) v :=
      Real.continuous_sqrt.continuousAt.comp hlog_at
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hsq_at)).continuousWithinAt
  have hgv₀ : g v₀ = 1 := by
    dsimp only [g, v₀]
    rw [Real.log_exp, Real.sqrt_sq hc.le, ← Real.exp_add]
    have : c ^ 2 + -c * c = 0 := by ring
    rw [this, Real.exp_zero]
  have hderiv : ∀ v : ℝ, v₀ ≤ v →
      HasDerivAt g (Real.exp (-c * Real.sqrt (Real.log v)) *
        (1 - c / (2 * Real.sqrt (Real.log v)))) v ∧
      (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log v)) ≤
        Real.exp (-c * Real.sqrt (Real.log v)) * (1 - c / (2 * Real.sqrt (Real.log v))) := by
    intro v hv
    have hv_gt1 : 1 < v := lt_of_lt_of_le hv₀_gt1 hv
    have hv_pos : 0 < v := lt_trans zero_lt_one hv_gt1
    have hlog_ge : c ^ 2 ≤ Real.log v := by
      have := Real.log_le_log (Real.exp_pos _) hv
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log v := lt_of_lt_of_le (by positivity) hlog_ge
    have hsq_ge : c ≤ Real.sqrt (Real.log v) := by
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq hc.le] at this
    have hsq_pos : 0 < Real.sqrt (Real.log v) := lt_of_lt_of_le hc hsq_ge
    have hd_log : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv_pos.ne'
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (Real.log x))
        ((2 * Real.sqrt (Real.log v))⁻¹ * v⁻¹) v := by
      have h := (Real.hasDerivAt_sqrt hlog_pos.ne').comp v hd_log
      exact h.congr_deriv (by field_simp [hv_pos.ne', hsq_pos.ne'])
    have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x)))
        (Real.exp (-c * Real.sqrt (Real.log v)) * (-c * ((2 * Real.sqrt (Real.log v))⁻¹ * v⁻¹))) v :=
      (hd_sqrt.const_mul (-c)).exp
    have hd_g : HasDerivAt g
        (1 * Real.exp (-c * Real.sqrt (Real.log v)) +
          v * (Real.exp (-c * Real.sqrt (Real.log v)) * (-c * ((2 * Real.sqrt (Real.log v))⁻¹ * v⁻¹)))) v :=
      (hasDerivAt_id v).mul hd_exp
    have heq_d :
        1 * Real.exp (-c * Real.sqrt (Real.log v)) +
          v * (Real.exp (-c * Real.sqrt (Real.log v)) * (-c * ((2 * Real.sqrt (Real.log v))⁻¹ * v⁻¹))) =
        Real.exp (-c * Real.sqrt (Real.log v)) * (1 - c / (2 * Real.sqrt (Real.log v))) := by
      field_simp [hv_pos.ne', hsq_pos.ne']; ring
    rw [heq_d] at hd_g
    refine ⟨hd_g, ?_⟩
    have hfrac : c / (2 * Real.sqrt (Real.log v)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hexp_nn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log v)) := (Real.exp_pos _).le
    nlinarith
  refine ⟨Real.exp (c ^ 2) + 2, by positivity, fun Y hY => ?_⟩
  rw [mul_assoc]
  change (∫ v in (1 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log v))) ≤
    (Real.exp (c ^ 2) + 2) * g Y
  by_cases hYv₀ : v₀ ≤ Y
  · have hi_1Y : IntervalIntegrable (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v))) volume 1 Y :=
      (hcont_f.mono (by
        rw [Set.uIcc_of_le hY]; intro v hv; exact hv.1)).intervalIntegrable
    have hi_1v₀ : IntervalIntegrable (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v))) volume 1 v₀ :=
      hi_1Y.mono_set (by
        rw [Set.uIcc_of_le hv₀_gt1.le, Set.uIcc_of_le hY]
        intro v hv; exact ⟨hv.1, le_trans hv.2 hYv₀⟩)
    have hi_v₀Y : IntervalIntegrable (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v))) volume v₀ Y :=
      hi_1Y.mono_set (by
        rw [Set.uIcc_of_le hYv₀, Set.uIcc_of_le hY]
        intro v hv; exact ⟨le_trans hv₀_gt1.le hv.1, hv.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_1v₀ hi_v₀Y]
    have hpart1 : (∫ v in (1 : ℝ)..v₀, Real.exp (-c * Real.sqrt (Real.log v))) ≤ v₀ := by
      calc (∫ v in (1 : ℝ)..v₀, Real.exp (-c * Real.sqrt (Real.log v)))
          ≤ ∫ _v in (1 : ℝ)..v₀, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hv₀_gt1.le hi_1v₀ intervalIntegrable_const fun v _ =>
              Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log v)])
        _ = v₀ - 1 := by simp
        _ ≤ v₀ := by linarith
    have hderiv_cont : ContinuousOn (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v)) *
        (1 - c / (2 * Real.sqrt (Real.log v)))) (Set.uIcc v₀ Y) := by
      rw [Set.uIcc_of_le hYv₀]
      intro v hv
      have hv_gt1 : 1 < v := lt_of_lt_of_le hv₀_gt1 hv.1
      have hlog_pos : 0 < Real.log v := Real.log_pos hv_gt1
      have hsq_pos : 0 < Real.sqrt (Real.log v) := Real.sqrt_pos.mpr hlog_pos
      have hf_at := (hcont_f v (le_trans hv₀_gt1.le hv.1)).continuousAt (Ici_mem_nhds hv_gt1)
      have hsq_at : ContinuousAt (fun x : ℝ => Real.sqrt (Real.log x)) v :=
        Real.continuous_sqrt.continuousAt.comp (Real.continuousAt_log (by linarith))
      exact (hf_at.mul (continuousAt_const.sub
        (continuousAt_const.div (continuousAt_const.mul hsq_at)
          (mul_ne_zero (by norm_num) hsq_pos.ne')))).continuousWithinAt
    have hftc : (∫ v in v₀..Y, Real.exp (-c * Real.sqrt (Real.log v)) *
        (1 - c / (2 * Real.sqrt (Real.log v)))) = g Y - g v₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv => (hderiv v (by rw [Set.uIcc_of_le hYv₀] at hv; exact hv.1)).1)
        hderiv_cont.intervalIntegrable
    have hpart2 : (∫ v in v₀..Y, Real.exp (-c * Real.sqrt (Real.log v))) ≤ 2 * (g Y - g v₀) := by
      have hle : (∫ v in v₀..Y, (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (Real.log v))) ≤
          ∫ v in v₀..Y, Real.exp (-c * Real.sqrt (Real.log v)) *
            (1 - c / (2 * Real.sqrt (Real.log v))) :=
        intervalIntegral.integral_mono_on hYv₀ (hi_v₀Y.const_mul _) hderiv_cont.intervalIntegrable
          fun v hv => (hderiv v hv.1).2
      rw [intervalIntegral.integral_const_mul, hftc] at hle
      linarith
    have hgY_ge : 1 ≤ g Y := by
      have hnn : 0 ≤ ∫ v in v₀..Y, Real.exp (-c * Real.sqrt (Real.log v)) :=
        intervalIntegral.integral_nonneg hYv₀ fun v _ => (Real.exp_pos _).le
      linarith [hgv₀]
    have hgY_nn : 0 ≤ g Y := by linarith
    dsimp only [v₀] at hpart1 hpart2 hgY_ge ⊢
    nlinarith [hgv₀]
  · push Not at hYv₀
    have hi_1Y : IntervalIntegrable (fun v : ℝ => Real.exp (-c * Real.sqrt (Real.log v))) volume 1 Y :=
      (hcont_f.mono (by
        rw [Set.uIcc_of_le hY]; intro v hv; exact hv.1)).intervalIntegrable
    have hpart : (∫ v in (1 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log v))) ≤ Y := by
      calc (∫ v in (1 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log v)))
          ≤ ∫ _v in (1 : ℝ)..Y, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hY hi_1Y intervalIntegrable_const fun v _ =>
              Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log v)])
        _ = Y - 1 := by simp
        _ ≤ Y := by linarith
    have hlog_le : Real.log Y ≤ c ^ 2 := by
      have := Real.log_le_log (by linarith : 0 < Y) hYv₀.le
      rwa [Real.log_exp] at this
    have hsq_le : Real.sqrt (Real.log Y) ≤ c := by
      have := Real.sqrt_le_sqrt hlog_le
      rwa [Real.sqrt_sq hc.le] at this
    have hY_le : Y ≤ Real.exp (c ^ 2) * g Y := by
      dsimp only [g]
      have hexp_ge : 1 ≤ Real.exp (c ^ 2) * Real.exp (-c * Real.sqrt (Real.log Y)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      nlinarith
    have hgY_nn : 0 ≤ g Y := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith

/-- Helper: `IntervalIntegrable` of `(fareyFLt v / v ^ 2) * elemW (k * v / X)` on `0..b`. -/
private lemma intervalIntegrable_fareyFLt_elemW {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    IntervalIntegrable (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (c * v)) volume 0 b := by
  refine (intervalIntegrable_fareyFLt_div_sq hb).mono_fun ?_ ?_
  · exact ((measurable_fareyFLt.div (measurable_id.pow_const 2)).mul
      (elemW_measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (elemW_abs_le_one _)

/-- Exact integral representation of the regular tail `fareyA11Tail_reg K X`
for all `0 < X` and `1 ≤ K`. -/
theorem fareyA11Tail_reg_eq_integral {K : ℕ} {X : ℝ} (hK : 1 ≤ K) (hX : 0 < X) :
    fareyA11Tail_reg K X =
      ∫ v in (1 : ℝ)..(eC * X / (K : ℝ)),
        (fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set B : ℝ := eC * X / (K : ℝ)
  have hB_pos : 0 < B := div_pos (mul_pos eC_pos hX) hK_pos
  by_cases hB1 : 1 ≤ B
  · have hterm_eq : ∀ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
        elemQf (X / (k : ℝ)) =
          ∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X) := by
      intro k hk
      have hkK : K < k := (Finset.mem_Ioc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hXk_pos : 0 < X / (k : ℝ) := div_pos hX hk_pos
      have hbk_le : eC * X / (k : ℝ) ≤ B :=
        div_le_div_of_nonneg_left (mul_pos eC_pos hX).le hK_pos (by exact_mod_cast hkK.le)
      rw [elemQf_eq_integral_fareyFLt hXk_pos]
      have hrew : (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (v / (X / (k : ℝ)))) =
          fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v) := by
        ext v; congr 2; field_simp [hX.ne', hk_pos.ne']
      have hrew' : (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X)) =
          fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v) := by
        ext v; congr 2; ring
      rw [show eC * (X / (k : ℝ)) = eC * X / (k : ℝ) by ring, hrew, hrew']
      have hi_0B : IntervalIntegrable
          (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) volume 0 B :=
        intervalIntegrable_fareyFLt_elemW hB_pos.le ((k : ℝ) / X)
      have hi_01 := hi_0B.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hB_pos.le]
        intro v hv; exact ⟨hv.1, le_trans hv.2 hB1⟩)
      have hi_1B := hi_0B.mono_set (by
        rw [Set.uIcc_of_le hB1, Set.uIcc_of_le hB_pos.le]
        intro v hv; exact ⟨le_trans zero_le_one hv.1, hv.2⟩)
      have hz_01 : (∫ v in (0 : ℝ)..1, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) = 0 := by
        have hc0 : (∫ v in (0 : ℝ)..1, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) =
            ∫ _v in (0 : ℝ)..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le zero_le_one] at hv
          rw [fareyFLt_eq_zero_of_le_one hv.2]; simp
        rw [hc0, intervalIntegral.integral_zero]
      by_cases hbk1 : 1 ≤ eC * X / (k : ℝ)
      · have hi_bkB := hi_0B.mono_set (by
          rw [Set.uIcc_of_le hbk_le, Set.uIcc_of_le hB_pos.le]
          intro v hv; exact ⟨le_trans (by linarith) hv.1, hv.2⟩)
        have hi_1bk := hi_0B.mono_set (by
          rw [Set.uIcc_of_le hbk1, Set.uIcc_of_le hB_pos.le]
          intro v hv; exact ⟨le_trans zero_le_one hv.1, le_trans hv.2 hbk_le⟩)
        have hz_bkB : (∫ v in (eC * X / (k : ℝ))..B, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) = 0 := by
          have hc0 : (∫ v in (eC * X / (k : ℝ))..B, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) =
              ∫ _v in (eC * X / (k : ℝ))..B, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le hbk_le] at hv
            have hnot : ((k : ℝ) / X) * v ∉ Set.Ico eA eC := fun hm => by
              have h1 : eC * X / (k : ℝ) ≤ v := hv.1
              have h2 : eC ≤ ((k : ℝ) / X) * v := by
                have := mul_le_mul_of_nonneg_left h1 (div_nonneg hk_pos.le hX.le)
                rwa [show ((k : ℝ) / X) * (eC * X / (k : ℝ)) = eC by field_simp [hX.ne', hk_pos.ne']] at this
              linarith [hm.2]
            rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
          rw [hc0, intervalIntegral.integral_zero]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_01 hi_1bk, hz_01, zero_add,
            ← intervalIntegral.integral_add_adjacent_intervals hi_1bk hi_bkB, hz_bkB, add_zero]
      · push Not at hbk1
        have hz_lhs : (∫ v in (0 : ℝ)..(eC * X / (k : ℝ)),
            (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) = 0 := by
          have hc0 : (∫ v in (0 : ℝ)..(eC * X / (k : ℝ)),
              (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) =
              ∫ _v in (0 : ℝ)..(eC * X / (k : ℝ)), (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le (by positivity [eC_pos])] at hv
            rw [fareyFLt_eq_zero_of_le_one (le_trans hv.2 hbk1.le)]; simp
          rw [hc0, intervalIntegral.integral_zero]
        have hz_rhs : (∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) = 0 := by
          have hc0 : (∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) =
              ∫ _v in (1 : ℝ)..B, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le hB1] at hv
            have hnot : ((k : ℝ) / X) * v ∉ Set.Ico eA eC := fun hm => by
              have h1 : eC * X / (k : ℝ) ≤ v := le_trans hbk1.le hv.1
              have h2 : eC ≤ ((k : ℝ) / X) * v := by
                have := mul_le_mul_of_nonneg_left h1 (div_nonneg hk_pos.le hX.le)
                rwa [show ((k : ℝ) / X) * (eC * X / (k : ℝ)) = eC by field_simp [hX.ne', hk_pos.ne']] at this
              linarith [hm.2]
            rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
          rw [hc0, intervalIntegral.integral_zero]
        rw [hz_lhs, hz_rhs]
    unfold fareyA11Tail_reg
    rw [Finset.sum_congr rfl fun k hk => by rw [hterm_eq k hk]]
    have hint_k : ∀ k ∈ Finset.Ioc K ⌊eC * X⌋₊, IntervalIntegrable
        (fun v : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) *
          ((fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X))) volume 1 B := by
      intro k _
      have h0B := intervalIntegrable_fareyFLt_elemW hB_pos.le ((k : ℝ) / X)
      have h1B := h0B.mono_set (by
        rw [Set.uIcc_of_le hB1, Set.uIcc_of_le hB_pos.le]
        intro v hv; exact ⟨le_trans zero_le_one hv.1, hv.2⟩)
      have hrew : (fun v : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) *
            ((fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X))) =
          fun v : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) *
            ((fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) := by
        ext v; congr 3; ring
      rw [hrew]; exact h1B.const_mul _
    calc (∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) *
            ∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X))
        = ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
            ∫ v in (1 : ℝ)..B, ((μ k : ℝ) / (k : ℝ) ^ 2) *
              ((fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X)) :=
          Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ v in (1 : ℝ)..B, ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
            ((μ k : ℝ) / (k : ℝ) ^ 2) * ((fareyFLt v / v ^ 2) * elemW ((k : ℝ) * v / X)) :=
          (intervalIntegral.integral_finsetSum hint_k).symm
      _ = ∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) *
            ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  · push Not at hB1
    have hlhs : fareyA11Tail_reg K X = 0 := by
      unfold fareyA11Tail_reg
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkK : K < k := (Finset.mem_Ioc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hbk_lt1 : eC * (X / (k : ℝ)) < 1 := by
        have h1 : eC * X / (k : ℝ) ≤ B :=
          div_le_div_of_nonneg_left (mul_pos eC_pos hX).le hK_pos (by exact_mod_cast hkK.le)
        linarith [show eC * (X / (k : ℝ)) = eC * X / (k : ℝ) by ring]
      rw [elemQf_eq_integral_fareyFLt (div_pos hX hk_pos)]
      have hc0 : (∫ v in (0 : ℝ)..(eC * (X / (k : ℝ))),
          (fareyFLt v / v ^ 2) * elemW (v / (X / (k : ℝ)))) =
          ∫ _v in (0 : ℝ)..(eC * (X / (k : ℝ))), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by positivity [eC_pos])] at hv
        rw [fareyFLt_eq_zero_of_le_one (le_trans hv.2 hbk_lt1.le)]; simp
      rw [hc0, intervalIntegral.integral_zero, mul_zero]
    have hrhs : (∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)) = 0 := by
      have hc0 : (∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) *
            ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)) =
          ∫ _v in (1 : ℝ)..B, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_ge hB1.le] at hv
        rw [fareyFLt_eq_zero_of_le_one hv.2]; simp
      rw [hc0, intervalIntegral.integral_zero]
    rw [hlhs, hrhs]

/-- **Double exponential cancellation bound for the regular A11 tail**:
given `MertensExpBound C_M c`, `0 < c₁ ≤ c`, `0 < c₂ < c`, there exists `C_R > 0` such that
`|fareyA11Tail_reg K X| ≤ C_R * exp (-c₁ √(log K) - c₂ √(log (X / K))) / K`
for all `1 ≤ X` and `1 ≤ K ≤ X`. -/
theorem fareyA11Tail_reg_double_bound {C_M c c₁ c₂ : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c) (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
      |fareyA11Tail_reg K X| ≤
        C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) -
          c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  have hCM := hM.1
  obtain ⟨C_F, hCF_pos, hCF⟩ := fareyFLt_exp_bound hM hc₂0 hc₂c
  obtain ⟨C_I, hCI_pos, hCI⟩ := integral_exp_neg_sqrt_log_le hc₂0
  let C_R : ℝ := (16 * C_M + 2) * (2 / eA) * C_F * C_I * eC
  have hCR_pos : 0 < C_R := by positivity [eA_pos, eC_pos]
  refine ⟨C_R, hCR_pos, fun X K hX hK hKX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set B : ℝ := eC * X / (K : ℝ)
  have hB_ge1 : 1 ≤ B := by
    have hXK : 1 ≤ X / (K : ℝ) := (one_le_div hK_pos).mpr hKX
    have heC1 : (1 : ℝ) ≤ eC := elem_order.1.le.trans (elem_order.2.1.le.trans elem_order.2.2.1.le)
    calc (1 : ℝ) ≤ X / (K : ℝ) := hXK
      _ = 1 * (X / (K : ℝ)) := by ring
      _ ≤ eC * (X / (K : ℝ)) := mul_le_mul_of_nonneg_right heC1 (by positivity)
      _ = B := by ring
  rw [fareyA11Tail_reg_eq_integral hK hX_pos]
  -- Pointwise bound on the integrand for v ∈ [1, B]
  let A_K : ℝ := (16 * C_M + 2) * (2 / eA) * C_F * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) / X
  have hpt : ∀ v ∈ Set.Icc (1 : ℝ) B,
      |(fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)| ≤
        A_K * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
    intro v hv
    have hv1 : 1 ≤ v := hv.1
    have hv_pos : 0 < v := by linarith
    -- Trim upper limit from ⌊eC * X⌋₊ to ⌊eC * (X / v) / 1⌋₊
    have htrim :
        (∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)) =
        ∑ k ∈ Finset.Ioc K ⌊eC * (X / v) / ((1 : ℕ) : ℝ)⌋₊,
          ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * 1 : ℕ) : ℝ) / (X / v)) := by
      have hsub : Finset.Ioc K ⌊eC * (X / v) / ((1 : ℕ) : ℝ)⌋₊ ⊆ Finset.Ioc K ⌊eC * X⌋₊ := by
        intro k hk
        refine Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1, le_trans (Finset.mem_Ioc.mp hk).2 ?_⟩
        refine Nat.floor_mono ?_
        have hdiv : X / v ≤ X := div_le_self hX_pos.le hv1
        simpa using mul_le_mul_of_nonneg_left hdiv eC_pos.le
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 2; push_cast; field_simp [hX_pos.ne', hv_pos.ne']
      · intro k hk hnot
        have hk_gt : ⌊eC * (X / v) / ((1 : ℕ) : ℝ)⌋₊ < k := by
          simp only [Finset.mem_Ioc, not_and_or, not_le] at hnot
          have := (Finset.mem_Ioc.mp hk).1; omega
        have hgt : eC * (X / v) < (k : ℝ) := by
          simpa using Nat.lt_of_floor_lt hk_gt
        have hnotmem : (k : ℝ) * v / X ∉ Set.Ico eA eC := fun hm => by
          have h1 : (k : ℝ) * v < eC * X := (div_lt_iff₀ hX_pos).mp hm.2
          have h2 : (k : ℝ) < eC * X / v := (lt_div_iff₀ hv_pos).mpr h1
          linarith [show eC * (X / v) = eC * X / v by ring]
        rw [show ((k * 1 : ℕ) : ℝ) / (X / v) = (k : ℝ) * v / X by push_cast; field_simp [hX_pos.ne', hv_pos.ne'],
            elemW_eq_zero_of_not_mem hnotmem, mul_zero]
    have hinner := inner_moebius_window_bound hM hK (le_refl 1) (div_pos hX_pos hv_pos)
    rw [← htrim] at hinner
    set Ln : ℝ := max (K : ℝ) (eA * (X / v) / ((1 : ℕ) : ℝ) / 2)
    have hLn_geK : (K : ℝ) ≤ Ln := le_max_left _ _
    have hLn_geX : eA * X / (2 * v) ≤ Ln := by
      calc eA * X / (2 * v) = eA * (X / v) / ((1 : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ Ln := le_max_right _ _
    have hLn_pos : 0 < Ln := lt_of_lt_of_le hK_pos hLn_geK
    have hexp_K : Real.exp (-c * Real.sqrt (Real.log Ln)) ≤
        Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) := by
      have hlog : Real.log (K : ℝ) ≤ Real.log Ln := Real.log_le_log hK_pos hLn_geK
      have hsq : Real.sqrt (Real.log (K : ℝ)) ≤ Real.sqrt (Real.log Ln) := Real.sqrt_le_sqrt hlog
      exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (K : ℝ))])
    have hinv_Ln : 1 / Ln ≤ (2 / eA) * v / X := by
      have hpos_l : 0 < eA * X / (2 * v) := by positivity [eA_pos]
      exact (div_le_div_of_nonneg_left zero_le_one hpos_l hLn_geX).trans_eq (by
        field_simp [eA_pos.ne', hX_pos.ne', hv_pos.ne'])
    have hinner_bd :
        |∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)| ≤
        (16 * C_M + 2) * (2 / eA) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * (v / X) := by
      calc |∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)|
          ≤ (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log Ln)) * (1 / Ln) := by
            simpa [div_eq_mul_inv, mul_assoc] using hinner
        _ ≤ (16 * C_M + 2) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * ((2 / eA) * v / X) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hexp_K (by positivity))
              hinv_Ln (by positivity) (by positivity)
        _ = (16 * C_M + 2) * (2 / eA) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * (v / X) := by
            ring
    have hf_bd : |fareyFLt v / v ^ 2| ≤ C_F * Real.exp (-c₂ * Real.sqrt (Real.log v)) / v := by
      rw [abs_div, abs_of_nonneg (sq_nonneg v)]
      exact (div_le_div_of_nonneg_right (hCF v hv1) (sq_nonneg v)).trans_eq
        (by field_simp [hv_pos.ne'])
    rw [abs_mul]
    calc |fareyFLt v / v ^ 2| *
          |∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)|
        ≤ (C_F * Real.exp (-c₂ * Real.sqrt (Real.log v)) / v) *
          ((16 * C_M + 2) * (2 / eA) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * (v / X)) :=
          mul_le_mul hf_bd hinner_bd (abs_nonneg _) (by positivity)
      _ = A_K * Real.exp (-c₂ * Real.sqrt (Real.log v)) := by
          dsimp only [A_K]; field_simp [hv_pos.ne', hX_pos.ne']
  -- Integrability of LHS norm and RHS
  have hi_int : IntervalIntegrable
      (fun v : ℝ => (fareyFLt v / v ^ 2) *
        ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)) volume 1 B := by
    have hrew : (fun v : ℝ => (fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)) =
        fun v : ℝ => ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
          ((μ k : ℝ) / (k : ℝ) ^ 2) * ((fareyFLt v / v ^ 2) * elemW (((k : ℝ) / X) * v)) := by
      ext v; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (k : ℝ) * v / X = ((k : ℝ) / X) * v by ring]; ring
    rw [hrew]
    refine intervalIntegrable_finset_sum' _ fun k _ => ?_
    have h0B := intervalIntegrable_fareyFLt_elemW (by linarith : 0 ≤ B) ((k : ℝ) / X)
    exact (h0B.mono_set (by
      rw [Set.uIcc_of_le hB_ge1, Set.uIcc_of_le (by linarith : 0 ≤ B)]
      intro v hv; exact ⟨le_trans zero_le_one hv.1, hv.2⟩)).const_mul _
  have hi_rhs : IntervalIntegrable
      (fun v : ℝ => A_K * Real.exp (-c₂ * Real.sqrt (Real.log v))) volume 1 B := by
    have hcont : ContinuousOn (fun v : ℝ => A_K * Real.exp (-c₂ * Real.sqrt (Real.log v))) (Set.uIcc 1 B) := by
      rw [Set.uIcc_of_le hB_ge1]
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv.1
      have hsq_at : ContinuousAt (fun x : ℝ => Real.sqrt (Real.log x)) v :=
        Real.continuous_sqrt.continuousAt.comp (Real.continuousAt_log hv_pos.ne')
      exact (continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hsq_at))).continuousWithinAt
    exact hcont.intervalIntegrable
  have hAK_nn : 0 ≤ A_K := by positivity [eA_pos]
  have hlog_mono : Real.log (X / (K : ℝ)) ≤ Real.log B := by
    refine Real.log_le_log (div_pos hX_pos hK_pos) ?_
    have heC1 : (1 : ℝ) ≤ eC := elem_order.1.le.trans (elem_order.2.1.le.trans elem_order.2.2.1.le)
    calc X / (K : ℝ) = 1 * (X / (K : ℝ)) := by ring
      _ ≤ eC * (X / (K : ℝ)) := mul_le_mul_of_nonneg_right heC1 (by positivity)
      _ = B := by ring
  have hexp_B : Real.exp (-c₂ * Real.sqrt (Real.log B)) ≤
      Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog_mono])
  calc |∫ v in (1 : ℝ)..B, (fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)|
      ≤ ∫ v in (1 : ℝ)..B, |(fareyFLt v / v ^ 2) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW ((k : ℝ) * v / X)| :=
        intervalIntegral.abs_integral_le_integral_abs hB_ge1
    _ ≤ ∫ v in (1 : ℝ)..B, A_K * Real.exp (-c₂ * Real.sqrt (Real.log v)) :=
        intervalIntegral.integral_mono_on hB_ge1 hi_int.abs hi_rhs hpt
    _ = A_K * ∫ v in (1 : ℝ)..B, Real.exp (-c₂ * Real.sqrt (Real.log v)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ A_K * (C_I * B * Real.exp (-c₂ * Real.sqrt (Real.log B))) :=
        mul_le_mul_of_nonneg_left (hCI B hB_ge1) hAK_nn
    _ ≤ A_K * (C_I * B * Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_B (by positivity)) hAK_nn
    _ = C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) -
          c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
        dsimp only [A_K, C_R, B]
        rw [Real.exp_sub, div_eq_mul_inv (Real.exp (-c₁ * _))]
        rw [← Real.exp_neg]
        simp only [neg_mul]
        field_simp [hX_pos.ne', hK_pos.ne', eA_pos.ne']

/-- Helper: uniform unconditional bound `|elemQf Y| ≤ 1 + log (25 / 16)` for all `Y`. -/
private lemma abs_elemQf_le (Y : ℝ) : |elemQf Y| ≤ 1 + Real.log (25 / 16) := by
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
        _ ≤ ∫ _t in (0 : ℝ)..Y, (1 + Real.log (25 / 16)) := by
            refine intervalIntegral.integral_mono_on hY.le
              (intervalIntegrable_elemTf hY.le).abs intervalIntegrable_const fun t ht => ?_
            by_cases ht0 : t = 0
            · subst ht0
              rw [elemTf_eq_zero_of_le (by positivity [eC_pos]), abs_zero]
              exact hM_nn
            · exact abs_elemTf_le (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        _ = (1 + Real.log (25 / 16)) * Y := by simp; ring
    calc (1 / Y) * |∫ t in (0 : ℝ)..Y, elemTf t|
        ≤ (1 / Y) * ((1 + Real.log (25 / 16)) * Y) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 + Real.log (25 / 16) := by field_simp [hY.ne']

/-- Helper: `∑_{d ∈ Icc 1 M} 1 / d² ≤ 2`. -/
private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : 1 ≤ M
  · have htel : ∀ N : ℕ, 1 ≤ N →
        (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htel M hM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · have h0 : M = 0 := by omega
    subst h0; simp

/-- **Reduced cutoff bound for the regular A11 tail**:
for `0 < a < (c₁ + c₂) / √2` and `K_X = ⌊√X * exp (-a * √(log X))⌋₊`,
there exists `C_0 > 0` such that `|fareyA11Tail_reg K_X X| ≤ C_0 * X ^ (-1 / 2)` for all `X ≥ 1`. -/
theorem fareyA11Tail_reg_reduced_cutoff {C_M c c₁ c₂ a : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c) (hc₂0 : 0 < c₂) (hc₂c : c₂ < c)
    (ha0 : 0 < a) (ha : a < (c₁ + c₂) / Real.sqrt 2) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      let K_X := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
      |fareyA11Tail_reg K_X X| ≤ C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := fareyA11Tail_reg_double_bound hM hc₁0 hc₁c hc₂0 hc₂c
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Choose δ ∈ (0, 1 / √2) so that δ * c₁ + c₂ / √2 ≥ a
  have hgap : 0 < (c₁ + c₂) / Real.sqrt 2 - a := by linarith
  set ε : ℝ := min (1 / (2 * Real.sqrt 2)) (((c₁ + c₂) / Real.sqrt 2 - a) / c₁)
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hgap hc₁0)
  set δ : ℝ := 1 / Real.sqrt 2 - ε
  have hδ_pos : 0 < δ := by
    have : ε ≤ 1 / (2 * Real.sqrt 2) := min_le_left _ _
    have : 1 / (2 * Real.sqrt 2) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by positivity) hsq2_pos]; linarith
    linarith
  have hδ_lt : δ < 1 / Real.sqrt 2 := by linarith
  have hcoef : a ≤ δ * c₁ + c₂ / Real.sqrt 2 := by
    have h1 : ε ≤ ((c₁ + c₂) / Real.sqrt 2 - a) / c₁ := min_le_right _ _
    have h2 : ε * c₁ ≤ (c₁ + c₂) / Real.sqrt 2 - a := (le_div_iff₀ hc₁0).mp h1
    dsimp only [δ]; linarith [show (c₁ + c₂) / Real.sqrt 2 = c₁ / Real.sqrt 2 + c₂ / Real.sqrt 2 by ring,
                             show (1 / Real.sqrt 2 - ε) * c₁ = c₁ / Real.sqrt 2 - ε * c₁ by ring]
  have hδsq_lt : δ ^ 2 < 1 / 2 := by
    have h1 : δ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  -- Choose T₀ large enough so that for t = √(log X) ≥ T₀:
  -- (1) t^2 / 2 - a * t ≥ log 2 (so R ≥ 2)
  -- (2) t^2 / 2 - a * t - log 2 ≥ δ^2 * t^2 (so √(log K_X) ≥ δ * t)
  set η : ℝ := 1 / 2 - δ ^ 2
  have hη_pos : 0 < η := sub_pos.mpr hδsq_lt
  set T₀ : ℝ := max 1 ((a + 2) / η)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set X₀ : ℝ := Real.exp (T₀ ^ 2)
  have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_exp (by positivity)
  set M_triv : ℝ := 2 * (1 + Real.log (25 / 16))
  have hM_triv_nn : 0 ≤ M_triv := by
    dsimp only [M_triv]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  set C_0 : ℝ := max (2 * C_R) (M_triv * Real.sqrt X₀ + 1)
  refine ⟨C_0, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hrpow_eq : X ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt X := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hX_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
  dsimp only
  set R : ℝ := Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))
  set K_X : ℕ := ⌊R⌋₊
  by_cases hbig : X₀ ≤ X
  · set t : ℝ := Real.sqrt (Real.log X)
    have hlog_ge : T₀ ^ 2 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hbig
      rwa [Real.log_exp] at this
    have ht_ge : T₀ ≤ t := by
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq hT₀_pos.le] at this
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
    have ht_sq : t ^ 2 = Real.log X := Real.sq_sqrt (Real.log_nonneg hX)
    have ht_η : a + 2 ≤ η * t := by
      have : (a + 2) / η ≤ t := le_trans (le_max_right _ _) ht_ge
      have h1 := (div_le_iff₀ hη_pos).mp this
      linarith [h1]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hR_eq : R = Real.exp (t ^ 2 / 2 - a * t) := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos, ← Real.exp_add]
      congr 1; linarith [ht_sq]
    have hquad : δ ^ 2 * t ^ 2 + Real.log 2 ≤ t ^ 2 / 2 - a * t := by
      have h1 : (a + 2) * t ≤ η * t ^ 2 := by
        have := mul_le_mul_of_nonneg_right ht_η (by linarith : 0 ≤ t)
        linarith [this]
      have h2 : η * t ^ 2 = t ^ 2 / 2 - δ ^ 2 * t ^ 2 := by dsimp only [η]; ring
      linarith [h1, h2, hl2, ht1]
    have hR_ge2 : 2 ≤ R := by
      rw [hR_eq]
      have hge : Real.log 2 ≤ t ^ 2 / 2 - a * t := by
        have hnn : 0 ≤ δ ^ 2 * t ^ 2 := by positivity
        linarith [hquad, hnn]
      have := Real.exp_le_exp.mpr hge
      rwa [Real.exp_log (by norm_num)] at this
    have hK_ge_half : R / 2 ≤ (K_X : ℝ) := by
      have := Nat.lt_floor_add_one R; linarith
    have hK_ge1 : 1 ≤ K_X := Nat.le_floor (by push_cast; linarith)
    have hK_le_sqrt : (K_X : ℝ) ≤ Real.sqrt X := by
      calc (K_X : ℝ) ≤ R := Nat.floor_le (by linarith)
        _ = Real.sqrt X * Real.exp (-a * t) := rfl
        _ ≤ Real.sqrt X * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ a * t := mul_nonneg ha0.le (by linarith)
              linarith))
            (Real.sqrt_nonneg X)
        _ = Real.sqrt X := mul_one _
    have hsqrt_le_X : Real.sqrt X ≤ X := by
      have hsq : X ≤ X ^ 2 := by
        calc X = 1 * X := by ring
          _ ≤ X * X := mul_le_mul_of_nonneg_right hX hX_pos.le
          _ = X ^ 2 := by ring
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hX_pos.le] at this
    have hK_le_X : (K_X : ℝ) ≤ X := le_trans hK_le_sqrt hsqrt_le_X
    have hK_pos : (0 : ℝ) < (K_X : ℝ) := by exact_mod_cast hK_ge1
    have hlogK_ge : δ ^ 2 * t ^ 2 ≤ Real.log (K_X : ℝ) := by
      have h1 : Real.log (R / 2) ≤ Real.log (K_X : ℝ) := Real.log_le_log (by linarith) hK_ge_half
      rw [hR_eq, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      linarith
    have hsqK_ge : δ * t ≤ Real.sqrt (Real.log (K_X : ℝ)) := by
      have := Real.sqrt_le_sqrt hlogK_ge
      rwa [show δ ^ 2 * t ^ 2 = (δ * t) ^ 2 by ring,
           Real.sqrt_sq (mul_nonneg hδ_pos.le (by linarith : 0 ≤ t))] at this
    have hXK_ge : Real.sqrt X ≤ X / (K_X : ℝ) := by
      rw [le_div_iff₀ hK_pos]
      have : Real.sqrt X * (K_X : ℝ) ≤ Real.sqrt X * Real.sqrt X :=
        mul_le_mul_of_nonneg_left hK_le_sqrt (Real.sqrt_nonneg X)
      rwa [Real.mul_self_sqrt hX_pos.le] at this
    have hlogXK_ge : t ^ 2 / 2 ≤ Real.log (X / (K_X : ℝ)) := by
      have h1 : Real.log (Real.sqrt X) ≤ Real.log (X / (K_X : ℝ)) :=
        Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hXK_ge
      rw [Real.log_sqrt hX_pos.le] at h1
      linarith [ht_sq]
    have hsqXK_ge : t / Real.sqrt 2 ≤ Real.sqrt (Real.log (X / (K_X : ℝ))) := by
      have := Real.sqrt_le_sqrt hlogXK_ge
      rwa [Real.sqrt_div (by positivity : 0 ≤ t ^ 2), Real.sqrt_sq (by linarith : 0 ≤ t)] at this
    have hexp_le :
        Real.exp (-c₁ * Real.sqrt (Real.log (K_X : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K_X : ℝ)))) ≤
          Real.exp (-a * t) :=
      Real.exp_le_exp.mpr (by
        have h1 : c₁ * (δ * t) ≤ c₁ * Real.sqrt (Real.log (K_X : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqK_ge hc₁0.le
        have h2 : c₂ * (t / Real.sqrt 2) ≤ c₂ * Real.sqrt (Real.log (X / (K_X : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqXK_ge hc₂0.le
        have h3 : a * t ≤ (δ * c₁ + c₂ / Real.sqrt 2) * t :=
          mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ t)
        have h4 : (δ * c₁ + c₂ / Real.sqrt 2) * t = c₁ * (δ * t) + c₂ * (t / Real.sqrt 2) := by ring
        linarith [h1, h2, h3, h4])
    have hbd := hCR X K_X hX hK_ge1 hK_le_X
    rw [hrpow_eq]
    calc |fareyA11Tail_reg K_X X|
        ≤ C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K_X : ℝ)) -
            c₂ * Real.sqrt (Real.log (X / (K_X : ℝ)))) / (K_X : ℝ) := hbd
      _ ≤ C_R * Real.exp (-a * t) / (R / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le hCR_pos.le)
            (by linarith) hK_ge_half
      _ = 2 * C_R * (1 / Real.sqrt X) := by
          dsimp only [R, t]
          have he_ne : Real.exp (-a * t) ≠ 0 := (Real.exp_pos _).ne'
          have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
          field_simp [he_ne, hs_ne]
      _ ≤ C_0 * (1 / Real.sqrt X) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hbig
    have htriv : |fareyA11Tail_reg K_X X| ≤ M_triv := by
      unfold fareyA11Tail_reg
      calc |∑ k ∈ Finset.Ioc K_X ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemQf (X / (k : ℝ))|
          ≤ ∑ k ∈ Finset.Ioc K_X ⌊eC * X⌋₊, |((μ k : ℝ) / (k : ℝ) ^ 2) * elemQf (X / (k : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc K_X ⌊eC * X⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
            exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _))
              (abs_elemQf_le _) (abs_nonneg _) (by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
              exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]))
            intro k hk
            rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        _ = (∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, 1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
            rw [Finset.sum_mul]
        _ ≤ 2 * (1 + Real.log (25 / 16)) :=
            mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two _)
              (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
    rw [hrpow_eq]
    have hsq_le : Real.sqrt X ≤ Real.sqrt X₀ := Real.sqrt_le_sqrt hbig.le
    have hM_le : M_triv ≤ C_0 * (1 / Real.sqrt X) := by
      rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hX_pos)]
      calc M_triv * Real.sqrt X ≤ M_triv * Real.sqrt X₀ :=
            mul_le_mul_of_nonneg_left hsq_le hM_triv_nn
        _ ≤ M_triv * Real.sqrt X₀ + 1 := by linarith
        _ ≤ C_0 := le_max_right _ _
    exact htriv.trans hM_le

end CasuCasu.A11RegularDoubleCancellation
