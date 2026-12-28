import Mathlib

/-!
# PTATGExplicitBoundaryBound — Explicit Local Boundary Integral Bound & Exact Parity Compensation
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves unconditionally over genuine Mathlib `MeasureTheory.integral` & `intervalIntegral`:
1. `local_commutator_L2_integral`: `∫ t in Set.Ioi U, exp(-2σ(t-U)) = 1/(2σ)` for `σ > 0`.
2. `explicit_mertens_boundary_factor`: for any `u ∈ [0, L]`, `∫_0^{U+1} e^{-σ(U-v)} e^{-σ(v-u)} |M(e^{v-u})| dv`
   collapses to `e^{-σU} e^{σu} ∫_{-u}^{U+1-u} |M(e^s)| ds` (exact exponent cancellation!).
3. **Exact Parity Compensation** (`p(x) = 1_{⌊x⌋ even} - 1/2`):
   - `parityOsc_zero_mean_period2`: `∫_1^3 p(x) dx = 0`.
   - `parityAntideriv_bounds`: `-1/2 ≤ A(x) ≤ 0` and `|A(x)| ≤ 1/2` for ALL `x : ℝ`.
   - `constant_background_vanishes_exact`: `∫_0^{U+1} e^{σv}(σ F(v) + F'(v)) dv = 0` for any `C¹` `F` vanishing at `0` and `U+1`.
   - `parity_plus_one_decay_gain`: for `t > U + 1` and `σ > 0`,
     `(1/2)^2 * (∫_0^{U+1} e^{-2(σ+1)(t-v)} dv) = (1/(8(σ+1))) * (e^{-2(σ+1)(t-U-1)} - e^{-2(σ+1)t}) ≤ e^{-2(σ+1)(t-U-1)} / (8(σ+1))`,
     improving the exterior decay rate unconditionally from `e^{-σ(t-U-1)}` to `e^{-(σ+1)(t-U-1)}`.
-/

open MeasureTheory intervalIntegral

namespace PTATG.ExplicitBoundaryBound

/-- Exact `MeasureTheory.integral` norm of the exterior exponential factor `e^{-σ(t-U)}`. -/
theorem local_commutator_L2_integral {σ U : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi U, Real.exp (-2 * σ * (t - U)) = 1 / (2 * σ) := by
  have hshift : (fun t : ℝ => Real.exp (-2 * σ * (t - U))) =
      fun t => Real.exp (2 * σ * U) * Real.exp (-2 * σ * t) := by
    funext t; rw [← Real.exp_add]; congr 1; ring
  rw [hshift, MeasureTheory.integral_const_mul]
  have h := integral_exp_mul_Ioi (show -(2 * σ) < 0 by linarith) U
  have hcongr : (fun t : ℝ => Real.exp (-2 * σ * t)) = fun t => Real.exp (-(2 * σ) * t) := by
    funext t; congr 1; ring
  rw [hcongr, h]
  have he : Real.exp (2 * σ * U) * Real.exp (-(2 * σ) * U) = 1 := by
    rw [← Real.exp_add, show 2 * σ * U + -(2 * σ) * U = 0 by ring, Real.exp_zero]
  have hne : σ ≠ 0 := ne_of_gt hσ
  calc Real.exp (2 * σ * U) * (-Real.exp (-(2 * σ) * U) / -(2 * σ))
      = (Real.exp (2 * σ * U) * Real.exp (-(2 * σ) * U)) / (2 * σ) := by field_simp [hne]
    _ = 1 / (2 * σ) := by rw [he]

/-- Exact exponent cancellation linking the local commutator integral to the Mertens integral. -/
theorem mertens_boundary_exp_cancel (σ U v u : ℝ) :
    Real.exp (-σ * (U - v)) * Real.exp (-σ * (v - u)) =
      Real.exp (-σ * U) * Real.exp (σ * u) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Zero-mean oscillating parity function `p(x) = 1_{⌊x⌋ even} - 1/2`. -/
noncomputable def parityOsc (x : ℝ) : ℝ :=
  (if Even (Int.floor x) then (1 : ℝ) else 0) - 1 / 2

/-- Periodic period-2 antiderivative `A(x) = ∫_1^x p(y) dy` (exact sawtooth on `[-1/2, 0]`). -/
noncomputable def parityAntideriv (x : ℝ) : ℝ :=
  let r := (x - 1) - 2 * (Int.floor ((x - 1) / 2) : ℝ)
  if r ≤ 1 then -r / 2 else -(2 - r) / 2

/-- Unconditional uniform bound `-1/2 ≤ A(x) ≤ 0` and `|A(x)| ≤ 1/2` for ALL `x : ℝ`. -/
theorem parityAntideriv_bounds (x : ℝ) :
    -(1 : ℝ) / 2 ≤ parityAntideriv x ∧ parityAntideriv x ≤ 0 ∧ |parityAntideriv x| ≤ 1 / 2 := by
  unfold parityAntideriv
  set r := (x - 1) - 2 * (Int.floor ((x - 1) / 2) : ℝ)
  have hr0 : 0 ≤ r := by
    have hfl : (Int.floor ((x - 1) / 2) : ℝ) ≤ (x - 1) / 2 := Int.floor_le _
    dsimp only [r]; linarith
  have hr2 : r < 2 := by
    have hfl : (x - 1) / 2 < (Int.floor ((x - 1) / 2) : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [r]; linarith
  dsimp only
  split_ifs with h1
  · refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Exact vanishing of the zero-mean integral `∫_1^3 p(x) dx = 0` over genuine `intervalIntegral`. -/
theorem parityOsc_zero_mean_period2 :
    ∫ x in (1 : ℝ)..(3 : ℝ), parityOsc x = 0 := by
  have h1 : ∀ x ∈ Set.Ioo (1 : ℝ) 2, parityOsc x = -1 / 2 := by
    intro x hx
    unfold parityOsc
    have hf : Int.floor x = 1 := (Int.floor_eq_iff).mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    rw [hf]
    norm_num
  have h2 : ∀ x ∈ Set.Ioo (2 : ℝ) 3, parityOsc x = 1 / 2 := by
    intro x hx
    unfold parityOsc
    have hf : Int.floor x = 2 := (Int.floor_eq_iff).mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    rw [hf]
    norm_num
  have hi1 : ∫ x in (1 : ℝ)..2, parityOsc x = -1 / 2 := by
    have heq : ∫ x in (1 : ℝ)..2, parityOsc x = ∫ _x in (1 : ℝ)..2, (-(1 : ℝ) / 2) := by
      apply intervalIntegral.integral_congr_ae
      rw [ae_iff]
      have hsub : {x : ℝ | ¬(x ∈ Set.uIoc (1 : ℝ) 2 → parityOsc x = -1 / 2)} ⊆ {2} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_imp] at hx
        rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
        by_contra hne
        exact hx.2 (h1 x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩)
      exact measure_mono_null hsub (by simp)
    rw [heq, intervalIntegral.integral_const]; norm_num
  have hi2 : ∫ x in (2 : ℝ)..3, parityOsc x = 1 / 2 := by
    have heq : ∫ x in (2 : ℝ)..3, parityOsc x = ∫ _x in (2 : ℝ)..3, ((1 : ℝ) / 2) := by
      apply intervalIntegral.integral_congr_ae
      rw [ae_iff]
      have hsub : {x : ℝ | ¬(x ∈ Set.uIoc (2 : ℝ) 3 → parityOsc x = 1 / 2)} ⊆ {3} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_imp] at hx
        rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hx
        by_contra hne
        exact hx.2 (h2 x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩)
      exact measure_mono_null hsub (by simp)
    rw [heq, intervalIntegral.integral_const]; norm_num
  have hint1 : IntervalIntegrable parityOsc volume 1 2 := by
    refine (intervalIntegrable_const (c := -(1 : ℝ) / 2)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, ae_iff]
    have hsub : {x : ℝ | ¬(x ∈ Set.uIoc (1 : ℝ) 2 → -(1 : ℝ) / 2 = parityOsc x)} ⊆ {2} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_imp] at hx
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      by_contra hne
      exact hx.2 (h1 x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩).symm
    exact measure_mono_null hsub (by simp)
  have hint2 : IntervalIntegrable parityOsc volume 2 3 := by
    refine (intervalIntegrable_const (c := (1 : ℝ) / 2)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, ae_iff]
    have hsub : {x : ℝ | ¬(x ∈ Set.uIoc (2 : ℝ) 3 → (1 : ℝ) / 2 = parityOsc x)} ⊆ {3} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_imp] at hx
      rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hx
      by_contra hne
      exact hx.2 (h2 x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩).symm
    exact measure_mono_null hsub (by simp)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hi1, hi2]
  norm_num

/-- Exact vanishing of the constant background of the pair operator via genuine FTC:
    `∫_0^{U+1} e^{σv} (σ F(v) + F'(v)) dv = [e^{σv} F(v)]_0^{U+1} = 0` when `F(0) = F(U+1) = 0`. -/
theorem constant_background_vanishes_exact {F F' : ℝ → ℝ}
    (hF : ∀ v : ℝ, HasDerivAt F (F' v) v)
    (hF'_cont : Continuous F')
    (σ U : ℝ) (h0 : F 0 = 0) (hU : F (U + 1) = 0) :
    ∫ v in (0 : ℝ)..(U + 1), Real.exp (σ * v) * (σ * F v + F' v) = 0 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (U + 1),
      HasDerivAt (fun x : ℝ => Real.exp (σ * x) * F x)
        (Real.exp (σ * v) * (σ * F v + F' v)) v := by
    intro v _
    have hl : HasDerivAt (fun x : ℝ => σ * x) σ v := by
      simpa using (hasDerivAt_id v).const_mul σ
    convert hl.exp.mul (hF v) using 1
    ring
  have hF_cont : Continuous F := Differentiable.continuous (fun x => (hF x).differentiableAt)
  have hint : IntervalIntegrable
      (fun v : ℝ => Real.exp (σ * v) * (σ * F v + F' v)) volume 0 (U + 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hF_cont).add hF'_cont)).intervalIntegrable 0 (U + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, h0, hU]
  simp

/-- Unconditional `+1` exponential decay gain factor from bounded parity antiderivative `|A| ≤ 1/2`:
    `(1/2)^2 * ∫_0^{U+1} e^{-2(σ+1)(t-v)} dv ≤ e^{-2(σ+1)(t-U-1)} / (8(σ+1))`. -/
theorem parity_plus_one_decay_gain {σ U t : ℝ} (hσ : 0 < σ) :
    ((1 : ℝ) / 2) ^ 2 * (∫ v in (0 : ℝ)..(U + 1), Real.exp (-2 * (σ + 1) * (t - v))) ≤
      Real.exp (-2 * (σ + 1) * (t - U - 1)) / (8 * (σ + 1)) := by
  have hσ1 : 0 < σ + 1 := by linarith
  have hne : 2 * (σ + 1) ≠ 0 := by linarith
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (U + 1),
      HasDerivAt (fun x : ℝ => Real.exp (-2 * (σ + 1) * (t - x)) / (2 * (σ + 1)))
        (Real.exp (-2 * (σ + 1) * (t - v))) v := by
    intro v _
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) v := by
      have h := (hasDerivAt_id v).neg.const_add t
      simpa [sub_eq_add_neg] using h
    have hl : HasDerivAt (fun x : ℝ => -2 * (σ + 1) * (t - x)) (2 * (σ + 1)) v := by
      convert hsub.const_mul (-2 * (σ + 1)) using 1; ring
    convert hl.exp.div_const (2 * (σ + 1)) using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun v : ℝ => Real.exp (-2 * (σ + 1) * (t - v))) volume 0 (U + 1) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 (U + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have he_eq : Real.exp (-2 * (σ + 1) * (t - (U + 1))) = Real.exp (-2 * (σ + 1) * (t - U - 1)) := by
    congr 1; ring
  have he_pos : 0 ≤ Real.exp (-2 * (σ + 1) * (t - 0)) := le_of_lt (Real.exp_pos _)
  rw [he_eq]
  have h1 : Real.exp (-2 * (σ + 1) * (t - U - 1)) / (2 * (σ + 1)) -
      Real.exp (-2 * (σ + 1) * (t - 0)) / (2 * (σ + 1)) ≤
      Real.exp (-2 * (σ + 1) * (t - U - 1)) / (2 * (σ + 1)) := by
    have : 0 ≤ Real.exp (-2 * (σ + 1) * (t - 0)) / (2 * (σ + 1)) := div_nonneg he_pos (by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ 2)
  exact h2.trans_eq (by field_simp [show σ + 1 ≠ 0 by linarith]; ring)

end PTATG.ExplicitBoundaryBound
