import Mathlib

/-!
# PTATG XXXVI — Continuous Even Kernel, Exact FTC Pair Identity & Low-Band Contraction
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

open MeasureTheory intervalIntegral

namespace PTATG.ContinuousPairAndBand

/-- Continuous even-parity kernel `K_σ^{even}(u) = e^{-σu} * 1_{⌊e^u⌋ even} * 1_{u ≥ 0}`. -/
noncomputable def evenKernel (σ u : ℝ) : ℝ :=
  if 0 ≤ u then if Even (Nat.floor (Real.exp u)) then Real.exp (-σ * u) else 0 else 0

/-- Unconditional pointwise kernel bound `0 ≤ K_σ^{even}(u) ≤ e^{-σu}` (PTATG XXXVI.4). -/
theorem evenKernel_bounds (σ u : ℝ) :
    0 ≤ evenKernel σ u ∧ evenKernel σ u ≤ Real.exp (-σ * u) := by
  unfold evenKernel
  split_ifs
  · exact ⟨le_of_lt (Real.exp_pos _), le_refl _⟩
  · exact ⟨le_refl 0, le_of_lt (Real.exp_pos _)⟩
  · exact ⟨le_refl 0, le_of_lt (Real.exp_pos _)⟩

/-- Genuine `intervalIntegral` FTC pair identity (PTATG XXXVI.3):
    for ANY `C¹` function `f` with derivative `f'`, ALL `t, σ : ℝ`, and ALL `m ≥ 1`:
    `∫_{ln(2m)}^{ln(2m+1)} e^{-σu} (σ f(t-u) + f'(t-u)) du = (2m)^{-σ} f(t-ln(2m)) - (2m+1)^{-σ} f(t-ln(2m+1))`. -/
theorem continuous_pair_ftc_exact {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f')
    (t σ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Real.log ((2 * m : ℕ) : ℝ)..Real.log ((2 * m + 1 : ℕ) : ℝ),
      Real.exp (-σ * u) * (σ * f (t - u) + f' (t - u)) =
    ((2 * m : ℕ) : ℝ) ^ (-σ) * f (t - Real.log ((2 * m : ℕ) : ℝ)) -
      ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) * f (t - Real.log ((2 * m + 1 : ℕ) : ℝ)) := by
  set a := Real.log ((2 * m : ℕ) : ℝ)
  set b := Real.log ((2 * m + 1 : ℕ) : ℝ)
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.exp (-σ * x) * f (t - x)))
        (Real.exp (-σ * u) * (σ * f (t - u) + f' (t - u))) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -σ * x) (-σ) u := by
      simpa using (hasDerivAt_id u).const_mul (-σ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-σ * x)) (Real.exp (-σ * u) * (-σ)) u :=
      hlin.exp
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) u := by
      have h := (hasDerivAt_id u).neg.const_add t
      simpa [sub_eq_add_neg] using h
    have hfcomp : HasDerivAt (fun x : ℝ => f (t - x)) (f' (t - u) * (-1)) u :=
      (hf (t - u)).comp u hsub
    have hmul := (hexp.mul hfcomp).neg
    convert hmul using 1
    ring
  have hf_cont : Continuous f := Differentiable.continuous (fun x => (hf x).differentiableAt)
  have hint : IntervalIntegrable
      (fun u : ℝ => Real.exp (-σ * u) * (σ * f (t - u) + f' (t - u))) volume a b := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (hf_cont.comp (continuous_const.sub continuous_id))).add
        (hf'_cont.comp (continuous_const.sub continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  have he_a : Real.exp (-σ * a) = ((2 * m : ℕ) : ℝ) ^ (-σ) := by
    rw [Real.rpow_def_of_pos h2m_pos]; congr 1; ring
  have he_b : Real.exp (-σ * b) = ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [Real.rpow_def_of_pos h2m1_pos]; congr 1; ring
  rw [he_a, he_b]
  ring

/-- Genuine `intervalIntegral` evaluation of each even-interval block of `‖K_σ^{even}‖₁`
    (PTATG XXXVI.4): `∫_{ln(2m)}^{ln(2m+1)} e^{-σu} du = ((2m)^{-σ} - (2m+1)^{-σ}) / σ`. -/
theorem even_kernel_interval_integral_exact {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Real.log ((2 * m : ℕ) : ℝ)..Real.log ((2 * m + 1 : ℕ) : ℝ),
      Real.exp (-σ * u) =
    (((2 * m : ℕ) : ℝ) ^ (-σ) - ((2 * m + 1 : ℕ) : ℝ) ^ (-σ)) / σ := by
  set a := Real.log ((2 * m : ℕ) : ℝ)
  set b := Real.log ((2 * m + 1 : ℕ) : ℝ)
  have hne : σ ≠ 0 := ne_of_gt hσ
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.exp (-σ * x) / σ)) (Real.exp (-σ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -σ * x) (-σ) u := by
      simpa using (hasDerivAt_id u).const_mul (-σ)
    have h := (hlin.exp.div_const σ).neg
    convert h using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-σ * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  have he_a : Real.exp (-σ * a) = ((2 * m : ℕ) : ℝ) ^ (-σ) := by
    rw [Real.rpow_def_of_pos h2m_pos]; congr 1; ring
  have he_b : Real.exp (-σ * b) = ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [Real.rpow_def_of_pos h2m1_pos]; congr 1; ring
  rw [he_a, he_b]
  ring

/-- Exact unconditional low-band contraction threshold `T_crit(σ)` (PTATG XXXVI.5):
    for any `σ > 0` and `0 < η < 1`, every `0 ≤ T < T_crit(σ)` satisfies
    `q_σ(T) = (1 - η) * √(1 + T²/σ²) < 1`. -/
theorem low_band_contraction_threshold {σ η T : ℝ}
    (hσ : 0 < σ) (hη0 : 0 < η) (hη1 : η < 1) (hT0 : 0 ≤ T)
    (hTlt : T < σ * Real.sqrt (1 / (1 - η) ^ 2 - 1)) :
    0 < σ * Real.sqrt (1 / (1 - η) ^ 2 - 1) ∧
      (1 - η) * Real.sqrt (1 + T ^ 2 / σ ^ 2) < 1 := by
  have h1m : 0 < 1 - η := by linarith
  have h1m_lt1 : 1 - η < 1 := by linarith
  have hsq_lt : (1 - η) ^ 2 < 1 := by nlinarith
  have hinv_gt : 1 < 1 / (1 - η) ^ 2 := by
    rw [one_lt_div (pow_pos h1m 2)]; exact hsq_lt
  have hrad_pos : 0 < 1 / (1 - η) ^ 2 - 1 := by linarith
  have hTcrit_pos : 0 < σ * Real.sqrt (1 / (1 - η) ^ 2 - 1) :=
    mul_pos hσ (Real.sqrt_pos.mpr hrad_pos)
  refine ⟨hTcrit_pos, ?_⟩
  have hTsq : T ^ 2 < σ ^ 2 * (1 / (1 - η) ^ 2 - 1) := by
    have hs := pow_lt_pow_left₀ hTlt hT0 (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)] at hs
    exact hs
  have hdiv_lt : 1 + T ^ 2 / σ ^ 2 < 1 / (1 - η) ^ 2 := by
    have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
    have : T ^ 2 / σ ^ 2 < 1 / (1 - η) ^ 2 - 1 := by
      rw [div_lt_iff₀ hσ2]; linarith
    linarith
  have hsqrt_lt : Real.sqrt (1 + T ^ 2 / σ ^ 2) < 1 / (1 - η) := by
    have h1 : Real.sqrt (1 + T ^ 2 / σ ^ 2) < Real.sqrt (1 / (1 - η) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    have h2 : Real.sqrt (1 / (1 - η) ^ 2) = 1 / (1 - η) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
          Real.sqrt_sq (le_of_lt h1m)]
    rw [h2] at h1
    exact h1
  calc (1 - η) * Real.sqrt (1 + T ^ 2 / σ ^ 2)
      < (1 - η) * (1 / (1 - η)) := mul_lt_mul_of_pos_left hsqrt_lt h1m
    _ = 1 := mul_one_div_cancel (ne_of_gt h1m)

end PTATG.ContinuousPairAndBand
