import Mathlib

/-!
# A11LogarithmicTransfer — Logarithmic Averaging Filter & Exact Fourier Transfer Conservation

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms).

Formalizes:
- Logarithmic averaging filter
  `avgFilter g x := ∫ s in Set.Ioi 0, (Real.exp (-s) : ℂ) * g (x - s)`.
- Exact change-of-variables identity `avgFilter_eq_log_avg`:
  `avgFilter (fun x => f (Real.exp x)) (Real.log X) = (1 / X : ℂ) * ∫ t in 0..X, f t`
  for all `f : ℝ → ℂ` and `0 < X`.
- Regular and residual Fourier transfer symbols:
  `transferReg ω = 1 / (1 + i ω)`, `transferRand ω = (i ω) / (1 + i ω)`.
- Exact Laplace-Fourier integral `avgKernel_fourier`.
- Partition of unity `transferReg ω + transferRand ω = 1`.
- Exact Pythagorean / energy conservation:
  `normSq (transferReg ω) + normSq (transferRand ω) = 1` and
  `‖transferReg ω‖ ^ 2 + ‖transferRand ω‖ ^ 2 = 1`.
- Exact eigenfunction identities for `u ↦ exp (i ω u)` under both `avgFilter` and `id - avgFilter`.
-/

open MeasureTheory Set Real Complex intervalIntegral

set_option autoImplicit false

namespace CasuCasu.A11LogarithmicTransfer

/-- Logarithmic causal exponential averaging filter:
`(avgFilter g)(x) = ∫_0^∞ e^{-s} g(x - s) ds`. -/
noncomputable def avgFilter (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-s) : ℂ) * g (x - s)

/-- Exact change of variables `t = X e^{-s}` identifying `avgFilter` in log coordinates
with the Cesàro average `(1 / X) ∫_0^X f(t) dt` for every `f : ℝ → ℂ` and `0 < X`. -/
theorem avgFilter_eq_log_avg (f : ℝ → ℂ) {X : ℝ} (hX : 0 < X) :
    avgFilter (fun x => f (Real.exp x)) (Real.log X) =
      (1 / (X : ℂ)) * ∫ t in (0 : ℝ)..X, f t := by
  let φ : ℝ → ℝ := fun s => X * Real.exp (-s)
  let φ' : ℝ → ℝ := fun s => -(X * Real.exp (-s))
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) X := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨mul_pos hX (Real.exp_pos _), ?_⟩
      have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith
    · rintro ⟨ht0, htX⟩
      refine ⟨-Real.log (t / X), ?_, ?_⟩
      · have hlt1 : t / X < 1 := (div_lt_one hX).mpr htX
        have := Real.log_neg (div_pos ht0 hX) hlt1
        linarith
      · rw [neg_neg, Real.exp_log (div_pos ht0 hX), mul_div_cancel₀ _ hX.ne']
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Set.Ioi 0) s := fun s _ => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
      have h := (hasDerivAt_id s).neg.exp
      simpa using h
    have h2 : HasDerivAt φ (X * (-Real.exp (-s))) s := h1.const_mul X
    exact (h2.congr_deriv (by dsimp only [φ']; ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro s₁ _ s₂ _ heq
    dsimp only [φ] at heq
    have h1 : Real.exp (-s₁) = Real.exp (-s₂) := mul_left_cancel₀ hX.ne' heq
    linarith [Real.exp_injective h1]
  have hcov : (∫ t in Set.Ioo (0 : ℝ) X, f t) =
      ∫ s in Set.Ioi (0 : ℝ), |φ' s| • f (φ s) := by
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f
  have hIoo : (∫ t in (0 : ℝ)..X, f t) = ∫ t in Set.Ioo (0 : ℝ) X, f t := by
    rw [intervalIntegral.integral_of_le hX.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo, hcov]
  have hsimp : (∫ s in Set.Ioi (0 : ℝ), |φ' s| • f (φ s)) =
      (X : ℂ) * avgFilter (fun x => f (Real.exp x)) (Real.log X) := by
    unfold avgFilter
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have habs : |φ' s| = X * Real.exp (-s) := by
      dsimp only [φ']
      rw [abs_neg, abs_of_pos (mul_pos hX (Real.exp_pos _))]
    have hexp_eq : Real.exp (Real.log X - s) = φ s := by
      dsimp only [φ]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hX]
    dsimp only
    rw [habs, hexp_eq, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [hsimp]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp [hXc]

/-- Regular (low-pass) Fourier transfer symbol `1 / (1 + i ω)`. -/
noncomputable def transferReg (ω : ℝ) : ℂ :=
  1 / (1 + (ω : ℂ) * Complex.I)

/-- Residual (high-pass) Fourier transfer symbol `(i ω) / (1 + i ω)`. -/
noncomputable def transferRand (ω : ℝ) : ℂ :=
  ((ω : ℂ) * Complex.I) / (1 + (ω : ℂ) * Complex.I)

private lemma one_add_mul_I_ne_zero (ω : ℝ) : (1 + (ω : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre : (1 + (ω : ℂ) * Complex.I).re = 0 := congrArg Complex.re h
  simp at hre

/-- Exact Laplace-Fourier integral of the causal averaging kernel:
`∫_0^∞ exp(-(1 + i ω) s) ds = 1 / (1 + i ω)`. -/
theorem avgKernel_fourier (ω : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(1 + (ω : ℂ) * Complex.I) * (s : ℂ))) =
      transferReg ω := by
  have hre : (-(1 + (ω : ℂ) * Complex.I)).re < 0 := by simp
  have h := integral_exp_mul_complex_Ioi hre (0 : ℝ)
  have hne := one_add_mul_I_ne_zero ω
  rw [h]; unfold transferReg
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne]

/-- Partition of unity: `transferReg ω + transferRand ω = 1`. -/
theorem transferReg_add_transferRand (ω : ℝ) :
    transferReg ω + transferRand ω = 1 := by
  unfold transferReg transferRand
  have hne := one_add_mul_I_ne_zero ω
  rw [← add_div, div_self hne]

/-- Exact energy conservation in `Complex.normSq`:
`normSq (transferReg ω) + normSq (transferRand ω) = 1`. -/
theorem transfer_energy_conservation (ω : ℝ) :
    Complex.normSq (transferReg ω) + Complex.normSq (transferRand ω) = 1 := by
  unfold transferReg transferRand
  rw [map_div₀, map_div₀, ← add_div]
  have h1 : Complex.normSq (1 : ℂ) = 1 := map_one _
  have h2 : Complex.normSq ((ω : ℂ) * Complex.I) = ω ^ 2 := by
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, sq]
  have h3 : Complex.normSq (1 + (ω : ℂ) * Complex.I) = 1 + ω ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [h1, h2, h3]
  have hpos : (1 : ℝ) + ω ^ 2 ≠ 0 := by positivity
  exact div_self hpos

/-- Exact energy conservation in squared operator norm:
`‖transferReg ω‖ ^ 2 + ‖transferRand ω‖ ^ 2 = 1`. -/
theorem transfer_norm_sq_conservation (ω : ℝ) :
    ‖transferReg ω‖ ^ 2 + ‖transferRand ω‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact transfer_energy_conservation ω

/-- Exact eigenfunction identity for `avgFilter`:
`avgFilter (fun u => exp (i ω u)) x = transferReg ω * exp (i ω x)`. -/
theorem avgFilter_eigenfunction (ω x : ℝ) :
    avgFilter (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      transferReg ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  unfold avgFilter
  have hrew : (fun s : ℝ => (Real.exp (-s) : ℂ) *
        Complex.exp ((ω : ℂ) * Complex.I * ((x - s : ℝ) : ℂ))) =
      fun s : ℝ => Complex.exp (-(1 + (ω : ℂ) * Complex.I) * (s : ℂ)) *
        Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
    ext s
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrew, MeasureTheory.integral_mul_const, avgKernel_fourier]

/-- Exact eigenfunction identity for the residual operator `id - avgFilter`:
`exp (i ω x) - avgFilter (fun u => exp (i ω u)) x = transferRand ω * exp (i ω x)`. -/
theorem sub_avgFilter_eigenfunction (ω x : ℝ) :
    Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) -
      avgFilter (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      transferRand ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  rw [avgFilter_eigenfunction]
  have h1 := transferReg_add_transferRand ω
  linear_combination -Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) * h1

end CasuCasu.A11LogarithmicTransfer
