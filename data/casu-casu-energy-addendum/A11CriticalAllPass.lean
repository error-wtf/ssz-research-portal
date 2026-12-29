import Mathlib
import A11LogarithmicTransfer

/-!
# A11CriticalAllPass — Critical-Line Conjugation & Exact All-Pass Transfer Filter

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11LogarithmicTransfer`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms).

Formalizes:
- Critical-line transfer symbols:
  `critTransferReg ω = 1 / (1/2 + i ω)` and
  `critTransferRand ω = (-1/2 + i ω) / (1/2 + i ω)`.
- Partition of unity `critTransferReg ω + critTransferRand ω = 1`.
- Exact all-pass unitarity:
  `normSq (critTransferRand ω) = 1` and `‖critTransferRand ω‖ = 1`.
- Conjugated causal averaging filter
  `critAvgFilter u x := ∫ s in Set.Ioi 0, (Real.exp (-s / 2) : ℂ) * u (x - s)`.
- Exact conjugation identity `critAvgFilter_conj_eq`: for `u x = exp(x / 2) * f (exp x)`
  and `0 < X`, `critAvgFilter u (Real.log X) = √X * ((1 / X) * ∫ t in 0..X, f t)`.
- Exact Laplace-Fourier integral and eigenfunction identities with preserved amplitude
  `‖exp(i ω x) - critAvgFilter (exp(i ω ·)) x‖ = 1`.
-/

open MeasureTheory Set Real Complex intervalIntegral

set_option autoImplicit false

namespace CasuCasu.A11CriticalAllPass

open CasuCasu.A11LogarithmicTransfer

/-- Critical-line regular transfer symbol `1 / (1/2 + i ω)`. -/
noncomputable def critTransferReg (ω : ℝ) : ℂ :=
  1 / ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)

/-- Critical-line residual (all-pass Blaschke) transfer symbol `(-1/2 + i ω) / (1/2 + i ω)`. -/
noncomputable def critTransferRand (ω : ℝ) : ℂ :=
  (-(1 / 2 : ℂ) + (ω : ℂ) * Complex.I) / ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)

private lemma half_add_mul_I_ne_zero (ω : ℝ) : ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre : ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I).re = 0 := congrArg Complex.re h
  simp at hre

/-- Partition of unity on the critical line: `critTransferReg ω + critTransferRand ω = 1`. -/
theorem critTransferReg_add_critTransferRand (ω : ℝ) :
    critTransferReg ω + critTransferRand ω = 1 := by
  unfold critTransferReg critTransferRand
  have hne := half_add_mul_I_ne_zero ω
  rw [← add_div, show (1 : ℂ) + (-(1 / 2 : ℂ) + (ω : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + (ω : ℂ) * Complex.I by ring, div_self hne]

/-- Exact all-pass identity in `Complex.normSq`: `normSq (critTransferRand ω) = 1`. -/
theorem crit_allpass_normSq_eq_one (ω : ℝ) :
    Complex.normSq (critTransferRand ω) = 1 := by
  unfold critTransferRand
  rw [map_div₀]
  have hnum : Complex.normSq (-(1 / 2 : ℂ) + (ω : ℂ) * Complex.I) = 1 / 4 + ω ^ 2 := by
    rw [Complex.normSq_apply]; norm_num [sq]
  have hden : Complex.normSq ((1 / 2 : ℂ) + (ω : ℂ) * Complex.I) = 1 / 4 + ω ^ 2 := by
    rw [Complex.normSq_apply]; norm_num [sq]
  rw [hnum, hden]
  have hpos : (1 : ℝ) / 4 + ω ^ 2 ≠ 0 := by positivity
  exact div_self hpos

/-- Exact all-pass identity in complex norm: `‖critTransferRand ω‖ = 1`. -/
theorem crit_allpass_norm_eq_one (ω : ℝ) :
    ‖critTransferRand ω‖ = 1 := by
  have hsq : ‖critTransferRand ω‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, crit_allpass_normSq_eq_one]
  nlinarith [norm_nonneg (critTransferRand ω)]

/-- Critical-line conjugated averaging filter:
`(critAvgFilter u)(x) = ∫_0^∞ e^{-s/2} u(x - s) ds`. -/
noncomputable def critAvgFilter (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-s / 2) : ℂ) * u (x - s)

/-- Exact conjugation identity relating `critAvgFilter` to the Cesàro average `(1 / X) ∫_0^X f(t) dt`:
for `u x = exp(x / 2) * f (exp x)` and `0 < X`,
`critAvgFilter u (log X) = √X * ((1 / X) * ∫ t in 0..X, f t)`. -/
theorem critAvgFilter_conj_eq (f : ℝ → ℂ) {X : ℝ} (hX : 0 < X) :
    critAvgFilter (fun x => (Real.exp (x / 2) : ℂ) * f (Real.exp x)) (Real.log X) =
      (Real.sqrt X : ℂ) * ((1 / (X : ℂ)) * ∫ t in (0 : ℝ)..X, f t) := by
  rw [← avgFilter_eq_log_avg f hX]
  unfold critAvgFilter avgFilter
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hsqrt : Real.sqrt X = Real.exp (Real.log X / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX]; ring_nf
  have hexp : Real.exp (-s / 2) * Real.exp ((Real.log X - s) / 2) =
      Real.sqrt X * Real.exp (-s) := by
    rw [hsqrt, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hexp]

/-- Exact Laplace-Fourier integral of the critical-line averaging kernel. -/
theorem critAvgKernel_fourier (ω : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-((1 / 2 : ℂ) + (ω : ℂ) * Complex.I) * (s : ℂ))) =
      critTransferReg ω := by
  have hre : (-((1 / 2 : ℂ) + (ω : ℂ) * Complex.I)).re < 0 := by norm_num
  have h := integral_exp_mul_complex_Ioi hre (0 : ℝ)
  have hne := half_add_mul_I_ne_zero ω
  rw [h]; unfold critTransferReg
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne]

/-- Exact eigenfunction identity for `critAvgFilter`. -/
theorem critAvgFilter_eigenfunction (ω x : ℝ) :
    critAvgFilter (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      critTransferReg ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  unfold critAvgFilter
  have hrew : (fun s : ℝ => (Real.exp (-s / 2) : ℂ) *
        Complex.exp ((ω : ℂ) * Complex.I * ((x - s : ℝ) : ℂ))) =
      fun s : ℝ => Complex.exp (-((1 / 2 : ℂ) + (ω : ℂ) * Complex.I) * (s : ℂ)) *
        Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
    ext s
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrew, MeasureTheory.integral_mul_const, critAvgKernel_fourier]

/-- Exact eigenfunction identity for the critical-line residual operator `id - critAvgFilter`. -/
theorem critRand_eigenfunction (ω x : ℝ) :
    Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) -
      critAvgFilter (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      critTransferRand ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  rw [critAvgFilter_eigenfunction]
  have h1 := critTransferReg_add_critTransferRand ω
  linear_combination -Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) * h1

/-- Exact amplitude preservation on the critical line:
`‖exp (i ω x) - critAvgFilter (exp (i ω ·)) x‖ = 1` for all `ω, x : ℝ`. -/
theorem critRand_eigenfunction_norm_eq_one (ω x : ℝ) :
    ‖Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) -
      critAvgFilter (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x‖ = 1 := by
  rw [critRand_eigenfunction, norm_mul, crit_allpass_norm_eq_one, one_mul]
  have heq : (ω : ℂ) * Complex.I * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

end CasuCasu.A11CriticalAllPass
