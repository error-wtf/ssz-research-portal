import Mathlib

/-!
# PTATGSourceNonvanishing — Exact Nonvanishing of `b̂_σ(ρ - σ)` in the Critical Strip
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves unconditionally over `ℂ`:
1. `one_sub_two_cpow_ne_zero`: for any `ρ : ℂ` with `ρ.re < 1`, `1 - (2 : ℂ) ^ (1 - ρ) ≠ 0`
   (because `‖(2 : ℂ) ^ (1 - ρ)‖ = 2 ^ (1 - ρ.re) > 1 = ‖(1 : ℂ)‖`).
2. `source_bhat_ne_zero`: for any `ρ : ℂ` with `ρ.re < 1`, any `L : ℝ`, and `L_W_val ≠ 0`,
   `(1 - (2 : ℂ) ^ (1 - ρ)) * Complex.exp (-(ρ - 1) * (L : ℂ)) * L_W_val ≠ 0`.
-/

namespace PTATG.SourceNonvanishing

/-- Genuine complex proof that `1 - 2^{1 - ρ} ≠ 0` for every `ρ : ℂ` with `Re ρ < 1`. -/
theorem one_sub_two_cpow_ne_zero {ρ : ℂ} (hre : ρ.re < 1) :
    (1 : ℂ) - (2 : ℂ) ^ (1 - ρ) ≠ 0 := by
  intro heq
  have h1 : (2 : ℂ) ^ (1 - ρ) = 1 := (sub_eq_zero.mp heq).symm
  have hnorm_eq : ‖(2 : ℂ) ^ (1 - ρ)‖ = 1 := by rw [h1, norm_one]
  have hnorm_cpow : ‖((2 : ℝ) : ℂ) ^ (1 - ρ)‖ = (2 : ℝ) ^ ((1 - ρ).re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - ρ)
  have hre_pos : 0 < (1 - ρ).re := by simp; linarith
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 - ρ).re) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hre_pos
  have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [hcast] at hnorm_cpow
  linarith

/-- Full nonvanishing of the source transform `b̂_σ(ρ - σ) = (1 - 2^{1-ρ}) e^{-(ρ-1)L} L_W(ρ)`. -/
theorem source_bhat_ne_zero {ρ L_W_val : ℂ} (hre : ρ.re < 1) (L : ℝ) (hLW : L_W_val ≠ 0) :
    ((1 : ℂ) - (2 : ℂ) ^ (1 - ρ)) * Complex.exp (-(ρ - 1) * (L : ℂ)) * L_W_val ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (one_sub_two_cpow_ne_zero hre) (Complex.exp_ne_zero _)) hLW

end PTATG.SourceNonvanishing
