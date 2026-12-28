import Mathlib

/-!
# PTATG IX.3 — Coprime Euler Factor `G_σ(L; q)` Uniform Bounds & Tail Estimate
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.CoprimeEuler

/-- Uniform summability of `G_σ(∞; q) = ∑_{(d,q)=1} μ(d)² / d^{2σ}` for every `σ > 1/2`. -/
theorem G_sigma_summable (sigma : ℝ) (hs : (1 : ℝ) / 2 < sigma) (q : ℕ) :
    Summable (fun d : ℕ =>
      if Nat.Coprime d q then (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) ^ (2 * sigma) else 0) := by
  have hp : Summable (fun d : ℕ => 1 / (d : ℝ) ^ (2 * sigma)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity) (fun d => ?_) hp
  split_ifs
  · have hmu : (ArithmeticFunction.moebius d : ℝ) ^ 2 ≤ 1 := by
      by_cases h : Squarefree d
      · have h1 : |(ArithmeticFunction.moebius d : ℤ)| = 1 := by
          simp [ArithmeticFunction.moebius_apply_of_squarefree h]
        have h2 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by exact_mod_cast h1
        rw [← sq_abs, h2]; norm_num
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    exact div_le_div_of_nonneg_right hmu (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · positivity

/-- Elementary tail integral upper bound: `∫_L^∞ x^{-2σ} dx = L^{1-2σ} / (2σ - 1)` for `σ > 1/2, L > 0`. -/
theorem G_sigma_tail_integral_formula (L sigma : ℝ) (hL : 0 < L) (hs : (1 : ℝ) / 2 < sigma) :
    ∫ x in Set.Ioi L, x ^ (-2 * sigma) = L ^ (1 - 2 * sigma) / (2 * sigma - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -2 * sigma < -1) hL]
  rw [show -2 * sigma + 1 = 1 - 2 * sigma by ring]
  have hne1 : 1 - 2 * sigma ≠ 0 := by linarith
  have hne2 : 2 * sigma - 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hne1 hne2]; ring

end PTATG.CoprimeEuler
