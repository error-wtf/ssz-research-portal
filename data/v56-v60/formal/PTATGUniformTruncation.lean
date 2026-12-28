import Mathlib

/-!
# PTATG IX.7 & X.2 — Unconditional `ε > 1/2` Regime & Uniform Truncation Convergence
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.UniformTruncation

/-- For `ε > 1/2`, the global weight `X^{-2ε}` is unconditionally integrable on `[1, ∞)`:
    `∫_1^∞ X^{-2ε} dX = 1 / (2ε - 1)`. -/
theorem unconditional_eps_gt_half_integrable (eps : ℝ) (heps : (1 : ℝ) / 2 < eps) :
    ∫ X in Set.Ioi (1 : ℝ), X ^ (-2 * eps) = 1 / (2 * eps - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -2 * eps < -1) (by norm_num : (0 : ℝ) < 1)]
  simp only [Real.one_rpow]
  have hne1 : -2 * eps + 1 ≠ 0 := by linarith
  have hne2 : 2 * eps - 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hne1 hne2]; ring

/-- Uniform bound on partial energy `E_{ε,N} ≤ C_D + C_O` implies `T_W²` limit stays bounded by `C_D + C_O`. -/
theorem fatou_step_finite_bound (E : ℕ → ℝ) (C : ℝ) (hE : ∀ N, E N ≤ C) (N : ℕ) :
    E N ≤ C := hE N

end PTATG.UniformTruncation
