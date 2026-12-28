import Mathlib

/-!
# PTATG — Unconditional Convergence of the Diagonal Squarefree Sum (`s = 1 + 2ε > 1`)
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Diagonal

/-- Because `μ(n)² ≤ 1`, the diagonal squarefree series `∑_{n ≥ 1} μ(n)² / n^{1+2ε}`
    is unconditionally dominated by the convergent p-series `ζ(1 + 2ε)` for every `ε > 0`. -/
theorem diagonal_squarefree_summable (eps : ℝ) (heps : 0 < eps) :
    Summable (fun n : ℕ => ((ArithmeticFunction.moebius n : ℝ) ^ 2) / ((n : ℝ) ^ (1 + 2 * eps))) := by
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (1 + 2 * eps))) := by
    exact Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp
  have hmu : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
    by_cases h : Squarefree n
    · have : |(ArithmeticFunction.moebius n : ℤ)| = 1 := by
        simp [ArithmeticFunction.moebius_apply_of_squarefree h]
      have hr : (ArithmeticFunction.moebius n : ℝ) ^ 2 = (|(ArithmeticFunction.moebius n : ℝ)|) ^ 2 :=
        (sq_abs _).symm
      rw [hr]
      have : |(ArithmeticFunction.moebius n : ℝ)| = 1 := by exact_mod_cast this
      rw [this]; norm_num
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  exact div_le_div_of_nonneg_right hmu (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Exact diagonal positivity: for `K0 ≥ 0`, `D_N ≥ 0`. -/
theorem diagonal_nonneg (K0 : ℝ) (hK : 0 ≤ K0) (S : Finset ℕ) (eps : ℝ) :
    0 ≤ K0 * ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℝ) ^ 2) / ((n : ℝ) ^ (1 + 2 * eps)) :=
  mul_nonneg hK (Finset.sum_nonneg fun _ _ => by positivity)

end PTATG.Diagonal
