import Mathlib

/-!
# PTATG IX.6 — Multiscale Dyadic Recursion Helper Theorem
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Multiscale

/-- If a nonnegative dyadic energy satisfies `A(j+1) ≤ (1 + η) A(j) + B` with `η ≥ 0, B ≥ 0`,
    then `A(j) ≤ (1 + η)^j * (A(0) + j * B)` (yielding subpolynomial growth whenever `η → 0`). -/
theorem multiscale_linear_growth_bound (A : ℕ → ℝ) (eta B : ℝ)
    (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (hrec : ∀ j, A (j + 1) ≤ (1 + eta) * A j + B) :
    ∀ j, A j ≤ (1 + eta) ^ j * (A 0 + (j : ℝ) * B) := by
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ (1 + eta) ^ (k + 1) := one_le_pow₀ (by linarith)
    have hmul : (1 + eta) * A k ≤ (1 + eta) * ((1 + eta) ^ k * (A 0 + (k : ℝ) * B)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hstep : A (k + 1) ≤ (1 + eta) * ((1 + eta) ^ k * (A 0 + (k : ℝ) * B)) + B := by
      linarith [hrec k, hmul]
    have hB_le : B ≤ (1 + eta) ^ (k + 1) * B := by nlinarith [h1, hB]
    have halg : (1 + eta) * ((1 + eta) ^ k * (A 0 + (k : ℝ) * B)) + B ≤
        (1 + eta) ^ (k + 1) * (A 0 + ((k + 1 : ℕ) : ℝ) * B) := by
      have hp : (1 + eta) ^ (k + 1) * (A 0 + ((k + 1 : ℕ) : ℝ) * B) =
          (1 + eta) * ((1 + eta) ^ k * (A 0 + (k : ℝ) * B)) + (1 + eta) ^ (k + 1) * B := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
      rw [hp]
      linarith [hB_le]
    exact hstep.trans halg

end PTATG.Multiscale
