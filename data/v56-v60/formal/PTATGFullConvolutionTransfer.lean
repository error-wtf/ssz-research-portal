import Mathlib

/-!
# PTATG — Truncated vs. Full Dirichlet Convolution Transfer Decomposition
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.ConvolutionTransfer

/-- Exact partition of any divisor-pair sum `μ * μ` at cutoff `H` into:
    (1) truncated core `a ≤ H, b ≤ H`,
    (2) mixed cross terms `a ≤ H < b` or `b ≤ H < a`,
    (3) tail term `H < a, H < b`. -/
theorem convolution_cutoff_exact_partition {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) (H : ℕ) (f : ι → ℝ) :
    (∑ p : ι, f p) =
      (∑ p with a p ≤ H ∧ b p ≤ H, f p) +
      (∑ p with (a p ≤ H ∧ H < b p) ∨ (H < a p ∧ b p ≤ H), f p) +
      (∑ p with H < a p ∧ H < b p, f p) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun p => a p ≤ H ∧ b p ≤ H) f
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p => ¬(a p ≤ H ∧ b p ≤ H)))
    (fun p => (a p ≤ H ∧ H < b p) ∨ (H < a p ∧ b p ≤ H)) f
  have hf1 : (Finset.univ.filter (fun p => ¬(a p ≤ H ∧ b p ≤ H))).filter
      (fun p => (a p ≤ H ∧ H < b p) ∨ (H < a p ∧ b p ≤ H)) =
      Finset.univ.filter (fun p => (a p ≤ H ∧ H < b p) ∨ (H < a p ∧ b p ≤ H)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hf2 : (Finset.univ.filter (fun p => ¬(a p ≤ H ∧ b p ≤ H))).filter
      (fun p => ¬((a p ≤ H ∧ H < b p) ∨ (H < a p ∧ b p ≤ H))) =
      Finset.univ.filter (fun p => H < a p ∧ H < b p) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hf1, hf2] at h2
  linarith

/-- Whenever `a * b ≤ R * X < (H + 1)²`, the tail region `H < a ∧ H < b` is strictly empty! -/
theorem tail_empty_when_above_sqrt (a b H RX : ℕ) (hprod : a * b ≤ RX) (hH : RX < (H + 1) * (H + 1)) :
    ¬(H < a ∧ H < b) := by
  intro ⟨ha, hb⟩
  have h1 : H + 1 ≤ a := ha
  have h2 : H + 1 ≤ b := hb
  have hmul : (H + 1) * (H + 1) ≤ a * b := Nat.mul_le_mul h1 h2
  omega

end PTATG.ConvolutionTransfer
