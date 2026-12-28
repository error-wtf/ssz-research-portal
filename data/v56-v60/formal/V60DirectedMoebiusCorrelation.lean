import Mathlib

/-!
# SSZ V60 — Directed Möbius Correlation & Fourier Support Cauchy–Schwarz Barrier
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V60.Correlation

/-- Sharp Fourier support Cauchy–Schwarz bound: `|∑ a_i| ≤ √|S| · (∑ |a_i|²)¹/²`. -/
theorem fourier_support_cauchy_schwarz {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * (∑ i, a i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) a
  simpa [mul_comm] using h

/-- Exact algebraic relation separating undirected `|M|²` and directed `M²` for `M = u + i v`:
    `Re(M²) = u² - v²` differs from `|M|² = u² + v²` by `2 v²` (zero iff `M` is purely real). -/
theorem directed_vs_undirected_gap (u v : ℝ) :
    (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) = 2 * v ^ 2 ∧
    (u ^ 2 - v ^ 2 = u ^ 2 + v ^ 2 ↔ v = 0) := by
  refine ⟨by ring, ?_⟩
  constructor
  · intro h; nlinarith
  · intro h; simp [h]

/-- Exact finite prime-factor splitting identity: for any predicate `isSmall`,
    `∑ c_i = (∑_{small} c_i) + (∑_{¬small} c_i)`. -/
theorem exact_prime_sector_split {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (isSmall : ι → Bool) :
    (∑ i, c i) =
      (∑ i with isSmall i = true, c i) +
      (∑ i with isSmall i = false, c i) := by
  have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun i => isSmall i = true) c
  simpa [Bool.not_eq_true] using this.symm

end SSZ.V60.Correlation
