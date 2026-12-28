import Mathlib

/-!
# PTATG — Off-Diagonal Shift Parametrization (`m = n + h`, `0 < h < n/4`) & Open Status
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
Does NOT assume `sup_N O_{ε,N} < ∞`!
-/

namespace PTATG.OffDiagonal

/-- Exact `R = 5/4` shift-band equivalence: for positive naturals `n < m`, `m < (5/4) n ↔ 0 < m - n ∧ 4*(m - n) < n`. -/
theorem shift_band_R_5_over_4 (n m : ℕ) (hnm : n < m) :
    4 * m < 5 * n ↔ 0 < m - n ∧ 4 * (m - n) < n := by
  omega

/-- Shift substitution recovers `m = n + h` uniquely. -/
theorem shift_reconstruct (n m : ℕ) (hnm : n < m) :
    n + (m - n) = m := by
  omega

/-- Explicit target predicate for the STILL-OPEN unconditional one-sided off-diagonal producer. -/
def OffDiagonalProducerOpenTarget (O : ℝ → ℕ → ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, ∀ N : ℕ, O eps N ≤ C

/-- Conditional combination lemma: any unconditional bound on `O_{ε,N}` plus the already-proved
    uniform bound on `D_{ε,N}` immediately bounds `E_{ε,N} = D_{ε,N} + O_{ε,N}` uniformly in `N`. -/
theorem uniform_scale_energy_of_offdiag (D O : ℝ → ℕ → ℝ)
    (hD : ∀ eps : ℝ, 0 < eps → ∃ C_D : ℝ, ∀ N : ℕ, D eps N ≤ C_D)
    (hO : OffDiagonalProducerOpenTarget O) :
    ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, ∀ N : ℕ, D eps N + O eps N ≤ C := by
  intro eps heps
  rcases hD eps heps with ⟨CD, hCD⟩
  rcases hO eps heps with ⟨CO, hCO⟩
  exact ⟨CD + CO, fun N => add_le_add (hCD N) (hCO N)⟩

end PTATG.OffDiagonal
