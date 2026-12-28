import Mathlib

/-!
# PTATG IX.7 & X.1 — Off-Diagonal Closure Reduction (Conditional; Producer Remains OPEN)
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.OffDiagonalClosure

/-- Exact equivalence between uniform upper bounds on `O = E - D` and `E`
    whenever the unconditional diagonal `D` satisfies `0 ≤ D(N) ≤ C_D`. -/
theorem offdiag_bound_iff_energy_bound (D O : ℕ → ℝ) (CD : ℝ)
    (hD0 : ∀ N, 0 ≤ D N) (hDC : ∀ N, D N ≤ CD) :
    (∃ CO : ℝ, ∀ N, O N ≤ CO) ↔ (∃ CE : ℝ, ∀ N, D N + O N ≤ CE) := by
  constructor
  · rintro ⟨CO, hO⟩
    exact ⟨CD + CO, fun N => add_le_add (hDC N) (hO N)⟩
  · rintro ⟨CE, hE⟩
    exact ⟨CE, fun N => by linarith [hD0 N, hE N]⟩

end PTATG.OffDiagonalClosure
