import Mathlib

/-!
# SSZ V56 — Causal Characteristics & Concavity No-Go for Single-Scalar K-Essence
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V56.Causal

/-- General static radial characteristic speed condition for K-essence `P(X)` (`X < 0`, `P_X > 0`):
    `c_r² = 1 + 2 X P_XX / P_X ≤ 1 ↔ P_XX ≥ 0`.
    In particular, any theory matching V33's `P_XX(0) < 0` is strictly superluminal near `X = 0⁻`. -/
theorem kessence_concavity_nogo (X PX PXX : ℝ) (hX : X < 0) (hPX : 0 < PX) :
    (1 + 2 * X * PXX / PX ≤ 1 ↔ 0 ≤ PXX) ∧
    (PXX < 0 → 1 < 1 + 2 * X * PXX / PX) := by
  constructor
  · constructor
    · intro h
      have h1 : 2 * X * PXX / PX ≤ 0 := by linarith
      have h2 : 2 * X * PXX ≤ 0 := by
        have := (div_le_iff₀ hPX).mp h1; linarith
      nlinarith
    · intro h
      have h2 : 2 * X * PXX ≤ 0 := by nlinarith
      have h1 : 2 * X * PXX / PX ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 (le_of_lt hPX)
      linarith
  · intro hneg
    have h2 : 0 < 2 * X * PXX := by nlinarith
    have h1 : 0 < 2 * X * PXX / PX := div_pos h2 hPX
    linarith

/-- DBI causality window in both static (`X < 0`) and bounded FLRW (`0 < X < Λ⁴/2`) sectors. -/
theorem dbi_both_branches_causal (Lam : ℝ) (hL : 0 < Lam) :
    (∀ X : ℝ, X < 0 → 0 < Lam ^ 4 / (Lam ^ 4 - 2 * X) ∧ Lam ^ 4 / (Lam ^ 4 - 2 * X) < 1) ∧
    (∀ X : ℝ, 0 < X → X < Lam ^ 4 / 2 → 0 < 1 - 2 * X / Lam ^ 4 ∧ 1 - 2 * X / Lam ^ 4 < 1) := by
  have hL4 : 0 < Lam ^ 4 := by positivity
  constructor
  · intro X hX
    have hd : 0 < Lam ^ 4 - 2 * X := by linarith
    exact ⟨div_pos hL4 hd, (div_lt_one hd).2 (by linarith)⟩
  · intro X hX0 hX1
    have hp : 0 < 2 * X / Lam ^ 4 := by positivity
    have hl : 2 * X / Lam ^ 4 < 1 := (div_lt_one hL4).2 (by linarith)
    exact ⟨by linarith, by linarith⟩

end SSZ.V56.Causal
