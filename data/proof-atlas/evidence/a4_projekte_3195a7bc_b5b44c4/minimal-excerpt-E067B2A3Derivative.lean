import Mathlib
/-- Abstrakter Ableitungsoperator: Additivitaet + Leibniz. -/
structure TotDeriv where
  D : ℝ → ℝ
  hadd : ∀ x y : ℝ, D (x + y) = D x + D y
  hmul : ∀ x y : ℝ, D (x * y) = D x * y + x * D y

namespace TotDeriv

/-- Slot-Definitionen. -/
noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2
noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2
end TotDeriv
