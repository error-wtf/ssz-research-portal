import Mathlib

namespace WeightedSplitControls

/-- Without `hS`, a negative first summand can cancel the nonnegative second. -/
theorem control_hS_necessary :
    ¬ ∀ {SΦ w' w : ℝ}, (SΦ * w' ^ 2 + 2 * w ^ 2 = 0) →
      (SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0) := by
  intro h
  have bad := h (SΦ := -2) (w' := 1) (w := 1) (by norm_num)
  norm_num at bad

/-- Without `hcoef`, nonnegativity alone does not force either term to vanish. -/
theorem control_hcoef_necessary :
    ¬ ∀ {SΦ w' w : ℝ}, (0 ≤ SΦ) →
      (SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0) := by
  intro h
  have bad := h (SΦ := 1) (w' := 1) (w := 0) (by norm_num)
  norm_num at bad

/-- Changing only the hypothesis coefficient from `2` to `-2` invalidates the split. -/
theorem control_coefficient_two_necessary :
    ¬ ∀ {SΦ w' w : ℝ}, (0 ≤ SΦ) →
      (SΦ * w' ^ 2 - 2 * w ^ 2 = 0) →
      (SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0) := by
  intro h
  have bad := h (SΦ := 2) (w' := 1) (w := 1) (by norm_num) (by norm_num)
  norm_num at bad

end WeightedSplitControls
