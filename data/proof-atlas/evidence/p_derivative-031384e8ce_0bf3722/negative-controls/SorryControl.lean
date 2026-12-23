import Mathlib

/-! Intentional isolated failure: warningAsError must reject this sorry. -/
theorem pDerivativeSorryControl (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := by
  sorry
