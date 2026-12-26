import Mathlib

namespace EnergyReductionControls

/-- Without hprod the original conclusion is not universally valid.
This is a counterexample to the weakened statement, not to energy_reduction. -/
theorem control_hprod_necessary : ¬ ∀ {A P dAP H E h' φ' : ℝ},
    dAP = E * h' + 2 * φ' * H → dAP - 2 * A * P * φ' = E * h' := by
  intro h
  have bad := h (A := 2) (P := 1) (dAP := 3) (H := 1) (E := 1) (h' := 1) (φ' := 1) (by norm_num)
  norm_num at bad

/-- Without hdAP the original conclusion is not universally valid.
This is a counterexample to the weakened statement, not to energy_reduction. -/
theorem control_hdAP_necessary : ¬ ∀ {A P dAP H E h' φ' : ℝ},
    A * P = H → dAP - 2 * A * P * φ' = E * h' := by
  intro h
  have bad := h (A := 0) (P := 0) (dAP := 1) (H := 0) (E := 0) (h' := 0) (φ' := 0) (by norm_num)
  norm_num at bad

/-- Changing the coefficient in hdAP from 2 to 3 invalidates the original conclusion.
This is a counterexample to the altered statement, not to energy_reduction. -/
theorem control_coefficient_two_necessary : ¬ ∀ {A P dAP H E h' φ' : ℝ},
    A * P = H → dAP = E * h' + 3 * φ' * H → dAP - 2 * A * P * φ' = E * h' := by
  intro h
  have bad := h (A := 1) (P := 1) (dAP := 4) (H := 1) (E := 1) (h' := 1) (φ' := 1) (by norm_num) (by norm_num)
  norm_num at bad

end EnergyReductionControls
