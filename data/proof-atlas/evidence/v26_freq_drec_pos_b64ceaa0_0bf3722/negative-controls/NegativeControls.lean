import DynamicReciprocalFrequencyReconstruction

namespace SSZ.V26.Freq.DrecNegativeControls

theorem sqrt_neg_two : Real.sqrt (-2 : ℝ) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by norm_num)

theorem one_div_zero : (1 : ℝ) / 0 = 0 := by norm_num

theorem zero_div_zero : (0 : ℝ) / 0 = 0 := by norm_num

theorem not_pos_one_div_zero : ¬ 0 < (1 : ℝ) / 0 := by norm_num

theorem not_pos_zero_div_zero : ¬ 0 < (0 : ℝ) / 0 := by norm_num

theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem drec_original_negative_f0 : 2 * Real.sqrt (4 : ℝ) / ((2 : ℝ) + 2) = 1 := by
  rw [sqrt_four]
  norm_num

theorem drec_simplified_negative_f0 : 2 * (-2 : ℝ) / ((2 : ℝ) + 2) = -1 := by
  norm_num

theorem drec_rewrite_distinction :
    2 * Real.sqrt (4 : ℝ) / ((2 : ℝ) + 2) ≠ 2 * (-2 : ℝ) / ((2 : ℝ) + 2) := by
  rw [drec_original_negative_f0, drec_simplified_negative_f0]
  norm_num

theorem hprod_negative_f0 : (2 : ℝ) * 2 = (-2) ^ 2 := by norm_num

theorem hf0_negative_f0_violated : ¬ 0 < (-2 : ℝ) := by norm_num

theorem drec_negative_denominator : 2 * Real.sqrt (4 : ℝ) / ((-2 : ℝ) + (-2)) = -1 := by
  rw [sqrt_four]
  norm_num

theorem not_pos_drec_negative_denominator :
    ¬ 0 < 2 * Real.sqrt (4 : ℝ) / ((-2 : ℝ) + (-2)) := by
  rw [drec_negative_denominator]
  norm_num

theorem hprod_negative_denominator : (-2 : ℝ) * (-2) = (2 : ℝ) ^ 2 := by norm_num

theorem drec_zero_numerator : 2 * Real.sqrt (-2 : ℝ) / ((2 : ℝ) + (-1)) = 0 := by
  rw [sqrt_neg_two]
  norm_num

theorem drec_zero_denominator : 2 * Real.sqrt (-1 : ℝ) / ((1 : ℝ) + (-1)) = 0 := by
  have h : Real.sqrt (-1 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  rw [h]
  norm_num

#print axioms sqrt_neg_two
#print axioms one_div_zero
#print axioms zero_div_zero
#print axioms not_pos_one_div_zero
#print axioms not_pos_zero_div_zero
#print axioms sqrt_four
#print axioms drec_original_negative_f0
#print axioms drec_simplified_negative_f0
#print axioms drec_rewrite_distinction
#print axioms hprod_negative_f0
#print axioms hf0_negative_f0_violated
#print axioms drec_negative_denominator
#print axioms not_pos_drec_negative_denominator
#print axioms hprod_negative_denominator
#print axioms drec_zero_numerator
#print axioms drec_zero_denominator

end SSZ.V26.Freq.DrecNegativeControls
