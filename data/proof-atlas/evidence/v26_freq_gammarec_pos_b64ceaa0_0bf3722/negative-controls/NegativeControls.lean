import DynamicReciprocalFrequencyReconstruction

namespace SSZ.V26.Freq.NegativeControls

theorem sqrt_neg_two : Real.sqrt (-2 : ℝ) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by norm_num)

theorem one_div_zero : (1 : ℝ) / 0 = 0 := by norm_num

theorem zero_div_zero : (0 : ℝ) / 0 = 0 := by norm_num

theorem not_pos_one_div_zero : ¬ 0 < (1 : ℝ) / 0 := by norm_num

theorem not_pos_zero_div_zero : ¬ 0 < (0 : ℝ) / 0 := by norm_num

theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem original_negative_f0 : (4 : ℝ) / (2 * Real.sqrt (4 : ℝ)) = 1 := by
  rw [sqrt_four]
  norm_num

theorem simplified_negative_f0 : (4 : ℝ) / (2 * (-2 : ℝ)) = -1 := by
  norm_num

theorem rewrite_distinction :
    (4 : ℝ) / (2 * Real.sqrt (4 : ℝ)) ≠ (4 : ℝ) / (2 * (-2 : ℝ)) := by
  rw [original_negative_f0, simplified_negative_f0]
  norm_num

theorem hprod_negative_f0 : (2 : ℝ) * 2 = (-2) ^ 2 := by norm_num

theorem hf0_negative_f0_violated : ¬ 0 < (-2 : ℝ) := by norm_num

theorem negative_sum : (-3 : ℝ) / (2 * Real.sqrt (2 : ℝ)) < 0 := by
  apply div_neg_of_neg_of_pos (by norm_num)
  positivity

theorem hprod_negative_sum : (-1 : ℝ) * (-2) = (Real.sqrt 2) ^ 2 := by
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

#print axioms sqrt_neg_two
#print axioms one_div_zero
#print axioms zero_div_zero
#print axioms not_pos_one_div_zero
#print axioms not_pos_zero_div_zero
#print axioms sqrt_four
#print axioms original_negative_f0
#print axioms simplified_negative_f0
#print axioms rewrite_distinction
#print axioms hprod_negative_f0
#print axioms hf0_negative_f0_violated
#print axioms negative_sum
#print axioms hprod_negative_sum

end SSZ.V26.Freq.NegativeControls
