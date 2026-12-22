import DynamicReciprocalFrequencyReconstruction

namespace SSZ.V26.Freq.RatioEqNegativeControls

theorem ratio_u_one :
    (1 + (10 - 10) / (10 + 10)) / (1 - (10 - 10) / (10 + 10)) = (10 / 10 : ℝ) := by
  norm_num

theorem ratio_u_two :
    (1 + (20 - 10) / (20 + 10)) / (1 - (20 - 10) / (20 + 10)) = (20 / 10 : ℝ) := by
  norm_num

theorem ratio_u_four :
    (1 + (40 - 10) / (40 + 10)) / (1 - (40 - 10) / (40 + 10)) = (40 / 10 : ℝ) := by
  norm_num

theorem ratio_u_quarter :
    (1 + (10 - 40) / (10 + 40)) / (1 - (10 - 40) / (10 + 40)) = (10 / 40 : ℝ) := by
  norm_num

theorem hnum_u_four : 1 + (40 - 10) / (40 + 10) = (2 * 40 / (40 + 10) : ℝ) := by
  norm_num

theorem hden_u_four : 1 - (40 - 10) / (40 + 10) = (2 * 10 / (40 + 10) : ℝ) := by
  norm_num

theorem zero_sum_counterexample :
    ¬ (1 + (1 - (-1)) / (1 + (-1))) / (1 - (1 - (-1)) / (1 + (-1))) = (1 / (-1) : ℝ) := by
  norm_num

theorem zero_both_counterexample :
    ¬ (1 + (0 - 0) / (0 + 0)) / (1 - (0 - 0) / (0 + 0)) = (0 / 0 : ℝ) := by
  norm_num

theorem zero_minus_totalized :
    (1 + (2 - 0) / (2 + 0)) / (1 - (2 - 0) / (2 + 0)) = (2 / 0 : ℝ) := by
  norm_num

theorem zero_minus_left_zero :
    (1 + (2 - 0) / (2 + 0)) / (1 - (2 - 0) / (2 + 0)) = (0 : ℝ) := by
  norm_num

theorem zero_minus_right_zero : (2 : ℝ) / 0 = 0 := by
  norm_num

theorem hfMinus_zero_violated : ¬ 0 < (0 : ℝ) := by
  norm_num

theorem hsum_zero_violated : ¬ 0 < (1 : ℝ) + (-1) := by
  norm_num

theorem ratio_u_sixteen :
    (1 + (160 - 10) / (160 + 10)) / (1 - (160 - 10) / (160 + 10)) = (160 / 10 : ℝ) := by
  norm_num

theorem ratio_u_one_sixteenth :
    (1 + (10 - 160) / (10 + 160)) / (1 - (10 - 160) / (10 + 160)) = (10 / 160 : ℝ) := by
  norm_num

theorem ratio_u_256 :
    (1 + (2560 - 10) / (2560 + 10)) / (1 - (2560 - 10) / (2560 + 10)) = (2560 / 10 : ℝ) := by
  norm_num

theorem ratio_u_one_256 :
    (1 + (10 - 2560) / (10 + 2560)) / (1 - (10 - 2560) / (10 + 2560)) = (10 / 2560 : ℝ) := by
  norm_num

#print axioms ratio_u_one
#print axioms ratio_u_two
#print axioms ratio_u_four
#print axioms ratio_u_quarter
#print axioms hnum_u_four
#print axioms hden_u_four
#print axioms zero_sum_counterexample
#print axioms zero_both_counterexample
#print axioms zero_minus_totalized
#print axioms zero_minus_left_zero
#print axioms zero_minus_right_zero
#print axioms hfMinus_zero_violated
#print axioms hsum_zero_violated
#print axioms ratio_u_sixteen
#print axioms ratio_u_one_sixteenth
#print axioms ratio_u_256
#print axioms ratio_u_one_256

end SSZ.V26.Freq.RatioEqNegativeControls
