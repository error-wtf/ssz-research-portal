import DynamicReciprocalFrequencyReconstruction

namespace SSZ.V26.Freq.BetaRecMemIccNegativeControls

theorem icc_zero : (0 : ℝ) ∈ Set.Icc (-1) 1 := by
  norm_num

theorem icc_minus_one_endpoint : (-1 : ℝ) ∈ Set.Icc (-1) 1 := by
  norm_num

theorem icc_one_endpoint : (1 : ℝ) ∈ Set.Icc (-1) 1 := by
  norm_num

theorem ioo_minus_one_endpoint_excluded : (-1 : ℝ) ∉ Set.Ioo (-1) 1 := by
  norm_num

theorem ioo_one_endpoint_excluded : (1 : ℝ) ∉ Set.Ioo (-1) 1 := by
  norm_num

theorem icc_below_outside : (-2 : ℝ) ∉ Set.Icc (-1) 1 := by
  norm_num

theorem icc_above_outside : (2 : ℝ) ∉ Set.Icc (-1) 1 := by
  norm_num

theorem subset_application_zero : (0 : ℝ) ∈ Set.Icc (-1) 1 :=
  Set.Ioo_subset_Icc_self (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)

theorem beta_u_one_mem_icc :
    betaRec (ofRatio 1 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_two_mem_icc :
    betaRec (ofRatio 2 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_four_mem_icc :
    betaRec (ofRatio 4 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_quarter_mem_icc :
    betaRec (ofRatio (1 / 4 : ℝ) 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_256_mem_icc :
    betaRec (ofRatio 256 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_one_256_mem_icc :
    betaRec (ofRatio (1 / 256 : ℝ) 10 (by norm_num) (by norm_num)) ∈ Set.Icc (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_two_not_endpoint_lower :
    betaRec (ofRatio 2 10 (by norm_num) (by norm_num)) ≠ -1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_two_not_endpoint_upper :
    betaRec (ofRatio 2 10 (by norm_num) (by norm_num)) ≠ 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_u_two_mem_ioo :
    betaRec (ofRatio 2 10 (by norm_num) (by norm_num)) ∈ Set.Ioo (-1) 1 := by
  rw [betaRec_ofRatio]
  norm_num

theorem beta_reciprocal_symmetry :
    betaRec (ofRatio 2 10 (by norm_num) (by norm_num)) =
      -betaRec (ofRatio (1 / 2 : ℝ) 10 (by norm_num) (by norm_num)) := by
  simp only [betaRec_ofRatio]
  norm_num

theorem invalid_structure_upper_counterexample :
    ¬ (((2 - (-1)) / (2 + (-1)) : ℝ) ∈ Set.Icc (-1) 1) := by
  norm_num

theorem invalid_structure_lower_counterexample :
    ¬ (((-1 - 2) / (-1 + 2) : ℝ) ∈ Set.Icc (-1) 1) := by
  norm_num

theorem zero_denominator_totalized :
    ((1 - (-1)) / (1 + (-1)) : ℝ) = 0 := by
  norm_num

theorem zero_denominator_membership_not_structure :
    ((1 - (-1)) / (1 + (-1)) : ℝ) ∈ Set.Icc (-1) 1 := by
  norm_num

#print axioms icc_zero
#print axioms icc_minus_one_endpoint
#print axioms icc_one_endpoint
#print axioms ioo_minus_one_endpoint_excluded
#print axioms ioo_one_endpoint_excluded
#print axioms icc_below_outside
#print axioms icc_above_outside
#print axioms subset_application_zero
#print axioms beta_u_one_mem_icc
#print axioms beta_u_two_mem_icc
#print axioms beta_u_four_mem_icc
#print axioms beta_u_quarter_mem_icc
#print axioms beta_u_256_mem_icc
#print axioms beta_u_one_256_mem_icc
#print axioms beta_u_two_not_endpoint_lower
#print axioms beta_u_two_not_endpoint_upper
#print axioms beta_u_two_mem_ioo
#print axioms beta_reciprocal_symmetry
#print axioms invalid_structure_upper_counterexample
#print axioms invalid_structure_lower_counterexample
#print axioms zero_denominator_totalized
#print axioms zero_denominator_membership_not_structure

end SSZ.V26.Freq.BetaRecMemIccNegativeControls
