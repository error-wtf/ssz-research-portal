import XiPhase

/-! Actual-target reapplication, derivative equality, and an independent
product-rule derivation which uses neither P_derivative nor its consumers. -/
noncomputable section
namespace XiPDerivativeControls
open Complex Set Filter
open scoped ComplexConjugate Topology

theorem target_reapplication (x t : ℝ) :
    HasDerivAt (fun u => RHPhaseParity.P u t)
      ((deriv (deriv RHPhaseParity.X) (x+t*I) * conj (RHPhaseParity.X (x+t*I))).re +
        ‖deriv RHPhaseParity.X (x+t*I)‖^2) x :=
  RHPhaseParity.P_derivative x t

theorem target_deriv_eq (x t : ℝ) :
    deriv (fun u => RHPhaseParity.P u t) x =
      (deriv (deriv RHPhaseParity.X) (x+t*I) * conj (RHPhaseParity.X (x+t*I))).re +
        ‖deriv RHPhaseParity.X (x+t*I)‖^2 :=
  (RHPhaseParity.P_derivative x t).deriv

theorem independent_chain_no_target (x t : ℝ) :
    HasDerivAt (fun u : ℝ => (deriv RHPhaseParity.X (u+t*I) * conj (RHPhaseParity.X (u+t*I))).re)
      ((deriv (deriv RHPhaseParity.X) (x+t*I) * conj (RHPhaseParity.X (x+t*I))).re +
        ‖deriv RHPhaseParity.X (x+t*I)‖^2) x := by
  have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal
  have hd := (RHPhaseParity.X_entire.deriv (x+t*I)).hasDerivAt.comp x hl
  rw [mul_one] at hd
  have h := hd.mul (RHPhaseParity.X_horizontal x t).star
  simpa only [Function.comp_def, reCLM_apply, star_def, add_re, Complex.mul_conj,
    ofReal_re, Complex.normSq_eq_norm_sq] using! reCLM.hasFDerivAt.comp_hasDerivAt x h

end XiPDerivativeControls
