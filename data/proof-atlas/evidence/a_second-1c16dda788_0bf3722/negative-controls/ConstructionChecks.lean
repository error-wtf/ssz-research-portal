import XiPhase

/-! Actual-target reapplication, its second-deriv equality, and an independent
chain rule derivation which uses neither A_second nor A_derivative. -/
noncomputable section
namespace XiSecondControls
open Complex Set Filter
open scoped ComplexConjugate Topology

theorem target_reapplication (t : ℝ) :
    HasDerivAt (deriv RHPhaseParity.A)
      (-(deriv (deriv RHPhaseParity.X) (t * I)).re) t :=
  RHPhaseParity.A_second t

theorem target_deriv_eq (t : ℝ) :
    deriv (deriv RHPhaseParity.A) t =
      -(deriv (deriv RHPhaseParity.X) (t * I)).re :=
  (RHPhaseParity.A_second t).deriv

theorem independent_chain_no_target (t : ℝ) :
    HasDerivAt (fun u : ℝ => -(deriv RHPhaseParity.X (u * I)).im)
      (-(deriv (deriv RHPhaseParity.X) (t * I)).re) t := by
  have hv := ((hasDerivAt_id' (t : ℂ)).mul_const I).comp_ofReal
  have hd := (RHPhaseParity.X_entire.deriv (t * I)).hasDerivAt.comp t hv
  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    (imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg

end XiSecondControls
