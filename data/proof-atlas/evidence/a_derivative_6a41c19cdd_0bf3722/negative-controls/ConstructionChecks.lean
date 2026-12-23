import XiPhase

/-! Actual-target reapplication, its deriv equality, and an independent chain
rule derivation which does not use RHPhaseParity.A_derivative. -/
noncomputable section
namespace XiDerivativeControls
open Complex Set Filter
open scoped ComplexConjugate Topology

theorem target_reapplication (t : ℝ) :
    HasDerivAt RHPhaseParity.A (-(deriv RHPhaseParity.X (t * I)).im) t :=
  RHPhaseParity.A_derivative t

theorem target_deriv_eq (t : ℝ) :
    deriv RHPhaseParity.A t = -(deriv RHPhaseParity.X (t * I)).im :=
  (RHPhaseParity.A_derivative t).deriv

theorem independent_chain_no_target (t : ℝ) :
    HasDerivAt (fun u : ℝ => (RHPhaseParity.X (u * I)).re)
      (-(deriv RHPhaseParity.X (t * I)).im) t := by
  have hv := ((hasDerivAt_id' (t : ℂ)).mul_const I).comp_ofReal
  have hd := (RHPhaseParity.X_entire (t * I)).hasDerivAt.comp t hv
  simpa only [Function.comp_def, one_mul, reCLM_apply, mul_I_re] using!
    reCLM.hasFDerivAt.comp_hasDerivAt t hd

end XiDerivativeControls
