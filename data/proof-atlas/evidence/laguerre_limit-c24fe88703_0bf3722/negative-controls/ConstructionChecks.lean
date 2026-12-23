import XiPhase

/-! Actual-target reapplication, limit-uniqueness against the true derivative,
and an independent limit derivation with an inlined product rule which uses
neither laguerre_limit, laguerre_boundary nor the P_derivative shortcut. -/
noncomputable section
namespace XiLaguerreLimitControls
open Complex Set Filter
open scoped ComplexConjugate Topology

theorem target_reapplication (t : ℝ) :
    Tendsto (fun u => RHPhaseParity.P u t / u) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv RHPhaseParity.A t ^ 2 - RHPhaseParity.A t * deriv (deriv RHPhaseParity.A) t)) :=
  RHPhaseParity.laguerre_limit t

theorem target_limit_unique (t : ℝ) :
    Tendsto (fun u => RHPhaseParity.P u t / u) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (fun u => RHPhaseParity.P u t) 0)) := by
  rw [(RHPhaseParity.laguerre_boundary t).deriv]
  exact RHPhaseParity.laguerre_limit t

theorem independent_chain_no_target (t : ℝ) :
    Tendsto (fun u => RHPhaseParity.P u t / u) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv RHPhaseParity.A t ^ 2 - RHPhaseParity.A t * deriv (deriv RHPhaseParity.A) t)) := by
  have hprod (x : ℝ) : HasDerivAt
      (fun u : ℝ => (deriv RHPhaseParity.X (u+t*I) * conj (RHPhaseParity.X (u+t*I))).re)
      ((deriv (deriv RHPhaseParity.X) (x+t*I) * conj (RHPhaseParity.X (x+t*I))).re +
        ‖deriv RHPhaseParity.X (x+t*I)‖^2) x := by
    have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal
    have hd := (RHPhaseParity.X_entire.deriv (x+t*I)).hasDerivAt.comp x hl
    rw [mul_one] at hd
    have h := hd.mul (RHPhaseParity.X_horizontal x t).star
    simpa only [Function.comp_def, reCLM_apply, star_def, add_re, Complex.mul_conj,
      ofReal_re, Complex.normSq_eq_norm_sq] using! reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hP : HasDerivAt (fun u => RHPhaseParity.P u t)
      ((deriv (deriv RHPhaseParity.X) ((0:ℝ)+t*I) * conj (RHPhaseParity.X ((0:ℝ)+t*I))).re +
        ‖deriv RHPhaseParity.X ((0:ℝ)+t*I)‖^2) 0 := by
    simpa only [RHPhaseParity.P] using hprod 0
  have him : (RHPhaseParity.X (t*I)).im = 0 := by rw [← RHPhaseParity.A_real, ofReal_im]
  have hderiv0 : HasDerivAt (fun u => RHPhaseParity.P u t)
      (deriv RHPhaseParity.A t ^ 2 - RHPhaseParity.A t * deriv (deriv RHPhaseParity.A) t) 0 := by
    convert hP using 1
    rw [(RHPhaseParity.A_derivative t).deriv, (RHPhaseParity.A_second t).deriv, ofReal_zero, zero_add,
      Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, RHPhaseParity.X_deriv_axis, him,
      RHPhaseParity.A]
    ring
  simpa only [zero_add, RHPhaseParity.P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul] using!
    hderiv0.tendsto_slope_zero

end XiLaguerreLimitControls
