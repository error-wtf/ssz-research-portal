import XiTransverse

/-!
Local phase at every nonzero point and the exact boundary derivative.
No global choice of logarithmic phase across zeros is needed.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter
open scoped ComplexConjugate Topology

/-- Anchor the logarithm at `z`, so even a negative value X(z) is allowed. -/
def localLog (z w : ℂ) : ℂ := log (X w / X z) + log (X z)

theorem localLog_exp {z : ℂ} (h : X z ≠ 0) :
    ∀ᶠ w in 𝓝 z, exp (localLog z w) = X w := by
  filter_upwards [(X_entire z).continuousAt.eventually_ne h] with w hw
  rw [localLog, exp_add, exp_log (div_ne_zero hw h), exp_log h, div_mul_cancel₀ _ h]

theorem localLog_deriv {z : ℂ} (h : X z ≠ 0) :
    HasDerivAt (localLog z) (deriv X z / X z) z := by
  have hs : X z / X z ∈ slitPlane := by rw [div_self h]; exact one_mem_slitPlane
  simpa only [localLog, div_self h, div_one] using!
    (((X_entire z).hasDerivAt.div_const (X z)).clog hs).add_const (log (X z))

theorem log_norm_horizontal (x t : ℝ) (h : X (x+t*I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖X (u+t*I)‖) (P x t / ‖X (x+t*I)‖^2) x := by
  rw [P_ratio x t h]
  have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal
  have hd := (localLog_deriv h).comp x hl
  rw [mul_one] at hd
  refine (reCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_of_eventuallyEq ?_
  filter_upwards [hl.continuousAt.eventually (localLog_exp h)] with u hu
  change Real.log ‖X (u+t*I)‖ = (localLog (x+t*I) (u+t*I)).re
  rw [← hu, norm_exp, Real.log_exp]

theorem phase_vertical (x t : ℝ) (h : X (x+t*I) ≠ 0) :
    HasDerivAt (fun v : ℝ => (localLog (x+t*I) (x+v*I)).im) (P x t / ‖X (x+t*I)‖^2) t := by
  rw [P_ratio x t h]
  have hv := (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ)).comp_ofReal
  have hd := (localLog_deriv h).comp t hv
  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    imCLM.hasFDerivAt.comp_hasDerivAt t hd

/-- Restriction to the imaginary axis. -/
def A (t : ℝ) : ℝ := (X (t*I)).re

theorem A_real (t : ℝ) : (A t : ℂ) = X (t*I) := by
  have he : conj (X (t*I)) = X (t*I) := by
    rw [← X_conj, map_mul, conj_ofReal, conj_I, mul_neg, X_neg]
  exact Complex.ext rfl (by rw [ofReal_im, conj_eq_iff_im.mp he])

theorem X_deriv_axis (t : ℝ) : (deriv X (t*I)).re = 0 := by
  have he : conj (deriv X (t*I)) = -deriv X (t*I) := by
    rw [← X_deriv_conj, map_mul, conj_ofReal, conj_I, mul_neg, X_deriv_neg]
  have h := congrArg Complex.re he
  rw [conj_re, neg_re] at h
  linarith

theorem A_derivative (t : ℝ) : HasDerivAt A (-(deriv X (t*I)).im) t := by
  have hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal
  have hd := (X_entire (t*I)).hasDerivAt.comp t hv
  simpa only [A, Function.comp_def, one_mul, reCLM_apply, mul_I_re] using!
    reCLM.hasFDerivAt.comp_hasDerivAt t hd

theorem A_second (t : ℝ) : HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t := by
  rw [show deriv A = fun v : ℝ => -(deriv X (v*I)).im by
        funext v; exact (A_derivative v).deriv]
  have hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal
  have hd := (X_entire.deriv (t*I)).hasDerivAt.comp t hv
  simpa only [Function.comp_def, one_mul, imCLM_apply, mul_I_im] using!
    (imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg

theorem P_derivative (x t : ℝ) :
    HasDerivAt (fun u => P u t)
      ((deriv (deriv X) (x+t*I) * conj (X (x+t*I))).re - ‖deriv X (x+t*I)‖^2) x := by
  have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal
  have hd := (X_entire.deriv (x+t*I)).hasDerivAt.comp x hl
  rw [mul_one] at hd
  have h := hd.mul (X_horizontal x t).star
  simpa only [P, Function.comp_def, reCLM_apply, star_def, add_re, Complex.mul_conj,
    ofReal_re, Complex.normSq_eq_norm_sq] using! reCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Exact first transverse term at the symmetry axis. -/
theorem laguerre_boundary (t : ℝ) :
    HasDerivAt (fun u => P u t)
      (deriv A t ^ 2 - A t * deriv (deriv A) t) 0 := by
  have him : (X (t*I)).im = 0 := by rw [← A_real, ofReal_im]
  convert P_derivative 0 t using 1
  rw [(A_derivative t).deriv, (A_second t).deriv, ofReal_zero, zero_add, Complex.sq_norm,
    normSq_apply, mul_re, conj_re, conj_im, X_deriv_axis, him, A]
  ring

theorem laguerre_limit (t : ℝ) :
    Tendsto (fun u => P u t / u) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv A t ^ 2 - A t * deriv (deriv A) t)) := by
  simpa only [zero_add, P_axis, sub_zero, smul_eq_mul, div_eq_inv_mul] using!
    (laguerre_boundary t).tendsto_slope_zero

end RHPhaseParity
#print axioms RHPhaseParity.localLog_exp
#print axioms RHPhaseParity.localLog_deriv
#print axioms RHPhaseParity.log_norm_horizontal
#print axioms RHPhaseParity.phase_vertical
#print axioms RHPhaseParity.A_real
#print axioms RHPhaseParity.X_deriv_axis
#print axioms RHPhaseParity.A_derivative
#print axioms RHPhaseParity.A_second
#print axioms RHPhaseParity.P_derivative
#print axioms RHPhaseParity.laguerre_boundary
#print axioms RHPhaseParity.laguerre_limit
