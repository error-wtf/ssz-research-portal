import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Functional radial derivatives for the neutral P5 slot conventions.
The input profiles are hypotheses; this is not a derivation of the background from the action. -/
namespace E067B2A3Radial

noncomputable def F (φ : ℝ → ℝ) (r : ℝ) : ℝ := 2 - φ r
noncomputable def q (f h : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (f r * h r)
noncomputable def a1 (f h : ℝ → ℝ) (r : ℝ) : ℝ := -(r ^ 2) * q f h r / 2
noncomputable def a4 (f h φ : ℝ → ℝ) (r : ℝ) : ℝ := a4 f h φ r * q f h r / 2
noncomputable def a3 (f h p φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -p r * a1 f h r / 2 - r * a4 f h φ r

theorem a3_eq_closed (f h p φ : ℝ → ℝ) : a3 f h p φ =
    (fun r => q f h r * (p r * r ^ 2 / 4 - r * F φ r / 2)) := by
  funext r
  unfold a3 a1 a4
  ring

theorem hasDerivAt_F {φ : ℝ → ℝ} {r dφ : ℝ} (hφ : HasDerivAt φ dφ r) :
    HasDerivAt (F φ) (-dφ) r := by
  exact hφ.const_sub 2

theorem hasDerivAt_q {f h : ℝ → ℝ} {r df dh : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r) (hfh : 0 < f r * h r) :
    HasDerivAt (q f h) ((df * h r + f r * dh) / (2 * q f h r)) r := by
  unfold q
  simpa only [Pi.mul_apply, div_eq_mul_inv, mul_comm] using
    (hf.mul hh).sqrt (ne_of_gt hfh)

theorem hasDerivAt_a3_expanded {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hp : HasDerivAt p dp r) (hφ : HasDerivAt φ dφ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h p φ)
      (((df * h r + f r * dh) / (2 * q f h r)) *
        (p r * r ^ 2 / 4 - r * F φ r / 2) +
      q f h r * (dp * r ^ 2 / 4 + p r * r / 2 - F φ r / 2 + r * dφ / 2)) r := by
  rw [a3_eq_closed]
  have hu := (hp.mul (hasDerivAt_pow 2 r)).div_const (4 : ℝ)
  have hv := ((hasDerivAt_id' r).mul (hasDerivAt_F hφ)).div_const (2 : ℝ)
  convert (hasDerivAt_q hf hh hfh).mul (hu.sub hv) using 1
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-- The physical slot uses `p = φ'`, rather than a second unrelated input profile. -/
theorem hasDerivAt_a3_profile {f h φ : ℝ → ℝ} {r df dh dφ d₂φ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hφ : HasDerivAt φ dφ r) (hφ₂ : HasDerivAt (deriv φ) d₂φ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h (deriv φ) φ)
      (((df * h r + f r * dh) / (2 * q f h r)) *
        (dφ * r ^ 2 / 4 - r * F φ r / 2) +
      q f h r * (d₂φ * r ^ 2 / 4 + dφ * r / 2 - F φ r / 2 + r * dφ / 2)) r := by
  simpa only [hφ.deriv] using hasDerivAt_a3_expanded hf hh hφ₂ hφ hfh

end E067B2A3Radial
