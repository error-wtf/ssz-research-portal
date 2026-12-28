import Mathlib

/-!
# PTATG — Mellin Window Nonvanishing & Conditional Zero Exclusion
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Mellin

/-- Closed-form B-spline derivative Mellin factor `L_W(s) = -(s-1) * ((e^{a(s-1)} - 1) / (a(s-1)))^4`
    is strictly nonzero on the entire half-plane `Re(s) < 1` (hence on `1/2 < Re(s) < 1`). -/
theorem L_W_ne_zero_of_re_lt_one (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s.re < 1) :
    -(s - 1) * ((Complex.exp ((a : ℂ) * (s - 1)) - 1) / ((a : ℂ) * (s - 1))) ^ 4 ≠ 0 := by
  have hre : ((a : ℂ) * (s - 1)).re < 0 := by
    have : ((a : ℂ) * (s - 1)).re = a * (s.re - 1) := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hs1 : s - 1 ≠ 0 := by
    intro hz; have : (s - 1).re = 0 := by rw [hz]; simp
    simp at this; linarith
  have ha1 : (a : ℂ) * (s - 1) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ha)) hs1
  have hexp : Complex.exp ((a : ℂ) * (s - 1)) - 1 ≠ 0 := by
    intro hz
    have hnorm : ‖Complex.exp ((a : ℂ) * (s - 1))‖ = Real.exp (((a : ℂ) * (s - 1)).re) :=
      Complex.norm_exp _
    rw [sub_eq_zero.mp hz, norm_one] at hnorm
    have hlt := Real.exp_lt_one_iff.mpr hre
    linarith
  exact mul_ne_zero (neg_ne_zero.mpr hs1) (pow_ne_zero 4 (div_ne_zero hexp ha1))

/-- Conditional zero exclusion step: if `ζ(s) * M_W(s) = L_W(s)` and `L_W(s) ≠ 0`,
    then `ζ(s) ≠ 0` (eliminating every potential zero in `1/2 < Re(s) < 1` once `M_W` is holomorphic). -/
theorem zeta_ne_zero_of_mellin_identity (zeta_s M_s L_s : ℂ)
    (hid : zeta_s * M_s = L_s) (hL : L_s ≠ 0) :
    zeta_s ≠ 0 := by
  intro hz
  rw [hz, zero_mul] at hid
  exact hL hid.symm

end PTATG.Mellin
