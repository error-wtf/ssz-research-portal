import Mathlib
import A11BoundaryDecomposition

/-!
# B14DirectedSecondDifference — Exact Directed Second-Difference Form of `elemPf`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms).

Formalizes the exact logarithmic-coordinate second-difference representation of the boundary
component `elemPf`:
- Step size `aStep := Real.log (5 / 4)` with `eB / eA = 5 / 4` and `eC / eB = 5 / 4`.
- Log-normalized Farey prefix sum `logNormF x := Real.exp (-x) * fareyFLt (Real.exp x)`.
- Forward difference operators `diffFwd` and `diffFwd2`.
- Exact identities `elemPf_exp_eq_second_diff` and `elemPf_eq_neg_second_diff`:
  `elemPf X = -diffFwd2 aStep logNormF (Real.log X + Real.log eA)` for all `0 < X`.
- Exact short signed sum identity `short_signed_sum_eq_neg_second_diff`:
  `∑ k ∈ Icc 1 K, (μ k / k^2) * elemPf (X / k) = - ∑ k ∈ Icc 1 K, (μ k / k^2) * diffFwd2 aStep logNormF (log X - log k + log eA)`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B14DirectedSecondDifference

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.A11BoundaryDecomposition
open RH.A11.Elem

/-- Logarithmic step size `log (5 / 4)` separating the A11 window knots `eA`, `eB`, `eC`. -/
noncomputable def aStep : ℝ := Real.log (5 / 4)

/-- Positivity of the logarithmic step size `aStep`. -/
theorem aStep_pos : 0 < aStep := Real.log_pos (by norm_num)

/-- Log-normalized strict prefix sum of the multiplicative Farey kernel:
`logNormF x = e^{-x} * fareyFLt (e^x)`. -/
noncomputable def logNormF (x : ℝ) : ℝ :=
  Real.exp (-x) * fareyFLt (Real.exp x)

/-- Forward difference operator with step `a`: `(diffFwd a g) y = g (y + a) - g y`. -/
def diffFwd (a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  g (y + a) - g y

/-- Forward second difference operator with step `a`:
`(diffFwd2 a g) y = diffFwd a (diffFwd a g) y`. -/
def diffFwd2 (a : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  diffFwd a (diffFwd a g) y

/-- Expanded formula for the forward second difference. -/
theorem diffFwd2_apply (a : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    diffFwd2 a g y = g (y + 2 * a) - 2 * g (y + a) + g y := by
  unfold diffFwd2 diffFwd
  have h : y + a + a = y + 2 * a := by ring
  rw [h]
  ring

/-- First ratio identity for the A11 window knots: `eB / eA = 5 / 4`. -/
theorem eB_div_eA : eB / eA = 5 / 4 := by
  unfold eB eA; norm_num

/-- Second ratio identity for the A11 window knots: `eC / eB = 5 / 4`. -/
theorem eC_div_eB : eC / eB = 5 / 4 := by
  unfold eC eB; norm_num

private lemma logNormF_eq_div (x : ℝ) :
    logNormF x = fareyFLt (Real.exp x) / Real.exp x := by
  unfold logNormF
  rw [Real.exp_neg, div_eq_inv_mul]

/-- Exact directed second-difference identity for `elemPf` in logarithmic coordinates (`x : ℝ`):
`elemPf (exp x) = -diffFwd2 aStep logNormF (x + log eA)`. -/
theorem elemPf_exp_eq_second_diff (x : ℝ) :
    elemPf (Real.exp x) = -diffFwd2 aStep logNormF (x + Real.log eA) := by
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have heA : Real.exp (x + Real.log eA) = eA * Real.exp x := by
    rw [Real.exp_add, Real.exp_log eA_pos, mul_comm]
  have heB : Real.exp (x + Real.log eA + aStep) = eB * Real.exp x := by
    unfold aStep
    rw [Real.exp_add, heA, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
    have hmul : eA * (5 / 4 : ℝ) = eB := by
      have := eB_div_eA
      rw [div_eq_iff eA_pos.ne'] at this
      linarith
    calc eA * Real.exp x * (5 / 4) = eA * (5 / 4) * Real.exp x := by ring
      _ = eB * Real.exp x := by rw [hmul]
  have heC : Real.exp (x + Real.log eA + 2 * aStep) = eC * Real.exp x := by
    have harg : x + Real.log eA + 2 * aStep = (x + Real.log eA + aStep) + aStep := by ring
    rw [harg, Real.exp_add, heB]
    unfold aStep
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
    have hmul : eB * (5 / 4 : ℝ) = eC := by
      have := eC_div_eB
      rw [div_eq_iff eB_pos.ne'] at this
      linarith
    calc eB * Real.exp x * (5 / 4) = eB * (5 / 4) * Real.exp x := by ring
      _ = eC * Real.exp x := by rw [hmul]
  unfold elemPf
  rw [ite_eq_right (not_le_of_gt hpos), diffFwd2_apply,
      logNormF_eq_div, logNormF_eq_div, logNormF_eq_div,
      heA, heB, heC]
  ring

/-- Exact directed second-difference identity for `elemPf X` (`0 < X`):
`elemPf X = -diffFwd2 aStep logNormF (log X + log eA)`. -/
theorem elemPf_eq_neg_second_diff {X : ℝ} (hX : 0 < X) :
    elemPf X = -diffFwd2 aStep logNormF (Real.log X + Real.log eA) := by
  have h := elemPf_exp_eq_second_diff (Real.log X)
  rwa [Real.exp_log hX] at h

/-- Exact directed second-difference representation of the short signed boundary sum (`0 < X`):
`∑_{1 ≤ k ≤ K} (μ(k)/k²) * elemPf(X/k) = - ∑_{1 ≤ k ≤ K} (μ(k)/k²) * diffFwd2 aStep logNormF (log X - log k + log eA)`. -/
theorem short_signed_sum_eq_neg_second_diff (K : ℕ) {X : ℝ} (hX : 0 < X) :
    (∑ k ∈ Finset.Icc 1 K, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))) =
      - ∑ k ∈ Finset.Icc 1 K,
        ((μ k : ℝ) / (k : ℝ) ^ 2) *
          diffFwd2 aStep logNormF (Real.log X - Real.log (k : ℝ) + Real.log eA) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [elemPf_eq_neg_second_diff (div_pos hX hk_pos), Real.log_div hX.ne' hk_pos.ne']
  ring

end CasuCasu.B14DirectedSecondDifference
