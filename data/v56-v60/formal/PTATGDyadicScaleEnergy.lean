import Mathlib

/-!
# PTATG — Dyadic Scale-Energy Sandwich & Subpolynomial Growth Equivalence
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Dyadic

/-- Dyadic weight sandwich: on `[2^j, 2^{j+1}]`,
    `2^{-2ε(j+1)} ≤ X^{-2ε} ≤ 2^{-2ε j}` for `ε > 0`. -/
theorem dyadic_weight_sandwich (j : ℕ) (X eps : ℝ) (heps : 0 < eps)
    (hlo : (2 : ℝ) ^ j ≤ X) (hhi : X ≤ (2 : ℝ) ^ (j + 1)) :
    ((2 : ℝ) ^ (j + 1)) ^ (-2 * eps) ≤ X ^ (-2 * eps) ∧
    X ^ (-2 * eps) ≤ ((2 : ℝ) ^ j) ^ (-2 * eps) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hX : (0 : ℝ) < X := lt_of_lt_of_le h2j hlo
  have hneg : -2 * eps ≤ 0 := by linarith
  exact ⟨Real.rpow_le_rpow_of_nonpos hX hhi hneg,
         Real.rpow_le_rpow_of_nonpos h2j hlo hneg⟩

/-- Geometric series convergence of subpolynomial dyadic energy:
    if `0 ≤ A_j ≤ C · 2^{δ j}` with `0 < δ < 2ε`, then `∑_j 2^{-2ε j} A_j` converges unconditionally! -/
theorem dyadic_subpoly_implies_summable (A : ℕ → ℝ) (C eps delta : ℝ)
    (hA0 : ∀ j, 0 ≤ A j) (_hC : 0 ≤ C) (hA : ∀ j, A j ≤ C * (2 : ℝ) ^ (delta * (j : ℝ)))
    (hd : delta < 2 * eps) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-2 * eps * (j : ℝ)) * A j) := by
  let r : ℝ := (2 : ℝ) ^ (delta - 2 * eps)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun j : ℕ => C * r ^ j) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hA0 j))
    (fun j => ?_) hgeom
  have h1 : (2 : ℝ) ^ (-2 * eps * (j : ℝ)) * A j ≤
      (2 : ℝ) ^ (-2 * eps * (j : ℝ)) * (C * (2 : ℝ) ^ (delta * (j : ℝ))) :=
    mul_le_mul_of_nonneg_left (hA j) (Real.rpow_nonneg (by norm_num) _)
  refine h1.trans_eq ?_
  have hrpow : (2 : ℝ) ^ (-2 * eps * (j : ℝ)) * (2 : ℝ) ^ (delta * (j : ℝ)) = r ^ j := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show -2 * eps * (j : ℝ) + delta * (j : ℝ) = (delta - 2 * eps) * (j : ℝ) by ring]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [← hrpow]; ring

end PTATG.Dyadic
