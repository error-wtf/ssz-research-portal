import Mathlib
import A11BoundaryDecomposition
import A11RegularDoubleCancellation
import ClassicalMertensDVP
import FareyA11TailCancellation

/-!
# B14SingularTailClosure — Common Reduced-Cutoff Closure for `R_{K_X}^T`, `R_{K_X}^Q`, `R_{K_X}^P`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`
+ `A11RegularDoubleCancellation` + `ClassicalMertensDVP` + `FareyA11TailCancellation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms, ZERO `MertensExpBound` theorem parameters).

Formalizes:
- `fareyA11Tail_eq_rand_add_reg_uncond`: re-export of `R_K^T(X) = R_K^P(X) + R_K^Q(X)`.
- `singular_tail_common_reduced_cutoff_uncond`: using `ClassicalMertensDVP.exists_mertens_exp_bound`,
  exhibits constants `a, C_T, C_Q, C_P > 0` such that for all `X ≥ 1`, with
  `K_X := ⌊√X * exp (-a * √(log X))⌋₊`, all three tail channels satisfy the `X ^ (-1/2)` bound:
  `|R_{K_X}^T(X)| ≤ C_T X^(-1/2)`, `|R_{K_X}^Q(X)| ≤ C_Q X^(-1/2)`, `|R_{K_X}^P(X)| ≤ C_P X^(-1/2)`.

**Honesty note:** This closes the singular boundary tail `R_{K_X}^P` purely by subtraction
`R_K^P = R_K^T - R_K^Q` at a common reduced cutoff `K_X = ⌊√X * exp (-a * √(log X))⌋₊`.
It does NOT prove stronger double cancellation for `P_f` (of the form `exp(-c₁ √(log K) - c₂ √(log (X/K))) / K`),
and it does NOT bound the remaining short signed sum `k ≤ K_X`.
Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B14SingularTailClosure

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11TailCancellation
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.A11RegularDoubleCancellation
open CasuCasu.ClassicalMertensDVP
open RH.A11.Elem

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : 1 ≤ M
  · have htel : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htel M hM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · have h0 : M = 0 := by omega
    subst h0; simp

private lemma abs_fareyA11Tail_le_triv (K : ℕ) {X : ℝ} (hX : 0 < X) :
    |fareyA11Tail K X| ≤ 2 * (1 + Real.log (25 / 16)) := by
  have hM_nn : 0 ≤ 1 + Real.log (25 / 16) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  unfold fareyA11Tail
  calc |∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))|
      ≤ ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, |((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          exact_mod_cast this
        rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _))
          (abs_elemTf_le (div_pos hX hk_pos)) (abs_nonneg _) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg (by positivity) hM_nn
        intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    _ = (∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, 1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (1 + Real.log (25 / 16)) :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two _) hM_nn

/-- Unconditional decomposition of the A11 tail into its boundary and regular components
(`0 < X`): `R_K^T(X) = R_K^P(X) + R_K^Q(X)`. -/
theorem fareyA11Tail_eq_rand_add_reg_uncond (K : ℕ) {X : ℝ} (hX : 0 < X) :
    fareyA11Tail K X = fareyA11Tail_rand K X + fareyA11Tail_reg K X :=
  fareyA11Tail_eq_rand_add_reg K hX

/-- **Unconditional common reduced-cutoff closure for all three tail channels**:
there exist `a, C_T, C_Q, C_P > 0` such that for all `X ≥ 1`, letting
`K_X := ⌊√X * exp (-a * √(log X))⌋₊`,
`|R_{K_X}^T(X)| ≤ C_T X^(-1/2)`, `|R_{K_X}^Q(X)| ≤ C_Q X^(-1/2)`, and
`|R_{K_X}^P(X)| ≤ C_P X^(-1/2)`.

Note: The bound for `R_{K_X}^P` is obtained by subtraction `R_K^P = R_K^T - R_K^Q` at the
common reduced cutoff `K_X`; this does NOT establish stronger double cancellation for `P_f`
and does NOT bound the short signed sum `k ≤ K_X`. -/
theorem singular_tail_common_reduced_cutoff_uncond :
    ∃ a C_T C_Q C_P : ℝ, 0 < a ∧ 0 < C_T ∧ 0 < C_Q ∧ 0 < C_P ∧
      ∀ X : ℝ, 1 ≤ X →
        let K_X := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
        |fareyA11Tail K_X X| ≤ C_T * X ^ (-(1 : ℝ) / 2) ∧
        |fareyA11Tail_reg K_X X| ≤ C_Q * X ^ (-(1 : ℝ) / 2) ∧
        |fareyA11Tail_rand K_X X| ≤ C_P * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hCM : 0 ≤ C_M := hM.1
  have hc : 0 < c := hM.2.1
  set a : ℝ := c / 4
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha_lt_half : a < c / 2 := by dsimp only [a]; linarith
  have ha_lt_reg : a < (c + c / 2) / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    dsimp only [a]; nlinarith
  obtain ⟨X0, hX0_ge1, hT_big⟩ := elemT_reduced_cutoff_decomp hM ha0 ha_lt_half
  obtain ⟨C_Q, hCQ_pos, hQ_all⟩ := fareyA11Tail_reg_reduced_cutoff hM hc le_rfl
    (by linarith : 0 < c / 2) (by linarith : c / 2 < c) ha0 ha_lt_reg
  set M_triv : ℝ := 2 * (1 + Real.log (25 / 16))
  have hM_triv_nn : 0 ≤ M_triv := by
    dsimp only [M_triv]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  set C_T : ℝ := max (8 * (16 * C_M + 2)) (M_triv * Real.sqrt X0 + 1)
  have hCT_pos : 0 < C_T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_P : ℝ := C_T + C_Q
  have hCP_pos : 0 < C_P := by positivity
  refine ⟨a, C_T, C_Q, C_P, ha0, hCT_pos, hCQ_pos, hCP_pos, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hrpow_eq : X ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt X := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hX_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
  dsimp only
  set K_X : ℕ := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
  have hT_bd : |fareyA11Tail K_X X| ≤ C_T * X ^ (-(1 : ℝ) / 2) := by
    rw [hrpow_eq]
    by_cases hbig : X0 ≤ X
    · have hK_le : K_X ≤ ⌊eC * X⌋₊ := Nat.floor_mono (by
        have hexp1 : Real.exp (-a * Real.sqrt (Real.log X)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])
        have hsq : Real.sqrt X ≤ X := by
          have := Real.sqrt_le_sqrt (by nlinarith : X ≤ X ^ 2)
          rwa [Real.sqrt_sq hX_pos.le] at this
        have heC : (1 : ℝ) ≤ eC := by unfold eC; norm_num
        nlinarith [Real.sqrt_nonneg X])
      have h1 := hT_big X hbig
      dsimp only at h1
      rw [elemT_eq_short_add_tail hX_pos hK_le, add_sub_cancel_left] at h1
      calc |fareyA11Tail K_X X|
          ≤ 8 * (16 * C_M + 2) / Real.sqrt X := h1
        _ = (8 * (16 * C_M + 2)) * (1 / Real.sqrt X) := by ring
        _ ≤ C_T * (1 / Real.sqrt X) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hbig
      have htriv := abs_fareyA11Tail_le_triv K_X hX_pos
      have hsq_le : Real.sqrt X ≤ Real.sqrt X0 := Real.sqrt_le_sqrt hbig.le
      refine htriv.trans ?_
      rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hX_pos)]
      calc M_triv * Real.sqrt X ≤ M_triv * Real.sqrt X0 :=
            mul_le_mul_of_nonneg_left hsq_le hM_triv_nn
        _ ≤ M_triv * Real.sqrt X0 + 1 := by linarith
        _ ≤ C_T := le_max_right _ _
  have hQ_bd : |fareyA11Tail_reg K_X X| ≤ C_Q * X ^ (-(1 : ℝ) / 2) := hQ_all X hX
  have hP_bd : |fareyA11Tail_rand K_X X| ≤ C_P * X ^ (-(1 : ℝ) / 2) := by
    have heq : fareyA11Tail_rand K_X X = fareyA11Tail K_X X - fareyA11Tail_reg K_X X := by
      linarith [fareyA11Tail_eq_rand_add_reg_uncond K_X hX_pos]
    rw [heq]
    calc |fareyA11Tail K_X X - fareyA11Tail_reg K_X X|
        ≤ |fareyA11Tail K_X X| + |fareyA11Tail_reg K_X X| := abs_sub _ _
      _ ≤ C_T * X ^ (-(1 : ℝ) / 2) + C_Q * X ^ (-(1 : ℝ) / 2) := add_le_add hT_bd hQ_bd
      _ = C_P * X ^ (-(1 : ℝ) / 2) := by dsimp only [C_P]; ring
  exact ⟨hT_bd, hQ_bd, hP_bd⟩

end CasuCasu.B14SingularTailClosure
