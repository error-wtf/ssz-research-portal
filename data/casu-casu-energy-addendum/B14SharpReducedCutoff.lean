import Mathlib
import A11BoundaryDecomposition
import A11RegularDoubleCancellation
import ClassicalMertensDVP
import FareyA11TailCancellation

/-!
# B14SharpReducedCutoff — Sharp Endpoint Reduced Cutoff `a = c / √2`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`
+ `A11RegularDoubleCancellation` + `ClassicalMertensDVP` + `FareyA11TailCancellation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms).

Improves the reduced-cutoff exponent from `a < c / 2` to the sharp endpoint `a ≤ c / √2`
using the lower bound `√(s² / 2 - a s - d) ≥ s / √2 - a / √2 - C₀ / s`:
- `sqrt_log_cutoff_lower`: sharp algebraic square-root lower bound.
- `elemT_sharp_reduced_cutoff_decomp`: from `MertensExpBound C_M c` and any `0 < a ≤ c / √2`,
  proves `|fareyA11Tail K_X X| ≤ C_0 * X ^ (-1 / 2)` for all `X ≥ 1`.
- `elemT_sharp_reduced_cutoff_uncond`: unconditional instantiation at the exact endpoint
  `a = c / √2` (via `ClassicalMertensDVP.exists_mertens_exp_bound`).
- `singular_tail_sharp_cutoff_uncond`: since `c / √2 < (c + c / 2) / √2`, the exact endpoint
  `a = c / √2` simultaneously controls `R_{K_X}^T`, `R_{K_X}^Q`, and `R_{K_X}^P` unconditionally
  on the `X ^ (-1 / 2)` scale.

**Honesty note:** Pushing the reduced cutoff to `a = c / √2` sharpens the constant in the
sub-polynomial factor `exp(-a √(log X))`, NOT to a power saving. It does NOT prove double
cancellation for `P_f` and does NOT bound the short signed sum `k ≤ K_X`.
Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B14SharpReducedCutoff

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

/-- Sharp lower bound for the square-root cutoff logarithm:
for any `a > 0` and `d : ℝ`, there exist `S₀ ≥ 1` and `C₀ ≥ 0` such that for all `s ≥ S₀`,
`0 ≤ s² / 2 - a * s - d` and `s / √2 - a / √2 - C₀ / s ≤ √(s² / 2 - a * s - d)`. -/
theorem sqrt_log_cutoff_lower {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃ S₀ C₀ : ℝ, 1 ≤ S₀ ∧ 0 ≤ C₀ ∧ ∀ s : ℝ, S₀ ≤ s →
      0 ≤ s ^ 2 / 2 - a * s - d ∧
      s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s ≤ Real.sqrt (s ^ 2 / 2 - a * s - d) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ge1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set C₀ : ℝ := Real.sqrt 2 * (|d| + a ^ 2 / 2 + 2)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  set S₀ : ℝ := max (2 * a + 2 * |d| + 2) (max (4 * a * C₀ + 2) (C₀ ^ 2 + 1))
  have hS₀_ge1 : 1 ≤ S₀ := le_trans (by linarith [abs_nonneg d]) (le_max_left _ _)
  refine ⟨S₀, C₀, hS₀_ge1, hC₀_nn, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans hS₀_ge1 hs
  have hs_pos : 0 < s := by linarith
  have hs_a : 2 * a + 2 * |d| + 2 ≤ s := le_trans (le_max_left _ _) hs
  have hs_b : 4 * a * C₀ + 2 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hs_c : C₀ ^ 2 + 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have harg_nn : 0 ≤ s ^ 2 / 2 - a * s - d := by
    have hd_le : d ≤ |d| := le_abs_self d
    have h1 : (2 * a + 2 * |d| + 2) * s ≤ s ^ 2 := by nlinarith
    have h2 : |d| ≤ |d| * s := by nlinarith [abs_nonneg d]
    nlinarith
  refine ⟨harg_nn, ?_⟩
  by_cases hlhs : s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s ≤ 0
  · exact le_trans hlhs (Real.sqrt_nonneg _)
  · push Not at hlhs
    have hsq_le : (s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s) ^ 2 ≤ s ^ 2 / 2 - a * s - d := by
      have hexp : (s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s) ^ 2 =
          s ^ 2 / 2 - a * s + a ^ 2 / 2 - 2 * C₀ / Real.sqrt 2 +
            2 * a * C₀ / (Real.sqrt 2 * s) + C₀ ^ 2 / s ^ 2 := by
        have h1 : (s / Real.sqrt 2 - a / Real.sqrt 2) ^ 2 =
            s ^ 2 / 2 - a * s + a ^ 2 / 2 := by
          have := hsq2_sq
          field_simp [hsq2_pos.ne']
          nlinarith [this]
        have h2 : (s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s) ^ 2 =
            (s / Real.sqrt 2 - a / Real.sqrt 2) ^ 2 -
              2 * (s / Real.sqrt 2 - a / Real.sqrt 2) * (C₀ / s) + (C₀ / s) ^ 2 := by ring
        rw [h2, h1]
        field_simp [hsq2_pos.ne', hs_pos.ne']
        ring
      rw [hexp]
      have ht1 : 2 * a * C₀ / (Real.sqrt 2 * s) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : s ≤ Real.sqrt 2 * s := by nlinarith
        nlinarith
      have ht2 : C₀ ^ 2 / s ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : s ≤ s ^ 2 := by nlinarith
        linarith
      have ht3 : 2 * C₀ / Real.sqrt 2 = 2 * |d| + a ^ 2 + 4 := by
        dsimp only [C₀]; field_simp [hsq2_pos.ne']; ring
      have hd_le : d ≤ |d| := le_abs_self d
      have hd_nn : 0 ≤ |d| := abs_nonneg d
      nlinarith [sq_nonneg a]
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hlhs.le] at this

/-- **Sharp reduced-cutoff tail bound** up to the exact endpoint `a ≤ c / √2`:
given `MertensExpBound C_M c` and any `0 < a ≤ c / √2`, there exists `C_0 > 0` such that
`|fareyA11Tail ⌊√X * exp (-a * √(log X))⌋₊ X| ≤ C_0 * X ^ (-1 / 2)` for all `X ≥ 1`. -/
theorem elemT_sharp_reduced_cutoff_decomp {C_M c a : ℝ} (hM : MertensExpBound C_M c)
    (ha0 : 0 < a) (ha : a ≤ c / Real.sqrt 2) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      let K_X := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
      |fareyA11Tail K_X X| ≤ C_0 * X ^ (-(1 : ℝ) / 2) := by
  have hCM : 0 ≤ C_M := hM.1
  have hc : 0 < c := hM.2.1
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨S₀, C₀, hS₀_ge1, hC₀_nn, hsqrt_lb⟩ := sqrt_log_cutoff_lower ha0 (Real.log 2)
  set S₁ : ℝ := max S₀ (2 * a + 4)
  have hS₁_ge1 : 1 ≤ S₁ := le_trans hS₀_ge1 (le_max_left _ _)
  set X₀ : ℝ := Real.exp (S₁ ^ 2)
  set K_exp : ℝ := Real.exp (c * a / Real.sqrt 2 + c * C₀)
  set C_big : ℝ := 8 * (16 * C_M + 2) * K_exp
  set M_triv : ℝ := 2 * (1 + Real.log (25 / 16))
  have hM_triv_nn : 0 ≤ M_triv := by
    dsimp only [M_triv]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  set C_0 : ℝ := max C_big (M_triv * Real.sqrt X₀ + 1)
  refine ⟨C_0, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hrpow_eq : X ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt X := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hX_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
  dsimp only
  set R : ℝ := Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))
  set K_X : ℕ := ⌊R⌋₊
  rw [hrpow_eq]
  by_cases hbig : X₀ ≤ X
  · set s : ℝ := Real.sqrt (Real.log X)
    have hlog_ge : S₁ ^ 2 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
    have hs_ge : S₁ ≤ s := by
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq (by linarith)] at this
    have hs_S₀ : S₀ ≤ s := le_trans (le_max_left _ _) hs_ge
    have hs_2a4 : 2 * a + 4 ≤ s := le_trans (le_max_right _ _) hs_ge
    have hs1 : 1 ≤ s := le_trans hS₁_ge1 hs_ge
    have hs_sq : s ^ 2 = Real.log X := Real.sq_sqrt (Real.log_nonneg hX)
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hR_eq : R = Real.exp (s ^ 2 / 2 - a * s) := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos, ← Real.exp_add]
      congr 1; linarith [hs_sq]
    have hR_ge2 : 2 ≤ R := by
      rw [hR_eq]
      have hge : Real.log 2 ≤ s ^ 2 / 2 - a * s := by nlinarith
      have := Real.exp_le_exp.mpr hge; rwa [Real.exp_log (by norm_num)] at this
    have hK_ge_half : R / 2 ≤ (K_X : ℝ) := by
      have := Nat.lt_floor_add_one R; linarith
    have hK_ge1 : 1 ≤ K_X := Nat.le_floor (by push_cast; linarith)
    have hlogK_ge : s ^ 2 / 2 - a * s - Real.log 2 ≤ Real.log (K_X : ℝ) := by
      have h1 : Real.log (R / 2) ≤ Real.log (K_X : ℝ) := Real.log_le_log (by linarith) hK_ge_half
      rw [hR_eq, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      exact h1
    have hsqK_lb : s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s ≤ Real.sqrt (Real.log (K_X : ℝ)) :=
      (hsqrt_lb s hs_S₀).2.trans (Real.sqrt_le_sqrt hlogK_ge)
    have hexp_bd : Real.exp (-c * Real.sqrt (Real.log (K_X : ℝ))) ≤
        K_exp * Real.exp (-a * s) := by
      dsimp only [K_exp]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -c * Real.sqrt (Real.log (K_X : ℝ)) ≤
          -c * (s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s) := by nlinarith
      have h2 : a * s ≤ (c / Real.sqrt 2) * s := mul_le_mul_of_nonneg_right ha (by linarith)
      have h3 : c * (C₀ / s) ≤ c * C₀ :=
        mul_le_mul_of_nonneg_left (div_le_self hC₀_nn hs1) hc.le
      linarith [show -c * (s / Real.sqrt 2 - a / Real.sqrt 2 - C₀ / s) =
        -(c / Real.sqrt 2) * s + c * a / Real.sqrt 2 + c * (C₀ / s) by ring]
    have htail := fareyA11Tail_saved_bound hM hK_ge1 hX
    calc |fareyA11Tail K_X X|
        ≤ 4 * (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log (K_X : ℝ))) / (K_X : ℝ) := htail
      _ ≤ 4 * (16 * C_M + 2) * (K_exp * Real.exp (-a * s)) / (R / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) (by linarith) hK_ge_half
      _ = C_big * (1 / Real.sqrt X) := by
          dsimp only [C_big, R, s]
          have he_ne : Real.exp (-a * Real.sqrt (Real.log X)) ≠ 0 := (Real.exp_pos _).ne'
          have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
          field_simp [he_ne, hs_ne]; ring
      _ ≤ C_0 * (1 / Real.sqrt X) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hbig
    have htriv := abs_fareyA11Tail_le_triv K_X hX_pos
    have hsq_le : Real.sqrt X ≤ Real.sqrt X₀ := Real.sqrt_le_sqrt hbig.le
    refine htriv.trans ?_
    rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hX_pos)]
    calc M_triv * Real.sqrt X ≤ M_triv * Real.sqrt X₀ :=
          mul_le_mul_of_nonneg_left hsq_le hM_triv_nn
      _ ≤ M_triv * Real.sqrt X₀ + 1 := by linarith
      _ ≤ C_0 := le_max_right _ _

/-- **Unconditional sharp reduced-cutoff bound** at the exact endpoint `a = c / √2`. -/
theorem elemT_sharp_reduced_cutoff_uncond :
    ∃ c C_0 : ℝ, 0 < c ∧ 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      let K_X := ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊
      |fareyA11Tail K_X X| ≤ C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  have ha0 : 0 < c / Real.sqrt 2 := div_pos hc (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨C_0, hC0, hbnd⟩ := elemT_sharp_reduced_cutoff_decomp hM ha0 le_rfl
  exact ⟨c, C_0, hc, hC0, hbnd⟩

/-- **Unconditional sharp common reduced-cutoff bound for all three channels**
`R_{K_X}^T`, `R_{K_X}^Q`, and `R_{K_X}^P` at the exact endpoint `a = c / √2`
(using `c₁ = c`, `c₂ = c / 2`, so `c / √2 < (3c / 2) / √2` holds for `R_{K_X}^Q`).

Note: The bound on `R_{K_X}^P` is obtained from `R_K^P = R_K^T - R_K^Q` and does NOT prove
stronger double cancellation for `P_f` or bound the short signed sum `k ≤ K_X`. -/
theorem singular_tail_sharp_cutoff_uncond :
    ∃ c C_T C_Q C_P : ℝ, 0 < c ∧ 0 < C_T ∧ 0 < C_Q ∧ 0 < C_P ∧
      ∀ X : ℝ, 1 ≤ X →
        let K_X := ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊
        |fareyA11Tail K_X X| ≤ C_T * X ^ (-(1 : ℝ) / 2) ∧
        |fareyA11Tail_reg K_X X| ≤ C_Q * X ^ (-(1 : ℝ) / 2) ∧
        |fareyA11Tail_rand K_X X| ≤ C_P * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha0 : 0 < c / Real.sqrt 2 := div_pos hc hsq2_pos
  have ha_lt_reg : c / Real.sqrt 2 < (c + c / 2) / Real.sqrt 2 :=
    div_lt_div_of_pos_right (by linarith) hsq2_pos
  obtain ⟨C_T, hCT_pos, hT_all⟩ := elemT_sharp_reduced_cutoff_decomp hM ha0 le_rfl
  obtain ⟨C_Q, hCQ_pos, hQ_all⟩ := fareyA11Tail_reg_reduced_cutoff hM hc le_rfl
    (by linarith : 0 < c / 2) (by linarith : c / 2 < c) ha0 ha_lt_reg
  refine ⟨c, C_T, C_Q, C_T + C_Q, hc, hCT_pos, hCQ_pos, by positivity, fun X hX => ?_⟩
  have hT := hT_all X hX
  have hQ := hQ_all X hX
  have hP : |fareyA11Tail_rand
        ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊ X| ≤
      (C_T + C_Q) * X ^ (-(1 : ℝ) / 2) := by
    have heq : fareyA11Tail_rand
          ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊ X =
        fareyA11Tail
          ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊ X -
        fareyA11Tail_reg
          ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊ X := by
      linarith [fareyA11Tail_eq_rand_add_reg
        ⌊Real.sqrt X * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log X))⌋₊ (by linarith : 0 < X)]
    rw [heq]
    calc |fareyA11Tail _ X - fareyA11Tail_reg _ X|
        ≤ |fareyA11Tail _ X| + |fareyA11Tail_reg _ X| := abs_sub _ _
      _ ≤ C_T * X ^ (-(1 : ℝ) / 2) + C_Q * X ^ (-(1 : ℝ) / 2) := add_le_add hT hQ
      _ = (C_T + C_Q) * X ^ (-(1 : ℝ) / 2) := by ring
  exact ⟨hT, hQ, hP⟩

end CasuCasu.B14SharpReducedCutoff
