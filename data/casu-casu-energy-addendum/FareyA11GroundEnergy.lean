import Mathlib
import FareyA11WindowEnergy

/-!
# FareyA11GroundEnergy — Ground Energy Lower Bound & Asymptotic for the A11 Farey Window

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11WindowEnergy`
(and transitive dependencies `SawtoothFareyGram`, `FareyScaleDecomposition`,
`FareyA11Transfer`, `ElementaryMellinKernel`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- Reusable Abel summation estimates `sum_jordanTotient2_div_fourth_Ioc_approx`,
  `sum_jordanTotient2_div_fourth_Ico_approx`, and `sum_jordanTotient2_div_fourth_Ioo_approx`
  for `∑ J₂(k) / k⁴` over discrete and scaled intervals.
- Ground energy `fareyA11GroundEnergy X` arising from the single-term (`n = 1`) regime
  `eA * X ≤ k < eC * X`, where `elemTf (X / k) ^ 2 = 1` (`fareyA11GroundEnergy_eq_window_term`).
- Lower bound `fareyA11GroundEnergy_le_fareyWindowEnergy`: for all `1 ≤ X`,
  `fareyA11GroundEnergy X ≤ fareyWindowEnergy X`.
- Constant identity `ground_energy_const`: `(1 / 12) * (1 / eA - 1 / eC) = 1 / 40`.
- Asymptotic `fareyA11GroundEnergy_asymptotic`:
  `∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → |X * fareyA11GroundEnergy X - 1 / (40 * (riemannZeta 3).re)| ≤ C / X`.
- Limit `fareyA11GroundEnergy_tendsto`:
  `Filter.Tendsto (fun X : ℝ => X * fareyA11GroundEnergy X) Filter.atTop (nhds (1 / (40 * (riemannZeta 3).re)))`.
-/

open scoped BigOperators
open Finset Real Filter Topology

set_option autoImplicit false

namespace CasuCasu.FareyA11GroundEnergy

open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11WindowEnergy
open RH.A11.Elem

/-- Helper: `0 < (riemannZeta 3).re`. -/
theorem re_zeta_three_pos : 0 < (riemannZeta 3).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
  have hreal : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, inv_pow, one_div]; norm_cast
  have hsumC : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) := by
    refine Summable.of_norm (hreal.congr fun n => ?_)
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    norm_cast; simp [inv_pow]
  have hre := Complex.reCLM.hasSum hsumC.hasSum
  have hval : Complex.reCLM (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) =
      (riemannZeta 3).re := by
    have hz' : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = riemannZeta 3 := by
      rw [hz]; exact tsum_congr fun n => by push_cast; rfl
    rw [hz']; rfl
  rw [hval] at hre
  have hterm : ∀ n : ℕ,
      Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
    intro n
    rw [Complex.reCLM_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        show (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 3 = ((((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) by
          push_cast; simp [inv_pow], Complex.ofReal_re]
  have hhs := hre.congr_fun fun n => (hterm n).symm
  calc (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by norm_num
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := hhs.summable.le_tsum 0 fun _ _ => by positivity
    _ = (riemannZeta 3).re := hhs.tsum_eq

/-- Helper: `0 ≤ jordanTotient2 k / k⁴ ≤ 1 / k²` for `k ≥ 1`. -/
theorem jordanTotient2_div_fourth_le_inv_sq {k : ℕ} (hk : 1 ≤ k) :
    (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hprod_le : (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) ≤ 1 := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p T hpT ih =>
        intro hpr
        rw [Finset.prod_insert hpT]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (hpr p (Finset.mem_insert_self p T)).two_le
        have h1_nn : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
          have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        have h1_le : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by
          linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
        have hT := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
        calc (1 - 1 / (p : ℝ) ^ 2) * ∏ q ∈ T, (1 - 1 / (q : ℝ) ^ 2)
            ≤ (1 - 1 / (p : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hT h1_nn
          _ ≤ 1 := by linarith
    exact haux k.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  have hj_le : (jordanTotient2 k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [jordanTotient2_eq_prod hk]
    exact mul_le_of_le_one_right (sq_nonneg _) hprod_le
  calc (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4
      ≤ (k : ℝ) ^ 2 / (k : ℝ) ^ 4 := div_le_div_of_nonneg_right hj_le (by positivity)
    _ = 1 / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']

/-- Helper: two-sided telescoping bounds for `∑_{M < k ≤ N} 1 / k²` (`1 ≤ M ≤ N`). -/
private lemma sum_inv_sq_Ioc_bounds {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    1 / ((M + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      1 / (M : ℝ) - 1 / (N : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ r hr ihr =>
    have hsplit : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    have hhi : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
      rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
        push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    have hlo : 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
      rw [show 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) =
          1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) by
        push_cast; field_simp [hr1_pos.ne', hr2_pos.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    exact ⟨by linarith [ihr.1, hlo], by linarith [ihr.2, hhi]⟩

/-- Helper: comparison of `∑_{M < k ≤ N} 1 / k²` with `1 / M - 1 / N` for `1 ≤ M ≤ N`. -/
private lemma sum_inv_sq_Ioc_approx {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |(∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2) - (1 / (M : ℝ) - 1 / (N : ℝ))| ≤
      1 / (M : ℝ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := sum_inv_sq_Ioc_bounds hM hMN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans hM hMN)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hdiff : (1 / (M : ℝ) - 1 / (N : ℝ)) - (1 / ((M + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) ≤
      1 / (M : ℝ) ^ 2 := by
    have h1 : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) = 1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hM_pos.ne', hM1_pos.ne']; ring
    have h2 : 0 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      have : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hN_pos (by push_cast; linarith)
      linarith
    have h3 : 1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) ≤ 1 / (M : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reusable Abel summation asymptotic for `∑_{M < k ≤ N} J₂(k) / k⁴` for all `1 ≤ M ≤ N`. -/
theorem sum_jordanTotient2_div_fourth_Ioc_approx {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |(∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
      (1 / (riemannZeta 3).re) * (1 / (M : ℝ) - 1 / (N : ℝ))| ≤
      (1 / (riemannZeta 3).re + 6) / (M : ℝ) ^ 2 := by
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let A : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2
  let R : ℕ → ℝ := fun m => A m - (m : ℝ) / (riemannZeta 3).re
  have hR_le : ∀ m : ℕ, |R m| ≤ 3 := fun m => by
    cases m with
    | zero => simp [R, A]
    | succ r => exact sum_jordanTotient2_div_sq_approx (Nat.succ_pos r)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 - 1 / (riemannZeta 3).re = R k - R (k - 1) := by
    intro k hk
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hA : A k - A (k - 1) = (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 := by
      dsimp only [A]
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    dsimp only [R]
    have hcast : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [← hA]
    have hmul : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := hcast
    field_simp [hz_pos.ne', hk_ne]
    nlinarith [hmul]
  have hsplit_err :
      (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Ioc M N, (R k - R (k - 1)) / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [← hstep k hk1]; field_simp [hk_ne]
  have habp_err : |∑ k ∈ Finset.Ioc M N, (R k - R (k - 1)) / (k : ℝ) ^ 2| ≤ 6 / (M : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp; positivity
    · have habp : ∀ m : ℕ, M + 1 ≤ m →
          (∑ k ∈ Finset.Ioc M m, (R k - R (k - 1)) / (k : ℝ) ^ 2) =
            R m / (m : ℝ) ^ 2 - R M / ((M + 1 : ℕ) : ℝ) ^ 2 +
            ∑ k ∈ Finset.Ico (M + 1) m,
              R k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have h1 : Finset.Ioc M (M + 1) = {M + 1} := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have h2 : Finset.Ico (M + 1) (M + 1) = ∅ := by simp
          rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]; ring
        | succ r hr ihr =>
          have hs1 : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hs2 : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hs1, Finset.sum_insert (by simp), ihr, hs2,
              Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.add_sub_cancel]
          ring
      have htel : ∀ m : ℕ, M + 1 ≤ m →
          (∑ k ∈ Finset.Ico (M + 1) m, (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
            1 / ((M + 1 : ℕ) : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hs : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ihr]; ring
      rw [habp N hlt]
      have hsum_abs :
          |∑ k ∈ Finset.Ico (M + 1) N, R k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| ≤
          3 * (1 / ((M + 1 : ℕ) : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2) := by
        rw [← htel N hlt, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk1 : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Ico.mp hk).1; omega : 0 < k)
        have hdiff_nn : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          linarith
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hR_le k) hdiff_nn
      have hb1 : |R N / (N : ℝ) ^ 2| ≤ 3 / (N : ℝ) ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg (N : ℝ))]
        exact div_le_div_of_nonneg_right (hR_le N) (sq_nonneg _)
      have hb2 : |R M / ((M + 1 : ℕ) : ℝ) ^ 2| ≤ 3 / ((M + 1 : ℕ) : ℝ) ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg ((M + 1 : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right (hR_le M) (sq_nonneg _)
      have hM1_le : 6 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 6 / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
      calc |R N / (N : ℝ) ^ 2 - R M / ((M + 1 : ℕ) : ℝ) ^ 2 +
              ∑ k ∈ Finset.Ico (M + 1) N, R k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)|
          ≤ |R N / (N : ℝ) ^ 2 - R M / ((M + 1 : ℕ) : ℝ) ^ 2| +
              |∑ k ∈ Finset.Ico (M + 1) N, R k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| :=
            abs_add_le _ _
        _ ≤ (|R N / (N : ℝ) ^ 2| + |R M / ((M + 1 : ℕ) : ℝ) ^ 2|) +
              3 * (1 / ((M + 1 : ℕ) : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2) :=
            add_le_add (abs_sub _ _) hsum_abs
        _ ≤ (3 / (N : ℝ) ^ 2 + 3 / ((M + 1 : ℕ) : ℝ) ^ 2) +
              3 * (1 / ((M + 1 : ℕ) : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2) := by linarith
        _ = 6 / ((M + 1 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 6 / (M : ℝ) ^ 2 := hM1_le
  have hmain := sum_inv_sq_Ioc_approx hM hMN
  have htri :
      (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (1 / (M : ℝ) - 1 / (N : ℝ)) =
      ((∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (1 / (riemannZeta 3).re) * (∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2)) +
      (1 / (riemannZeta 3).re) *
          ((∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2) - (1 / (M : ℝ) - 1 / (N : ℝ))) := by ring
  rw [htri]
  calc _ ≤ |∑ k ∈ Finset.Ioc M N, (R k - R (k - 1)) / (k : ℝ) ^ 2| +
            |(1 / (riemannZeta 3).re) *
              ((∑ k ∈ Finset.Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2) - (1 / (M : ℝ) - 1 / (N : ℝ)))| := by
          rw [← hsplit_err]; exact abs_add_le _ _
    _ ≤ 6 / (M : ℝ) ^ 2 + (1 / (riemannZeta 3).re) * (1 / (M : ℝ) ^ 2) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (riemannZeta 3).re)]
          exact add_le_add habp_err (mul_le_mul_of_nonneg_left hmain (by positivity))
    _ = (1 / (riemannZeta 3).re + 6) / (M : ℝ) ^ 2 := by ring

/-- Scaled-interval Abel asymptotic for `∑_{a * X < k < b * X} J₂(k) / k⁴` (`0 < a < b`). -/
theorem sum_jordanTotient2_div_fourth_Ioo_approx {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |X * (∑ k ∈ (Finset.Icc 1 ⌊b * X⌋₊).filter (fun k : ℕ => a * X < (k : ℝ) ∧ (k : ℝ) < b * X),
              (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (1 / a - 1 / b)| ≤ C / X := by
  have hb : 0 < b := lt_trans ha hab
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  let C_big : ℝ := (4 * (1 / (riemannZeta 3).re + 6) + 4 * (1 / (riemannZeta 3).re) + 4) / a ^ 2
  let C_small : ℝ := (2 / a) * (2 * (2 / a) + (1 / (riemannZeta 3).re) * (1 / a))
  refine ⟨max C_big C_small, le_trans (by positivity : 0 ≤ C_big) (le_max_left _ _), ?_⟩
  intro X hX
  have hX_pos : 0 < X := by linarith
  by_cases hlarge : 2 ≤ a * X
  · set M : ℕ := ⌊a * X⌋₊
    set N : ℕ := ⌊b * X⌋₊
    have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
    have hMN : M ≤ N := Nat.floor_mono (by nlinarith)
    have habX : a * X < b * X := by nlinarith
    have hM_lo : a * X / 2 ≤ (M : ℝ) := by
      have hlt : a * X < (M : ℝ) + 1 := Nat.lt_floor_add_one (a * X)
      linarith
    have hM_hi : (M : ℝ) ≤ a * X := Nat.floor_le (by positivity)
    have hN_lo : b * X / 2 ≤ (N : ℝ) := by
      have hlt : b * X < (N : ℝ) + 1 := Nat.lt_floor_add_one (b * X)
      have hbX : 2 ≤ b * X := by linarith
      linarith
    have hN_hi : (N : ℝ) ≤ b * X := Nat.floor_le (by positivity)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    set S_oo := (Finset.Icc 1 N).filter (fun k : ℕ => a * X < (k : ℝ) ∧ (k : ℝ) < b * X)
    have hsub : S_oo ⊆ Finset.Ioc M N := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, hlo, _⟩
      exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hlo, (Finset.mem_Icc.mp hkI).2⟩
    have hsdiff : Finset.Ioc M N \ S_oo ⊆ {N} := by
      intro k hk
      rcases Finset.mem_sdiff.mp hk with ⟨hkI, hnot⟩
      rcases Finset.mem_Ioc.mp hkI with ⟨hkM, hkN⟩
      have hk_gt : a * X < (k : ℝ) := by
        have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkM
        linarith [Nat.lt_floor_add_one (a * X)]
      have hk_ge_b : b * X ≤ (k : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hkN⟩, hk_gt, hlt⟩)
      have hk_eq : k = N := by
        by_contra hne
        have : k + 1 ≤ N := by omega
        have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      exact Finset.mem_singleton.mpr hk_eq
    have hdiff_sum :
        |(∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)| ≤
        4 / (a * X) ^ 2 := by
      have heq : (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) =
          ∑ k ∈ Finset.Ioc M N \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 := by
        have hun := Finset.sum_sdiff hsub (f := fun k => (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)
        linarith
      rw [abs_sub_comm, heq, abs_of_nonneg (Finset.sum_nonneg fun k hk => by
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hk).1).1; omega
        exact div_nonneg (jordanTotient2_nonneg hk1) (by positivity))]
      have hN1 : 1 ≤ N := le_trans hM1 hMN
      calc ∑ k ∈ Finset.Ioc M N \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4
          ≤ ∑ k ∈ {N}, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff fun k hk _ => by
              have : k = N := Finset.mem_singleton.mp hk
              subst this; exact div_nonneg (jordanTotient2_nonneg hN1) (by positivity)
        _ = (jordanTotient2 N : ℝ) / (N : ℝ) ^ 4 := Finset.sum_singleton _ _
        _ ≤ 1 / (N : ℝ) ^ 2 := jordanTotient2_div_fourth_le_inv_sq hN1
        _ ≤ 1 / (a * X / 2) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by
              have hle : a * X / 2 ≤ (N : ℝ) := by linarith
              nlinarith)
        _ = 4 / (a * X) ^ 2 := by ring
    have hMN_bd := sum_jordanTotient2_div_fourth_Ioc_approx hM1 hMN
    have hM_inv : |1 / (M : ℝ) - 1 / (a * X)| ≤ 2 / (a * X) ^ 2 := by
      have h1 : 1 / (M : ℝ) - 1 / (a * X) = (a * X - (M : ℝ)) / ((M : ℝ) * (a * X)) := by
        field_simp [hM_pos.ne', (mul_pos ha hX_pos).ne']
      rw [h1, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have hnum : a * X - (M : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (a * X)]
      have hden : (a * X) ^ 2 / 2 ≤ (M : ℝ) * (a * X) := by nlinarith
      calc (a * X - (M : ℝ)) / ((M : ℝ) * (a * X))
          ≤ 1 / ((a * X) ^ 2 / 2) :=
            div_le_div₀ zero_le_one hnum (by positivity) hden
        _ = 2 / (a * X) ^ 2 := by ring
    have hN_inv : |1 / (N : ℝ) - 1 / (b * X)| ≤ 2 / (a * X) ^ 2 := by
      have h1 : 1 / (N : ℝ) - 1 / (b * X) = (b * X - (N : ℝ)) / ((N : ℝ) * (b * X)) := by
        field_simp [hN_pos.ne', (mul_pos hb hX_pos).ne']
      rw [h1, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have hnum : b * X - (N : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (b * X)]
      have hden : (a * X) ^ 2 / 2 ≤ (N : ℝ) * (b * X) := by
        have h1' : a * X / 2 ≤ (N : ℝ) := by linarith
        have h2' : a * X ≤ b * X := habX.le
        nlinarith
      calc (b * X - (N : ℝ)) / ((N : ℝ) * (b * X))
          ≤ 1 / ((a * X) ^ 2 / 2) :=
            div_le_div₀ zero_le_one hnum (by positivity) hden
        _ = 2 / (a * X) ^ 2 := by ring
    have hinv_diff : |(1 / (M : ℝ) - 1 / (N : ℝ)) - (1 / (a * X) - 1 / (b * X))| ≤
        4 / (a * X) ^ 2 := by
      rw [show (1 / (M : ℝ) - 1 / (N : ℝ)) - (1 / (a * X) - 1 / (b * X)) =
          (1 / (M : ℝ) - 1 / (a * X)) - (1 / (N : ℝ) - 1 / (b * X)) by ring]
      calc |(1 / (M : ℝ) - 1 / (a * X)) - (1 / (N : ℝ) - 1 / (b * X))|
          ≤ |1 / (M : ℝ) - 1 / (a * X)| + |1 / (N : ℝ) - 1 / (b * X)| := abs_sub _ _
        _ ≤ 2 / (a * X) ^ 2 + 2 / (a * X) ^ 2 := add_le_add hM_inv hN_inv
        _ = 4 / (a * X) ^ 2 := by ring
    have hM2_bd : (1 / (riemannZeta 3).re + 6) / (M : ℝ) ^ 2 ≤
        4 * (1 / (riemannZeta 3).re + 6) / (a * X) ^ 2 := by
      have hc : 0 ≤ 1 / (riemannZeta 3).re + 6 := by positivity
      calc (1 / (riemannZeta 3).re + 6) / (M : ℝ) ^ 2
          ≤ (1 / (riemannZeta 3).re + 6) / (a * X / 2) ^ 2 :=
            div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
        _ = 4 * (1 / (riemannZeta 3).re + 6) / (a * X) ^ 2 := by ring
    have hcomb :
        |(∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (1 / (riemannZeta 3).re) * (1 / (a * X) - 1 / (b * X))| ≤ C_big / X ^ 2 := by
      have htri :
          (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (1 / (a * X) - 1 / (b * X)) =
          ((∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
              (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) +
          ((∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
              (1 / (riemannZeta 3).re) * (1 / (M : ℝ) - 1 / (N : ℝ))) +
          (1 / (riemannZeta 3).re) *
              ((1 / (M : ℝ) - 1 / (N : ℝ)) - (1 / (a * X) - 1 / (b * X))) := by ring
      rw [htri]
      calc _ ≤ |(∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
                  (∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)| +
                |(∑ k ∈ Finset.Ioc M N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
                  (1 / (riemannZeta 3).re) * (1 / (M : ℝ) - 1 / (N : ℝ))| +
                |(1 / (riemannZeta 3).re) *
                  ((1 / (M : ℝ) - 1 / (N : ℝ)) - (1 / (a * X) - 1 / (b * X)))| := by
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 4 / (a * X) ^ 2 + 4 * (1 / (riemannZeta 3).re + 6) / (a * X) ^ 2 +
              (1 / (riemannZeta 3).re) * (4 / (a * X) ^ 2) := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (riemannZeta 3).re)]
              exact add_le_add (add_le_add hdiff_sum (hMN_bd.trans hM2_bd))
                (mul_le_mul_of_nonneg_left hinv_diff (by positivity))
        _ = C_big / X ^ 2 := by
              dsimp only [C_big]
              field_simp [ha.ne', hX_pos.ne']
              ring
    have hmulX :
        |X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (1 / (riemannZeta 3).re) * (1 / a - 1 / b)| ≤ C_big / X := by
      have hrew : X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (1 / (riemannZeta 3).re) * (1 / a - 1 / b) =
          X * ((∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (1 / (a * X) - 1 / (b * X))) := by
        field_simp [ha.ne', hb.ne', hX_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hX_pos]
      calc X * _ ≤ X * (C_big / X ^ 2) := mul_le_mul_of_nonneg_left hcomb hX_pos.le
        _ = C_big / X := by field_simp [hX_pos.ne']
    exact hmulX.trans (div_le_div_of_nonneg_right (le_max_left _ _) hX_pos.le)
  · -- Small X: X < 2 / a
    have hX_le : X ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
    set S_oo := (Finset.Icc 1 ⌊b * X⌋₊).filter (fun k : ℕ => a * X < (k : ℝ) ∧ (k : ℝ) < b * X)
    have hsum_le : ∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 ≤ 2 := by
      calc ∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4
          ≤ ∑ k ∈ Finset.Icc 1 ⌊b * X⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
              div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity)).trans ?_
            exact Finset.sum_le_sum fun k hk =>
              jordanTotient2_div_fourth_le_inv_sq (Finset.mem_Icc.mp hk).1
        _ ≤ 2 := by
            have ht : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
              intro m
              cases m with
              | zero => simp
              | succ r =>
                have hs : Finset.Icc 1 (r + 1) = insert 1 (Finset.Ioc 1 (r + 1)) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
                rw [hs, Finset.sum_insert (by simp)]
                have h2 : ∑ k ∈ Finset.Ioc 1 (r + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
                  have hhi := (sum_inv_sq_Ioc_bounds (M := 1) (N := r + 1) le_rfl (Nat.succ_pos r)).2
                  have h1eq : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
                  have hnn : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := by positivity
                  linarith
                have h1sq : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
                linarith
            exact ht ⌊b * X⌋₊
    have hsum_nn : 0 ≤ ∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 :=
      Finset.sum_nonneg fun k hk =>
        div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
          (by positivity)
    have htarget_nn : 0 ≤ (1 / (riemannZeta 3).re) * (1 / a - 1 / b) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab.le))
    have htarget_le : (1 / (riemannZeta 3).re) * (1 / a - 1 / b) ≤
        (1 / (riemannZeta 3).re) * (1 / a) :=
      mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / b by positivity]) (by positivity)
    have hbd : |X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (1 / a - 1 / b)| ≤
        2 * (2 / a) + (1 / (riemannZeta 3).re) * (1 / a) := by
      rw [abs_le]; constructor
      · nlinarith
      · nlinarith
    calc |X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (1 / a - 1 / b)|
        ≤ 2 * (2 / a) + (1 / (riemannZeta 3).re) * (1 / a) := hbd
      _ ≤ C_small / X := by
          dsimp only [C_small]
          rw [le_div_iff₀ hX_pos]
          have hnn : 0 ≤ 2 * (2 / a) + (1 / (riemannZeta 3).re) * (1 / a) := by positivity
          exact mul_le_mul_of_nonneg_left hX_le hnn |>.trans_eq (mul_comm _ _)
      _ ≤ max C_big C_small / X := div_le_div_of_nonneg_right (le_max_right _ _) hX_pos.le

/-- Scaled-interval Abel asymptotic for `∑_{a * X ≤ k < b * X} J₂(k) / k⁴` (`0 < a < b`). -/
theorem sum_jordanTotient2_div_fourth_Ico_approx {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |X * (∑ k ∈ (Finset.Icc 1 ⌊b * X⌋₊).filter (fun k : ℕ => a * X ≤ (k : ℝ) ∧ (k : ℝ) < b * X),
              (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (1 / a - 1 / b)| ≤ C / X := by
  obtain ⟨C, hC_nn, hC⟩ := sum_jordanTotient2_div_fourth_Ioo_approx ha hab
  refine ⟨C + 1 / a ^ 2, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  set S_oo := (Finset.Icc 1 ⌊b * X⌋₊).filter (fun k : ℕ => a * X < (k : ℝ) ∧ (k : ℝ) < b * X)
  set S_co := (Finset.Icc 1 ⌊b * X⌋₊).filter (fun k : ℕ => a * X ≤ (k : ℝ) ∧ (k : ℝ) < b * X)
  have hsub : S_oo ⊆ S_co := fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hk1, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨hk1, hlo.le, hhi⟩
  have hsdiff : S_co \ S_oo ⊆ {⌊a * X⌋₊} := by
    intro k hk
    rcases Finset.mem_sdiff.mp hk with ⟨hco, hnoo⟩
    rcases Finset.mem_filter.mp hco with ⟨hk1, hlo, hhi⟩
    have hkeq : (k : ℝ) = a * X := by
      by_contra hne
      exact hnoo (Finset.mem_filter.mpr ⟨hk1, lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩)
    exact Finset.mem_singleton.mpr (by rw [← hkeq, Nat.floor_natCast])
  have hdiff :
      |X * (∑ k ∈ S_co, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)| ≤ (1 / a ^ 2) / X := by
    rw [← mul_sub, abs_mul, abs_of_pos hX_pos]
    have heq : (∑ k ∈ S_co, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) =
        ∑ k ∈ S_co \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 := by
      have hun := Finset.sum_sdiff hsub (f := fun k => (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)
      linarith
    rw [heq, abs_of_nonneg (Finset.sum_nonneg fun k hk =>
      div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).1).1)
        (by positivity))]
    by_cases hne : (S_co \ S_oo).Nonempty
    · rcases hne with ⟨k₀, hk₀⟩
      have hk₀_eq : k₀ = ⌊a * X⌋₊ := Finset.mem_singleton.mp (hsdiff hk₀)
      have hlo : a * X ≤ (k₀ : ℝ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk₀).1).2.1
      have hk₀1 : 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk₀).1).1).1
      have hs_le : ∑ k ∈ S_co \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 ≤ 1 / (a * X) ^ 2 := by
        calc ∑ k ∈ S_co \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4
            ≤ ∑ k ∈ {k₀}, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4 :=
              Finset.sum_le_sum_of_subset_of_nonneg (hk₀_eq ▸ hsdiff) fun k hk _ => by
                have := Finset.mem_singleton.mp hk; subst this
                exact div_nonneg (jordanTotient2_nonneg hk₀1) (by positivity)
          _ = (jordanTotient2 k₀ : ℝ) / (k₀ : ℝ) ^ 4 := Finset.sum_singleton _ _
          _ ≤ 1 / (k₀ : ℝ) ^ 2 := jordanTotient2_div_fourth_le_inv_sq hk₀1
          _ ≤ 1 / (a * X) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
      calc X * (∑ k ∈ S_co \ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)
          ≤ X * (1 / (a * X) ^ 2) := mul_le_mul_of_nonneg_left hs_le hX_pos.le
        _ = (1 / a ^ 2) / X := by field_simp [ha.ne', hX_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]; positivity
  calc |X * (∑ k ∈ S_co, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
          (1 / (riemannZeta 3).re) * (1 / a - 1 / b)|
      ≤ |X * (∑ k ∈ S_co, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)| +
          |X * (∑ k ∈ S_oo, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (1 / a - 1 / b)| := abs_sub_le _ _ _
    _ ≤ (1 / a ^ 2) / X + C / X := add_le_add hdiff (hC X hX)
    _ = (C + 1 / a ^ 2) / X := by ring

/-- Ground energy from the single-term (`n = 1`) regime `eA * X ≤ k < eC * X`. -/
noncomputable def fareyA11GroundEnergy (X : ℝ) : ℝ :=
  (1 / 12 : ℝ) *
    ∑ k ∈ (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun k : ℕ => eA * X ≤ (k : ℝ) ∧ (k : ℝ) < eC * X),
      (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4

/-- On `eA * X ≤ k < eC * X` with `0 < X`, only `n = 1` contributes to `elemTf (X / k)`,
so `elemTf (X / k) ^ 2 = 1`. -/
theorem fareyA11GroundEnergy_eq_window_term {X : ℝ} (hX : 0 < X) {k : ℕ}
    (hk_lo : eA * X ≤ (k : ℝ)) (hk_hi : (k : ℝ) < eC * X) :
    elemTf (X / (k : ℝ)) ^ 2 = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos eA_pos hX) hk_lo
  have hY_pos : 0 < X / (k : ℝ) := div_pos hX hk_pos
  rw [elemTf_eq_finset_sum hY_pos]
  have hge1 : 1 ≤ eC * (X / (k : ℝ)) := by
    rw [show eC * (X / (k : ℝ)) = (eC * X) / (k : ℝ) by ring, le_div_iff₀ hk_pos]
    linarith
  have hlt2 : eC * (X / (k : ℝ)) < 2 := by
    have hratio : eC / eA = 25 / 16 := by unfold eC eA; norm_num
    have h1 : (eC * X) / (k : ℝ) ≤ eC / eA := by
      rw [div_le_div_iff₀ hk_pos eA_pos]
      have := mul_le_mul_of_nonneg_left hk_lo eC_pos.le
      linarith
    rw [show eC * (X / (k : ℝ)) = (eC * X) / (k : ℝ) by ring]
    linarith
  have hfl : ⌊eC * (X / (k : ℝ))⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; exact hge1, by norm_num; exact hlt2⟩
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, fareyF_one]
  have harg : (1 : ℝ) / (X / (k : ℝ)) = (k : ℝ) / X := by field_simp [hX.ne', hk_pos.ne']
  simp only [Nat.cast_one, div_one, one_mul, harg]
  have hlo' : eA ≤ (k : ℝ) / X := (le_div_iff₀ hX).mpr hk_lo
  have hhi' : (k : ℝ) / X < eC := (div_lt_iff₀ hX).mpr hk_hi
  unfold elemW
  by_cases hB : (k : ℝ) / X < eB
  · have h1 : (k : ℝ) / X ∈ Set.Ico eA eB := ⟨hlo', hB⟩
    have h2 : (k : ℝ) / X ∉ Set.Ico eB eC := fun h => not_lt_of_ge h.1 hB
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · have h1 : (k : ℝ) / X ∉ Set.Ico eA eB := fun h => hB h.2
    have h2 : (k : ℝ) / X ∈ Set.Ico eB eC := ⟨le_of_not_gt hB, hhi'⟩
    simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]

/-- Ground-energy lower bound: `fareyA11GroundEnergy X ≤ fareyWindowEnergy X` for all `1 ≤ X`. -/
theorem fareyA11GroundEnergy_le_fareyWindowEnergy {X : ℝ} (hX : 1 ≤ X) :
    fareyA11GroundEnergy X ≤ fareyWindowEnergy X := by
  rw [fareyWindowEnergy_eq_sum_elemTf hX]
  unfold fareyA11GroundEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ k ∈ (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun k : ℕ => eA * X ≤ (k : ℝ) ∧ (k : ℝ) < eC * X),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4
      = ∑ k ∈ (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun k : ℕ => eA * X ≤ (k : ℝ) ∧ (k : ℝ) < eC * X),
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hcond := (Finset.mem_filter.mp hk).2
        rw [fareyA11GroundEnergy_eq_window_term (by linarith) hcond.1 hcond.2, mul_one]
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
          mul_nonneg (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity))
            (sq_nonneg _)

/-- Exact ground-energy constant `(1 / 12) * (1 / eA - 1 / eC) = 1 / 40`. -/
theorem ground_energy_const : (1 / 12 : ℝ) * (1 / eA - 1 / eC) = 1 / 40 := by
  unfold eA eC; norm_num

/-- Unconditional ground-energy asymptotic:
`∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → |X * fareyA11GroundEnergy X - 1 / (40 * ζ(3))| ≤ C / X`. -/
theorem fareyA11GroundEnergy_asymptotic :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      |X * fareyA11GroundEnergy X - 1 / (40 * (riemannZeta 3).re)| ≤ C / X := by
  have heAC : eA < eC := lt_trans elem_order.2.1 elem_order.2.2.1
  obtain ⟨C, _, hC⟩ := sum_jordanTotient2_div_fourth_Ico_approx eA_pos heAC
  refine ⟨C / 12, fun X hX => ?_⟩
  unfold fareyA11GroundEnergy
  have hconst : (1 / 12 : ℝ) * ((1 / (riemannZeta 3).re) * (1 / eA - 1 / eC)) =
      1 / (40 * (riemannZeta 3).re) := by
    have hz : (riemannZeta 3).re ≠ 0 := re_zeta_three_pos.ne'
    calc (1 / 12 : ℝ) * ((1 / (riemannZeta 3).re) * (1 / eA - 1 / eC))
        = ((1 / 12 : ℝ) * (1 / eA - 1 / eC)) / (riemannZeta 3).re := by ring
      _ = (1 / 40) / (riemannZeta 3).re := by rw [ground_energy_const]
      _ = 1 / (40 * (riemannZeta 3).re) := by field_simp [hz]
  rw [← hconst, show X * ((1 / 12 : ℝ) *
        ∑ k ∈ (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun k : ℕ => eA * X ≤ (k : ℝ) ∧ (k : ℝ) < eC * X),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
      (1 / 12 : ℝ) * ((1 / (riemannZeta 3).re) * (1 / eA - 1 / eC)) =
      (1 / 12 : ℝ) * (X *
        (∑ k ∈ (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun k : ℕ => eA * X ≤ (k : ℝ) ∧ (k : ℝ) < eC * X),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
        (1 / (riemannZeta 3).re) * (1 / eA - 1 / eC)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
  calc (1 / 12 : ℝ) * _ ≤ (1 / 12 : ℝ) * (C / X) :=
        mul_le_mul_of_nonneg_left (hC X hX) (by norm_num)
    _ = (C / 12) / X := by ring

/-- Exact ground-energy limit: `X * fareyA11GroundEnergy X → 1 / (40 * ζ(3))` as `X → ∞`. -/
theorem fareyA11GroundEnergy_tendsto :
    Filter.Tendsto (fun X : ℝ => X * fareyA11GroundEnergy X) Filter.atTop
      (nhds (1 / (40 * (riemannZeta 3).re))) := by
  obtain ⟨C, hC⟩ := fareyA11GroundEnergy_asymptotic
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun X hX => by simpa [Real.norm_eq_abs] using hC X hX⟩)
    (tendsto_const_nhds.div_atTop tendsto_id)

end CasuCasu.FareyA11GroundEnergy
