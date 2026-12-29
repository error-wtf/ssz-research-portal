import Mathlib
import B15SquarefreeCoprimeDensity
import B15KernelVariation

/-!
# B15CommonFactorTransfer — Common-Factor Density Transfer & Error Bound (B15.13)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15SquarefreeCoprimeDensity` + `B15KernelVariation`.

Formalizes the elementary BV-vs-discrepancy summation-by-parts transfer, dyadic extension,
divisor harmonic bound, and large-gcd decomposition error bound (B15.13):
1. `sum_sub_integral_of_hasVarBoundOn`: elementary BV-vs-discrepancy bound on `(G, u]`.
2. `common_factor_transfer_bound`: dyadic extension to arbitrary `u ≥ G ≥ 1` for `psiKernel`.
3. `sum_divisors_card_div_le`: `∑_{n=1}^N τ(n) / n ≤ (1 + log N)²`.
4. `largeGcdSum`, `largeGcdMain`, `largeGcdErr`.
5. `largeGcdErr_abs_le` (B15.13):
   `|largeGcdErr X G| ≤ C_E * (1 + log (max 1 (H / G)))⁴ / G^(3/2)`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory Set

set_option autoImplicit false

namespace CasuCasu.B15CommonFactorTransfer

open CasuCasu.B15SquarefreeCoprimeDensity
open CasuCasu.B15KernelVariation
open PTATGKernelAndHybridBridge PTATGCoupledPairAndPlateaus
open CasuCasu.EnergyToA11

private lemma abel_sum_Ioc {a f : ℕ → ℝ} {G0 u0 : ℕ} (h : G0 + 1 ≤ u0) :
    let E : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, a j
    (∑ g ∈ Finset.Ioc G0 u0, a g * f g) =
      E u0 * f u0 - E G0 * f (G0 + 1) +
        ∑ g ∈ Finset.Ioc G0 (u0 - 1), E g * (f g - f (g + 1)) := by
  intro E
  induction u0, h using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc G0 (G0 + 1) = {G0 + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioc G0 (G0 + 1 - 1) = ∅ := by
      ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hE_step : E (G0 + 1) = E G0 + a (G0 + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (G0 + 1) = insert (G0 + 1) (Finset.Icc 1 G0) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      ring
    rw [hE_step]; ring
  | succ m hm ih =>
    have hIoc1 : Finset.Ioc G0 (m + 1) = insert (m + 1) (Finset.Ioc G0 m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIoc2 : Finset.Ioc G0 (m + 1 - 1) = insert m (Finset.Ioc G0 (m - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hE_step : E (m + 1) = E m + a (m + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      ring
    rw [hIoc1, Finset.sum_insert (by simp), ih, hIoc2,
        Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and, not_le]; intro _; omega),
        hE_step]
    ring

/-- Elementary BV-vs-discrepancy transfer bound on a single dyadic range `(G, u]`
with `1 ≤ G ≤ u ≤ 2 * G`. -/
theorem sum_sub_integral_of_hasVarBoundOn {n : ℕ} (hn : 1 ≤ n)
    {G u M V : ℝ} (hG : 1 ≤ G) (hGu : G ≤ u) (hu2G : u ≤ 2 * G)
    {f : ℝ → ℝ} (hM_nn : 0 ≤ M) (hV_nn : 0 ≤ V)
    (hM : ∀ t ∈ Icc G (2 * G), |f t| ≤ M)
    (hV : HasVarBoundOn f G (2 * G) V)
    (hf_int : IntervalIntegrable f volume G u) :
    |(∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
        (μ g : ℝ) ^ 2 * f (g : ℝ)) -
      sfDensity n * ∫ t in G..u, f t| ≤
      23 * (n.divisors.card : ℝ) * Real.sqrt G * (M + V) := by
  have hG_pos : 0 < G := by linarith
  have hsqrtG_ge1 : 1 ≤ Real.sqrt G := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt G := Real.sqrt_le_sqrt hG
  have hdiv_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  set G0 : ℕ := ⌊G⌋₊
  set u0 : ℕ := ⌊u⌋₊
  have hG0_ge1 : 1 ≤ G0 := Nat.le_floor (by simpa using hG)
  have hG0_le_u0 : G0 ≤ u0 := Nat.floor_mono hGu
  have hu0_le_u : (u0 : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hG_lt_G01 : G < ((G0 + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one G
  have hu_lt_u01 : u < ((u0 + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
  let a : ℕ → ℝ := fun g => (if Nat.Coprime g n then (μ g : ℝ) ^ 2 else 0) - sfDensity n
  have hsum_split :
      (∑ g ∈ (Finset.Ioc G0 u0).filter (fun g => Nat.Coprime g n), (μ g : ℝ) ^ 2 * f (g : ℝ)) -
        sfDensity n * ∫ t in G..u, f t =
      (∑ g ∈ Finset.Ioc G0 u0, a g * f (g : ℝ)) +
        sfDensity n * ((∑ g ∈ Finset.Ioc G0 u0, f (g : ℝ)) - ∫ t in G..u, f t) := by
    have h1 : (∑ g ∈ (Finset.Ioc G0 u0).filter (fun g => Nat.Coprime g n), (μ g : ℝ) ^ 2 * f (g : ℝ)) =
        ∑ g ∈ Finset.Ioc G0 u0, (if Nat.Coprime g n then (μ g : ℝ) ^ 2 else 0) * f (g : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [h1, mul_sub, Finset.mul_sum, ← add_sub_assoc]
    have h2 : (∑ g ∈ Finset.Ioc G0 u0, a g * f (g : ℝ)) +
        (∑ g ∈ Finset.Ioc G0 u0, sfDensity n * f (g : ℝ)) =
        ∑ g ∈ Finset.Ioc G0 u0, (if Nat.Coprime g n then (μ g : ℝ) ^ 2 else 0) * f (g : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [a]; ring
    linarith
  have hpartA : |∑ g ∈ Finset.Ioc G0 u0, a g * f (g : ℝ)| ≤
      10 * (n.divisors.card : ℝ) * Real.sqrt G * (2 * M + V) := by
    by_cases hstep : G0 + 1 ≤ u0
    · have hE_bd : ∀ k : ℕ, G0 ≤ k → k ≤ u0 →
          |∑ j ∈ Finset.Icc 1 k, a j| ≤ 10 * (n.divisors.card : ℝ) * Real.sqrt G := by
        intro k hklo hkhi
        have hE_eq : (∑ j ∈ Finset.Icc 1 k, a j) = sfCoprimeCount n (k : ℝ) - sfDensity n * (k : ℝ) := by
          dsimp only [a]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
              show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_comm]
          congr 1
          unfold sfCoprimeCount
          rw [Nat.floor_natCast, Finset.sum_filter]
        rw [hE_eq]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hG0_ge1 hklo)
        have hk_le : (k : ℝ) ≤ 2 * G := (by exact_mod_cast hkhi : (k : ℝ) ≤ (u0 : ℝ)).trans (hu0_le_u.trans hu2G)
        have hsq2 : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt G := by
          calc Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * G) := Real.sqrt_le_sqrt hk_le
            _ = Real.sqrt 2 * Real.sqrt G := Real.sqrt_mul (by norm_num) G
            _ ≤ 2 * Real.sqrt G := mul_le_mul_of_nonneg_right
                ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num)))
                (Real.sqrt_nonneg G)
        have hraw := sfCoprimeCount_approx hn hk1
        have hnn : 0 ≤ 5 * (n.divisors.card : ℝ) := by positivity
        nlinarith
      have habel := abel_sum_Ioc (a := a) (f := fun g => f (g : ℝ)) hstep
      dsimp only at habel
      rw [habel]
      have hu0_mem : (u0 : ℝ) ∈ Icc G (2 * G) :=
        ⟨hG_lt_G01.le.trans (by exact_mod_cast hstep), hu0_le_u.trans hu2G⟩
      have hG01_mem : ((G0 + 1 : ℕ) : ℝ) ∈ Icc G (2 * G) :=
        ⟨hG_lt_G01.le, (by exact_mod_cast hstep : ((G0 + 1 : ℕ) : ℝ) ≤ (u0 : ℝ)).trans (hu0_le_u.trans hu2G)⟩
      set B_E : ℝ := 10 * (n.divisors.card : ℝ) * Real.sqrt G
      have hBE_nn : 0 ≤ B_E := by positivity
      have ht1 : |(∑ j ∈ Finset.Icc 1 u0, a j) * f (u0 : ℝ)| ≤ B_E * M := by
        rw [abs_mul]
        exact mul_le_mul (hE_bd u0 hG0_le_u0 le_rfl) (hM _ hu0_mem) (abs_nonneg _) hBE_nn
      have ht2 : |(∑ j ∈ Finset.Icc 1 G0, a j) * f ((G0 + 1 : ℕ) : ℝ)| ≤ B_E * M := by
        rw [abs_mul]
        exact mul_le_mul (hE_bd G0 le_rfl hG0_le_u0) (hM _ hG01_mem) (abs_nonneg _) hBE_nn
      have hvar_disc : ∑ g ∈ Finset.Ioc G0 (u0 - 1), |f (g : ℝ) - f ((g + 1 : ℕ) : ℝ)| ≤ V := by
        set k : ℕ := u0 - (G0 + 1)
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · have hempty : Finset.Ioc G0 (u0 - 1) = ∅ := by
            ext g; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]
          exact hV_nn
        · let ts : Fin (k + 1) → ℝ := fun i => ((G0 + 1 + i.val : ℕ) : ℝ)
          have hts0 : G ≤ ts 0 := by simpa [ts] using hG_lt_G01.le
          have hts_m : Monotone ts := fun i j hij => by
            dsimp only [ts]; exact_mod_cast Nat.add_le_add_left hij (G0 + 1)
          have hts_last : ts (Fin.last k) ≤ 2 * G := by
            dsimp only [ts]
            rw [show G0 + 1 + (Fin.last k).val = u0 by simp [Fin.last, k]; omega]
            exact hu0_le_u.trans hu2G
          have heq_sum : (∑ g ∈ Finset.Ioc G0 (u0 - 1), |f (g : ℝ) - f ((g + 1 : ℕ) : ℝ)|) =
              ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)| := by
            refine Finset.sum_nbij' (fun g => if h : g - (G0 + 1) < k then ⟨g - (G0 + 1), h⟩ else ⟨0, hk0⟩)
              (fun i => G0 + 1 + i.val) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i _; exact Finset.mem_Ioc.mpr ⟨by omega, by have := i.isLt; omega⟩
            · intro g hg
              rcases Finset.mem_Ioc.mp hg with ⟨hlo, hhi⟩
              have hlt : g - (G0 + 1) < k := by omega
              simp [hlt]; omega
            · intro i _; simp [i.isLt]
            · intro g hg
              rcases Finset.mem_Ioc.mp hg with ⟨hlo, hhi⟩
              have hlt : g - (G0 + 1) < k := by omega
              simp only [hlt, ↓reduceDIte, ts, Fin.val_succ, Fin.val_castSucc]
              rw [show G0 + 1 + (g - (G0 + 1)) = g by omega,
                  show G0 + 1 + (g - (G0 + 1) + 1) = g + 1 by omega, abs_sub_comm]
          rw [heq_sum]
          exact hV k ts hts0 hts_m hts_last
      have ht3 : |∑ g ∈ Finset.Ioc G0 (u0 - 1),
            (∑ j ∈ Finset.Icc 1 g, a j) * (f (g : ℝ) - f ((g + 1 : ℕ) : ℝ))| ≤ B_E * V := by
        calc _ ≤ ∑ g ∈ Finset.Ioc G0 (u0 - 1),
                |(∑ j ∈ Finset.Icc 1 g, a j) * (f (g : ℝ) - f ((g + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ g ∈ Finset.Ioc G0 (u0 - 1), B_E * |f (g : ℝ) - f ((g + 1 : ℕ) : ℝ)| :=
              Finset.sum_le_sum fun g hg => by
                rcases Finset.mem_Ioc.mp hg with ⟨hlo, hhi⟩
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hE_bd g hlo.le (by omega)) (abs_nonneg _)
          _ = B_E * ∑ g ∈ Finset.Ioc G0 (u0 - 1), |f (g : ℝ) - f ((g + 1 : ℕ) : ℝ)| := by
              rw [← Finset.mul_sum]
          _ ≤ B_E * V := mul_le_mul_of_nonneg_left hvar_disc hBE_nn
      have htri1 := abs_add_le
        ((∑ j ∈ Finset.Icc 1 u0, a j) * f (u0 : ℝ) - (∑ j ∈ Finset.Icc 1 G0, a j) * f ((G0 + 1 : ℕ) : ℝ))
        (∑ g ∈ Finset.Ioc G0 (u0 - 1), (∑ j ∈ Finset.Icc 1 g, a j) * (f (g : ℝ) - f ((g + 1 : ℕ) : ℝ)))
      have htri2 := abs_sub
        ((∑ j ∈ Finset.Icc 1 u0, a j) * f (u0 : ℝ))
        ((∑ j ∈ Finset.Icc 1 G0, a j) * f ((G0 + 1 : ℕ) : ℝ))
      linarith
    · have heq : u0 = G0 := by omega
      rw [heq, Finset.Ioc_self, Finset.sum_empty, abs_zero]
      positivity
  have hpartB : |(∑ g ∈ Finset.Ioc G0 u0, f (g : ℝ)) - ∫ t in G..u, f t| ≤ 3 * M + V := by
    have hsub_int : ∀ x y : ℝ, G ≤ x → x ≤ y → y ≤ u → IntervalIntegrable f volume x y :=
      fun x y hx hxy hy => hf_int.mono_set (by
        rw [uIcc_of_le hxy, uIcc_of_le hGu]
        exact Icc_subset_Icc hx hy)
    by_cases hstep : G0 + 1 ≤ u0
    · have hG01_le_u0 : ((G0 + 1 : ℕ) : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast hstep
      have hind_eq : ∀ m : ℕ, G0 + 1 ≤ m → m ≤ u0 →
          |(∑ g ∈ Finset.Ioc (G0 + 1) m, f (g : ℝ)) -
            ∫ t in ((G0 + 1 : ℕ) : ℝ)..(m : ℝ), f t| ≤
            varOn f ((G0 + 1 : ℕ) : ℝ) (m : ℝ) := by
        intro m hm1 hm2
        induction m, hm1 using Nat.le_induction with
        | base =>
          rw [Finset.Ioc_self, Finset.sum_empty, intervalIntegral.integral_same, sub_zero, abs_zero]
          exact varOn_nonneg f _ _
        | succ m hm ih =>
          have hm_le : m ≤ u0 := by omega
          have hih := ih hm_le
          have hIoc : Finset.Ioc (G0 + 1) (m + 1) = insert (m + 1) (Finset.Ioc (G0 + 1) m) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hm_r1 : G ≤ ((G0 + 1 : ℕ) : ℝ) := hG_lt_G01.le
          have hm_r2 : ((G0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hm_r3 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hm_r4 : ((m + 1 : ℕ) : ℝ) ≤ u := (by exact_mod_cast hm2 : ((m + 1 : ℕ) : ℝ) ≤ (u0 : ℝ)).trans hu0_le_u
          rw [hIoc, Finset.sum_insert (by simp)]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int _ _ hm_r1 hm_r2 (hm_r3.trans hm_r4))
            (hsub_int _ _ (hm_r1.trans hm_r2) hm_r3 hm_r4)]
          have hstep_bd : |f ((m + 1 : ℕ) : ℝ) - ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t| ≤
              varOn f (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
            have hconst_int : ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f ((m + 1 : ℕ) : ℝ) = f ((m + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              push_cast; ring
            have hsub_eq : f ((m + 1 : ℕ) : ℝ) - ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t =
                ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (f ((m + 1 : ℕ) : ℝ) - f t) := by
              rw [intervalIntegral.integral_sub intervalIntegrable_const
                (hsub_int _ _ (hm_r1.trans hm_r2) hm_r3 hm_r4), hconst_int]
            rw [hsub_eq]
            have hV_sub : HasVarBoundOn f (m : ℝ) ((m + 1 : ℕ) : ℝ) V :=
              hasVarBoundOn_mono_interval hV (hm_r1.trans hm_r2) (hm_r4.trans hu2G)
            have hpt : ∀ t ∈ uIoc (m : ℝ) ((m + 1 : ℕ) : ℝ),
                ‖f ((m + 1 : ℕ) : ℝ) - f t‖ ≤ varOn f (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
              intro t ht
              rw [uIoc_of_le hm_r3] at ht
              rw [Real.norm_eq_abs]
              exact abs_sub_le_varOn hV_sub ht.1.le ht.2 le_rfl
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
            rw [Real.norm_eq_abs] at hle
            have hlen : |((m + 1 : ℕ) : ℝ) - (m : ℝ)| = 1 := by
              push_cast; norm_num
            rw [hlen, mul_one] at hle
            exact hle
          have hvar_add : varOn f ((G0 + 1 : ℕ) : ℝ) (m : ℝ) +
              varOn f (m : ℝ) ((m + 1 : ℕ) : ℝ) ≤
              varOn f ((G0 + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) :=
            varOn_add_le (hasVarBoundOn_mono_interval hV hm_r1 (hm_r4.trans hu2G)) hm_r2 hm_r3
          have hrew : (f ((m + 1 : ℕ) : ℝ) + ∑ g ∈ Finset.Ioc (G0 + 1) m, f (g : ℝ)) -
              ((∫ t in ((G0 + 1 : ℕ) : ℝ)..(m : ℝ), f t) + ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t) =
              ((∑ g ∈ Finset.Ioc (G0 + 1) m, f (g : ℝ)) - ∫ t in ((G0 + 1 : ℕ) : ℝ)..(m : ℝ), f t) +
                (f ((m + 1 : ℕ) : ℝ) - ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t) := by ring
          rw [hrew]
          exact (abs_add_le _ _).trans (by linarith)
      have hmid : |(∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) -
          ∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t| ≤ V :=
        (hind_eq u0 hstep le_rfl).trans
          (varOn_le_of_hasVarBoundOn hG01_le_u0
            (hasVarBoundOn_mono_interval hV hG_lt_G01.le (hu0_le_u.trans hu2G)))
      have hsum_ins : ∑ g ∈ Finset.Ioc G0 u0, f (g : ℝ) =
          f ((G0 + 1 : ℕ) : ℝ) + ∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ) := by
        rw [show Finset.Ioc G0 u0 = insert (G0 + 1) (Finset.Ioc (G0 + 1) u0) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
      have hint_split : ∫ t in G..u, f t =
          (∫ t in G..((G0 + 1 : ℕ) : ℝ), f t) +
            (∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t) +
            (∫ t in (u0 : ℝ)..u, f t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hsub_int _ _ le_rfl hG_lt_G01.le (hG01_le_u0.trans hu0_le_u))
          (hsub_int _ _ hG_lt_G01.le hG01_le_u0 hu0_le_u),
          intervalIntegral.integral_add_adjacent_intervals
          (hsub_int _ _ le_rfl (hG_lt_G01.le.trans hG01_le_u0) hu0_le_u)
          (hsub_int _ _ (hG_lt_G01.le.trans hG01_le_u0) hu0_le_u le_rfl)]
      have hleft : |∫ t in G..((G0 + 1 : ℕ) : ℝ), f t| ≤ M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := G) (b := ((G0 + 1 : ℕ) : ℝ))
          (C := M) (f := f) fun t ht => by
            rw [uIoc_of_le hG_lt_G01.le] at ht
            rw [Real.norm_eq_abs]
            exact hM t ⟨ht.1.le, ht.2.trans (hG01_le_u0.trans (hu0_le_u.trans hu2G))⟩
        rw [Real.norm_eq_abs] at hle
        have hlen : |((G0 + 1 : ℕ) : ℝ) - G| ≤ 1 := by
          have hG0_le : (G0 : ℝ) ≤ G := Nat.floor_le hG_pos.le
          rw [abs_of_nonneg (by linarith)]; push_cast; linarith
        exact hle.trans (by nlinarith)
      have hright : |∫ t in (u0 : ℝ)..u, f t| ≤ M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u0 : ℝ)) (b := u)
          (C := M) (f := f) fun t ht => by
            rw [uIoc_of_le hu0_le_u] at ht
            rw [Real.norm_eq_abs]
            exact hM t ⟨(hG_lt_G01.le.trans hG01_le_u0).trans ht.1.le, ht.2.trans hu2G⟩
        rw [Real.norm_eq_abs] at hle
        have hlen : |u - (u0 : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; push_cast at hu_lt_u01; linarith
        exact hle.trans (by nlinarith)
      have hpt0 : |f ((G0 + 1 : ℕ) : ℝ)| ≤ M :=
        hM _ ⟨hG_lt_G01.le, hG01_le_u0.trans (hu0_le_u.trans hu2G)⟩
      rw [hsum_ins, hint_split]
      have hrew : (f ((G0 + 1 : ℕ) : ℝ) + ∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) -
          ((∫ t in G..((G0 + 1 : ℕ) : ℝ), f t) +
            (∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t) +
            (∫ t in (u0 : ℝ)..u, f t)) =
          ((∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) - ∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t) +
            f ((G0 + 1 : ℕ) : ℝ) +
            (-(∫ t in G..((G0 + 1 : ℕ) : ℝ), f t)) +
            (-(∫ t in (u0 : ℝ)..u, f t)) := by ring
      rw [hrew]
      have t1 := abs_add_le
        (((∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) - ∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t) +
          f ((G0 + 1 : ℕ) : ℝ) + (-(∫ t in G..((G0 + 1 : ℕ) : ℝ), f t)))
        (-(∫ t in (u0 : ℝ)..u, f t))
      have t2 := abs_add_le
        (((∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) - ∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t) +
          f ((G0 + 1 : ℕ) : ℝ))
        (-(∫ t in G..((G0 + 1 : ℕ) : ℝ), f t))
      have t3 := abs_add_le
        ((∑ g ∈ Finset.Ioc (G0 + 1) u0, f (g : ℝ)) - ∫ t in ((G0 + 1 : ℕ) : ℝ)..(u0 : ℝ), f t)
        (f ((G0 + 1 : ℕ) : ℝ))
      rw [abs_neg] at t1 t2
      linarith
    · have heq : u0 = G0 := by omega
      rw [heq, Finset.Ioc_self, Finset.sum_empty, zero_sub, abs_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := G) (b := u)
        (C := M) (f := f) fun t ht => by
          rw [uIoc_of_le hGu] at ht
          rw [Real.norm_eq_abs]
          exact hM t ⟨ht.1.le, ht.2.trans hu2G⟩
      rw [Real.norm_eq_abs] at hle
      have hlen : |u - G| ≤ 1 := by
        have hG0_le : (G0 : ℝ) ≤ G := Nat.floor_le hG_pos.le
        rw [heq] at hu_lt_u01; push_cast at hu_lt_u01
        rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
  rw [hsum_split]
  have htri := abs_add_le
    (∑ g ∈ Finset.Ioc G0 u0, a g * f (g : ℝ))
    (sfDensity n * ((∑ g ∈ Finset.Ioc G0 u0, f (g : ℝ)) - ∫ t in G..u, f t))
  rw [abs_mul, abs_of_pos (sfDensity_pos n)] at htri
  have hδ_term : sfDensity n * |(∑ g ∈ Finset.Ioc G0 u0, f (g : ℝ)) - ∫ t in G..u, f t| ≤
      3 * M + V :=
    (mul_le_mul (sfDensity_le_one n) hpartB (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hprod_ge1 : 1 ≤ (n.divisors.card : ℝ) * Real.sqrt G := by nlinarith
  nlinarith

/-- Explicit constant for the single-shell `psiKernel` transfer error. -/
noncomputable def transferConstSingle : ℝ :=
  23 * (4 * (1 + Real.log (25 / 4 : ℝ)) + (7 / 4) * (1 + Real.log (25 / 16 : ℝ)))

lemma transferConstSingle_pos : 0 < transferConstSingle := by
  unfold transferConstSingle
  have h1 : 0 ≤ Real.log (25 / 4 : ℝ) := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log (25 / 16 : ℝ) := Real.log_nonneg (by norm_num)
  linarith

private lemma sqrt_div_sq_eq {G : ℝ} (hG : 0 < G) :
    Real.sqrt G / G ^ 2 = 1 / G ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show G ^ 2 = G ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_sub hG,
      show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hG.le, one_div]

/-- Single-shell transfer bound for `psiKernel X n` on `(G, u]` (`1 ≤ G ≤ u ≤ 2 * G`). -/
theorem common_factor_transfer_dyadic {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {G u : ℝ} (hG : 1 ≤ G) (hGu : G ≤ u) (hu2G : u ≤ 2 * G) :
    |(∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
        (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
      sfDensity n * ∫ t in G..u, psiKernel X n t| ≤
      transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
  have hG_pos : 0 < G := by linarith
  set M0 : ℝ := 1 + Real.log (25 / 16 : ℝ)
  set V0 : ℝ := 4 * (1 + Real.log (25 / 4 : ℝ)) + (3 / 4) * (1 + Real.log (25 / 16 : ℝ))
  have hM0_nn : 0 ≤ M0 := by
    dsimp only [M0]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have hV0_nn : 0 ≤ V0 := by
    dsimp only [V0]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 4),
              Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have hraw := sum_sub_integral_of_hasVarBoundOn hn hG hGu hu2G
    (div_nonneg hM0_nn (sq_nonneg G)) (div_nonneg hV0_nn (sq_nonneg G))
    (fun t ht => abs_psiKernel_le_dyadic hX hn hG_pos ht)
    (hasVarBoundOn_psiKernel_dyadic hX hn hG_pos)
    (intervalIntegrable_psiKernel hX hn hG_pos hGu)
  have hrhs : 23 * (n.divisors.card : ℝ) * Real.sqrt G * (M0 / G ^ 2 + V0 / G ^ 2) =
      transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
    have hsum : 23 * (M0 + V0) = transferConstSingle := by
      dsimp only [M0, V0]; unfold transferConstSingle; ring
    calc 23 * (n.divisors.card : ℝ) * Real.sqrt G * (M0 / G ^ 2 + V0 / G ^ 2)
        = (23 * (M0 + V0)) * (n.divisors.card : ℝ) * (Real.sqrt G / G ^ 2) := by ring
      _ = transferConstSingle * (n.divisors.card : ℝ) * (1 / G ^ (3 / 2 : ℝ)) := by
          rw [hsum, sqrt_div_sq_eq hG_pos]
      _ = transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by ring
  linarith

/-- Explicit constant for the full dyadically extended transfer bound. -/
noncomputable def transferConst : ℝ := 2 * transferConstSingle

lemma transferConst_pos : 0 < transferConst := by
  unfold transferConst; linarith [transferConstSingle_pos]

/-- **Full common-factor density transfer bound:**
for all `X > 0`, `n ≥ 1`, `1 ≤ G ≤ u`,
`|∑_{⌊G⌋ < g ≤ ⌊u⌋, (g, n) = 1} μ(g)² ψ_{X,n}(g) - δ(n) ∫_G^u ψ_{X,n}(t) dt| ≤ C * τ(n) / G^(3/2)`. -/
theorem common_factor_transfer_bound {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {G u : ℝ} (hG : 1 ≤ G) (hGu : G ≤ u) :
    |(∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
        (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
      sfDensity n * ∫ t in G..u, psiKernel X n t| ≤
      transferConst * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
  have haux : ∀ K : ℕ, ∀ G u : ℝ, 1 ≤ G → G ≤ u → u ≤ (2 : ℝ) ^ K * G →
      |(∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
          (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
        sfDensity n * ∫ t in G..u, psiKernel X n t| ≤
        transferConst * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
    intro K
    induction K with
    | zero =>
      intro G u hG hGu huG
      simp only [pow_zero, one_mul] at huG
      have heq : u = G := le_antisymm huG hGu
      rw [heq, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty,
          intervalIntegral.integral_same, mul_zero, sub_zero, abs_zero]
      have : 0 < transferConst := transferConst_pos
      positivity
    | succ K ih =>
      intro G u hG hGu huK
      by_cases h2G : u ≤ 2 * G
      · have h1 := common_factor_transfer_dyadic hX hn hG hGu h2G
        have h2 : transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) ≤
            transferConst * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
          unfold transferConst
          exact div_le_div_of_nonneg_right
            (by nlinarith [transferConstSingle_pos, Nat.cast_nonneg (α := ℝ) n.divisors.card])
            (Real.rpow_nonneg (by linarith) _)
        exact h1.trans h2
      · push Not at h2G
        have hG_pos : 0 < G := by linarith
        have h2G_ge1 : 1 ≤ 2 * G := by linarith
        have huK' : u ≤ (2 : ℝ) ^ K * (2 * G) := by
          have : (2 : ℝ) ^ (K + 1) * G = (2 : ℝ) ^ K * (2 * G) := by ring
          linarith
        have hpart1 := common_factor_transfer_dyadic hX hn hG (by linarith) le_rfl
        have hpart2 := ih (2 * G) u h2G_ge1 h2G.le huK'
        have hIoc_split : (Finset.Ioc ⌊G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n) =
            (Finset.Ioc ⌊G⌋₊ ⌊2 * G⌋₊).filter (fun g => Nat.Coprime g n) ∪
            (Finset.Ioc ⌊2 * G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n) := by
          have hfl1 : ⌊G⌋₊ ≤ ⌊2 * G⌋₊ := Nat.floor_mono (by linarith)
          have hfl2 : ⌊2 * G⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono h2G.le
          ext g; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint
            ((Finset.Ioc ⌊G⌋₊ ⌊2 * G⌋₊).filter (fun g => Nat.Coprime g n))
            ((Finset.Ioc ⌊2 * G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n)) := by
          rw [Finset.disjoint_left]; intro g h1 h2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
        have hint_split : ∫ t in G..u, psiKernel X n t =
            (∫ t in G..(2 * G), psiKernel X n t) + ∫ t in (2 * G)..u, psiKernel X n t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_psiKernel hX hn hG_pos (by linarith))
            (intervalIntegrable_psiKernel hX hn (by linarith) h2G.le)).symm
        rw [hIoc_split, Finset.sum_union hdisj, hint_split]
        have hrew : ((∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊2 * G⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) +
            (∑ g ∈ (Finset.Ioc ⌊2 * G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ))) -
            sfDensity n * ((∫ t in G..(2 * G), psiKernel X n t) + ∫ t in (2 * G)..u, psiKernel X n t) =
            ((∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊2 * G⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
              sfDensity n * ∫ t in G..(2 * G), psiKernel X n t) +
            ((∑ g ∈ (Finset.Ioc ⌊2 * G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
              sfDensity n * ∫ t in (2 * G)..u, psiKernel X n t) := by ring
        rw [hrew]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hhalf : transferConst * (n.divisors.card : ℝ) / (2 * G) ^ (3 / 2 : ℝ) ≤
            transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hG_pos.le]
          have hden_ge : 2 * G ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * G ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hG_pos.le _)
          have hnum_nn : 0 ≤ transferConst * (n.divisors.card : ℝ) := by
            have := transferConst_pos; positivity
          calc transferConst * (n.divisors.card : ℝ) / ((2 : ℝ) ^ (3 / 2 : ℝ) * G ^ (3 / 2 : ℝ))
              ≤ transferConst * (n.divisors.card : ℝ) / (2 * G ^ (3 / 2 : ℝ)) :=
                div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
            _ = transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
                unfold transferConst; ring
        have htri := abs_add_le
          ((∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊2 * G⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
            sfDensity n * ∫ t in G..(2 * G), psiKernel X n t)
          ((∑ g ∈ (Finset.Ioc ⌊2 * G⌋₊ ⌊u⌋₊).filter (fun g => Nat.Coprime g n),
              (μ g : ℝ) ^ 2 * psiKernel X n (g : ℝ)) -
            sfDensity n * ∫ t in (2 * G)..u, psiKernel X n t)
        have hsum_eq : transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) +
            transferConstSingle * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) =
            transferConst * (n.divisors.card : ℝ) / G ^ (3 / 2 : ℝ) := by
          unfold transferConst; ring
        linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (u / G) (by norm_num : (1 : ℝ) < 2)
  have huK : u ≤ (2 : ℝ) ^ K * G := by
    have := (div_lt_iff₀ (by linarith : 0 < G)).mp hK
    linarith
  exact haux K G u hG hGu huK

/-- Elementary divisor harmonic bound: `∑_{n=1}^N τ(n) / n ≤ (1 + log N)²` for `N ≥ 1`. -/
theorem sum_divisors_card_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
  have hharm : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIco]
    exact sum_inv_Ico_le_one_add_log le_rfl (by exact_mod_cast hN) (by simp)
  have hrew : ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (1 : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hterm : ∀ d ∈ n.divisors, (1 : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) = (1 : ℝ) / (n : ℝ) := by
      intro d hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hmul_r : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      rw [hmul_r]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrew]
  have hpair : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (1 : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    rw [Finset.sum_sigma']
    let S := (Finset.Icc 1 N).sigma fun n => n.divisors
    let T := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
    have hmaps : ∀ x ∈ S, (x.2, x.1 / x.2) ∈ T := by
      rintro ⟨n, d⟩ hx
      have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1
      have hd := (Finset.mem_sigma.mp hx).2
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hk_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn.1 hd_dvd) hd_pos
      have hd_le : d ≤ N := (Nat.le_of_dvd hn.1 hd_dvd).trans hn.2
      have hk_le : n / d ≤ N := (Nat.div_le_self n d).trans hn.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
        Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)) (S : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨n₁, d₁⟩ h1 ⟨n₂, d₂⟩ h2 heq
      have h1d : d₁ ∣ n₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h1).2
      have h2d : d₂ ∣ n₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h2).2
      have hd : d₁ = d₂ := congrArg Prod.fst heq
      have hk : n₁ / d₁ = n₂ / d₂ := congrArg Prod.snd heq
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hk, hd]
      cases hn; cases hd; rfl
    have hsum_eq : ∑ x ∈ S, (1 : ℝ) / ((x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ)) =
        ∑ p ∈ S.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 / x.2)), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) hinj).symm
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      fun _ _ _ => by positivity
  have hprod : ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) =
      (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [hprod] at hpair
  exact hpair.trans (pow_le_pow_left₀ hnn hharm 2)

/-- Large-gcd contribution to `-elemT X`: `∑_{(d, e) ∈ [1, H]², gcd(d, e) > G} vaughanTerm X (d, e)`. -/
noncomputable def largeGcdSum (X G : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => G < (Nat.gcd x.1 x.2 : ℝ)),
    vaughanTerm X x

/-- Main term after replacing the common-factor sum by its density-weighted integral. -/
noncomputable def largeGcdMain (X G : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
      (fun p => Nat.Coprime p.1 p.2),
    ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) / ((p.1 : ℝ) * (p.2 : ℝ))) *
      ∫ t in G..((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)),
        elemKStar (t ^ 2 * ((p.1 * p.2 : ℕ) : ℝ) / X) / t ^ 2

/-- Density-transfer error term `largeGcdSum X G - largeGcdMain X G`. -/
noncomputable def largeGcdErr (X G : ℝ) : ℝ :=
  largeGcdSum X G - largeGcdMain X G

/-- Exact coprime factorization of `largeGcdSum X G` into primitive pairs `(a, b)` and `g > G`. -/
theorem largeGcdSum_eq_coprime_sum {X G : ℝ} (hG : 0 < G) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    largeGcdSum X G =
      ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
          (fun p => Nat.Coprime p.1 p.2),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊(H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)⌋₊).filter
              (fun g => Nat.Coprime g (p.1 * p.2)),
            (μ g : ℝ) ^ 2 * psiKernel X (p.1 * p.2) (g : ℝ) := by
  intro H
  unfold largeGcdSum
  let S_pair := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => G < (Nat.gcd x.1 x.2 : ℝ))
  let M : ℕ := ⌊(H : ℝ) / G⌋₊
  let S_cop := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => Nat.Coprime p.1 p.2)
  let T_idx := S_cop.sigma fun p =>
    (Finset.Ioc ⌊G⌋₊ ⌊(H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)⌋₊).filter (fun g => Nat.Coprime g (p.1 * p.2))
  have hdrop : ∑ x ∈ S_pair, vaughanTerm X x =
      ∑ x ∈ S_pair.filter
          (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
        vaughanTerm X x := by
    rw [← Finset.sum_filter_add_sum_filter_not S_pair
      (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2)))]
    have hzero : ∑ x ∈ S_pair.filter
        (fun x => ¬ Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
        vaughanTerm X x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnc := (Finset.mem_filter.mp hx).2
      set g := Nat.gcd x.1 x.2
      have hgx1 : x.1 = g * (x.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2)).symm
      have hgx2 : x.2 = g * (x.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)).symm
      have hmu_z : (μ x.1 : ℝ) * (μ x.2 : ℝ) = 0 := by
        rw [Nat.coprime_mul_iff_right] at hnc; push Not at hnc
        obtain ⟨q, hq_p, hq_d⟩ : ∃ q : ℕ, q.Prime ∧ (q ∣ g ∧ q ∣ (x.1 / g) * (x.2 / g)) := by
          by_cases h1 : Nat.Coprime g (x.1 / g)
          · obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd (hnc h1)
            exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left _ _),
              (hq_dvd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_mul_left _ _)⟩
          · obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd h1
            exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left _ _),
              (hq_dvd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_mul_right _ _)⟩
        rcases hq_p.dvd_mul.mp hq_d.2 with ha | hb
        · have hnsq : ¬ Squarefree x.1 := fun hs =>
            hq_p.not_isUnit (hs q (by rw [hgx1]; exact mul_dvd_mul hq_d.1 ha))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        · have hnsq : ¬ Squarefree x.2 := fun hs =>
            hq_p.not_isUnit (hs q (by rw [hgx2]; exact mul_dvd_mul hq_d.1 hb))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
      unfold vaughanTerm
      rw [hmu_z, zero_div, zero_mul]
    rw [hzero, add_zero]
  change ∑ x ∈ S_pair, vaughanTerm X x = _
  rw [hdrop]
  have hbij :
      ∑ x ∈ S_pair.filter
          (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
        vaughanTerm X x =
      ∑ t ∈ T_idx, vaughanTerm X (t.2 * t.1.1, t.2 * t.1.2) := by
    refine Finset.sum_nbij'
      (fun x => ⟨(x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2), Nat.gcd x.1 x.2⟩)
      (fun t => (t.2 * t.1.1, t.2 * t.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hcop_g⟩
      rcases Finset.mem_filter.mp hmem with ⟨hprod, hG_lt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      set g := Nat.gcd x.1 x.2
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp h1).1
      have hdH : x.1 ≤ H := (Finset.mem_Icc.mp h1).2
      have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp h2).1
      have heH : x.2 ≤ H := (Finset.mem_Icc.mp h2).2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 hd1
      have hmul1 : g * (x.1 / g) = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hmul2 : g * (x.2 / g) = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have ha1 : 1 ≤ x.1 / g := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hb1 : 1 ≤ x.2 / g := Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg_pos
      have haM : x.1 / g ≤ M := Nat.le_floor <| (le_div_iff₀ hG).mpr <| by
        have h1' : ((x.1 / g : ℕ) : ℝ) * (g : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (by rw [mul_comm, hmul1]; exact hdH : (x.1 / g) * g ≤ H)
        have hnn : (0 : ℝ) ≤ ((x.1 / g : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hbM : x.2 / g ≤ M := Nat.le_floor <| (le_div_iff₀ hG).mpr <| by
        have h2' : ((x.2 / g : ℕ) : ℝ) * (g : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (by rw [mul_comm, hmul2]; exact heH : (x.2 / g) * g ≤ H)
        have hnn : (0 : ℝ) ≤ ((x.2 / g : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hg_gt : ⌊G⌋₊ < g := (Nat.floor_lt hG.le).mpr hG_lt
      have hmax_pos : (0 : ℝ) < max ((x.1 / g : ℕ) : ℝ) ((x.2 / g : ℕ) : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast ha1) (le_max_left _ _)
      have hg_le : g ≤ ⌊(H : ℝ) / max ((x.1 / g : ℕ) : ℝ) ((x.2 / g : ℕ) : ℝ)⌋₊ := by
        refine Nat.le_floor <| (le_div_iff₀ hmax_pos).mpr ?_
        rw [max_def]; split_ifs
        · exact_mod_cast (by rw [hmul2]; exact heH : g * (x.2 / g) ≤ H)
        · exact_mod_cast (by rw [hmul1]; exact hdH : g * (x.1 / g) ≤ H)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, Finset.mem_Icc.mpr ⟨hb1, hbM⟩⟩,
        Nat.coprime_div_gcd_div_gcd hg_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hg_gt, hg_le⟩, hcop_g⟩⟩
    · intro t ht
      rcases Finset.mem_sigma.mp ht with ⟨hp, hg⟩
      rcases Finset.mem_filter.mp hp with ⟨hprod, hcop_ab⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      rcases Finset.mem_filter.mp hg with ⟨hgI, hcop_g⟩
      have ha1 : 1 ≤ t.1.1 := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ t.1.2 := (Finset.mem_Icc.mp hb).1
      have hG_lt : G < (t.2 : ℝ) := (Nat.floor_lt hG.le).mp (Finset.mem_Ioc.mp hgI).1
      have hg1 : 1 ≤ t.2 := by have := (Finset.mem_Ioc.mp hgI).1; omega
      have hmax_pos : (0 : ℝ) < max (t.1.1 : ℝ) (t.1.2 : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast ha1) (le_max_left _ _)
      have hgm_r : (t.2 : ℝ) * max (t.1.1 : ℝ) (t.1.2 : ℝ) ≤ (H : ℝ) :=
        (le_div_iff₀ hmax_pos).mp ((by exact_mod_cast (Finset.mem_Ioc.mp hgI).2 :
          (t.2 : ℝ) ≤ (⌊(H : ℝ) / max (t.1.1 : ℝ) (t.1.2 : ℝ)⌋₊ : ℝ)).trans
          (Nat.floor_le (div_nonneg (Nat.cast_nonneg H) hmax_pos.le)))
      have hdH : t.2 * t.1.1 ≤ H := by
        exact_mod_cast (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg t.2)).trans hgm_r
      have heH : t.2 * t.1.2 ≤ H := by
        exact_mod_cast (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg t.2)).trans hgm_r
      have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
        rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 ha1, hdH⟩,
         Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 hb1, heH⟩⟩,
        by rwa [hgcd_eq]⟩, ?_⟩
      rw [hgcd_eq, Nat.mul_div_cancel_left _ hg1, Nat.mul_div_cancel_left _ hg1]
      exact hcop_g
    · intro x _
      exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2))
    · intro t ht
      have hcop_ab := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).1).2
      have hg1 : 0 < t.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1).1; omega
      have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
        rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
      cases t with | mk p g =>
        simp only [hgcd_eq, Nat.mul_div_cancel_left _ hg1]
    · intro x _
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hcop_g : Nat.Coprime g (p.1 * p.2) := (Finset.mem_filter.mp hg).2
  have hmu1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hcop_g.coprime_dvd_right (dvd_mul_right _ _))
  have hmu2 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hcop_g.coprime_dvd_right (dvd_mul_left _ _))
  unfold vaughanTerm psiKernel
  rw [hmu1, hmu2]
  push_cast
  have hrew : (g : ℝ) * (p.1 : ℝ) * ((g : ℝ) * (p.2 : ℝ)) =
      (g : ℝ) ^ 2 * ((p.1 : ℝ) * (p.2 : ℝ)) := by ring
  rw [hrew]
  ring

/-- **B15.13 Large-gcd density-transfer error bound:**
`∃ C_E > 0, ∀ X G, 2 ≤ X → 1 ≤ G → |largeGcdErr X G| ≤ C_E * (1 + log (max 1 (H / G)))⁴ / G^(3/2)`. -/
theorem largeGcdErr_abs_le :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ X G : ℝ, 2 ≤ X → 1 ≤ G →
      let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
      |largeGcdErr X G| ≤
        C_E * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 / G ^ (3 / 2 : ℝ) := by
  refine ⟨transferConst, transferConst_pos, fun X G hX hG => ?_⟩
  intro H
  have hX_pos : 0 < X := by linarith
  have hG_pos : 0 < G := by linarith
  set M : ℕ := ⌊(H : ℝ) / G⌋₊
  have hlog_nn : 0 ≤ Real.log (max 1 ((H : ℝ) / G)) := Real.log_nonneg (le_max_left _ _)
  by_cases hM0 : M = 0
  · unfold largeGcdErr largeGcdMain
    rw [largeGcdSum_eq_coprime_sum hG_pos]
    change |∑ p ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => Nat.Coprime p.1 p.2), _ -
      ∑ p ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => Nat.Coprime p.1 p.2), _| ≤ _
    rw [hM0]
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.empty_product, Finset.filter_empty,
      Finset.sum_empty, sub_self, abs_zero]
    have := transferConst_pos
    positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    let S_cop := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => Nat.Coprime p.1 p.2)
    have herr_eq : largeGcdErr X G =
        ∑ p ∈ S_cop, ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ((∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊(H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)⌋₊).filter
              (fun g => Nat.Coprime g (p.1 * p.2)),
            (μ g : ℝ) ^ 2 * psiKernel X (p.1 * p.2) (g : ℝ)) -
          sfDensity (p.1 * p.2) *
            ∫ t in G..((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)), psiKernel X (p.1 * p.2) t) := by
      unfold largeGcdErr largeGcdMain
      rw [largeGcdSum_eq_coprime_sum hG_pos, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold psiKernel; push_cast; ring
    rw [herr_eq]
    have hmu_le : ∀ k : ℕ, |(μ k : ℝ)| ≤ 1 := fun k => by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    have hdiv_mul_le : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
      intro a b ha hb
      have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
        intro d hd
        have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
        let d1 := Nat.gcd d a
        let d2 := d / d1
        have hd1_dvd_a : d1 ∣ a := Nat.gcd_dvd_right d a
        have hd1_dvd_d : d1 ∣ d := Nat.gcd_dvd_left d a
        have hd_eq : d1 * d2 = d := Nat.mul_div_cancel' hd1_dvd_d
        have hd2_dvd_b : d2 ∣ b := by
          have ha_eq : a = d1 * (a / d1) := (Nat.mul_div_cancel' hd1_dvd_a).symm
          have hcop : Nat.Coprime d2 (a / d1) := by
            have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_right d ha
            exact Nat.coprime_div_gcd_div_gcd hd1_pos
          have hdvd_mul : d1 * d2 ∣ d1 * ((a / d1) * b) := by
            rw [hd_eq, ← mul_assoc, ← ha_eq]; exact hd_dvd
          have hd2_dvd : d2 ∣ (a / d1) * b :=
            (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d ha)).mp hdvd_mul
          exact hcop.dvd_of_dvd_mul_left hd2_dvd
        exact Finset.mem_image.mpr ⟨(d1, d2),
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_a, by omega⟩,
            Nat.mem_divisors.mpr ⟨hd2_dvd_b, by omega⟩⟩, hd_eq⟩
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_product] at hcard
      exact_mod_cast hcard
    have hstep1 :
        |∑ p ∈ S_cop, ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ((∑ g ∈ (Finset.Ioc ⌊G⌋₊ ⌊(H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)⌋₊).filter
              (fun g => Nat.Coprime g (p.1 * p.2)),
            (μ g : ℝ) ^ 2 * psiKernel X (p.1 * p.2) (g : ℝ)) -
          sfDensity (p.1 * p.2) *
            ∫ t in G..((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)), psiKernel X (p.1 * p.2) t)| ≤
        (transferConst / G ^ (3 / 2 : ℝ)) *
          ∑ p ∈ S_cop, ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) *
            ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
      have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
      have haM : p.1 ≤ M := (Finset.mem_Icc.mp hp1).2
      have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
      have hbM : p.2 ≤ M := (Finset.mem_Icc.mp hp2).2
      have hab_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hb1
      have hmax_pos : (0 : ℝ) < max (p.1 : ℝ) (p.2 : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast ha1) (le_max_left _ _)
      have hGu : G ≤ (H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ) := by
        rw [le_div_iff₀ hmax_pos]
        have hmax_le : max (p.1 : ℝ) (p.2 : ℝ) ≤ (M : ℝ) :=
          max_le (by exact_mod_cast haM) (by exact_mod_cast hbM)
        have hM_le : (M : ℝ) ≤ (H : ℝ) / G := Nat.floor_le (div_nonneg (Nat.cast_nonneg H) hG_pos.le)
        have := (le_div_iff₀ hG_pos).mp (hmax_le.trans hM_le)
        linarith
      have htr := common_factor_transfer_bound hX_pos (Nat.mul_pos ha1 hb1) hG hGu
      have hmu_prod : |(μ p.1 : ℝ) * (μ p.2 : ℝ)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hmu_le p.1) (hmu_le p.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_mul, abs_div, abs_of_pos hab_pos]
      calc (|(μ p.1 : ℝ) * (μ p.2 : ℝ)| / ((p.1 : ℝ) * (p.2 : ℝ))) * _
          ≤ (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
              (transferConst * ((p.1 * p.2).divisors.card : ℝ) / G ^ (3 / 2 : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hmu_prod hab_pos.le) htr
              (abs_nonneg _) (by positivity)
        _ ≤ (1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
              (transferConst * ((p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ)) / G ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hdiv_mul_le p.1 p.2 ha1 hb1) transferConst_pos.le)
                (Real.rpow_nonneg hG_pos.le _))
              (by positivity)
        _ = (transferConst / G ^ (3 / 2 : ℝ)) *
              (((p.1.divisors.card : ℝ) / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) / (p.2 : ℝ))) := by ring
    have hstep2 :
        ∑ p ∈ S_cop, ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) *
            ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) ≤
        (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 := by
      have hsub : ∑ p ∈ S_cop, ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) *
            ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) ≤
          ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M), ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) *
            ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hprod : ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
            ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) =
          (∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      have hlog_le : Real.log (M : ℝ) ≤ Real.log (max 1 ((H : ℝ) / G)) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have hM_le : (M : ℝ) ≤ (H : ℝ) / G := Nat.floor_le (div_nonneg (Nat.cast_nonneg H) hG_pos.le)
        exact Real.log_le_log hM_pos (hM_le.trans (le_max_right _ _))
      have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) / (a : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h1log_nn : 0 ≤ 1 + Real.log (M : ℝ) :=
        by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
      have hbd : ∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) / (a : ℝ) ≤
          (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 2 :=
        (sum_divisors_card_div_le hM1).trans
          (pow_le_pow_left₀ h1log_nn (by linarith) 2)
      rw [hprod] at hsub
      calc _ ≤ ((1 + Real.log (max 1 ((H : ℝ) / G))) ^ 2) ^ 2 :=
            hsub.trans (pow_le_pow_left₀ hsum_nn hbd 2)
        _ = (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 := by ring
    calc _ ≤ (transferConst / G ^ (3 / 2 : ℝ)) *
            ∑ p ∈ S_cop, ((p.1.divisors.card : ℝ) / (p.1 : ℝ)) *
              ((p.2.divisors.card : ℝ) / (p.2 : ℝ)) := hstep1
      _ ≤ (transferConst / G ^ (3 / 2 : ℝ)) * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 :=
          mul_le_mul_of_nonneg_left hstep2 (div_nonneg transferConst_pos.le (Real.rpow_nonneg hG_pos.le _))
      _ = transferConst * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 / G ^ (3 / 2 : ℝ) := by ring

end CasuCasu.B15CommonFactorTransfer
