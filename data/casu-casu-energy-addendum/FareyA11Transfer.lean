import Mathlib
import FareyScaleDecomposition
import ElementaryMellinKernel
import ElemMellinDirichlet

/-!
# FareyA11Transfer — Exact Dirichlet Inversion `μ = f * (μ / id)` & Unconditional A11 Tail Bound

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyScaleDecomposition` + `ElementaryMellinKernel`
+ `ElemMellinDirichlet`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Transfers the multiplicative Farey kernel `f(n) = (1/n) ∏_{p∣n}(1-p)` directly into the existing
concrete A11 window `elemW` (`A = 6/5, B = 3/2, C = 15/8`) and producer `elemT`:

- Exact Dirichlet inversion: `∑_{d ∣ n} f(d) · μ(n / d) / (n / d) = μ(n)` for all `n ≥ 1`.
- Uniform bound `|T_f(Y)| ≤ 1 + ln(25 / 16)` for all `Y > 0`.
- Exact back-transformation `T_*(X) = ∑_{k ≥ 1} (μ(k) / k²) T_f(X / k)` for all `X > 0`.
- Unconditional tail bound `|R_K(X)| ≤ (1 + ln(25 / 16)) / K` for all `K ≥ 1`, `X > 0`,
  and `K = ⌊√X⌋₊ ⇒ |R_K(X)| ≤ 2 (1 + ln(25 / 16)) / √X` for all `X ≥ 1`.

**Honesty note:** This controls the tail `k > √X` unconditionally on the `X^{-1/2}` scale; the
remaining short signed sum `k ≤ √X` (including `k = 1`) and standalone Casu–Casu RH remain OPEN.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.FareyA11Transfer

open CasuCasu.FareyScaleDecomposition
open RH.A11.Elem
open RH.A11.Dirichlet

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Exact Dirichlet inversion: `∑_{d ∣ n} f(d) * (μ(n / d) / (n / d)) = μ(n)` for `n ≥ 1`. -/
theorem moebius_eq_fareyF_conv {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, fareyF d * ((μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ))) = (μ n : ℝ) := by
  have hsum_mu : ∀ q : ℕ, (∑ m ∈ q.divisors, (μ m : ℝ)) = if q = 1 then 1 else 0 := fun q => by
    have hq : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q) = (1 : ArithmeticFunction ℤ) q :=
      congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hq
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hq
      have h1 : (∑ k ∈ q.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q / k)) =
          ∑ k ∈ q.divisors, μ k := Finset.sum_congr rfl fun k hk => by
        have hdiv : q / k ≠ 0 := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
          intro h0; rw [h0, mul_zero] at this; exact hq0 this.symm
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv]
      rw [h1] at hq; exact_mod_cast hq
  let muR : ArithmeticFunction ℝ := ⟨fun m => (μ m : ℝ), by simp⟩
  let invR : ArithmeticFunction ℝ := ⟨fun m => if m = 0 then 0 else 1 / (m : ℝ), by simp⟩
  let muInvR : ArithmeticFunction ℝ := ⟨fun m => if m = 0 then 0 else (μ m : ℝ) / (m : ℝ), by simp⟩
  have hf_eq : ∀ d : ℕ, (muR * invR) d = fareyF d := fun d => by
    unfold fareyF
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => muR a * invR b)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : r ≠ 0 := (Nat.pos_of_mem_divisors hr).ne'
    dsimp only [muR, invR, ArithmeticFunction.coe_mk]
    simp [hr0]; ring
  have hinv_cancel : invR * muInvR = 1 := by
    ext m
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Nat.sum_divisorsAntidiagonal (fun a b => invR a * muInvR b)]
      have hrew : (∑ a ∈ m.divisors, invR a * muInvR (m / a)) =
          (1 / (m : ℝ)) * ∑ a ∈ m.divisors, (μ (m / a) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
        have hq_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
          (Nat.dvd_of_mem_divisors ha)) ha_pos
        dsimp only [invR, muInvR, ArithmeticFunction.coe_mk]
        simp only [ha_pos.ne', hq_pos.ne', ↓reduceIte]
        have hmul : (a : ℝ) * ((m / a : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
        rw [← hmul]; field_simp [ha_pos.ne', hq_pos.ne']
      rw [hrew, Nat.sum_div_divisors m (fun q => (μ q : ℝ)), hsum_mu]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · simp [hm1]
  have hprod : (muR * invR) * muInvR = muR := by
    rw [mul_assoc, hinv_cancel, mul_one]
  have heval := congrArg (fun g : ArithmeticFunction ℝ => g n) hprod
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => (muR * invR) a * muInvR b)] at heval
  change (∑ d ∈ n.divisors, fareyF d * ((μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ))) = muR n
  rw [← heval]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd)).ne'
  rw [hf_eq d]; dsimp only [muInvR, muR, ArithmeticFunction.coe_mk]; simp [hq0]

/-- Transformed A11 window sum `T_f(Y) = ∑_{n ≥ 1} (f(n) / n) * W_*(n / Y)`. -/
noncomputable def elemTf (Y : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y)

/-- Finite-sum form of `elemTf Y` supported on `1 ≤ n ≤ ⌊eC * Y⌋₊`. -/
theorem elemTf_eq_finset_sum {Y : ℝ} (hY : 0 < Y) :
    elemTf Y = ∑ n ∈ Finset.Icc 1 ⌊eC * Y⌋₊, (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
  unfold elemTf
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊eC * Y⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => by simp [show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega]
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hgt : ⌊eC * Y⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        rcases hn with h | h <;> omega
      have hnot : (n : ℝ) / Y ∉ Set.Ico eA eC := fun hmem => by
        have hlt : (n : ℝ) < eC * Y := (div_lt_iff₀ hY).mp hmem.2
        have hle : n ≤ ⌊eC * Y⌋₊ := Nat.le_floor hlt.le
        omega
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]

/-- Elementary harmonic bound: `∑_{n ∈ Icc a b} 1/n ≤ 1/a + ln(b / a)` for `1 ≤ a ≤ b`. -/
private lemma harmonic_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Icc a b, 1 / (n : ℝ)) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [div_self (by positivity : (a : ℝ) ≠ 0)]
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans ha hm
    have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have hneg : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    have hlog_add : Real.log ((m : ℝ) / (a : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    linarith

/-- Uniform unconditional bound `|T_f(Y)| ≤ 1 + ln(25 / 16)` for every `Y > 0`. -/
theorem abs_elemTf_le {Y : ℝ} (hY : 0 < Y) :
    |elemTf Y| ≤ 1 + Real.log (25 / 16) := by
  rw [elemTf_eq_finset_sum hY]
  have hlog_nn : 0 ≤ Real.log (25 / 16) := Real.log_nonneg (by norm_num)
  let S : Finset ℕ := (Finset.Icc 1 ⌊eC * Y⌋₊).filter (fun n => (n : ℝ) / Y ∈ Set.Ico eA eC)
  have hrew : (∑ n ∈ Finset.Icc 1 ⌊eC * Y⌋₊, (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y)) =
      ∑ n ∈ S, (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hnm : (n : ℝ) / Y ∉ Set.Ico eA eC := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [elemW_eq_zero_of_not_mem hnm, mul_zero]
  rw [hrew]
  by_cases hne : S.Nonempty
  · let a : ℕ := S.min' hne
    let b : ℕ := S.max' hne
    have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_mem.1).1
    have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
    have hsub : S ⊆ Finset.Icc a b := fun n hn =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    have hba : (b : ℝ) / (a : ℝ) ≤ 25 / 16 := by
      have ha_lo : eA * Y ≤ (a : ℝ) := (le_div_iff₀ hY).mp ha_mem.2.1
      have hb_hi : (b : ℝ) < eC * Y := (div_lt_iff₀ hY).mp hb_mem.2.2
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ))]
      have hratio : eC = (25 / 16 : ℝ) * eA := by unfold eC eA; norm_num
      have hmul : (25 / 16 : ℝ) * (eA * Y) ≤ (25 / 16 : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left ha_lo (by norm_num : (0 : ℝ) ≤ 25 / 16)
      linarith [show (25 / 16 : ℝ) * (eA * Y) = eC * Y by rw [hratio]; ring]
    have h1a : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast ha1
    calc |∑ n ∈ S, (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y)|
        ≤ ∑ n ∈ S, |(fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, 1 / (n : ℝ) := Finset.sum_le_sum fun n _ => by
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
          have hf := abs_fareyF_le_one n
          have hw := elemW_abs_le_one ((n : ℝ) / Y)
          calc |fareyF n| / (n : ℝ) * |elemW ((n : ℝ) / Y)|
              ≤ (1 / (n : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hf (Nat.cast_nonneg n)) hw
                  (abs_nonneg _) (by positivity)
            _ = 1 / (n : ℝ) := mul_one _
      _ ≤ ∑ n ∈ Finset.Icc a b, 1 / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := harmonic_Icc_le ha1 hab
      _ ≤ 1 + Real.log (25 / 16) := by
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < a) hab)
          linarith [Real.log_le_log (div_pos hb_pos (by positivity)) hba]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith

/-- Finite-sum form of `elemT X` for `X > 0`. -/
theorem elemT_eq_finset_sum {X : ℝ} (hX : 0 < X) :
    elemT X = ∑ n ∈ Finset.Icc 1 ⌊eC * X⌋₊, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
  unfold elemT
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊eC * X⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => by
      simp [show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega]
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hgt : ⌊eC * X⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        rcases hn with h | h <;> omega
      have hnot : (n : ℝ) / X ∉ Set.Ico eA eC := fun hmem => by
        have hlt : (n : ℝ) < eC * X := (div_lt_iff₀ hX).mp hmem.2
        have hle : n ≤ ⌊eC * X⌋₊ := Nat.le_floor hlt.le
        omega
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]

/-- Exact back-transformation (finite sum for `X > 0`):
`T_*(X) = ∑_{1 ≤ k ≤ ⌊eC * X⌋₊} (μ(k) / k²) * T_f(X / k)`. -/
theorem elemT_eq_sum_elemTf {X : ℝ} (hX : 0 < X) :
    elemT X = ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ)) := by
  rw [elemT_eq_finset_sum hX]
  set N := ⌊eC * X⌋₊
  have h1 : (∑ n ∈ Finset.Icc 1 N, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        (fareyF d / (d : ℝ)) * ((μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ) ^ 2) * elemW ((n : ℝ) / X) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := (Finset.mem_Icc.mp hn).1
    rw [← moebius_eq_fareyF_conv hn1, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hd)) hd_pos
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← hmul]; field_simp [hd_pos.ne', hq_pos.ne']
  rw [h1]
  have hrhs : (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k),
        (fareyF d / (d : ℝ)) * ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * d : ℕ) : ℝ) / X) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hXk : 0 < X / (k : ℝ) := div_pos hX (by positivity)
    rw [elemTf_eq_finset_sum hXk, Finset.mul_sum]
    have hfl : ⌊eC * (X / (k : ℝ))⌋₊ = N / k := by
      dsimp only [N]
      rw [show eC * (X / (k : ℝ)) = (eC * X) / (k : ℝ) by ring, Nat.floor_div_natCast]
    rw [hfl]
    refine Finset.sum_congr rfl fun d _ => ?_
    have harg : (d : ℝ) / (X / (k : ℝ)) = ((k * d : ℕ) : ℝ) / X := by
      push_cast; field_simp [hX.ne', (by positivity : (k : ℝ) ≠ 0)]
    rw [harg]; ring
  rw [hrhs]
  have hlhs_s : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        (fareyF d / (d : ℝ)) * ((μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ) ^ 2) * elemW ((n : ℝ) / X)) =
      ∑ x ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors),
        (fareyF x.2 / (x.2 : ℝ)) * ((μ (x.1 / x.2) : ℝ) / ((x.1 / x.2 : ℕ) : ℝ) ^ 2) * elemW ((x.1 : ℝ) / X) :=
    (Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun n : ℕ => n.divisors)
      (f := fun x : (n : ℕ) × ℕ =>
        (fareyF x.2 / (x.2 : ℝ)) * ((μ (x.1 / x.2) : ℝ) / ((x.1 / x.2 : ℕ) : ℝ) ^ 2) * elemW ((x.1 : ℝ) / X))).symm
  have hrhs_s : (∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k),
        (fareyF d / (d : ℝ)) * ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * d : ℕ) : ℝ) / X)) =
      ∑ y ∈ (Finset.Icc 1 N).sigma (fun k => Finset.Icc 1 (N / k)),
        (fareyF y.2 / (y.2 : ℝ)) * ((μ y.1 : ℝ) / (y.1 : ℝ) ^ 2) * elemW (((y.1 * y.2 : ℕ) : ℝ) / X) :=
    (Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun k : ℕ => Finset.Icc 1 (N / k))
      (f := fun y : (k : ℕ) × ℕ =>
        (fareyF y.2 / (y.2 : ℝ)) * ((μ y.1 : ℝ) / (y.1 : ℝ) ^ 2) * elemW (((y.1 * y.2 : ℕ) : ℝ) / X))).symm
  rw [hlhs_s, hrhs_s]
  refine Finset.sum_nbij' (fun x => ⟨x.1 / x.2, x.2⟩) (fun y => ⟨y.1 * y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd
    have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd1
    have hqN : x.1 / x.2 ≤ N := le_trans (Nat.div_le_self _ _) hnN
    have hd_le : x.2 ≤ N / (x.1 / x.2) :=
      (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_div_cancel' hd_dvd]; exact hnN)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩, Finset.mem_Icc.mpr ⟨hd1, hd_le⟩⟩
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hk, hd⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
    have hmul_le : y.1 * y.2 ≤ N := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp hdN
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hd1, hmul_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left y.2 y.1, (Nat.mul_pos hk1 hd1).ne'⟩⟩
  · intro x hx
    have hd_dvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2
    exact Sigma.ext (Nat.div_mul_cancel hd_dvd) (heq_of_eq rfl)
  · intro y hy
    have hd1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).2).1
    exact Sigma.ext (Nat.mul_div_cancel y.1 hd1) (heq_of_eq rfl)
  · intro x hx
    have hd_dvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2
    dsimp only; rw [Nat.div_mul_cancel hd_dvd]

/-- Tail `R_K(X) = ∑_{K < k ≤ ⌊eC * X⌋₊} (μ(k) / k²) * T_f(X / k)`. -/
noncomputable def fareyA11Tail (K : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))

/-- Exact split `T_*(X) = ∑_{k=1}^K (μ(k)/k²) T_f(X/k) + R_K(X)`. -/
theorem elemT_eq_short_add_tail {K : ℕ} {X : ℝ} (hX : 0 < X) (hK : K ≤ ⌊eC * X⌋₊) :
    elemT X =
      (∑ k ∈ Finset.Icc 1 K, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) +
        fareyA11Tail K X := by
  rw [elemT_eq_sum_elemTf hX]; unfold fareyA11Tail
  have hunion : Finset.Icc 1 ⌊eC * X⌋₊ = Finset.Icc 1 K ∪ Finset.Ioc K ⌊eC * X⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K ⌊eC * X⌋₊) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Elementary telescoping bound: `∑_{K < k ≤ M} 1/k² ≤ 1/K` for `K ≥ 1`. -/
private lemma sum_inv_sq_Ioc_le {K M : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ioc K M, 1 / (k : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hKM : K ≤ M
  · induction M, hKM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htel : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
      have hih_tel : (∑ k ∈ Finset.Ioc K m, 1 / (k : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (m : ℝ) := by
        clear hsplit htel ih
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hsp : Finset.Ioc K (r + 1) = insert (r + 1) (Finset.Ioc K r) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hr1p : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have ht : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
              push_cast; field_simp [hrp.ne', hr1p.ne']; ring]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
          linarith
      linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  · have : Finset.Ioc K M = ∅ := by ext k; simp; omega
    rw [this, Finset.sum_empty]; positivity

/-- Unconditional tail bound: `|R_K(X)| ≤ (1 + ln(25 / 16)) / K` for all `K ≥ 1`, `X > 0`. -/
theorem abs_fareyA11Tail_le {K : ℕ} {X : ℝ} (hK : 1 ≤ K) (hX : 0 < X) :
    |fareyA11Tail K X| ≤ (1 + Real.log (25 / 16)) / (K : ℝ) := by
  unfold fareyA11Tail
  calc |∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))|
      ≤ ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, |((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _))
          (abs_elemTf_le (div_pos hX (by positivity))) (abs_nonneg _) (by positivity)
    _ = (∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, 1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
        rw [Finset.sum_mul]
    _ ≤ (1 / (K : ℝ)) * (1 + Real.log (25 / 16)) :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_Ioc_le hK)
          (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
    _ = (1 + Real.log (25 / 16)) / (K : ℝ) := by ring

/-- Unconditional `√X`-cutoff decomposition:
`|T_*(X) - ∑_{k ≤ ⌊√X⌋₊} (μ(k)/k²) T_f(X/k)| ≤ 2 (1 + ln(25/16)) / √X` for all `X ≥ 1`. -/
theorem elemT_sqrt_decomp {X : ℝ} (hX : 1 ≤ X) :
    |elemT X - ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))| ≤
      2 * (1 + Real.log (25 / 16)) / Real.sqrt X := by
  set K := ⌊Real.sqrt X⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hX)
  have hKle : K ≤ ⌊eC * X⌋₊ := Nat.floor_mono (by
    have hsq : Real.sqrt X ≤ X := by
      have := Real.sqrt_le_sqrt (by nlinarith : X ≤ X ^ 2)
      rwa [Real.sqrt_sq (by linarith)] at this
    have heC : (1 : ℝ) ≤ eC := by unfold eC; norm_num
    nlinarith)
  rw [elemT_eq_short_add_tail (by linarith) hKle, add_sub_cancel_left]
  have h1 := abs_fareyA11Tail_le hK1 (by linarith)
  have hK_ge : Real.sqrt X / 2 ≤ (K : ℝ) := by
    have hlt : Real.sqrt X < (K : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt X)
    have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hlog : 0 ≤ 1 + Real.log (25 / 16) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  exact h1.trans (by
    calc (1 + Real.log (25 / 16)) / (K : ℝ)
        ≤ (1 + Real.log (25 / 16)) / (Real.sqrt X / 2) :=
          div_le_div_of_nonneg_left hlog (by positivity) hK_ge
      _ = 2 * (1 + Real.log (25 / 16)) / Real.sqrt X := by ring)

end CasuCasu.FareyA11Transfer
