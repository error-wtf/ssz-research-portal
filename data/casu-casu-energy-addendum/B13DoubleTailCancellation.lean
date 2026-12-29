import Mathlib
import FareyA11Transfer
import FareyA11TailCancellation
import KernelLocalization

/-!
# B13DoubleTailCancellation — `fareyF` Prefix-Sum Cancellation & 2D Double-Tail Bound

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11Transfer` + `FareyA11TailCancellation`
+ `KernelLocalization`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms; note: cancellation bounds take the classical de la Vallée Poussin hypothesis
`FareyA11TailCancellation.MertensExpBound` explicitly as a theorem parameter).

Formalizes:
- `fareyFSum x = ∑_{1 ≤ n ≤ ⌊x⌋₊} fareyF n`, exact identity `fareyFSum_eq_sum_mertens`, and
  exponential saving `fareyFSum_exp_bound` for any `0 < c₂ < c`.
- Exact mixed partial derivative formula `b13_mixed_deriv_formula` for any `C²` kernel `W`.
- Double tail sum `b13DoubleTail W K X`, 2D Abel summation bound `b13DoubleTail_bound_piecewise`
  (with specializations `b13DoubleTail_bound` for any `C²` `W` supported in `[1, 5/4]` and
  `b13_double_tail_b13W4_bound` directly for `KernelLocalization.b13W4`).
- Reduced cutoff decomposition `b13_reduced_cutoff_decomp` (and `b13_reduced_cutoff_decomp_b13W4`)
  with `K_X = ⌊√X * exp(-a * √(log X))⌋₊` for any `0 < a < (c₁ + c₂) / √2`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral
set_option autoImplicit false

namespace CasuCasu.B13DoubleTailCancellation

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11TailCancellation
open CasuCasu.KernelLocalization

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Prefix sum of the Farey multiplicative kernel `fareyF`. -/
noncomputable def fareyFSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fareyF n

/-- Exact Dirichlet-hyperbola identity:
`fareyFSum x = ∑_{1 ≤ d ≤ ⌊x⌋₊} (1 / d) * ∑_{1 ≤ m ≤ ⌊x / d⌋₊} μ(m)` for all `x ≥ 0`. -/
theorem fareyFSum_eq_sum_mertens {x : ℝ} (hx : 0 ≤ x) :
    fareyFSum x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ) := by
  unfold fareyFSum fareyF
  set N : ℕ := ⌊x⌋₊
  have hfl : ∀ d : ℕ, ⌊x / (d : ℝ)⌋₊ = N / d := fun d => Nat.floor_div_natCast x d
  simp_rw [hfl, Finset.mul_sum]
  have hL :
      (∑ n ∈ Finset.Icc 1 N, ∑ r ∈ n.divisors, (μ (n / r) : ℝ) / (r : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors), (μ (p.1 / p.2) : ℝ) / (p.2 : ℝ) :=
    Finset.sum_sigma' _ _ _
  have hR :
      (∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (1 / (d : ℝ)) * (μ m : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)), (1 / (p.1 : ℝ)) * (μ p.2 : ℝ) :=
    Finset.sum_sigma' _ _ _
  have _ := hx
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    have hd1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1
    have hm1 : 1 ≤ p.1 / p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_of_dvd hp.1.1 hp.2.1) hp.1.2⟩,
      Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, hmul]; exact hp.1.2)⟩⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hle : p.1 * p.2 ≤ N := by
      have := (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2; linarith
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1 hp.2.1, hle⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
  · intro p hp
    rw [Finset.mem_sigma] at hp
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)) HEq.rfl
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
  · intro p _; dsimp only; ring

/-- Helper: `∑_{d ∈ Icc 1 M} 1 / d² ≤ 2` for all `M : ℕ`. -/
private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have htel : ∀ N : ℕ, 1 ≤ N →
          (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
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
      have _ := ih
      linarith [htel (m + 1) (Nat.succ_pos m), show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]

/-- Helper: `∑_{K < d ≤ M} 1 / d² ≤ 1 / K` for all `K ≥ 1`, `M : ℕ`. -/
private lemma sum_inv_sq_Ioc_le_inv {K M : ℕ} (hK : 1 ≤ K) :
    (∑ d ∈ Finset.Ioc K M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hKM : K ≤ M
  · have htel : ∀ w : ℕ, K ≤ w →
        (∑ d ∈ Finset.Ioc K w, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (w : ℝ) := by
      intro w hw
      induction w, hw using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        have hsp : Finset.Ioc K (r + 1) = insert (r + 1) (Finset.Ioc K r) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (le_trans hK hr)
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htel M hKM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · have : Finset.Ioc K M = ∅ := by ext k; simp; omega
    rw [this, Finset.sum_empty]; positivity

/-- Exponential saving for `fareyFSum x` from `MertensExpBound C_M c`, for any `0 < c₂ < c`. -/
theorem fareyFSum_exp_bound {C_M c c₂ : ℝ} (hM : MertensExpBound C_M c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ x : ℝ, 1 ≤ x →
      |fareyFSum x| ≤ C_F * x * Real.exp (-c₂ * Real.sqrt (Real.log x)) := by
  rcases hM with ⟨hCM, hc, hbound⟩
  have hrat_lt : (c₂ / c) ^ 2 < 1 := by
    have h1 : c₂ / c < 1 := (div_lt_one hc).mpr hc₂c
    have h0 : 0 < c₂ / c := div_pos hc₂0 hc
    nlinarith
  set T₀ : ℝ := c₂ / (1 - (c₂ / c) ^ 2)
  have hT₀_pos : 0 < T₀ := div_pos hc₂0 (by linarith)
  set C_F : ℝ := max (2 * C_M + 2) (Real.exp (c₂ * T₀))
  refine ⟨C_F, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  set t : ℝ := Real.sqrt (Real.log x)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  by_cases ht : T₀ ≤ t
  · -- Large x: split d ≤ ⌊D⌋₊ vs d > ⌊D⌋₊ with D = exp(c₂ * t)
    set D : ℝ := Real.exp (c₂ * t)
    have hD_ge1 : 1 ≤ D := Real.one_le_exp (by positivity)
    have hc₂_le_t : c₂ ≤ t := by
      have : 1 - (c₂ / c) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (c₂ / c)]
      have h1 : c₂ ≤ c₂ / (1 - (c₂ / c) ^ 2) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      linarith
    have hD_le_x : D ≤ x := by
      calc D = Real.exp (c₂ * t) := rfl
        _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (Real.log x) := by rw [ht_sq]
        _ = x := Real.exp_log hx_pos
    set d₀ : ℕ := ⌊D⌋₊
    have hd₀_ge1 : 1 ≤ d₀ := Nat.le_floor (by push_cast; exact hD_ge1)
    have hd₀_le : d₀ ≤ ⌊x⌋₊ := Nat.floor_mono hD_le_x
    have hxD_ge1 : 1 ≤ x / D := (one_le_div (Real.exp_pos _)).mpr hD_le_x
    have hlog_xD : (c₂ / c) ^ 2 * t ^ 2 ≤ Real.log (x / D) := by
      rw [Real.log_div hx_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← ht_sq]
      have hmul : c₂ ≤ (1 - (c₂ / c) ^ 2) * t := by
        have h1 := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 - (c₂ / c) ^ 2)
        dsimp only [T₀] at h1
        have h2 : (1 - (c₂ / c) ^ 2) * (c₂ / (1 - (c₂ / c) ^ 2)) = c₂ :=
          mul_div_cancel₀ c₂ (by linarith)
        linarith
      nlinarith
    have hsqrt_xD : c₂ * t ≤ c * Real.sqrt (Real.log (x / D)) := by
      have h1 := Real.sqrt_le_sqrt hlog_xD
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hc₂0.le hc.le),
          Real.sqrt_sq ht_nn] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have hcancel : c * (c₂ / c * t) = c₂ * t := by field_simp [hc.ne']
      linarith
    have hexp_xD : Real.exp (-c * Real.sqrt (Real.log (x / D))) ≤ Real.exp (-c₂ * t) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [fareyFSum_eq_sum_mertens hx_pos.le]
    have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 d₀ ∪ Finset.Ioc d₀ ⌊x⌋₊ := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 d₀) (Finset.Ioc d₀ ⌊x⌋₊) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : |∑ d ∈ Finset.Icc 1 d₀, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)| ≤
        2 * C_M * x * Real.exp (-c₂ * t) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 d₀, |(1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 d₀, (C_M * x * Real.exp (-c₂ * t)) * (1 / (d : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hd_le_D : (d : ℝ) ≤ D :=
              le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2) (Nat.floor_le (Real.exp_pos _).le)
            have hxd_ge : x / D ≤ x / (d : ℝ) := div_le_div_of_nonneg_left hx_pos.le hd_pos hd_le_D
            have hxd_ge1 : 1 ≤ x / (d : ℝ) := le_trans hxD_ge1 hxd_ge
            have hmb := hbound (x / (d : ℝ)) hxd_ge1
            have hlog_ge : Real.log (x / D) ≤ Real.log (x / (d : ℝ)) :=
              Real.log_le_log (by linarith) hxd_ge
            have hexp_ge : Real.exp (-c * Real.sqrt (Real.log (x / (d : ℝ)))) ≤ Real.exp (-c₂ * t) :=
              (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog_ge])).trans hexp_xD
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ))]
            calc (1 / (d : ℝ)) * |∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)|
                ≤ (1 / (d : ℝ)) * (C_M * (x / (d : ℝ)) * Real.exp (-c₂ * t)) :=
                  mul_le_mul_of_nonneg_left
                    (hmb.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))) (by positivity)
              _ = (C_M * x * Real.exp (-c₂ * t)) * (1 / (d : ℝ) ^ 2) := by ring
        _ = (C_M * x * Real.exp (-c₂ * t)) * ∑ d ∈ Finset.Icc 1 d₀, (1 / (d : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (C_M * x * Real.exp (-c₂ * t)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two d₀) (by positivity)
        _ = 2 * C_M * x * Real.exp (-c₂ * t) := by ring
    have hhigh : |∑ d ∈ Finset.Ioc d₀ ⌊x⌋₊, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)| ≤
        2 * x * Real.exp (-c₂ * t) := by
      have hd₀_ge_half : D / 2 ≤ (d₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one D
        have hd₀_r : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_ge1
        linarith
      calc _ ≤ ∑ d ∈ Finset.Ioc d₀ ⌊x⌋₊, |(1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Ioc d₀ ⌊x⌋₊, x * (1 / (d : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ))]
            have htriv : |∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)| ≤ x / (d : ℝ) := by
              calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (1 : ℝ) := Finset.sum_le_sum fun m _ => abs_moebius_le_one m
                _ = (⌊x / (d : ℝ)⌋₊ : ℝ) := by simp [Nat.card_Icc]
                _ ≤ x / (d : ℝ) := Nat.floor_le (by positivity)
            calc (1 / (d : ℝ)) * |∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ)|
                ≤ (1 / (d : ℝ)) * (x / (d : ℝ)) := mul_le_mul_of_nonneg_left htriv (by positivity)
              _ = x * (1 / (d : ℝ) ^ 2) := by ring
        _ = x * ∑ d ∈ Finset.Ioc d₀ ⌊x⌋₊, (1 / (d : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ x * (1 / (d₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le_inv hd₀_ge1) hx_pos.le
        _ ≤ x * (1 / (D / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) hd₀_ge_half) hx_pos.le
        _ = 2 * x * Real.exp (-c₂ * t) := by
            dsimp only [D]; rw [show -c₂ * t = -(c₂ * t) by ring, Real.exp_neg]
            field_simp [(Real.exp_pos _).ne']
    have htri := abs_add_le
      (∑ d ∈ Finset.Icc 1 d₀, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ))
      (∑ d ∈ Finset.Ioc d₀ ⌊x⌋₊, (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (μ m : ℝ))
    have hCF : 2 * C_M + 2 ≤ C_F := le_max_left _ _
    have hpos_xe : 0 ≤ x * Real.exp (-c₂ * t) := by positivity
    calc _ ≤ 2 * C_M * x * Real.exp (-c₂ * t) + 2 * x * Real.exp (-c₂ * t) :=
            htri.trans (add_le_add hlow hhigh)
      _ = (2 * C_M + 2) * (x * Real.exp (-c₂ * t)) := by ring
      _ ≤ C_F * (x * Real.exp (-c₂ * t)) := mul_le_mul_of_nonneg_right hCF hpos_xe
      _ = C_F * x * Real.exp (-c₂ * t) := by ring
  · -- Small x: t < T₀, use trivial |fareyFSum x| ≤ x
    have htriv : |fareyFSum x| ≤ x := by
      unfold fareyFSum
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |fareyF n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => abs_fareyF_le_one n
        _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ x := Nat.floor_le hx_pos.le
    have h1 : 1 ≤ Real.exp (c₂ * T₀) * Real.exp (-c₂ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hCF : Real.exp (c₂ * T₀) ≤ C_F := le_max_right _ _
    calc |fareyFSum x| ≤ x := htriv
      _ = 1 * x := by ring
      _ ≤ (Real.exp (c₂ * T₀) * Real.exp (-c₂ * t)) * x :=
          mul_le_mul_of_nonneg_right h1 hx_pos.le
      _ ≤ (C_F * Real.exp (-c₂ * t)) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (Real.exp_pos _).le) hx_pos.le
      _ = C_F * x * Real.exp (-c₂ * t) := by ring

/-- Pointwise `HasDerivAt` version of the mixed partial derivative formula for
`g(u, v) = W(u * v / X) / (u² * v)`. -/
theorem b13_u_deriv_hasDerivAt {W : ℝ → ℝ} {w' X u v : ℝ}
    (hW : HasDerivAt W w' (u * v / X)) (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun u' => W (u' * v / X) / (u' ^ 2 * v))
      (((u * v / X) * w' - 2 * W (u * v / X)) / (u ^ 3 * v)) u := by
  have hlin : HasDerivAt (fun u' : ℝ => u' * v / X) (v / X) u := by
    have := ((hasDerivAt_id u).mul_const v).div_const X
    simpa only [id_eq, one_mul] using this
  have hcomp : HasDerivAt (fun u' : ℝ => W (u' * v / X)) (w' * (v / X)) u := hW.comp u hlin
  have hden : HasDerivAt (fun u' : ℝ => u' ^ 2 * v) (2 * u * v) u := by
    have := ((hasDerivAt_pow 2 u).mul_const v)
    convert this using 1; ring
  have hden_ne : u ^ 2 * v ≠ 0 := by positivity
  refine (hcomp.div hden hden_ne).congr_deriv ?_
  field_simp [hX.ne', hu.ne', hv.ne']

/-- Exact mixed partial derivative formula for any `C²` function `W : ℝ → ℝ`:
`∂_v ∂_u (W(u v / X) / (u² v)) = (2 W(y) - 2 y W'(y) + y² W''(y)) / (u³ v²)` where `y = u v / X`. -/
theorem b13_mixed_deriv_formula {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {X u v : ℝ} (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) :
    let y := u * v / X
    deriv (fun v' => deriv (fun u' => W (u' * v' / X) / (u' ^ 2 * v')) u) v =
      (2 * W y - 2 * y * deriv W y + y ^ 2 * deriv (deriv W) y) / (u ^ 3 * v ^ 2) := by
  intro y
  have hW_diff : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW'_diff : Differentiable ℝ (deriv W) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) W := hW
    have hcd1 : ContDiff ℝ 1 (deriv W) := (contDiff_succ_iff_deriv (n := 1)).mp h2 |>.2.2
    exact hcd1.differentiable (by norm_num)
  have hdu_eq : ∀ v' : ℝ, 0 < v' →
      deriv (fun u' => W (u' * v' / X) / (u' ^ 2 * v')) u =
        (((u * v' / X) * deriv W (u * v' / X) - 2 * W (u * v' / X)) / v') / u ^ 3 := by
    intro v' hv'
    have hd := b13_u_deriv_hasDerivAt (hW_diff (u * v' / X)).hasDerivAt hX hu hv'
    rw [hd.deriv]; field_simp [hu.ne', hv'.ne']
  have hev : (fun v' => deriv (fun u' => W (u' * v' / X) / (u' ^ 2 * v')) u) =ᶠ[nhds v]
      (fun v' => (((u * v' / X) * deriv W (u * v' / X) - 2 * W (u * v' / X)) / v') / u ^ 3) := by
    filter_upwards [lt_mem_nhds hv] with v' hv'
    exact hdu_eq v' hv'
  rw [hev.deriv_eq]
  have hy_d : HasDerivAt (fun v' : ℝ => u * v' / X) (u / X) v := by
    have := ((hasDerivAt_id v).const_mul u).div_const X
    simpa only [id_eq, mul_one] using this
  have hW_y : HasDerivAt (fun v' : ℝ => W (u * v' / X)) (deriv W y * (u / X)) v :=
    (hW_diff y).hasDerivAt.comp v hy_d
  have hW'_y : HasDerivAt (fun v' : ℝ => deriv W (u * v' / X)) (deriv (deriv W) y * (u / X)) v := by
    simpa only [Function.comp_def] using (hW'_diff y).hasDerivAt.comp v hy_d
  have hnum : HasDerivAt
      (fun v' : ℝ => (u * v' / X) * deriv W (u * v' / X) - 2 * W (u * v' / X))
      ((u / X) * deriv W y + y * (deriv (deriv W) y * (u / X)) - 2 * (deriv W y * (u / X))) v :=
    (hy_d.mul hW'_y).sub (hW_y.const_mul 2)
  have hq : HasDerivAt
      (fun v' : ℝ => (((u * v' / X) * deriv W (u * v' / X) - 2 * W (u * v' / X)) / v') / u ^ 3)
      ((((u / X) * deriv W y + y * (deriv (deriv W) y * (u / X)) - 2 * (deriv W y * (u / X))) * v -
        (y * deriv W y - 2 * W y) * 1) / v ^ 2 / u ^ 3) v :=
    (hnum.div (hasDerivAt_id v) hv.ne').div_const (u ^ 3)
  rw [hq.deriv]
  dsimp only [y]
  field_simp [hX.ne', hu.ne', hv.ne']; ring

/-- Double tail sum for a window `W` supported in `[1, 5/4]`. -/
noncomputable def b13DoubleTail (W : ℝ → ℝ) (K : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc K ⌈(5 / 4 : ℝ) * X⌉₊,
    ∑ n ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊,
      ((μ k : ℝ) * fareyF n / ((k : ℝ) ^ 2 * (n : ℝ))) * W ((k : ℝ) * (n : ℝ) / X)

/-- Helper: `√(log (X / K)) ≤ √(log 2) + √(log (v / 2)) + √(log (u / K))` when `u ≥ K > 0`, `u*v ≥ X > 0`. -/
private lemma sqrt_log_split {X K u v : ℝ} (hX : 0 < X) (hK : 0 < K) (huK : K ≤ u)
    (huv : X ≤ u * v) :
    Real.sqrt (Real.log (X / K)) ≤
      Real.sqrt (Real.log 2) + Real.sqrt (Real.log (v / 2)) + Real.sqrt (Real.log (u / K)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hK huK
  have hv_pos : 0 < v := by nlinarith
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hle_prod : X / K ≤ 2 * (v / 2) * (u / K) := by
    rw [show 2 * (v / 2) * (u / K) = u * v / K by ring]
    exact div_le_div_of_nonneg_right huv hK.le
  have hlog_le : Real.log (X / K) ≤
      max 0 (Real.log 2) + max 0 (Real.log (v / 2)) + max 0 (Real.log (u / K)) := by
    calc Real.log (X / K)
        ≤ Real.log (2 * (v / 2) * (u / K)) := Real.log_le_log (div_pos hX hK) hle_prod
      _ = Real.log 2 + Real.log (v / 2) + Real.log (u / K) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity)]
      _ ≤ max 0 (Real.log 2) + max 0 (Real.log (v / 2)) + max 0 (Real.log (u / K)) :=
          add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hsq_eq : ∀ z : ℝ, Real.sqrt (max 0 z) = Real.sqrt z := fun z => by
    by_cases hz : 0 ≤ z
    · rw [max_eq_right hz]
    · rw [max_eq_left (le_of_not_ge hz), Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz)]
  calc Real.sqrt (Real.log (X / K))
      ≤ Real.sqrt (max 0 (Real.log 2) + max 0 (Real.log (v / 2)) + max 0 (Real.log (u / K))) :=
        Real.sqrt_le_sqrt hlog_le
    _ ≤ Real.sqrt (max 0 (Real.log 2) + max 0 (Real.log (v / 2))) + Real.sqrt (max 0 (Real.log (u / K))) :=
        hsqrt_add _ _ (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    _ ≤ Real.sqrt (max 0 (Real.log 2)) + Real.sqrt (max 0 (Real.log (v / 2))) +
          Real.sqrt (max 0 (Real.log (u / K))) :=
        add_le_add (hsqrt_add _ _ (le_max_left _ _) (le_max_left _ _)) le_rfl
    _ = Real.sqrt (Real.log 2) + Real.sqrt (Real.log (v / 2)) + Real.sqrt (Real.log (u / K)) := by
        rw [hsq_eq, hsq_eq, hsq_eq]

/-- Helper: `exp(c₂ * √(log(u / K))) / u² ≤ exp(c₂² / 2) * K^(-1/2) * u^(-3/2)` for `u ≥ K > 0`. -/
private lemma exp_sqrt_log_absorb {c₂ K u : ℝ} (hK : 0 < K) (huK : K ≤ u) :
    Real.exp (c₂ * Real.sqrt (Real.log (u / K))) / u ^ 2 ≤
      Real.exp (c₂ ^ 2 / 2) * K ^ (-(1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hK huK
  set s : ℝ := Real.sqrt (Real.log (u / K))
  have hs_sq : s ^ 2 = Real.log (u / K) := Real.sq_sqrt (Real.log_nonneg ((one_le_div hK).mpr huK))
  have hcomp : c₂ * s - s ^ 2 / 2 ≤ c₂ ^ 2 / 2 := by nlinarith [sq_nonneg (s - c₂)]
  have hrhs_eq : K ^ (-(1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2) = (u / K) ^ ((1 : ℝ) / 2) / u ^ 2 := by
    rw [Real.div_rpow hu_pos.le hK.le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hK.le]
    have hu_eq : u ^ (-(3 : ℝ) / 2) = u ^ ((1 : ℝ) / 2) / u ^ 2 := by
      rw [← Real.rpow_two u, ← Real.rpow_sub hu_pos]; congr 1; norm_num
    rw [hu_eq]; ring
  have hexp_uK : (u / K) ^ ((1 : ℝ) / 2) = Real.exp (s ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos (div_pos hu_pos hK), hs_sq]; congr 1; ring
  rw [mul_assoc, hrhs_eq, hexp_uK]
  have : Real.exp (c₂ * s) ≤ Real.exp (c₂ ^ 2 / 2) * Real.exp (s ^ 2 / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (c₂ * s) / u ^ 2
      ≤ (Real.exp (c₂ ^ 2 / 2) * Real.exp (s ^ 2 / 2)) / u ^ 2 :=
        div_le_div_of_nonneg_right this (sq_nonneg u)
    _ = Real.exp (c₂ ^ 2 / 2) * (Real.exp (s ^ 2 / 2) / u ^ 2) := by ring

/-- Helper: `∑_{n ∈ Icc 1 U} ∫_n^{n+1} 1_{[a,b]}(v) / v dv ≤ log(b / a)` for `0 < a < b`. -/
private lemma sum_indicator_inv_integral_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (U : ℕ) :
    (∑ n ∈ Finset.Icc 1 U,
      ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Set.Icc a b).indicator (fun t => 1 / t) v) ≤
      Real.log (b / a) := by
  let f : ℝ → ℝ := (Set.Icc a b).indicator (fun t => 1 / t)
  have hf_meas : Measurable f := (measurable_const.div measurable_id).indicator measurableSet_Icc
  have hf_int : ∀ p q : ℝ, 0 ≤ p → p ≤ q → IntervalIntegrable f volume p q := by
    intro p q _ _
    refine (intervalIntegrable_const (c := 1 / a)).mono_fun' hf_meas.aestronglyMeasurable ?_
    filter_upwards with t
    dsimp only [f]
    have hnn : 0 ≤ (Set.Icc a b).indicator (fun s : ℝ => 1 / s) t :=
      Set.indicator_nonneg (fun s hs => div_nonneg zero_le_one (lt_of_lt_of_le ha hs.1).le) t
    rw [Real.norm_of_nonneg hnn]
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]
      exact div_le_div_of_nonneg_left zero_le_one ha ht.1
    · rw [Set.indicator_of_notMem ht]; positivity
  have hsum_eq : (∑ n ∈ Finset.Icc 1 U, ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), f v) =
      ∫ v in (1 : ℝ)..((U + 1 : ℕ) : ℝ), f v := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => ((j + 1 : ℕ) : ℝ)) (f := f) (n := U)
      (fun j _ => hf_int ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ) (by positivity) (by push_cast; linarith))
    simp only [Nat.zero_add, Nat.cast_one] at h1
    rw [← h1]
    refine Finset.sum_nbij' (fun n => n - 1) (fun j => j + 1)
      (fun n hn => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
      (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)
      (fun _ _ => by omega)
      (fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        congr 1
        · exact_mod_cast (by omega : n = n - 1 + 1)
        · exact_mod_cast (by omega : n + 1 = n - 1 + 1 + 1))
  rw [hsum_eq, intervalIntegral.integral_of_le (by push_cast; linarith : (1 : ℝ) ≤ ((U + 1 : ℕ) : ℝ))]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hint_ab : IntegrableOn (fun t : ℝ => 1 / t) (Set.Icc a b) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  have hmono : (∫ v in Set.Ioc (1 : ℝ) ((U + 1 : ℕ) : ℝ) ∩ Set.Icc a b, (1 / v)) ≤
      ∫ v in Set.Icc a b, (1 / v) :=
    MeasureTheory.setIntegral_mono_set hint_ab
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have := lt_of_lt_of_le ha ht.1; positivity)
      (Set.inter_subset_right.eventuallyLE)
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  simpa only [one_div] using integral_inv h0

/-- Helper: `∑_{k ∈ Ioc K U} ∫_k^{k+1} u^(-3/2) du ≤ 2 * K^(-1/2)` for `K ≥ 1`. -/
private lemma sum_rpow_neg_three_halves_le {K U : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Ioc K U, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2)) ≤
      2 * (K : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcont_rpow : ∀ p q : ℝ, 0 < p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => u ^ (-(3 : ℝ) / 2)) volume p q := fun p q hp hpq =>
    (show ContinuousOn (fun u : ℝ => u ^ (-(3 : ℝ) / 2)) (Set.uIcc p q) from by
      rw [Set.uIcc_of_le hpq]
      intro u hu
      exact (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt).intervalIntegrable
  by_cases hKU : K ≤ U
  · have hsum_eq : (∑ k ∈ Finset.Ioc K U, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2)) =
        ∫ u in ((K + 1 : ℕ) : ℝ)..((U + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2) := by
      have h1 := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => ((K + 1 + j : ℕ) : ℝ)) (f := fun u : ℝ => u ^ (-(3 : ℝ) / 2)) (n := U - K)
        (fun j _ => hcont_rpow _ _ (by positivity) (by push_cast; linarith))
      rw [show K + 1 + 0 = K + 1 by omega, show K + 1 + (U - K) = U + 1 by omega] at h1
      rw [← h1]
      refine Finset.sum_nbij' (fun k => k - (K + 1)) (fun j => K + 1 + j)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega))
        (fun j hj => Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun k hk => by have := (Finset.mem_Ioc.mp hk).1; omega)
        (fun _ _ => by omega)
        (fun k hk => by
          have hk1 := (Finset.mem_Ioc.mp hk).1
          rw [show K + 1 + (k - (K + 1)) = k by omega, show K + 1 + (k - (K + 1) + 1) = k + 1 by omega])
    rw [hsum_eq]
    have hftc : (∫ u in ((K + 1 : ℕ) : ℝ)..((U + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2)) =
        (-2 * ((U + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) - (-2 * ((K + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
      have hKU1 : ((K + 1 : ℕ) : ℝ) ≤ ((U + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ U + 1)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => -2 * u ^ (-(1 : ℝ) / 2)) (fun u hu => ?_)
        (hcont_rpow _ _ (by positivity) hKU1)
      rw [Set.uIcc_of_le hKU1] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have hd := (Real.hasDerivAt_rpow_const (x := u) (p := -(1 : ℝ) / 2) (Or.inl hu_pos.ne')).const_mul (-2)
      refine hd.congr_deriv ?_
      have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
      rw [hexp]; ring
    rw [hftc]
    have hle : ((K + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ (K : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hK_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos _)
        (Real.rpow_le_rpow hK_pos.le (by push_cast; linarith) (by norm_num))
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((U + 1 : ℕ) : ℝ)) (-(1 : ℝ) / 2)]
  · have : Finset.Ioc K U = ∅ := by ext k; simp; omega
    rw [this, Finset.sum_empty]; positivity

private lemma b13DoubleTail_term1_bound {W W' : ℝ → ℝ} {B₁ C_M C_F c₁ c₂ X M_K : ℝ} {K U : ℕ}
    (hB₁ : 0 ≤ B₁) (hCM_nn : 0 ≤ C_M) (hCF_pos : 0 < C_F) (hc₂0 : 0 < c₂)
    (hX_pos : 0 < X) (hK : 1 ≤ K) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hW1_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → y * W' y - W y = 0)
    (hB₁_bd : ∀ y ∈ Set.Icc (1 : ℝ) (5 / 4), |y * W' y - W y| ≤ B₁)
    (hF_bd : ∀ x : ℝ, 1 ≤ x → |fareyFSum x| ≤ C_F * x * Real.exp (-c₂ * Real.sqrt (Real.log x)))
    (hMK : |M_K| ≤ C_M * (K : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))))
    (hgv_int_all : ∀ u a b : ℝ, 0 < u → 0 < a → a ≤ b →
      IntervalIntegrable (fun v => ((u * v / X) * W' (u * v / X) - W (u * v / X)) / (u ^ 2 * v ^ 2)) volume a b)
    (hbd_gv_ftc : ∀ u a b : ℝ, 0 < u → 0 < a → a ≤ b →
      W (u * b / X) / (u ^ 2 * b) - W (u * a / X) / (u ^ 2 * a) =
        ∫ v in a..b, ((u * v / X) * W' (u * v / X) - W (u * v / X)) / (u ^ 2 * v ^ 2)) :
    |-M_K * ∑ n ∈ Finset.Icc 1 U,
        fareyFSum (n : ℝ) * (W (((K + 1 : ℕ) : ℝ) * (n : ℝ) / X) / (((K + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ)) -
          W (((K + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / X) / (((K + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)))| ≤
      (C_M * C_F * B₁ * Real.exp (c₂ * Real.sqrt (Real.log 4)) * Real.log (5 / 4)) *
        Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  set C₁ : ℝ := C_M * C_F * B₁ * Real.exp (c₂ * Real.sqrt (Real.log 4)) * Real.log (5 / 4)
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCM_nn hCF_pos.le) hB₁) (Real.exp_pos _).le) hlog54_pos.le
  set u : ℝ := ((K + 1 : ℕ) : ℝ)
  have hu_pos : 0 < u := by positivity
  have hK_u_le : (K : ℝ) / u ^ 2 ≤ 1 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hK_pos]
    dsimp only [u]; push_cast; nlinarith
  set A₁ : ℝ := C_F * B₁ * Real.exp (c₂ * Real.sqrt (Real.log 4)) *
    Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / u ^ 2
  have hA₁_nn : 0 ≤ A₁ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCF_pos.le hB₁) (Real.exp_pos _).le) (Real.exp_pos _).le) (sq_nonneg u)
  set ind₁ : ℝ → ℝ := (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t)
  have hind₁_nn : ∀ t : ℝ, 0 ≤ ind₁ t := fun t =>
    Set.indicator_nonneg (fun s hs => div_nonneg zero_le_one (lt_of_lt_of_le (div_pos hX_pos hu_pos) hs.1).le) t
  set gv_u : ℝ → ℝ := fun v => ((u * v / X) * W' (u * v / X) - W (u * v / X)) / (u ^ 2 * v ^ 2)
  have hstep : ∀ n ∈ Finset.Icc 1 U,
      |fareyFSum (n : ℝ) * (W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ)) -
        W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)))| ≤
      A₁ * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), ind₁ v := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hftc := hbd_gv_ftc u (n : ℝ) ((n + 1 : ℕ) : ℝ) hu_pos hn_pos (by push_cast; linarith)
    rw [abs_mul, show W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ)) - W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)) =
        -(W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)) - W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ))) by ring,
        abs_neg, hftc]
    have hFn := hF_bd (n : ℝ) (by exact_mod_cast hn1)
    have hgv_abs : |∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), gv_u v| ≤
        ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), |gv_u v| :=
      intervalIntegral.abs_integral_le_integral_abs (by push_cast; linarith)
    have hint_gv_abs : IntervalIntegrable (fun v => |gv_u v|) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (hgv_int_all u (n : ℝ) ((n + 1 : ℕ) : ℝ) hu_pos hn_pos (by push_cast; linarith)).norm
    have hint_ind : IntervalIntegrable ind₁ volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine (intervalIntegrable_const (c := 1 / (X / u))).mono_fun'
        (((measurable_const.div measurable_id).indicator measurableSet_Icc).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (hind₁_nn t)]
      dsimp only [ind₁]
      by_cases ht : t ∈ Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)
      · rw [Set.indicator_of_mem ht]; exact div_le_div_of_nonneg_left zero_le_one (div_pos hX_pos hu_pos) ht.1
      · rw [Set.indicator_of_notMem ht]; positivity
    calc |fareyFSum (n : ℝ)| * |∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), gv_u v|
        ≤ |fareyFSum (n : ℝ)| * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), |gv_u v| :=
          mul_le_mul_of_nonneg_left hgv_abs (abs_nonneg _)
      _ = ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), |fareyFSum (n : ℝ)| * |gv_u v| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), A₁ * ind₁ v := by
          refine intervalIntegral.integral_mono_on (by push_cast; linarith)
            (hint_gv_abs.const_mul _) (hint_ind.const_mul _) fun v hv => ?_
          have hv_lo : (n : ℝ) ≤ v := hv.1
          have hv_pos : 0 < v := lt_of_lt_of_le hn_pos hv_lo
          set y : ℝ := u * v / X
          by_cases hy : y ∈ Set.Icc (1 : ℝ) (5 / 4)
          · have hv_mem : v ∈ Set.Icc (X / u) ((5 / 4 : ℝ) * X / u) :=
              ⟨(div_le_iff₀ hu_pos).mpr (by have := (le_div_iff₀ hX_pos).mp hy.1; linarith),
               (le_div_iff₀ hu_pos).mpr (by have := (div_le_iff₀ hX_pos).mp hy.2; linarith)⟩
            change |fareyFSum (n : ℝ)| * |gv_u v| ≤ A₁ * (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v
            rw [Set.indicator_of_mem hv_mem]
            have hn_ge : X / (4 * (K : ℝ)) ≤ (n : ℝ) := by
              have h1 : X / u ≤ v := hv_mem.1
              have hu_le : u ≤ 2 * (K : ℝ) := by dsimp only [u]; push_cast; linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
              have h2 : X / (2 * (K : ℝ)) ≤ X / u := div_le_div_of_nonneg_left hX_pos.le hu_pos hu_le
              have h3 : v / 2 ≤ (n : ℝ) := by
                have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                have hv2 : v ≤ (n : ℝ) + 1 := by exact_mod_cast hv.2
                linarith
              calc X / (4 * (K : ℝ)) = (X / (2 * (K : ℝ))) / 2 := by ring
                _ ≤ (X / u) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
                _ ≤ v / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
                _ ≤ (n : ℝ) := h3
            have hsq_ge : Real.sqrt (Real.log (X / (K : ℝ))) ≤
                Real.sqrt (Real.log 4) + Real.sqrt (Real.log (n : ℝ)) := by
              have hlog_le : Real.log (X / (K : ℝ)) ≤ Real.log 4 + Real.log (n : ℝ) := by
                calc Real.log (X / (K : ℝ))
                    = Real.log (4 * (X / (4 * (K : ℝ)))) := by congr 1; ring
                  _ ≤ Real.log (4 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
                  _ = Real.log 4 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
              have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
                intro a b ha hb
                refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
                rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
              exact (Real.sqrt_le_sqrt hlog_le).trans
                (hsqrt_add _ _ (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by exact_mod_cast hn1)))
            have hexp_n : Real.exp (-c₂ * Real.sqrt (Real.log (n : ℝ))) ≤
                Real.exp (c₂ * Real.sqrt (Real.log 4)) * Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hmul := mul_le_mul_of_nonneg_left hsq_ge hc₂0.le
              linarith
            have hden_pos : 0 < u ^ 2 * v ^ 2 := mul_pos (sq_pos_of_pos hu_pos) (sq_pos_of_pos hv_pos)
            have hgv_le : |gv_u v| ≤ B₁ / (u ^ 2 * v ^ 2) := by
              dsimp only [gv_u]
              rw [abs_div, abs_of_pos hden_pos]
              exact div_le_div_of_nonneg_right (hB₁_bd y hy) hden_pos.le
            have hvv : v * (1 / (u ^ 2 * v ^ 2)) = (1 / u ^ 2) * (1 / v) := by
              have hu_ne := hu_pos.ne'; have hv_ne := hv_pos.ne'
              field_simp [hu_ne, hv_ne]
            calc |fareyFSum (n : ℝ)| * |gv_u v|
                ≤ (C_F * (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (n : ℝ)))) * (B₁ / (u ^ 2 * v ^ 2)) :=
                  mul_le_mul hFn hgv_le (abs_nonneg _)
                    (mul_nonneg (mul_nonneg hCF_pos.le hn_pos.le) (Real.exp_pos _).le)
              _ ≤ (C_F * v * (Real.exp (c₂ * Real.sqrt (Real.log 4)) *
                    Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))))) * (B₁ / (u ^ 2 * v ^ 2)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_left hv_lo hCF_pos.le) hexp_n (Real.exp_pos _).le
                      (mul_nonneg hCF_pos.le hv_pos.le))
                    (div_nonneg hB₁ hden_pos.le)
              _ = (C_F * B₁ * Real.exp (c₂ * Real.sqrt (Real.log 4)) *
                    Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) * (v * (1 / (u ^ 2 * v ^ 2))) := by ring
              _ = A₁ * (1 / v) := by rw [hvv]; dsimp only [A₁]; ring
          · have hgv0 : gv_u v = 0 := by
              dsimp only [gv_u]; rw [hW1_supp y hy, zero_div]
            rw [hgv0, abs_zero, mul_zero]
            exact mul_nonneg hA₁_nn (hind₁_nn v)
      _ = A₁ * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), ind₁ v := intervalIntegral.integral_const_mul _ _
  have hh_bd : |∑ n ∈ Finset.Icc 1 U,
      fareyFSum (n : ℝ) * (W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ)) -
        W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)))| ≤ A₁ * Real.log (5 / 4) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 U,
            |fareyFSum (n : ℝ) * (W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ)) -
              W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 U, A₁ * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), ind₁ v :=
          Finset.sum_le_sum hstep
      _ = A₁ * ∑ n ∈ Finset.Icc 1 U, ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), ind₁ v :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ A₁ * Real.log (5 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hA₁_nn
          have hlog := sum_indicator_inv_integral_le (a := X / u) (b := (5 / 4 : ℝ) * X / u)
            (div_pos hX_pos hu_pos) (div_le_div_of_nonneg_right (by linarith) hu_pos.le) U
          rwa [show ((5 / 4 : ℝ) * X / u) / (X / u) = 5 / 4 by field_simp [hX_pos.ne', hu_pos.ne']] at hlog
  have hD_eq : Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) =
      Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring_nf
  rw [abs_mul, abs_neg, hD_eq]
  calc |M_K| * |∑ n ∈ Finset.Icc 1 U,
          fareyFSum (n : ℝ) * (W (u * (n : ℝ) / X) / (u ^ 2 * (n : ℝ)) -
            W (u * ((n + 1 : ℕ) : ℝ) / X) / (u ^ 2 * ((n + 1 : ℕ) : ℝ)))|
      ≤ (C_M * (K : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)))) * (A₁ * Real.log (5 / 4)) :=
        mul_le_mul hMK hh_bd (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCM_nn hK_pos.le) (Real.exp_pos _).le)
    _ = C₁ * (Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) *
          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) * ((K : ℝ) / u ^ 2) := by
        dsimp only [C₁, A₁]; ring
    _ ≤ C₁ * (Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) *
          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hK_u_le
          (mul_nonneg hC₁_nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    _ = C₁ * (Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) *
          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) / (K : ℝ) := by
        rw [mul_one_div]

/-- General 2D Abel summation bound for `b13DoubleTail W K X` supporting piecewise-`C²` kernels
(including `KernelLocalization.b13W4` as well as any `ContDiff ℝ 2 W` supported in `[1, 5/4]`). -/
theorem b13DoubleTail_bound_piecewise {W W' W'' : ℝ → ℝ} {B₁ B₂ C_M c c₁ c₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hW_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → W y = 0)
    (hW1_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → y * W' y - W y = 0)
    (hW2_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → 2 * W y - 2 * y * W' y + y ^ 2 * W'' y = 0)
    (hW_d1 : ∀ y : ℝ, 0 < y → HasDerivAt W (W' y) y)
    (hW'_cont : ContinuousOn W' (Set.Ioi 0))
    (hW1_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun y => (y * W' y - W y) / y ^ 2) volume a b)
    (hW2_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun y => (2 * W y - 2 * y * W' y + y ^ 2 * W'' y) / y ^ 2) volume a b)
    (hW2_ftc : ∀ a b : ℝ, 0 < a → a ≤ b →
      (b * W' b - 2 * W b) / b - (a * W' a - 2 * W a) / a =
        ∫ y in a..b, (2 * W y - 2 * y * W' y + y ^ 2 * W'' y) / y ^ 2)
    (hB₁_bd : ∀ y ∈ Set.Icc (1 : ℝ) (5 / 4), |y * W' y - W y| ≤ B₁)
    (hB₂_bd : ∀ y ∈ Set.Icc (1 : ℝ) (5 / 4), |2 * W y - 2 * y * W' y + y ^ 2 * W'' y| ≤ B₂)
    (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
      |b13DoubleTail W K X| ≤
        C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  obtain ⟨C_F, hCF_pos, hF_bd⟩ := fareyFSum_exp_bound hM hc₂0 hc₂c
  have hCM_nn : 0 ≤ C_M := hM.1
  have hM_bd := hM.2.2
  have _ := hc₁0
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  set C₁ : ℝ := C_M * C_F * B₁ * Real.exp (c₂ * Real.sqrt (Real.log 4)) * Real.log (5 / 4)
  set C₂ : ℝ := C_M * C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) * 2 * Real.log (5 / 4)
  have hC₁_nn : 0 ≤ C₁ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCM_nn hCF_pos.le) hB₁) (Real.exp_pos _).le) hlog54_pos.le
  have hC₂_nn : 0 ≤ C₂ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCM_nn hCF_pos.le) hB₂)
      (Real.exp_pos _).le) (Real.exp_pos _).le) (by norm_num)) hlog54_pos.le
  refine ⟨C₁ + C₂ + 1, by linarith, fun X K hX hK hKX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set U : ℕ := ⌈(5 / 4 : ℝ) * X⌉₊
  have hU_ge_K : K ≤ U := by
    have : (K : ℝ) ≤ (5 / 4 : ℝ) * X := by linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  let g : ℝ → ℝ → ℝ := fun u v => W (u * v / X) / (u ^ 2 * v)
  let gu : ℝ → ℝ → ℝ := fun u v => ((u * v / X) * W' (u * v / X) - 2 * W (u * v / X)) / (u ^ 3 * v)
  let gv : ℝ → ℝ → ℝ := fun u v => ((u * v / X) * W' (u * v / X) - W (u * v / X)) / (u ^ 2 * v ^ 2)
  let K2 : ℝ → ℝ := fun y => 2 * W y - 2 * y * W' y + y ^ 2 * W'' y
  have hW_cont : ContinuousOn W (Set.Ioi 0) := fun y hy => (hW_d1 y hy).continuousAt.continuousWithinAt
  -- Vanishing at U + 1
  have hU1_zero : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → ((U + 1 : ℕ) : ℝ) ≤ u ∨ ((U + 1 : ℕ) : ℝ) ≤ v → g u v = 0 := by
    intro u v hu hv hor
    dsimp only [g]
    have hgt : (5 / 4 : ℝ) < u * v / X := by
      rw [lt_div_iff₀ hX_pos]
      have hU_gt : (5 / 4 : ℝ) * X < ((U + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil ((5 / 4 : ℝ) * X); push_cast; linarith
      rcases hor with h | h <;> nlinarith
    rw [hW_supp _ (fun h => not_le_of_gt hgt h.2), zero_div]
  -- Rewrite b13DoubleTail extending inner sum to Icc 1 (U + 1) and outer sum to Ioc K (U + 1)
  let M : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, (μ j : ℝ)
  let F : ℕ → ℝ := fun n => fareyFSum (n : ℝ)
  have hF_diff : ∀ n : ℕ, 1 ≤ n → F n - F (n - 1) = fareyF n := fun n hn => by
    dsimp only [F, fareyFSum]
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hM_diff : ∀ k : ℕ, 1 ≤ k → M k - M (k - 1) = (μ k : ℝ) := fun k hk => by
    dsimp only [M]
    have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hF0 : F 0 = 0 := by simp [F, fareyFSum]
  have hrew1 : b13DoubleTail W K X =
      ∑ k ∈ Finset.Ioc K (U + 1), (μ k : ℝ) * ∑ n ∈ Finset.Icc 1 (U + 1), fareyF n * g (k : ℝ) (n : ℝ) := by
    unfold b13DoubleTail
    have hinner : ∀ k ∈ Finset.Ioc K U,
        (∑ n ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊,
          ((μ k : ℝ) * fareyF n / ((k : ℝ) ^ 2 * (n : ℝ))) * W ((k : ℝ) * (n : ℝ) / X)) =
        (μ k : ℝ) * ∑ n ∈ Finset.Icc 1 (U + 1), fareyF n * g (k : ℝ) (n : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [Finset.mul_sum]
      have hsub : Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊ ⊆ Finset.Icc 1 (U + 1) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        refine ⟨hn.1, hn.2.trans ?_⟩
        have hle : (5 / 4 : ℝ) * X / (k : ℝ) ≤ (5 / 4 : ℝ) * X :=
          div_le_self (by positivity) (by exact_mod_cast hk1)
        have hcl : ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊ ≤ U := Nat.ceil_mono hle
        omega
      calc _ = ∑ n ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊, (μ k : ℝ) * (fareyF n * g (k : ℝ) (n : ℝ)) :=
              Finset.sum_congr rfl fun n _ => by dsimp only [g]; ring
        _ = ∑ n ∈ Finset.Icc 1 (U + 1), (μ k : ℝ) * (fareyF n * g (k : ℝ) (n : ℝ)) := by
              refine Finset.sum_subset hsub fun n hn hnot => ?_
              have hgt_n : ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊ < n := by
                simp only [Finset.mem_Icc, not_and_or, not_le] at hn hnot
                rcases hnot with h | h <;> omega
              have hgt_y : (5 / 4 : ℝ) < (k : ℝ) * (n : ℝ) / X := by
                have h1 : (5 / 4 : ℝ) * X / (k : ℝ) < (n : ℝ) :=
                  lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hgt_n)
                have h2 := (div_lt_iff₀ hk_pos).mp h1
                rw [lt_div_iff₀ hX_pos]; linarith
              dsimp only [g]; rw [hW_supp _ (fun h => not_le_of_gt hgt_y h.2)]; simp
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_subset (fun k hk => by
      simp only [Finset.mem_Ioc] at hk ⊢; exact ⟨hk.1, by omega⟩) ?_
    intro k hk hnot
    have hkeq : k = U + 1 := by simp only [Finset.mem_Ioc] at hk hnot; omega
    subst hkeq
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n hn => ?_)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [hU1_zero _ _ (by push_cast; linarith) hn1 (Or.inl le_rfl), mul_zero]
  -- 1D Abel summation in n
  let h : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 U, F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ))
  have habel_n : ∀ k ∈ Finset.Ioc K (U + 1),
      (∑ n ∈ Finset.Icc 1 (U + 1), fareyF n * g (k : ℝ) (n : ℝ)) = h k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 1 ≤ k)
    have hind : ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 (m + 1), fareyF n * g (k : ℝ) (n : ℝ)) =
        F (m + 1) * g (k : ℝ) ((m + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Icc 1 m, F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      intro m
      induction m with
      | zero => simp [F, fareyFSum]
      | succ r ih =>
        have hsp1 : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsp2 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp1, Finset.sum_insert (by simp), ih, hsp2, Finset.sum_insert (by simp),
            ← hF_diff (r + 2) (by omega), show r + 2 - 1 = r + 1 by omega]
        ring
    rw [hind U, hU1_zero _ _ hk1 (by push_cast; linarith) (Or.inr le_rfl), mul_zero, zero_add]
  have hrew2 : b13DoubleTail W K X = ∑ k ∈ Finset.Ioc K (U + 1), (μ k : ℝ) * h k := by
    rw [hrew1]; refine Finset.sum_congr rfl fun k hk => by rw [habel_n k hk]
  -- 1D Abel summation in k
  have hh_U1 : h (U + 1) = 0 := by
    dsimp only [h]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [hU1_zero _ _ (by push_cast; linarith) hn1 (Or.inl le_rfl),
        hU1_zero _ _ (by push_cast; linarith) (by push_cast; linarith) (Or.inl le_rfl)]
    ring
  have habel_k : ∀ w : ℕ, K ≤ w →
      (∑ k ∈ Finset.Ioc K (w + 1), (μ k : ℝ) * h k) =
      M (w + 1) * h (w + 1) - M K * h (K + 1) +
        ∑ k ∈ Finset.Ioc K w, M k * (h k - h (k + 1)) := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      have hI : Finset.Ioc K (K + 1) = {K + 1} := by ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_singleton, ← hM_diff (K + 1) (by omega), show K + 1 - 1 = K by omega]
      simp; ring
    | succ r hr ihr =>
      have hsp1 : Finset.Ioc K (r + 2) = insert (r + 2) (Finset.Ioc K (r + 1)) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hsp2 : Finset.Ioc K (r + 1) = insert (r + 1) (Finset.Ioc K r) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp1, Finset.sum_insert (by simp), ihr, hsp2, Finset.sum_insert (by simp),
          ← hM_diff (r + 2) (by omega), show r + 2 - 1 = r + 1 by omega]
      ring
  have hrew3 : b13DoubleTail W K X =
      -M K * h (K + 1) + ∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1)) := by
    rw [hrew2, habel_k U hU_ge_K, hh_U1]; ring
  -- Bound Term 1: |M K * h (K + 1)|
  have hD_eq : Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) =
      Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) := by
    rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring
  have hM_le_c1 : ∀ k : ℕ, K ≤ k →
      |M k| ≤ C_M * (k : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) := fun k hk => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hK hk)
    have hmb := hM_bd (k : ℝ) hk1
    rw [Nat.floor_natCast] at hmb
    have hlog : Real.log (K : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hK_pos (by exact_mod_cast hk)
    have hexp : Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) ≤
        Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog, Real.sqrt_nonneg (Real.log (K : ℝ))])
    exact hmb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hgv_int_all : ∀ u a b : ℝ, 0 < u → 0 < a → a ≤ b → IntervalIntegrable (gv u) volume a b := by
    intro u a b hu ha hab
    have hci := hW1_int (u * a / X) (u * b / X) (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hu.le) hX_pos.le)
    have hcomp := (hci.comp_mul_left (c := u / X)).const_mul (1 / X ^ 2)
    have hrew_int : IntervalIntegrable
        (fun v => (1 / X ^ 2) * (((u / X * v) * W' (u / X * v) - W (u / X * v)) / (u / X * v) ^ 2))
        volume a b := by
      have ha_eq : (u * a / X) / (u / X) = a := by field_simp [hX_pos.ne', hu.ne']
      have hb_eq : (u * b / X) / (u / X) = b := by field_simp [hX_pos.ne', hu.ne']
      rwa [ha_eq, hb_eq] at hcomp
    refine hrew_int.congr fun v hv => ?_
    rw [Set.uIoc_of_le hab] at hv
    have hv_ne : v ≠ 0 := (lt_of_lt_of_le ha hv.1.le).ne'
    dsimp only [gv]
    rw [show u / X * v = u * v / X by ring]
    field_simp [hX_pos.ne', hu.ne', hv_ne]
  have hbd_gv_ftc : ∀ u a b : ℝ, 0 < u → 0 < a → a ≤ b →
      g u b - g u a = ∫ v in a..b, gv u v := by
    intro u a b hu ha hab
    have hsub : ∀ v ∈ Set.uIcc a b, HasDerivAt (g u) (gv u v) v := by
      intro v hv
      rw [Set.uIcc_of_le hab] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le ha hv.1
      have hlin : HasDerivAt (fun v' : ℝ => u * v' / X) (u / X) v := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id v).const_mul u).div_const X
      have hcomp := (hW_d1 (u * v / X) (by positivity)).comp v hlin
      have hden : HasDerivAt (fun v' : ℝ => u ^ 2 * v') (u ^ 2) v := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul (u ^ 2)
      refine (hcomp.div hden (by positivity)).congr_deriv ?_
      dsimp only [gv, Function.comp_def]
      field_simp [hX_pos.ne', hu.ne', hv_pos.ne']
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hsub (hgv_int_all u a b hu ha hab)).symm
  have hterm1 : |-M K * h (K + 1)| ≤
      C₁ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) :=
    b13DoubleTail_term1_bound hB₁ hCM_nn hCF_pos hc₂0 hX_pos hK hK_pos hW1_supp hB₁_bd hF_bd
      (hM_le_c1 K le_rfl) hgv_int_all hbd_gv_ftc
  -- Bound Term 2: |∑_{k ∈ Ioc K U} M k * (h k - h (k + 1))|
  have hterm2 : |∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1))| ≤
      C₂ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
    set E_val : ℝ := C_M * C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
      Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ))) * Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
      Real.log (5 / 4) * (K : ℝ) ^ (-(1 : ℝ) / 2)
    have hEval_nn : 0 ≤ E_val :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hCM_nn hCF_pos.le) hB₂) (Real.exp_pos _).le) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le) hlog54_pos.le) (Real.rpow_nonneg hK_pos.le _)
    have hk_step : ∀ k ∈ Finset.Ioc K U,
        |M k * (h k - h (k + 1))| ≤
        E_val * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2) := by
      intro k hk
      have hk_gtK : K < k := (Finset.mem_Ioc.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hdiff_h : h k - h (k + 1) =
          ∑ n ∈ Finset.Icc 1 U, F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
            (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ))) := by
        dsimp only [h]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [abs_mul, hdiff_h]
      have hMk := hM_le_c1 k hk_gtK.le
      have hinner_u : ∀ n ∈ Finset.Icc 1 U,
          |F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
            (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)))| ≤
          ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hgu_cont : ∀ v : ℝ, 0 < v → ContinuousOn (fun u => gu u v) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
          intro v hv
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          have hy_cont : ContinuousAt (fun t : ℝ => t * v / X) u := by fun_prop
          have hW1c : ContinuousAt (fun t : ℝ => W' (t * v / X)) u :=
            (hW'_cont.continuousAt (Ioi_mem_nhds (by positivity))).comp hy_cont
          have hWc : ContinuousAt (fun t : ℝ => W (t * v / X)) u :=
            (hW_cont.continuousAt (Ioi_mem_nhds (by positivity))).comp hy_cont
          exact (((hy_cont.mul hW1c).sub (continuousAt_const.mul hWc)).div
            (by fun_prop) (by positivity)).continuousWithinAt
        have hftc_u : ∀ v : ℝ, 0 < v →
            g ((k + 1 : ℕ) : ℝ) v - g (k : ℝ) v = ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), gu u v := by
          intro v hv
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => g u v) (fun u hu => ?_)
            (hgu_cont v hv).intervalIntegrable).symm
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          exact b13_u_deriv_hasDerivAt (hW_d1 (u * v / X) (by positivity)) hX_pos hu_pos hv
        have hcomb : g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
            (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)) =
            ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)) := by
          rw [show g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
                (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)) =
              (g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ)) -
              (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g (k : ℝ) (n : ℝ)) by ring,
              hftc_u _ (by positivity), hftc_u _ hn_pos,
              ← intervalIntegral.integral_sub (hgu_cont _ (by positivity)).intervalIntegrable
                (hgu_cont _ hn_pos).intervalIntegrable]
        rw [abs_mul, hcomb]
        calc |F n| * |∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ))|
            ≤ |F n| * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| :=
              mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by push_cast; linarith))
                (abs_nonneg _)
          _ = ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| :=
              (intervalIntegral.integral_const_mul _ _).symm
      have hgu_int_n : ∀ n ∈ Finset.Icc 1 U,
          IntervalIntegrable (fun u => |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)|)
            volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        refine (ContinuousOn.intervalIntegrable ?_)
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
        have hgc : ∀ v : ℝ, 0 < v → ContinuousAt (fun t : ℝ => gu t v) u := fun v hv => by
          have hy_cont : ContinuousAt (fun t : ℝ => t * v / X) u := by fun_prop
          have hW1c : ContinuousAt (fun t : ℝ => W' (t * v / X)) u :=
            (hW'_cont.continuousAt (Ioi_mem_nhds (by positivity))).comp hy_cont
          have hWc : ContinuousAt (fun t : ℝ => W (t * v / X)) u :=
            (hW_cont.continuousAt (Ioi_mem_nhds (by positivity))).comp hy_cont
          exact ((hy_cont.mul hW1c).sub (continuousAt_const.mul hWc)).div
            (by fun_prop) (by positivity)
        exact (continuousAt_const.mul ((hgc _ (by positivity)).sub (hgc _ hn_pos)).abs).continuousWithinAt
      have hsum_le_int :
          |∑ n ∈ Finset.Icc 1 U, F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
            (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)))| ≤
          ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 U, |F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
                (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 U, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| := Finset.sum_le_sum hinner_u
          _ = ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                ∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| :=
              (intervalIntegral.integral_finsetSum hgu_int_n).symm
      -- Pointwise in u ∈ [k, k+1] bound the inner sum over n
      have hpt_u : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          (∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)|) ≤
          (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
            Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) * Real.log (5 / 4) *
            (K : ℝ) ^ (-(1 : ℝ) / 2)) * u ^ (-(5 : ℝ) / 2) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
        have hu_ge_K : (K : ℝ) ≤ u := le_trans (by exact_mod_cast hk_gtK.le) hu.1
        have hstep_n : ∀ n ∈ Finset.Icc 1 U,
            |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| ≤
            (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
              Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
              (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) *
              ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hftc_v : gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ) =
              ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), K2 (u * v / X) / (u ^ 3 * v ^ 2) := by
            have hya : 0 < u * (n : ℝ) / X := by positivity
            have hyab : u * (n : ℝ) / X ≤ u * ((n + 1 : ℕ) : ℝ) / X :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by push_cast; linarith) hu_pos.le) hX_pos.le
            have h1 := hW2_ftc (u * (n : ℝ) / X) (u * ((n + 1 : ℕ) : ℝ) / X) hya hyab
            have hsub := intervalIntegral.integral_comp_mul_left
              (f := fun y => K2 y / y ^ 2) (c := u / X) (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
              (by positivity)
            have hlhs : gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ) =
                (1 / (u ^ 2 * X)) *
                  (((u * ((n + 1 : ℕ) : ℝ) / X) * W' (u * ((n + 1 : ℕ) : ℝ) / X) -
                      2 * W (u * ((n + 1 : ℕ) : ℝ) / X)) / (u * ((n + 1 : ℕ) : ℝ) / X) -
                   ((u * (n : ℝ) / X) * W' (u * (n : ℝ) / X) -
                      2 * W (u * (n : ℝ) / X)) / (u * (n : ℝ) / X)) := by
              dsimp only [gu]; field_simp [hX_pos.ne', hu_pos.ne', hn_pos.ne', (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
            rw [hlhs, h1]
            have hcomp_eq : (∫ y in (u * (n : ℝ) / X)..(u * ((n + 1 : ℕ) : ℝ) / X), K2 y / y ^ 2) =
                (u / X) * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), K2 (u * v / X) / (u * v / X) ^ 2 := by
              rw [show (∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), K2 (u * v / X) / (u * v / X) ^ 2) =
                    ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), K2 (u / X * v) / (u / X * v) ^ 2 from
                    intervalIntegral.integral_congr fun v _ => by congr 1 <;> ring,
                  hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : u / X ≠ 0), one_mul]
              rw [show u / X * (n : ℝ) = u * (n : ℝ) / X by ring,
                  show u / X * ((n + 1 : ℕ) : ℝ) = u * ((n + 1 : ℕ) : ℝ) / X by ring]
            rw [hcomp_eq, ← mul_assoc, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le (by push_cast; linarith)] at hv
            have hv_ne : v ≠ 0 := (lt_of_lt_of_le hn_pos hv.1).ne'
            field_simp [hX_pos.ne', hu_pos.ne', hv_ne]
          have hK2_int : IntervalIntegrable (fun v => |K2 (u * v / X) / (u ^ 3 * v ^ 2)|)
              volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
            have hci := hW2_int (u * (n : ℝ) / X) (u * ((n + 1 : ℕ) : ℝ) / X) (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by push_cast; linarith) hu_pos.le) hX_pos.le)
            have hcomp := (hci.comp_mul_left (c := u / X)).const_mul (1 / (u * X ^ 2))
            have ha_eq : (u * (n : ℝ) / X) / (u / X) = (n : ℝ) := by field_simp [hX_pos.ne', hu_pos.ne']
            have hb_eq : (u * ((n + 1 : ℕ) : ℝ) / X) / (u / X) = ((n + 1 : ℕ) : ℝ) := by
              field_simp [hX_pos.ne', hu_pos.ne']
            rw [ha_eq, hb_eq] at hcomp
            exact (hcomp.congr fun v hv => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at hv
              have hv_ne : v ≠ 0 := (lt_of_lt_of_le hn_pos hv.1.le).ne'
              rw [show u / X * v = u * v / X by ring]
              dsimp only [K2]; field_simp [hX_pos.ne', hu_pos.ne', hv_ne]).norm
          have hint_ind : IntervalIntegrable
              ((Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t))
              volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
            refine (intervalIntegrable_const (c := 1 / (X / u))).mono_fun
              (((measurable_const.div measurable_id).indicator measurableSet_Icc).aestronglyMeasurable) ?_
            filter_upwards with t
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun s hs => by have := lt_of_lt_of_le (div_pos hX_pos hu_pos) hs.1; positivity) t),
                Real.norm_of_nonneg (by positivity)]
            by_cases ht : t ∈ Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)
            · rw [Set.indicator_of_mem ht]; exact div_le_div_of_nonneg_left zero_le_one (div_pos hX_pos hu_pos) ht.1
            · rw [Set.indicator_of_notMem ht]; positivity
          rw [hftc_v]
          calc |F n| * |∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), K2 (u * v / X) / (u ^ 3 * v ^ 2)|
              ≤ |F n| * ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), |K2 (u * v / X) / (u ^ 3 * v ^ 2)| :=
                mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by push_cast; linarith))
                  (abs_nonneg _)
            _ = ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), |F n| * |K2 (u * v / X) / (u ^ 3 * v ^ 2)| :=
                (intervalIntegral.integral_const_mul _ _).symm
            _ ≤ ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                  (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                    Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                    (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) *
                    (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v := by
                refine intervalIntegral.integral_mono_on (by push_cast; linarith)
                  (hK2_int.const_mul _) (hint_ind.const_mul _) fun v hv => ?_
                have hv_lo : (n : ℝ) ≤ v := hv.1
                have hv_hi : v ≤ 2 * (n : ℝ) := by
                  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                  push_cast at hv; linarith [hv.2]
                have hv_pos : 0 < v := lt_of_lt_of_le hn_pos hv_lo
                set y : ℝ := u * v / X
                by_cases hy : y ∈ Set.Icc (1 : ℝ) (5 / 4)
                · have hv_mem : v ∈ Set.Icc (X / u) ((5 / 4 : ℝ) * X / u) :=
                    ⟨(div_le_iff₀ hu_pos).mpr (by have := (le_div_iff₀ hX_pos).mp hy.1; linarith),
                     (le_div_iff₀ hu_pos).mpr (by have := (div_le_iff₀ hX_pos).mp hy.2; linarith)⟩
                  rw [Set.indicator_of_mem hv_mem]
                  have huv : X ≤ u * v := (le_div_iff₀ hX_pos).mp hy.1 |> fun h => by linarith
                  have hsq := sqrt_log_split hX_pos hK_pos hu_ge_K huv
                  have hsq_vn : Real.sqrt (Real.log (v / 2)) ≤ Real.sqrt (Real.log (n : ℝ)) :=
                    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
                  have hexp_n : Real.exp (-c₂ * Real.sqrt (Real.log (n : ℝ))) ≤
                      Real.exp (c₂ * Real.sqrt (Real.log 2)) *
                        Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                        Real.exp (c₂ * Real.sqrt (Real.log (u / (K : ℝ)))) := by
                    rw [← Real.exp_add, ← Real.exp_add]
                    refine Real.exp_le_exp.mpr ?_
                    have hmul := mul_le_mul_of_nonneg_left (hsq.trans (add_le_add (add_le_add le_rfl hsq_vn) le_rfl)) hc₂0.le
                    linarith
                  have habs := exp_sqrt_log_absorb (c₂ := c₂) hK_pos hu_ge_K
                  have hFn := hF_bd (n : ℝ) (by exact_mod_cast hn1)
                  have hK2_abs : |K2 y / (u ^ 3 * v ^ 2)| ≤ B₂ / (u ^ 3 * v ^ 2) := by
                    rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 3 * v ^ 2)]
                    exact div_le_div_of_nonneg_right (hB₂_bd y hy) (by positivity)
                  have hu_pow : u ^ (-(3 : ℝ) / 2) / u = u ^ (-(5 : ℝ) / 2) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]; congr 1; norm_num
                  calc |F n| * |K2 y / (u ^ 3 * v ^ 2)|
                      ≤ (C_F * (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (n : ℝ)))) *
                          (B₂ / (u ^ 3 * v ^ 2)) :=
                        mul_le_mul hFn hK2_abs (abs_nonneg _) (by positivity)
                    _ ≤ (C_F * v * (Real.exp (c₂ * Real.sqrt (Real.log 2)) *
                          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                          Real.exp (c₂ * Real.sqrt (Real.log (u / (K : ℝ)))))) *
                          (B₂ / (u ^ 3 * v ^ 2)) :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul (mul_le_mul_of_nonneg_left hv_lo hCF_pos.le) hexp_n
                            (Real.exp_pos _).le (by positivity))
                          (by positivity)
                    _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) *
                          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) *
                          (Real.exp (c₂ * Real.sqrt (Real.log (u / (K : ℝ)))) / u ^ 2) *
                          (1 / (u * v)) := by field_simp [hu_pos.ne', hv_pos.ne']
                    _ ≤ (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) *
                          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ))))) *
                          (Real.exp (c₂ ^ 2 / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2)) *
                          (1 / (u * v)) :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left habs (by positivity)) (by positivity)
                    _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                          (K : ℝ) ^ (-(1 : ℝ) / 2) * (u ^ (-(3 : ℝ) / 2) / u)) * (1 / v) := by
                        field_simp [hu_pos.ne', hv_pos.ne']
                    _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                          Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                          (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) * (1 / v) := by rw [hu_pow]
                · have h0 : K2 y = 0 := hW2_supp y hy
                  rw [h0, zero_div, abs_zero, mul_zero]
                  exact mul_nonneg (by positivity)
                    (Set.indicator_nonneg (fun s hs => by have := lt_of_lt_of_le (div_pos hX_pos hu_pos) hs.1; positivity) v)
            _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                  Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                  (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) *
                  ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                    (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v :=
                intervalIntegral.integral_const_mul _ _
        calc ∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)|
            ≤ ∑ n ∈ Finset.Icc 1 U,
                (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                  Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                  (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) *
                  ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                    (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v :=
              Finset.sum_le_sum hstep_n
          _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) *
                ∑ n ∈ Finset.Icc 1 U,
                  ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                    (Set.Icc (X / u) ((5 / 4 : ℝ) * X / u)).indicator (fun t => 1 / t) v := by
              rw [← Finset.mul_sum]
          _ ≤ (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
                (K : ℝ) ^ (-(1 : ℝ) / 2) * u ^ (-(5 : ℝ) / 2)) * Real.log (5 / 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hlog := sum_indicator_inv_integral_le (a := X / u) (b := (5 / 4 : ℝ) * X / u)
                (div_pos hX_pos hu_pos) (div_le_div_of_nonneg_right (by linarith) hu_pos.le) U
              rwa [show ((5 / 4 : ℝ) * X / u) / (X / u) = 5 / 4 by field_simp [hX_pos.ne', hu_pos.ne']] at hlog
          _ = (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) * Real.log (5 / 4) *
                (K : ℝ) ^ (-(1 : ℝ) / 2)) * u ^ (-(5 : ℝ) / 2) := by ring
      have hsum_int : IntervalIntegrable
          (fun u => ∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)|)
          volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        have haux : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 U →
            IntervalIntegrable (fun u => ∑ n ∈ S, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)|)
              volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert n s hns ih =>
            intro hsub
            simp_rw [Finset.sum_insert hns]
            exact (hgu_int_n n (hsub (Finset.mem_insert_self n s))).add
              (ih ((Finset.subset_insert n s).trans hsub))
        exact haux (Finset.Icc 1 U) Subset.rfl
      have hpow_int : IntervalIntegrable (fun u : ℝ => u ^ (-(5 : ℝ) / 2)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          exact (Real.continuousAt_rpow_const u _ (Or.inl hu_pos.ne')).continuousWithinAt)
      have hpow32_int : IntervalIntegrable (fun u : ℝ => u ^ (-(3 : ℝ) / 2)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          exact (Real.continuousAt_rpow_const u _ (Or.inl hu_pos.ne')).continuousWithinAt)
      calc |M k| * |∑ n ∈ Finset.Icc 1 U, F n * (g (k : ℝ) (n : ℝ) - g (k : ℝ) ((n + 1 : ℕ) : ℝ) -
              (g ((k + 1 : ℕ) : ℝ) (n : ℝ) - g ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ)))|
          ≤ (C_M * (k : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)))) *
              ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                ∑ n ∈ Finset.Icc 1 U, |F n| * |gu u ((n + 1 : ℕ) : ℝ) - gu u (n : ℝ)| :=
            mul_le_mul hMk hsum_le_int (abs_nonneg _) (by positivity)
        _ ≤ (C_M * (k : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)))) *
              ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (C_F * B₂ * Real.exp (c₂ * Real.sqrt (Real.log 2)) * Real.exp (c₂ ^ 2 / 2) *
                  Real.exp (-c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) * Real.log (5 / 4) *
                  (K : ℝ) ^ (-(1 : ℝ) / 2)) * u ^ (-(5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on (by push_cast; linarith) hsum_int (hpow_int.const_mul _) hpt_u)
              (by positivity)
        _ = E_val * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (k : ℝ) * u ^ (-(5 : ℝ) / 2) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            dsimp only [E_val]; ring
        _ ≤ E_val * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on (by push_cast; linarith) (hpow_int.const_mul _) hpow32_int fun u hu => ?_)
              hEval_nn
            have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
            calc (k : ℝ) * u ^ (-(5 : ℝ) / 2)
                ≤ u * u ^ (-(5 : ℝ) / 2) := mul_le_mul_of_nonneg_right hu.1 (Real.rpow_nonneg hu_pos.le _)
              _ = u ^ (1 : ℝ) * u ^ (-(5 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = u ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_add hu_pos]; congr 1; norm_num
    calc |∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1))|
        ≤ ∑ k ∈ Finset.Ioc K U, |M k * (h k - h (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K U, E_val * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2) :=
          Finset.sum_le_sum hk_step
      _ = E_val * ∑ k ∈ Finset.Ioc K U, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-(3 : ℝ) / 2) := by
          rw [← Finset.mul_sum]
      _ ≤ E_val * (2 * (K : ℝ) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_three_halves_le hK) hEval_nn
      _ = C₂ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) *
            ((K : ℝ) ^ (-(1 : ℝ) / 2) * (K : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [hD_eq]; dsimp only [E_val, C₂]; ring
      _ = C₂ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
          rw [← Real.rpow_add hK_pos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]; ring
  rw [hrew3]
  have htri := abs_add_le (-M K * h (K + 1)) (∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1)))
  calc |-M K * h (K + 1) + ∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1))|
      ≤ |-M K * h (K + 1)| + |∑ k ∈ Finset.Ioc K U, M k * (h k - h (k + 1))| := htri
    _ ≤ C₁ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) +
        C₂ * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) :=
        add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by ring
    _ ≤ (C₁ + C₂ + 1) * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hK_pos.le

/-- Double tail bound for any `C²` window `W` supported in `[1, 5/4]`. -/
theorem b13DoubleTail_bound {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hW_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → W y = 0)
    {C_M c c₁ c₂ : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
      |b13DoubleTail W K X| ≤
        C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  have hW_diff : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW'_cd : ContDiff ℝ 1 (deriv W) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ ((1 : ℕ) + 1) W from hW) |>.2.2
  have hW'_diff : Differentiable ℝ (deriv W) := hW'_cd.differentiable (by norm_num)
  have hW'_cont : Continuous (deriv W) := hW'_cd.continuous
  have hW''_cont : Continuous (deriv (deriv W)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (show ContDiff ℝ ((0 : ℕ) + 1) (deriv W) from hW'_cd)).2.2.continuous
  have hW'_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → deriv W y = 0 := fun y hy => by
    have hopen : IsOpen (Set.Icc (1 : ℝ) (5 / 4))ᶜ := isClosed_Icc.isOpen_compl
    have hev : W =ᶠ[nhds y] 0 := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hW_supp z hz
    rw [hev.deriv_eq]; simp
  have hW''_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → deriv (deriv W) y = 0 := fun y hy => by
    have hopen : IsOpen (Set.Icc (1 : ℝ) (5 / 4))ᶜ := isClosed_Icc.isOpen_compl
    have hev : deriv W =ᶠ[nhds y] 0 := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hW'_supp z hz
    rw [hev.deriv_eq]; simp
  have hc1 : Continuous (fun y : ℝ => |y * deriv W y - W y|) := by fun_prop
  have hc2 : Continuous (fun y : ℝ => |2 * W y - 2 * y * deriv W y + y ^ 2 * deriv (deriv W) y|) := by fun_prop
  have hne : (Set.Icc (1 : ℝ) (5 / 4)).Nonempty := ⟨1, by norm_num, by norm_num⟩
  obtain ⟨y1, _, hy1⟩ := isCompact_Icc.exists_isMaxOn hne hc1.continuousOn
  obtain ⟨y2, _, hy2⟩ := isCompact_Icc.exists_isMaxOn hne hc2.continuousOn
  have hK2_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun y => (2 * W y - 2 * y * deriv W y + y ^ 2 * deriv (deriv W) y) / y ^ 2) volume a b :=
    fun a b ha hab =>
      (show ContinuousOn (fun y => (2 * W y - 2 * y * deriv W y + y ^ 2 * deriv (deriv W) y) / y ^ 2) (Set.uIcc a b) from by
        rw [Set.uIcc_of_le hab]; intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
        exact ((((continuousAt_const.mul hW_diff.continuous.continuousAt).sub
          ((continuousAt_const.mul continuousAt_id).mul hW'_cont.continuousAt)).add
          ((continuousAt_id.pow 2).mul hW''_cont.continuousAt)).div
          (by fun_prop) (by positivity)).continuousWithinAt).intervalIntegrable
  refine b13DoubleTail_bound_piecewise
    (W := W) (W' := deriv W) (W'' := deriv (deriv W))
    (B₁ := |y1 * deriv W y1 - W y1|) (B₂ := |2 * W y2 - 2 * y2 * deriv W y2 + y2 ^ 2 * deriv (deriv W) y2|)
    (abs_nonneg _) (abs_nonneg _)
    hW_supp
    (fun y hy => by rw [hW_supp y hy, hW'_supp y hy]; ring)
    (fun y hy => by rw [hW_supp y hy, hW'_supp y hy, hW''_supp y hy]; ring)
    (fun y _ => (hW_diff y).hasDerivAt)
    hW'_cont.continuousOn
    (fun a b ha hab =>
      (show ContinuousOn (fun y => (y * deriv W y - W y) / y ^ 2) (Set.uIcc a b) from by
        rw [Set.uIcc_of_le hab]; intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
        exact (((continuousAt_id.mul hW'_cont.continuousAt).sub hW_diff.continuous.continuousAt).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).continuousWithinAt).intervalIntegrable)
    hK2_int
    (fun a b ha hab => by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (y * deriv W y - 2 * W y) / y) (fun y hy => ?_) (hK2_int a b ha hab)).symm
      rw [Set.uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
      have hnum := ((hasDerivAt_id y).mul (hW'_diff y).hasDerivAt).sub ((hW_diff y).hasDerivAt.const_mul 2)
      refine (hnum.div (hasDerivAt_id y) hy_pos.ne').congr_deriv ?_
      have hy_ne : y ≠ 0 := hy_pos.ne'
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq, one_mul, mul_one]
      field_simp [hy_ne]; ring)
    (fun y hy => hy1 hy)
    (fun y hy => hy2 hy)
    hM hc₁0 hc₁c hc₂0 hc₂c

/-- General reduced cutoff decomposition from a double-tail exponential bound. -/
theorem b13_reduced_cutoff_decomp_of_tail_bound {W : ℝ → ℝ} {B₀ C_R c₁ c₂ a : ℝ}
    (hB₀ : 0 ≤ B₀) (hW_bd : ∀ y : ℝ, |W y| ≤ B₀)
    (hCR : 0 < C_R) (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂)
    (hTail : ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
      |b13DoubleTail W K X| ≤
        C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ))
    (ha0 : 0 < a) (ha_lt : a < (c₁ + c₂) / Real.sqrt 2) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      |b13DoubleTail W ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊ X| ≤
        C_0 * X ^ (-(1 : ℝ) / 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcont : Continuous (fun δ : ℝ => c₁ * Real.sqrt (1 / 2 - δ) + c₂ / Real.sqrt 2) := by fun_prop
  have hval0 : a < c₁ * Real.sqrt (1 / 2 - 0) + c₂ / Real.sqrt 2 := by
    have hs : Real.sqrt (1 / 2 - 0) = 1 / Real.sqrt 2 := by
      rw [sub_zero, one_div, Real.sqrt_inv, one_div]
    rw [hs]
    have : c₁ * (1 / Real.sqrt 2) + c₂ / Real.sqrt 2 = (c₁ + c₂) / Real.sqrt 2 := by ring
    linarith
  have hnhds : ∀ᶠ δ : ℝ in nhds 0, a < c₁ * Real.sqrt (1 / 2 - δ) + c₂ / Real.sqrt 2 :=
    (hcont.continuousAt.eventually (lt_mem_nhds hval0))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  set δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_good : a < c₁ * Real.sqrt (1 / 2 - δ) + c₂ / Real.sqrt 2 := by
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Pick X0 large enough that for all X ≥ X0:
  -- (1) R(X) = √X * exp(-a√(log X)) ≥ 2
  -- (2) log(R(X)/2) ≥ (1/2 - δ) * log X
  have h1_ev : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X)) := by
    have hlog_ev : ∀ᶠ t : ℝ in Filter.atTop, Real.log 2 ≤ t / 2 - a * Real.sqrt t := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 ((2 * (max (Real.log 2) 1 + a)) ^ 2))] with t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have hsq : 2 * (max (Real.log 2) 1 + a) ≤ Real.sqrt t := by
        have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) ht)
        rwa [Real.sqrt_sq (by linarith [le_max_right (Real.log 2) 1])] at this
      have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
      have hfac : t / 2 - a * Real.sqrt t = Real.sqrt t * (Real.sqrt t / 2 - a) := by
        rw [mul_sub, show Real.sqrt t * (Real.sqrt t / 2) = Real.sqrt t ^ 2 / 2 by ring,
            Real.sq_sqrt (by linarith)]; ring
      rw [hfac]
      nlinarith [le_max_left (Real.log 2) 1, le_max_right (Real.log 2) 1]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually hlog_ev] with X hX h
    have hsq : Real.sqrt X = Real.exp (Real.log X / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hsq, ← Real.exp_add]
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_log (by norm_num)] at this
    exact this.trans_eq (by ring_nf)
  have h2_ev : ∀ᶠ X : ℝ in Filter.atTop,
      (1 / 2 - δ) * Real.log X ≤ Real.log (Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X)) / 2) := by
    have hlog_ev : ∀ᶠ t : ℝ in Filter.atTop, (1 / 2 - δ) * t ≤ t / 2 - a * Real.sqrt t - Real.log 2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 (((a + 1) / δ) ^ 2))] with t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have hsq : (a + 1) / δ ≤ Real.sqrt t := by
        have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) ht)
        rwa [Real.sqrt_sq (by positivity)] at this
      have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hmul : a + 1 ≤ δ * Real.sqrt t := by
        have h1 := mul_le_mul_of_nonneg_left hsq hδ_pos.le
        have h2 : δ * ((a + 1) / δ) = a + 1 := mul_div_cancel₀ _ hδ_pos.ne'
        linarith
      have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
      have hgoal : (a + 1) * Real.sqrt t ≤ δ * t := by
        calc (a + 1) * Real.sqrt t ≤ (δ * Real.sqrt t) * Real.sqrt t :=
              mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg t)
          _ = δ * Real.sqrt t ^ 2 := by ring
          _ = δ * t := by rw [ht_sq]
      nlinarith
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually hlog_ev] with X hX h
    have hsq : Real.sqrt X = Real.exp (Real.log X / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hsq, ← Real.exp_add, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (Filter.Eventually.and (Filter.eventually_ge_atTop (1 : ℝ))
    (Filter.Eventually.and h1_ev h2_ev))
  set X_hi : ℝ := max X0 1
  have hXhi_ge1 : 1 ≤ X_hi := le_max_right _ _
  set C_small : ℝ := ((5 / 4 : ℝ) * X_hi + 1) ^ 2 * B₀ * Real.sqrt X_hi
  refine ⟨max (2 * C_R) C_small, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun X hX1 => ?_⟩
  have hX_pos : 0 < X := by linarith
  by_cases hbig : X_hi ≤ X
  · rcases hX0 X (le_trans (le_max_left _ _) hbig) with ⟨_, h1, h2⟩
    set R : ℝ := Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))
    set KX : ℕ := ⌊R⌋₊
    have hKX_ge1 : 1 ≤ KX := Nat.le_floor (by push_cast; linarith)
    have hKX_ge_half : R / 2 ≤ (KX : ℝ) := by
      have := Nat.lt_floor_add_one R; linarith
    have hKX_le_R : (KX : ℝ) ≤ R := Nat.floor_le (by positivity)
    have hR_le_sqrt : R ≤ Real.sqrt X := by
      dsimp only [R]
      have hexp1 : Real.exp (-a * Real.sqrt (Real.log X)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])
      nlinarith [Real.sqrt_nonneg X]
    have hsqrt_le_X : Real.sqrt X ≤ X := by
      have := Real.sqrt_le_sqrt (by nlinarith : X ≤ X ^ 2)
      rwa [Real.sqrt_sq hX_pos.le] at this
    have hKX_le_X : (KX : ℝ) ≤ X := hKX_le_R.trans (hR_le_sqrt.trans hsqrt_le_X)
    have hlogK : (1 / 2 - δ) * Real.log X ≤ Real.log (KX : ℝ) :=
      h2.trans (Real.log_le_log (by linarith) hKX_ge_half)
    have hsqK : Real.sqrt (1 / 2 - δ) * Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log (KX : ℝ)) := by
      have := Real.sqrt_le_sqrt hlogK
      rwa [Real.sqrt_mul (by linarith)] at this
    have hlogXK : (1 / 2 : ℝ) * Real.log X ≤ Real.log (X / (KX : ℝ)) := by
      have hge : Real.sqrt X ≤ X / (KX : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hKX_ge1)]
        calc Real.sqrt X * (KX : ℝ) ≤ Real.sqrt X * Real.sqrt X :=
              mul_le_mul_of_nonneg_left (hKX_le_R.trans hR_le_sqrt) (Real.sqrt_nonneg X)
          _ = X := Real.mul_self_sqrt hX_pos.le
      calc (1 / 2 : ℝ) * Real.log X = Real.log (Real.sqrt X) := by
            rw [Real.log_sqrt hX_pos.le]; ring
        _ ≤ Real.log (X / (KX : ℝ)) := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hge
    have hsqXK : Real.sqrt (Real.log X) / Real.sqrt 2 ≤ Real.sqrt (Real.log (X / (KX : ℝ))) := by
      have := Real.sqrt_le_sqrt hlogXK
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, Real.sqrt_inv,
           show (Real.sqrt 2)⁻¹ * Real.sqrt (Real.log X) = Real.sqrt (Real.log X) / Real.sqrt 2 by ring] at this
    have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log (KX : ℝ)) - c₂ * Real.sqrt (Real.log (X / (KX : ℝ)))) ≤
        Real.exp (-a * Real.sqrt (Real.log X)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsum : a * Real.sqrt (Real.log X) ≤
          c₁ * Real.sqrt (Real.log (KX : ℝ)) + c₂ * Real.sqrt (Real.log (X / (KX : ℝ))) := by
        have h1' : c₁ * Real.sqrt (1 / 2 - δ) * Real.sqrt (Real.log X) ≤
            c₁ * Real.sqrt (Real.log (KX : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqK hc₁0.le
        have h2' : c₂ / Real.sqrt 2 * Real.sqrt (Real.log X) ≤
            c₂ * Real.sqrt (Real.log (X / (KX : ℝ))) := by
          rw [show c₂ / Real.sqrt 2 * Real.sqrt (Real.log X) =
              c₂ * (Real.sqrt (Real.log X) / Real.sqrt 2) by ring]
          exact mul_le_mul_of_nonneg_left hsqXK hc₂0.le
        have h3' : a * Real.sqrt (Real.log X) ≤
            (c₁ * Real.sqrt (1 / 2 - δ) + c₂ / Real.sqrt 2) * Real.sqrt (Real.log X) :=
          mul_le_mul_of_nonneg_right hδ_good.le (Real.sqrt_nonneg _)
        linarith
      linarith
    have hpow_eq : (Real.sqrt X)⁻¹ = X ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hX_pos.le]; congr 1; ring
    calc |b13DoubleTail W KX X|
        ≤ C_R * Real.exp (-c₁ * Real.sqrt (Real.log (KX : ℝ)) - c₂ * Real.sqrt (Real.log (X / (KX : ℝ)))) / (KX : ℝ) :=
          hTail X KX hX1 hKX_ge1 hKX_le_X
      _ ≤ C_R * Real.exp (-a * Real.sqrt (Real.log X)) / (R / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hexp_le hCR.le) (by linarith) hKX_ge_half
      _ = (2 * C_R) * X ^ (-(1 : ℝ) / 2) := by
          rw [← hpow_eq]; dsimp only [R]
          have he_ne : Real.exp (-a * Real.sqrt (Real.log X)) ≠ 0 := (Real.exp_pos _).ne'
          have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
          field_simp [he_ne, hs_ne]
      _ ≤ max (2 * C_R) C_small * X ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)
  · -- Bounded regime: 1 ≤ X < X_hi
    have hX_lt : X ≤ X_hi := le_of_not_ge hbig
    set KX : ℕ := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
    set U : ℕ := ⌈(5 / 4 : ℝ) * X⌉₊
    have hU_le : (U : ℝ) ≤ (5 / 4 : ℝ) * X_hi + 1 := by
      have h1 : (U : ℝ) < (5 / 4 : ℝ) * X + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have htriv : |b13DoubleTail W KX X| ≤ ((5 / 4 : ℝ) * X_hi + 1) ^ 2 * B₀ := by
      unfold b13DoubleTail
      calc _ ≤ ∑ k ∈ Finset.Ioc KX U, ∑ n ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊,
                |((μ k : ℝ) * fareyF n / ((k : ℝ) ^ 2 * (n : ℝ))) * W ((k : ℝ) * (n : ℝ) / X)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ k ∈ Finset.Ioc KX U, ∑ _n ∈ Finset.Icc 1 U, B₀ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            have hsub : Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊ ⊆ Finset.Icc 1 U :=
              Finset.Icc_subset_Icc le_rfl (Nat.ceil_mono (div_le_self (by positivity) (by exact_mod_cast hk1)))
            calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) * X / (k : ℝ)⌉₊, B₀ := by
                    refine Finset.sum_le_sum fun n hn => ?_
                    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ 2 * (n : ℝ))]
                    have hmu := abs_moebius_le_one k
                    have hf := abs_fareyF_le_one n
                    have hnum : |(μ k : ℝ)| * |fareyF n| ≤ 1 := by
                      nlinarith [abs_nonneg (μ k : ℝ), abs_nonneg (fareyF n)]
                    have hden : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) := by
                      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                      nlinarith
                    have hfrac : |(μ k : ℝ)| * |fareyF n| / ((k : ℝ) ^ 2 * (n : ℝ)) ≤ 1 :=
                      (div_le_one (by positivity)).mpr (hnum.trans hden)
                    exact (mul_le_mul hfrac (hW_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              _ ≤ ∑ _n ∈ Finset.Icc 1 U, B₀ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hB₀
        _ = ((Finset.Ioc KX U).card : ℝ) * ((U : ℝ) * B₀) := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (U : ℝ) * ((U : ℝ) * B₀) := by
            have hc : (Finset.Ioc KX U).card ≤ U := by rw [Nat.card_Ioc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = (U : ℝ) ^ 2 * B₀ := by ring
        _ ≤ ((5 / 4 : ℝ) * X_hi + 1) ^ 2 * B₀ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hU_le 2) hB₀
    have h1_le : 1 ≤ Real.sqrt X_hi * X ^ (-(1 : ℝ) / 2) := by
      rw [show X ^ (-(1 : ℝ) / 2) = (Real.sqrt X)⁻¹ by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hX_pos.le]; congr 1; ring,
          ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hX_pos)]
      exact Real.sqrt_le_sqrt hX_lt
    calc |b13DoubleTail W KX X|
        ≤ ((5 / 4 : ℝ) * X_hi + 1) ^ 2 * B₀ * 1 := by linarith
      _ ≤ ((5 / 4 : ℝ) * X_hi + 1) ^ 2 * B₀ * (Real.sqrt X_hi * X ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C_small * X ^ (-(1 : ℝ) / 2) := by dsimp only [C_small]; ring
      _ ≤ max (2 * C_R) C_small * X ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX_pos.le _)

/-- Reduced cutoff decomposition for any `C²` window `W` supported in `[1, 5/4]`. -/
theorem b13_reduced_cutoff_decomp {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hW_supp : ∀ y : ℝ, y ∉ Set.Icc (1 : ℝ) (5 / 4) → W y = 0)
    {C_M c c₁ c₂ a : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c)
    (ha0 : 0 < a) (ha_lt : a < (c₁ + c₂) / Real.sqrt 2) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      |b13DoubleTail W ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊ X| ≤
        C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_R, hCR, hTail⟩ := b13DoubleTail_bound hW hW_supp hM hc₁0 hc₁c hc₂0 hc₂c
  have hcW : Continuous (fun y : ℝ => |W y|) := hW.continuous.abs
  obtain ⟨y0, _, hy0⟩ := isCompact_Icc.exists_isMaxOn (⟨1, by norm_num, by norm_num⟩ : (Set.Icc (1 : ℝ) (5 / 4)).Nonempty) hcW.continuousOn
  have hW_bd : ∀ y : ℝ, |W y| ≤ |W y0| := fun y => by
    by_cases hy : y ∈ Set.Icc (1 : ℝ) (5 / 4)
    · exact hy0 hy
    · rw [hW_supp y hy, abs_zero]; exact abs_nonneg _
  exact b13_reduced_cutoff_decomp_of_tail_bound (abs_nonneg _) hW_bd hCR hc₁0 hc₂0 hTail ha0 ha_lt

/-! ## Concrete specialization to `KernelLocalization.b13W4` -/

/-- First derivative of `KernelLocalization.b13W4` on `(0, ∞)`. -/
noncomputable def b13W4' (y : ℝ) : ℝ :=
  if 0 < y then b13phi2 (Real.log y) / y else 0

/-- Piecewise second derivative of `KernelLocalization.b13W4` on `(0, ∞)`. -/
noncomputable def b13W4'' (y : ℝ) : ℝ :=
  if 0 < y then (b13phi3 (Real.log y) - b13phi2 (Real.log y)) / y ^ 2 else 0

private lemma hasDerivAt_kposPart_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ => (KernelLocalization.posPart t) ^ 2 / 2) (KernelLocalization.posPart x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ => (KernelLocalization.posPart t) ^ 2 / 2) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp [KernelLocalization.posPart, max_eq_right ht.le]
    rw [show KernelLocalization.posPart x = 0 by simp [KernelLocalization.posPart, max_eq_right hlt.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show KernelLocalization.posPart 0 = 0 by simp [KernelLocalization.posPart]]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < 2 * ε)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, KernelLocalization.posPart, max_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
      smul_eq_mul, mul_zero, Real.norm_eq_abs]
    have hmp : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    have hmp_nn : 0 ≤ max h 0 := le_max_right h 0
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have hev : (fun t : ℝ => (KernelLocalization.posPart t) ^ 2 / 2) =ᶠ[nhds x] fun t => t ^ 2 / 2 := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp [KernelLocalization.posPart, max_eq_left ht.le]
    rw [show KernelLocalization.posPart x = x by simp [KernelLocalization.posPart, max_eq_left hgt.le]]
    exact (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_b13phi1 (t : ℝ) : HasDerivAt b13phi1 (b13phi2 t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range 5) fun j _ =>
    (((hasDerivAt_kposPart_sq_div_two (t - (j : ℝ) * b13a)).comp t
      ((hasDerivAt_id t).sub_const ((j : ℝ) * b13a))).const_mul
      (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)))
  have heq : (fun x : ℝ => ∑ j ∈ Finset.range 5,
      ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
        (KernelLocalization.posPart (x - (j : ℝ) * b13a) ^ 2 / 2)) = b13phi1 := by
    funext x; unfold b13phi1; refine Finset.sum_congr rfl fun j _ => by ring
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · exact (congrFun heq x).symm
  · unfold b13phi2; refine Finset.sum_congr rfl fun j _ => by ring

private lemma continuous_kposPart : Continuous KernelLocalization.posPart := continuous_id.max continuous_const

private lemma continuous_b13phi2 : Continuous b13phi2 := by
  unfold b13phi2
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (continuous_kposPart.comp (continuous_id.sub continuous_const))

private lemma b13W4_supp {y : ℝ} (hy : y ∉ Set.Icc (1 : ℝ) (5 / 4)) : b13W4 y = 0 := by
  unfold b13W4
  split_ifs with hpos
  · unfold b13phi1
    have hlog_or : Real.log y < 0 ∨ Real.log (5 / 4) < Real.log y := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · left; exact Real.log_neg hpos h
      · right; exact Real.log_lt_log (by norm_num) h
    rcases hlog_or with hlt0 | hgt
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hneg : Real.log y - (j : ℝ) * b13a ≤ 0 := by
        have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      simp [KernelLocalization.posPart, max_eq_right hneg]
    · have h4a : 4 * b13a = Real.log (5 / 4) := by unfold b13a; ring
      have heq : ∀ j ∈ Finset.range 5,
          ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a)) ^ 2 / 2 =
          (Real.log y ^ 2 / 2) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) -
          (Real.log y * b13a) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ)) +
          (b13a ^ 2 / 2) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ) ^ 2) := by
        intro j hj
        have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
        have hnn : 0 ≤ Real.log y - (j : ℝ) * b13a := by
          have := b13a_bounds.1; nlinarith
        simp only [KernelLocalization.posPart, max_eq_left hnn]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases b13_binomial_sums with ⟨h0, h1, h2, _⟩
      rw [h0, h1, h2]; ring
  · rfl

private lemma b13W4'_supp {y : ℝ} (hy : y ∉ Set.Icc (1 : ℝ) (5 / 4)) : b13W4' y = 0 := by
  unfold b13W4'
  split_ifs with hpos
  · suffices h : b13phi2 (Real.log y) = 0 by rw [h, zero_div]
    unfold b13phi2
    have hlog_or : Real.log y < 0 ∨ Real.log (5 / 4) < Real.log y := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · left; exact Real.log_neg hpos h
      · right; exact Real.log_lt_log (by norm_num) h
    rcases hlog_or with hlt0 | hgt
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hneg : Real.log y - (j : ℝ) * b13a ≤ 0 := by
        have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      simp [KernelLocalization.posPart, max_eq_right hneg]
    · have h4a : 4 * b13a = Real.log (5 / 4) := by unfold b13a; ring
      have heq : ∀ j ∈ Finset.range 5,
          ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) =
          Real.log y * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) -
          b13a * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ)) := by
        intro j hj
        have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
        have hnn : 0 ≤ Real.log y - (j : ℝ) * b13a := by
          have := b13a_bounds.1; nlinarith
        simp only [KernelLocalization.posPart, max_eq_left hnn]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases b13_binomial_sums with ⟨h0, h1, _, _⟩
      rw [h0, h1]; ring
  · rfl

private lemma b13W4''_supp {y : ℝ} (hy : y ∉ Set.Icc (1 : ℝ) (5 / 4)) : b13W4'' y = 0 := by
  unfold b13W4''
  split_ifs with hpos
  · have h2 : b13phi2 (Real.log y) = 0 := by
      have := b13W4'_supp hy; unfold b13W4' at this; rw [ite_eq_left hpos] at this
      exact (div_eq_zero_iff.mp this).resolve_right hpos.ne'
    have h3 : b13phi3 (Real.log y) = 0 := by
      unfold b13phi3
      have hlog_or : Real.log y < 0 ∨ Real.log (5 / 4) < Real.log y := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · left; exact Real.log_neg hpos h
        · right; exact Real.log_lt_log (by norm_num) h
      rcases hlog_or with hlt0 | hgt
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ (j : ℝ) * b13a ≤ Real.log y := by
          have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        simp [hnot]
      · have h4a : 4 * b13a = Real.log (5 / 4) := by unfold b13a; ring
        have heq : ∀ j ∈ Finset.range 5,
            ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (if (j : ℝ) * b13a ≤ Real.log y then 1 else 0) =
            ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) := by
          intro j hj
          have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
          have hle : (j : ℝ) * b13a ≤ Real.log y := by
            have := b13a_bounds.1; nlinarith
          simp [hle]
        rw [Finset.sum_congr rfl heq]; exact b13_binomial_sums.1
    rw [h2, h3]; ring
  · rfl

private lemma b13W4_piece_ftc (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ((KernelLocalization.posPart (Real.log b - c) - KernelLocalization.posPart (Real.log b - c) ^ 2) / b) -
    ((KernelLocalization.posPart (Real.log a - c) - KernelLocalization.posPart (Real.log a - c) ^ 2) / a) =
    ∫ y in a..b,
      ((if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c) +
        KernelLocalization.posPart (Real.log y - c) ^ 2) / y ^ 2 := by
  let f : ℝ → ℝ := fun y => (KernelLocalization.posPart (Real.log y - c) - KernelLocalization.posPart (Real.log y - c) ^ 2) / y
  let f' : ℝ → ℝ := fun y =>
    ((if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c) +
      KernelLocalization.posPart (Real.log y - c) ^ 2) / y ^ 2
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hlc : ContinuousAt (fun t : ℝ => KernelLocalization.posPart (Real.log t - c)) y :=
      continuous_kposPart.continuousAt.comp ((Real.continuousAt_log hy_pos.ne').sub continuousAt_const)
    exact ((hlc.sub (hlc.pow 2)).div continuousAt_id hy_pos.ne').continuousWithinAt
  have hf'_int : ∀ p q : ℝ, 0 < p → p ≤ q → IntervalIntegrable f' volume p q := by
    intro p q hp hpq
    have hm : Measurable f' := by
      have hm_log : Measurable (fun y : ℝ => Real.log y) := Real.measurable_log
      have hm_ind : Measurable (fun y : ℝ => if c ≤ Real.log y then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le measurable_const hm_log) measurable_const measurable_const
      have hm_pp : Measurable (fun y : ℝ => KernelLocalization.posPart (Real.log y - c)) :=
        continuous_kposPart.measurable.comp (hm_log.sub measurable_const)
      exact ((hm_ind.sub (measurable_const.mul hm_pp)).add (hm_pp.pow_const 2)).div (measurable_id.pow_const 2)
    set M_pp : ℝ := max 0 (Real.log q - c)
    refine (intervalIntegrable_const (c := (1 + 3 * M_pp + M_pp ^ 2) / p ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hpq] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hp hy.1.le
    have hpp_nn : 0 ≤ KernelLocalization.posPart (Real.log y - c) := le_max_right _ _
    have hpp_le : KernelLocalization.posPart (Real.log y - c) ≤ M_pp := by
      dsimp only [M_pp, KernelLocalization.posPart]
      exact max_le ((sub_le_sub_right (Real.log_le_log hy_pos hy.2) c).trans (le_max_right _ _)) (le_max_left _ _)
    have hind_le : |(if c ≤ Real.log y then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hnum : |(if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c) +
        KernelLocalization.posPart (Real.log y - c) ^ 2| ≤ 1 + 3 * M_pp + M_pp ^ 2 := by
      have t1 := abs_add_le ((if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c))
        (KernelLocalization.posPart (Real.log y - c) ^ 2)
      have t2 := abs_sub (if c ≤ Real.log y then (1 : ℝ) else 0) (3 * KernelLocalization.posPart (Real.log y - c))
      rw [abs_of_nonneg (sq_nonneg (KernelLocalization.posPart (Real.log y - c)))] at t1
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * KernelLocalization.posPart (Real.log y - c))] at t2
      nlinarith [sq_nonneg M_pp]
    rw [Real.norm_eq_abs]
    dsimp only [f']
    rw [abs_div, abs_of_pos (by positivity : 0 < y ^ 2)]
    exact div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith [hy.1])
  set x₀ : ℝ := Real.exp c
  have hleft : ∀ p q : ℝ, 0 < p → p ≤ q → q ≤ x₀ → f q - f p = ∫ y in p..q, f' y := by
    intro p q hp hpq hqx
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (hf_cont.mono fun y hy => lt_of_lt_of_le hp hy.1)
      (fun y hy => ?_) (hf'_int p q hp hpq)).symm
    have hy_pos : 0 < y := lt_of_lt_of_le hp hy.1.le
    have hlt : Real.log y < c := by
      have := Real.log_lt_log hy_pos (lt_of_lt_of_le hy.2 hqx); rwa [Real.log_exp] at this
    have hev : f =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hy_pos, gt_mem_nhds (lt_of_lt_of_le hy.2 hqx)] with t ht0 ht
      have hlt_t : Real.log t < c := by
        have := Real.log_lt_log ht0 ht
        rwa [Real.log_exp] at this
      dsimp only [f]; simp [KernelLocalization.posPart, max_eq_right (by linarith : Real.log t - c ≤ 0)]
    have hval : f' y = 0 := by
      dsimp only [f']; simp [not_le_of_gt hlt, KernelLocalization.posPart, max_eq_right (by linarith : Real.log y - c ≤ 0)]
    rw [hval]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  have hright : ∀ p q : ℝ, 0 < p → p ≤ q → x₀ ≤ p → f q - f p = ∫ y in p..q, f' y := by
    intro p q hp hpq hxp
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
      (hf_cont.mono fun y hy => lt_of_lt_of_le hp hy.1)
      (fun y hy => ?_) (hf'_int p q hp hpq)).symm
    have hy_pos : 0 < y := lt_of_lt_of_le hp hy.1.le
    have hgt : c < Real.log y := by
      have := Real.log_lt_log (Real.exp_pos c) (lt_of_le_of_lt hxp hy.1); rwa [Real.log_exp] at this
    have hev : f =ᶠ[nhds y] fun t => ((Real.log t - c) - (Real.log t - c) ^ 2) / t := by
      filter_upwards [lt_mem_nhds (lt_of_le_of_lt hxp hy.1)] with t ht
      have hgt_t : c < Real.log t := by
        have := Real.log_lt_log (Real.exp_pos c) ht; rwa [Real.log_exp] at this
      dsimp only [f]; simp [KernelLocalization.posPart, max_eq_left (by linarith : 0 ≤ Real.log t - c)]
    have hval : f' y = (1 - 3 * (Real.log y - c) + (Real.log y - c) ^ 2) / y ^ 2 := by
      dsimp only [f', KernelLocalization.posPart]
      rw [ite_eq_left hgt.le, max_eq_left (by linarith : 0 ≤ Real.log y - c)]
    rw [hval]
    have hlog_d : HasDerivAt (fun t : ℝ => Real.log t - c) (1 / y) y := by
      simpa only [one_div] using (Real.hasDerivAt_log hy_pos.ne').sub_const c
    have hnum_d := hlog_d.sub (hlog_d.pow 2)
    have hdiv_d : HasDerivAt (fun t : ℝ => ((Real.log t - c) - (Real.log t - c) ^ 2) / t)
        ((1 - 3 * (Real.log y - c) + (Real.log y - c) ^ 2) / y ^ 2) y :=
      (hnum_d.div (hasDerivAt_id y) hy_pos.ne').congr_deriv (by
        have hy_ne : y ≠ 0 := hy_pos.ne'
        simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
        field_simp [hy_ne]; ring)
    exact hdiv_d.congr_of_eventuallyEq hev
  by_cases h1 : b ≤ x₀
  · exact hleft a b ha hab h1
  · by_cases h2 : x₀ ≤ a
    · exact hright a b ha hab h2
    · have hax : a ≤ x₀ := le_of_not_ge h2
      have hxb : x₀ ≤ b := le_of_not_ge h1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf'_int a x₀ ha hax)
            (hf'_int x₀ b (Real.exp_pos c) hxb),
          ← hleft a x₀ ha hax le_rfl, ← hright x₀ b (Real.exp_pos c) hxb le_rfl]
      ring

/-- Double tail bound specialized directly to `KernelLocalization.b13W4`. -/
theorem b13_double_tail_b13W4_bound {C_M c c₁ c₂ : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
      |b13DoubleTail b13W4 K X| ≤
        C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) - c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  have hb_phi1 : ∀ t : ℝ, 0 ≤ t → t ≤ 4 * b13a → |b13phi1 t| ≤ 1 / 2 := by
    intro t ht0 ht4
    unfold b13phi1
    have h4a : 4 * b13a < 1 / 4 := b13a_bounds.2
    have hsum16 := b13_binomial_sums.2.2.2
    calc _ ≤ ∑ j ∈ Finset.range 5,
              |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (KernelLocalization.posPart (t - (j : ℝ) * b13a)) ^ 2 / 2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| * (1 / 32) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_div, abs_mul, abs_pow,
              abs_of_nonneg (show 0 ≤ KernelLocalization.posPart (t - (j : ℝ) * b13a) from le_max_right _ _),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hpp_nn : 0 ≤ KernelLocalization.posPart (t - (j : ℝ) * b13a) := le_max_right _ _
          have hpp_le : KernelLocalization.posPart (t - (j : ℝ) * b13a) ≤ 1 / 4 :=
            max_le (by have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
          have hsq : (KernelLocalization.posPart (t - (j : ℝ) * b13a)) ^ 2 / 2 ≤ 1 / 32 := by nlinarith
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) * (1 / 32) := by rw [← Finset.sum_mul]
      _ = 1 / 2 := by rw [hsum16]; norm_num
  have hb_phi2 : ∀ t : ℝ, 0 ≤ t → t ≤ 4 * b13a → |b13phi2 t| ≤ 4 := by
    intro t ht0 ht4
    unfold b13phi2
    have h4a : 4 * b13a < 1 / 4 := b13a_bounds.2
    have hsum16 := b13_binomial_sums.2.2.2
    calc _ ≤ ∑ j ∈ Finset.range 5,
              |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * KernelLocalization.posPart (t - (j : ℝ) * b13a)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| * (1 / 4) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (show 0 ≤ KernelLocalization.posPart (t - (j : ℝ) * b13a) from le_max_right _ _)]
          have hpp_le : KernelLocalization.posPart (t - (j : ℝ) * b13a) ≤ 1 / 4 :=
            max_le (by have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
          exact mul_le_mul_of_nonneg_left hpp_le (abs_nonneg _)
      _ = (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) * (1 / 4) := by rw [← Finset.sum_mul]
      _ = 4 := by rw [hsum16]; norm_num
  have hb_phi3 : ∀ t : ℝ, |b13phi3 t| ≤ 16 := by
    intro t; unfold b13phi3
    calc _ ≤ ∑ j ∈ Finset.range 5,
              |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (if (j : ℝ) * b13a ≤ t then 1 else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; split_ifs <;> simp
      _ = 16 := b13_binomial_sums.2.2.2
  refine b13DoubleTail_bound_piecewise
    (W := b13W4) (W' := b13W4') (W'' := b13W4'')
    (B₁ := 9 / 2) (B₂ := 29) (by norm_num) (by norm_num)
    (fun _ hy => b13W4_supp hy)
    (fun y hy => by rw [b13W4_supp hy, b13W4'_supp hy]; ring)
    (fun y hy => by rw [b13W4_supp hy, b13W4'_supp hy, b13W4''_supp hy]; ring)
    (fun y hy => by
      have hev : b13W4 =ᶠ[nhds y] fun t => b13phi1 (Real.log t) := by
        filter_upwards [lt_mem_nhds hy] with t ht
        unfold b13W4; rw [ite_eq_left ht]
      have hd := (hasDerivAt_b13phi1 (Real.log y)).comp y (Real.hasDerivAt_log hy.ne')
      have hval : b13W4' y = b13phi2 (Real.log y) * y⁻¹ := by
        unfold b13W4'; rw [ite_eq_left hy, div_eq_mul_inv]
      rw [hval]; exact hd.congr_of_eventuallyEq hev)
    (fun y hy => by
      have hy_pos : 0 < y := hy
      have hcont : ContinuousAt (fun t : ℝ => b13phi2 (Real.log t) / t) y :=
        (continuous_b13phi2.continuousAt.comp (Real.continuousAt_log hy_pos.ne')).div
          continuousAt_id hy_pos.ne'
      have hev : b13W4' =ᶠ[nhds y] fun t => b13phi2 (Real.log t) / t := by
        filter_upwards [lt_mem_nhds hy_pos] with t ht
        unfold b13W4'; rw [ite_eq_left ht]
      exact (hcont.congr hev.symm).continuousWithinAt)
    (fun a b ha hab => by
      refine (show ContinuousOn (fun t : ℝ => (t * b13W4' t - b13W4 t) / t ^ 2) (Set.uIcc a b) from by
        rw [Set.uIcc_of_le hab]; intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
        have hrew : (fun t : ℝ => (t * b13W4' t - b13W4 t) / t ^ 2) =ᶠ[nhds y]
            fun t => (b13phi2 (Real.log t) - b13phi1 (Real.log t)) / t ^ 2 := by
          filter_upwards [lt_mem_nhds hy_pos] with t ht
          unfold b13W4' b13W4; rw [ite_eq_left ht, ite_eq_left ht]
          field_simp [ht.ne']
        have hphi1_c : Continuous b13phi1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_b13phi1 t).continuousAt
        exact (((continuous_b13phi2.continuousAt.comp (Real.continuousAt_log hy_pos.ne')).sub
          (hphi1_c.continuousAt.comp (Real.continuousAt_log hy_pos.ne'))).div
          (by fun_prop) (by positivity) |>.congr hrew.symm).continuousWithinAt).intervalIntegrable)
    (fun a b ha hab => by
      have hm_eq : Set.EqOn
          (fun y : ℝ => (2 * b13W4 y - 2 * y * b13W4' y + y ^ 2 * b13W4'' y) / y ^ 2)
          (fun y : ℝ => (b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y)) / y ^ 2)
          (Set.uIcc a b) := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
        dsimp only
        unfold b13W4 b13W4' b13W4''
        rw [ite_eq_left hy_pos, ite_eq_left hy_pos, ite_eq_left hy_pos]
        field_simp [hy_pos.ne']; ring
      have hphi1_c : Continuous b13phi1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_b13phi1 t).continuousAt
      have hm : Measurable (fun y : ℝ => (b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y)) / y ^ 2) := by
        have hm3 : Measurable (fun y : ℝ => b13phi3 (Real.log y)) := by
          unfold b13phi3
          refine Finset.measurable_sum _ fun j _ => measurable_const.mul
            (Measurable.ite (measurableSet_le measurable_const Real.measurable_log) measurable_const measurable_const)
        exact ((hm3.sub (measurable_const.mul (continuous_b13phi2.measurable.comp Real.measurable_log))).add
          (measurable_const.mul (hphi1_c.measurable.comp Real.measurable_log))).div (measurable_id.pow_const 2)
      refine ((intervalIntegrable_const (c := (29 : ℝ) / a ^ 2)).mono_fun' hm.aestronglyMeasurable ?_).congr
        (fun y hy => (hm_eq (Set.uIoc_subset_uIcc hy)).symm)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < y ^ 2)]
      have hnum : |b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y)| ≤ 29 := by
        by_cases hmem : y ∈ Set.Icc (1 : ℝ) (5 / 4)
        · have ht0 : 0 ≤ Real.log y := Real.log_nonneg hmem.1
          have ht4 : Real.log y ≤ 4 * b13a := by
            rw [show 4 * b13a = Real.log (5 / 4) by unfold b13a; ring]
            exact Real.log_le_log hy_pos hmem.2
          have t1 := abs_add_le (b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y)) (2 * b13phi1 (Real.log y))
          have t2 := abs_sub (b13phi3 (Real.log y)) (3 * b13phi2 (Real.log y))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t2
          linarith [hb_phi1 _ ht0 ht4, hb_phi2 _ ht0 ht4, hb_phi3 (Real.log y)]
        · have heq := hm_eq (Set.Ioc_subset_Icc_self hy |> fun h => by rwa [Set.uIcc_of_le hab])
          dsimp only at heq
          rw [b13W4_supp hmem, b13W4'_supp hmem, b13W4''_supp hmem] at heq
          simp only [mul_zero, sub_zero, add_zero, zero_div] at heq
          have : b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y) = 0 :=
            (div_eq_zero_iff.mp heq.symm).resolve_right (by positivity)
          rw [this, abs_zero]; norm_num
      exact div_le_div₀ (by norm_num) hnum (by positivity) (by nlinarith [hy.1]))
    (fun a b ha hab => by
      have hb_pos : 0 < b := lt_of_lt_of_le ha hab
      have hterm_eq : ∀ t : ℝ, 0 < t → (t * b13W4' t - 2 * b13W4 t) / t =
          ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
            ((KernelLocalization.posPart (Real.log t - (j : ℝ) * b13a) -
              KernelLocalization.posPart (Real.log t - (j : ℝ) * b13a) ^ 2) / t) := fun t ht => by
        unfold b13W4 b13W4'; rw [ite_eq_left ht, ite_eq_left ht]
        rw [show t * (b13phi2 (Real.log t) / t) = b13phi2 (Real.log t) by field_simp [ht.ne']]
        unfold b13phi1 b13phi2
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlhs : (b * b13W4' b - 2 * b13W4 b) / b - (a * b13W4' a - 2 * b13W4 a) / a =
          ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
            (((KernelLocalization.posPart (Real.log b - (j : ℝ) * b13a) - KernelLocalization.posPart (Real.log b - (j : ℝ) * b13a) ^ 2) / b) -
             ((KernelLocalization.posPart (Real.log a - (j : ℝ) * b13a) - KernelLocalization.posPart (Real.log a - (j : ℝ) * b13a) ^ 2) / a)) := by
        rw [hterm_eq b hb_pos, hterm_eq a ha, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs]
      simp_rw [b13W4_piece_ftc _ a b ha hab]
      have hpiece_int : ∀ j ∈ Finset.range 5, IntervalIntegrable (fun y : ℝ =>
          ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
            (((if (j : ℝ) * b13a ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) +
              KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) ^ 2) / y ^ 2)) volume a b := by
        intro j _
        set c := (j : ℝ) * b13a
        have hm : Measurable (fun y : ℝ =>
            ((if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c) +
              KernelLocalization.posPart (Real.log y - c) ^ 2) / y ^ 2) :=
          (((Measurable.ite (measurableSet_le measurable_const Real.measurable_log) measurable_const measurable_const).sub
            (measurable_const.mul (continuous_kposPart.measurable.comp (Real.measurable_log.sub measurable_const)))).add
            ((continuous_kposPart.measurable.comp (Real.measurable_log.sub measurable_const)).pow_const 2)).div
            (measurable_id.pow_const 2)
        set M_pp : ℝ := max 0 (Real.log b - c)
        refine ((intervalIntegrable_const (c := (1 + 3 * M_pp + M_pp ^ 2) / a ^ 2)).mono_fun'
          hm.aestronglyMeasurable ?_).const_mul _
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le hab] at hy
        have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1.le
        have hpp_nn : 0 ≤ KernelLocalization.posPart (Real.log y - c) := le_max_right _ _
        have hpp_le : KernelLocalization.posPart (Real.log y - c) ≤ M_pp := by
          dsimp only [M_pp, KernelLocalization.posPart]
          exact max_le ((sub_le_sub_right (Real.log_le_log hy_pos hy.2) c).trans (le_max_right _ _)) (le_max_left _ _)
        have hind_le : |(if c ≤ Real.log y then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hnum : |(if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c) +
            KernelLocalization.posPart (Real.log y - c) ^ 2| ≤ 1 + 3 * M_pp + M_pp ^ 2 := by
          have t1 := abs_add_le ((if c ≤ Real.log y then (1 : ℝ) else 0) - 3 * KernelLocalization.posPart (Real.log y - c))
            (KernelLocalization.posPart (Real.log y - c) ^ 2)
          have t2 := abs_sub (if c ≤ Real.log y then (1 : ℝ) else 0) (3 * KernelLocalization.posPart (Real.log y - c))
          rw [abs_of_nonneg (sq_nonneg (KernelLocalization.posPart (Real.log y - c)))] at t1
          rw [abs_of_nonneg (by positivity : 0 ≤ 3 * KernelLocalization.posPart (Real.log y - c))] at t2
          nlinarith [sq_nonneg M_pp]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < y ^ 2)]
        exact div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith [hy.1])
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum hpiece_int]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
      unfold b13W4 b13W4' b13W4''
      rw [ite_eq_left hy_pos, ite_eq_left hy_pos, ite_eq_left hy_pos]
      rw [mul_assoc (2 : ℝ) y,
          show y * (b13phi2 (Real.log y) / y) = b13phi2 (Real.log y) by field_simp [hy_pos.ne'],
          show y ^ 2 * ((b13phi3 (Real.log y) - b13phi2 (Real.log y)) / y ^ 2) =
            b13phi3 (Real.log y) - b13phi2 (Real.log y) by field_simp [hy_pos.ne']]
      rw [show 2 * b13phi1 (Real.log y) - 2 * b13phi2 (Real.log y) +
            (b13phi3 (Real.log y) - b13phi2 (Real.log y)) =
          b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y) by ring]
      unfold b13phi1 b13phi2 b13phi3
      rw [show 2 * (∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
            KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) ^ 2 / 2) =
            ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) *
              KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) ^ 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring)
    (fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      have ht0 : 0 ≤ Real.log y := Real.log_nonneg hy.1
      have ht4 : Real.log y ≤ 4 * b13a := by
        rw [show 4 * b13a = Real.log (5 / 4) by unfold b13a; ring]
        exact Real.log_le_log hy_pos hy.2
      unfold b13W4 b13W4'; rw [ite_eq_left hy_pos, ite_eq_left hy_pos]
      rw [show y * (b13phi2 (Real.log y) / y) = b13phi2 (Real.log y) by field_simp [hy_pos.ne']]
      have t := abs_sub (b13phi2 (Real.log y)) (b13phi1 (Real.log y))
      linarith [hb_phi1 _ ht0 ht4, hb_phi2 _ ht0 ht4])
    (fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      have ht0 : 0 ≤ Real.log y := Real.log_nonneg hy.1
      have ht4 : Real.log y ≤ 4 * b13a := by
        rw [show 4 * b13a = Real.log (5 / 4) by unfold b13a; ring]
        exact Real.log_le_log hy_pos hy.2
      unfold b13W4 b13W4' b13W4''
      rw [ite_eq_left hy_pos, ite_eq_left hy_pos, ite_eq_left hy_pos]
      rw [show 2 * b13phi1 (Real.log y) - 2 * y * (b13phi2 (Real.log y) / y) +
            y ^ 2 * ((b13phi3 (Real.log y) - b13phi2 (Real.log y)) / y ^ 2) =
          b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y) + 2 * b13phi1 (Real.log y) by
            field_simp [hy_pos.ne']; ring]
      have t1 := abs_add_le (b13phi3 (Real.log y) - 3 * b13phi2 (Real.log y)) (2 * b13phi1 (Real.log y))
      have t2 := abs_sub (b13phi3 (Real.log y)) (3 * b13phi2 (Real.log y))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t2
      linarith [hb_phi1 _ ht0 ht4, hb_phi2 _ ht0 ht4, hb_phi3 (Real.log y)])
    hM hc₁0 hc₁c hc₂0 hc₂c

/-- Reduced cutoff decomposition specialized directly to `KernelLocalization.b13W4`. -/
theorem b13_reduced_cutoff_decomp_b13W4 {C_M c c₁ c₂ a : ℝ} (hM : MertensExpBound C_M c)
    (hc₁0 : 0 < c₁) (hc₁c : c₁ ≤ c)
    (hc₂0 : 0 < c₂) (hc₂c : c₂ < c)
    (ha0 : 0 < a) (ha_lt : a < (c₁ + c₂) / Real.sqrt 2) :
    ∃ C_0 : ℝ, 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      |b13DoubleTail b13W4 ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊ X| ≤
        C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_R, hCR, hTail⟩ := b13_double_tail_b13W4_bound hM hc₁0 hc₁c hc₂0 hc₂c
  have hW_bd : ∀ y : ℝ, |b13W4 y| ≤ 1 / 2 := fun y => by
    by_cases hmem : y ∈ Set.Icc (1 : ℝ) (5 / 4)
    · have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hmem.1
      have ht0 : 0 ≤ Real.log y := Real.log_nonneg hmem.1
      have ht4 : Real.log y ≤ 4 * b13a := by
        rw [show 4 * b13a = Real.log (5 / 4) by unfold b13a; ring]
        exact Real.log_le_log hy_pos hmem.2
      unfold b13W4; rw [ite_eq_left hy_pos]
      unfold b13phi1
      have h4a : 4 * b13a < 1 / 4 := b13a_bounds.2
      calc _ ≤ ∑ j ∈ Finset.range 5,
                |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a)) ^ 2 / 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| * (1 / 32) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_div, abs_mul, abs_pow,
                abs_of_nonneg (show 0 ≤ KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) from le_max_right _ _),
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hpp_nn : 0 ≤ KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) := le_max_right _ _
            have hpp_le : KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a) ≤ 1 / 4 :=
              max_le (by have := b13a_bounds.1; nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
            have hsq : (KernelLocalization.posPart (Real.log y - (j : ℝ) * b13a)) ^ 2 / 2 ≤ 1 / 32 := by nlinarith
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        _ = (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) * (1 / 32) := by rw [← Finset.sum_mul]
        _ = 1 / 2 := by rw [b13_binomial_sums.2.2.2]; norm_num
    · rw [b13W4_supp hmem, abs_zero]; norm_num
  exact b13_reduced_cutoff_decomp_of_tail_bound (by norm_num) hW_bd hCR hc₁0 hc₂0 hTail ha0 ha_lt

end CasuCasu.B13DoubleTailCancellation

