import Mathlib

/-!
# PTATG XXXIV–XXXV — Renewal Non-Arithmeticity, Signed Pair Decomposition & Tail Bounds
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

open scoped BigOperators

namespace PTATG.RenewalAndPair

/-- Non-arithmeticity of the renewal delays (PTATG XXXIV.3):
    `ln 2 / ln 3 ∉ ℚ` (proved by unique parity of `2^p` vs `3^q`). -/
theorem ln2_div_ln3_irrational :
    ¬ ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Real.log 2 / Real.log 3 = (p : ℝ) / (q : ℝ) := by
  rintro ⟨p, q, hq, heq⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpos : 0 < (p : ℝ) / (q : ℝ) := by rw [← heq]; exact div_pos hlog2 hlog3
    exact (div_pos_iff_of_pos_right hq_pos).mp hpos
  have hp_nat : 0 < p := by exact_mod_cast hp_pos
  lift p to ℕ using le_of_lt hp_nat
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hmul : (q : ℝ) * Real.log 2 = (p : ℝ) * Real.log 3 := by
    have h := (div_eq_div_iff (ne_of_gt hlog3) hq_ne).mp heq
    calc (q : ℝ) * Real.log 2 = Real.log 2 * (q : ℝ) := mul_comm _ _
      _ = (p : ℝ) * Real.log 3 := h
  have hpow_real : ((2 ^ q : ℕ) : ℝ) = ((3 ^ p : ℕ) : ℝ) := by
    have h1 : Real.exp ((q : ℝ) * Real.log 2) = Real.exp ((p : ℝ) * Real.log 3) :=
      congrArg Real.exp hmul
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h1
    exact_mod_cast h1
  have hpow_nat : 2 ^ q = 3 ^ p := by exact_mod_cast hpow_real
  have h2dvd : 2 ∣ 3 ^ p := by
    rw [← hpow_nat]
    exact dvd_pow_self 2 (Nat.ne_of_gt hq)
  have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  omega

/-- Exact pointwise majorization `|g(t)| ≤ G(t)` for causal delay solutions
    with step size `≥ ln 2` (PTATG XXXIV.1), proved by strong induction on `k` with `t < k * ln 2`. -/
theorem majorant_dominates_signed (b g G : ℝ → ℝ)
    (hg0 : ∀ t < 0, g t = 0)
    (hG0 : ∀ t < 0, G t = 0)
    (hg_eq : ∀ t : ℝ, 0 ≤ t →
      g t = b t + ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp t)),
        (((-1 : ℝ) ^ n) / (n : ℝ)) * g (t - Real.log (n : ℝ)))
    (hG_eq : ∀ t : ℝ, 0 ≤ t →
      G t = |b t| + ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp t)),
        (1 / (n : ℝ)) * G (t - Real.log (n : ℝ))) :
    ∀ t : ℝ, |g t| ≤ G t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hstep : ∀ k : ℕ, ∀ t : ℝ, t < (k : ℝ) * Real.log 2 → |g t| ≤ G t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hneg : t < 0 := by simpa using ht
      rw [hg0 t hneg, hG0 t hneg, abs_zero]
    | succ m ih =>
      intro t ht
      by_cases hneg : t < 0
      · rw [hg0 t hneg, hG0 t hneg, abs_zero]
      · push Not at hneg
        rw [hg_eq t hneg, hG_eq t hneg]
        refine (abs_add_le _ _).trans ?_
        refine add_le_add le_rfl ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum ?_
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn2)
        have hlag_lt : t - Real.log (n : ℝ) < (m : ℝ) * Real.log 2 := by
          push_cast at ht; linarith
        have hih := ih (t - Real.log (n : ℝ)) hlag_lt
        rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hn_pos]
        exact mul_le_mul_of_nonneg_left hih (by positivity)
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (t / Real.log 2)
  exact hstep k t ((div_lt_iff₀ hlog2).mp hk)

/-- Exact signed pair operator decomposition (PTATG XXXV.2):
    splits into weight-difference term plus translation-difference term. -/
theorem pair_diff_split_exact (f : ℝ → ℝ) (t σ : ℝ) (m : ℕ) :
    ((2 * m : ℕ) : ℝ) ^ (-σ) * f (t - Real.log ((2 * m : ℕ) : ℝ)) -
      ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) * f (t - Real.log ((2 * m + 1 : ℕ) : ℝ)) =
    (((2 * m : ℕ) : ℝ) ^ (-σ) - ((2 * m + 1 : ℕ) : ℝ) ^ (-σ)) *
        f (t - Real.log ((2 * m : ℕ) : ℝ)) +
      ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) *
        (f (t - Real.log ((2 * m : ℕ) : ℝ)) - f (t - Real.log ((2 * m + 1 : ℕ) : ℝ))) := by
  ring

/-- Genuine Mean Value Theorem bound (PTATG XXXV.3):
    for all `m ≥ 1` and `σ > 0`, `0 ≤ (2m)^{-σ} - (2m+1)^{-σ} ≤ σ * (2m)^{-σ-1}`. -/
theorem pair_weight_diff_mvt_bound {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    let a : ℝ := ((2 * m : ℕ) : ℝ)
    let b : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    0 ≤ a ^ (-σ) - b ^ (-σ) ∧ a ^ (-σ) - b ^ (-σ) ≤ σ * a ^ (-σ - 1) := by
  intro a b
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < 2 * m)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by omega : 2 * m < 2 * m + 1)
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hnonneg : 0 ≤ a ^ (-σ) - b ^ (-σ) := by
    have hle : b ^ (-σ) ≤ a ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos ha_pos (le_of_lt hab) (by linarith)
    linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.Icc a b) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; left; exact ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y : ℝ => y ^ (-σ)) (-σ * x ^ (-σ - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ha_pos hx.1)))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-σ))
    (fun x : ℝ => -σ * x ^ (-σ - 1)) hab hcont hderiv
  have hba : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  rw [hba, div_one] at hslope
  have hdiff_eq : a ^ (-σ) - b ^ (-σ) = σ * c ^ (-σ - 1) := by linarith
  have hc_le : c ^ (-σ - 1) ≤ a ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos ha_pos (le_of_lt hc.1) (by linarith)
  refine ⟨hnonneg, ?_⟩
  rw [hdiff_eq]
  exact mul_le_mul_of_nonneg_left hc_le (le_of_lt hσ)

/-- Exact logarithmic pair delay bound `ln((2m+1)/(2m)) ≤ 1/(2m)` for all `m ≥ 1`. -/
theorem pair_delay_le_inv_two_m {m : ℕ} (hm : 1 ≤ m) :
    Real.log (((2 * m + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ≤ 1 / ((2 * m : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hdiv : ((2 * m + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = 1 + 1 / ((2 * m : ℕ) : ℝ) := by
    push_cast; field_simp [ne_of_gt hm_pos]
  rw [hdiv]
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((2 * m : ℕ) : ℝ))
  linarith

/-- Exact alternating pair-tail bound (PTATG XXXVI.4):
    `∑_{k<K} [(2(M+k))^{-σ} - (2(M+k)+1)^{-σ}] ≤ (2M)^{-σ}` for ALL `M ≥ 1, K : ℕ, σ > 0`. -/
theorem pair_tail_sum_bound (M : ℕ) (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (((2 * (M + k) : ℕ) : ℝ) ^ (-σ) - ((2 * (M + k) + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      ((2 * M : ℕ) : ℝ) ^ (-σ) - ((2 * (M + K) : ℕ) : ℝ) ^ (-σ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1_pos : (0 : ℝ) < ((2 * (M + n) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (M + n) + 1)
    have h1_le_2 : ((2 * (M + n) + 1 : ℕ) : ℝ) ≤ ((2 * (M + (n + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (M + n) + 1 ≤ 2 * (M + (n + 1)))
    have hmono : ((2 * (M + (n + 1)) : ℕ) : ℝ) ^ (-σ) ≤ ((2 * (M + n) + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos h1_pos h1_le_2 (by linarith)
    have _ := hM
    linarith

/-- Positive mean-delay summand `(ln n) * n^{-(1+r)} > 0` for all `n ≥ 2` (PTATG XXXIV.3). -/
theorem renewal_mean_delay_term_pos {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    0 < Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + r)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpow : 0 < (n : ℝ) ^ (-(1 + r)) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hn1) _
  exact mul_pos hlog hpow

end PTATG.RenewalAndPair
