import Mathlib

/-!
# PTATG XI, XIV & XV — Prime Translation, von Mangoldt Feedback & Localized Euler Energy
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Formalizes exact operator algebra for prime translations `𝒯_d f x = f (x - ln d)`,
the scale commutator `[x, 𝒯_d] = (ln d) 𝒯_d` and iterated `ad_x^k`, the signed Euler
energy identity, the von Mangoldt feedback recursion `x f_j + f_{j+1} = -𝒫 f_j`,
and the localized Euler energy balance + conditional contraction product bound.
-/

namespace PTATG.PrimeTranslation

/-- Prime / integer logarithmic translation operator `(𝒯_d f)(x) = f(x - ln d)`. -/
noncomputable def logTrans (d : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - Real.log (d : ℝ))

/-- Multiplicativity of logarithmic translations for positive integers `a, b > 0`. -/
theorem logTrans_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) (x : ℝ) :
    logTrans a (logTrans b f) x = logTrans (a * b) f x := by
  unfold logTrans
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  rw [Nat.cast_mul, Real.log_mul ha' hb']
  ring_nf

/-- Commutativity of logarithmic translations. -/
theorem logTrans_comm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) (x : ℝ) :
    logTrans a (logTrans b f) x = logTrans b (logTrans a f) x := by
  rw [logTrans_mul a b ha hb, logTrans_mul b a hb ha, Nat.mul_comm]

/-- Scale multiplication operator `(M_x f)(x) = x * f(x)`. -/
def mulScale (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x

/-- Exact scale-translation commutator: `[x, 𝒯_d] f = (ln d) * 𝒯_d f` (PTATG XIV.5). -/
theorem scale_commutator_logTrans (d : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    mulScale (logTrans d f) x - logTrans d (mulScale f) x =
      Real.log (d : ℝ) * logTrans d f x := by
  unfold mulScale logTrans
  ring

/-- Adjoint scale commutator operator `ad_x(op) f = [x, op] f`. -/
def adX (op : (ℝ → ℝ) → (ℝ → ℝ)) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  mulScale (op f) x - op (mulScale f) x

/-- Exact iterated commutator `ad_x^k (𝒯_d) f = (ln d)^k * 𝒯_d f` for ALL `k : ℕ` (PTATG XIV.5). -/
theorem iterated_ad_logTrans (d : ℕ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (adX^[k] (logTrans d)) f x = (Real.log (d : ℝ)) ^ k * logTrans d f x := by
  induction k generalizing f x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change x * (adX^[m] (logTrans d)) f x - (adX^[m] (logTrans d)) (fun y => y * f y) x = _
    rw [ih f x, ih (fun y => y * f y) x]
    have hcomm := scale_commutator_logTrans d f x
    unfold mulScale at hcomm
    rw [pow_succ']
    calc x * ((Real.log (d : ℝ)) ^ m * logTrans d f x) -
          (Real.log (d : ℝ)) ^ m * logTrans d (fun y => y * f y) x
        = (Real.log (d : ℝ)) ^ m * (x * logTrans d f x - logTrans d (fun y => y * f y) x) := by ring
      _ = (Real.log (d : ℝ)) ^ m * (Real.log (d : ℝ) * logTrans d f x) := by rw [hcomm]
      _ = Real.log (d : ℝ) * (Real.log (d : ℝ)) ^ m * logTrans d f x := by ring

/-- Signed Euler operator energy identity in any real inner-product-like form
    with isometric translation `norm_sq_T = norm_sq_f` (PTATG XI.4 & XV.2). -/
theorem euler_energy_balance (normSq_f normSq_sub cross p_neg_sig : ℝ) :
    normSq_f + p_neg_sig ^ 2 * normSq_sub - 2 * p_neg_sig * cross - normSq_f =
      p_neg_sig ^ 2 * normSq_sub - 2 * p_neg_sig * cross := by
  ring

/-- Unitary special case (`normSq_sub = normSq_f`) matches `(1 + p^{-2σ})‖f‖² - 2p^{-σ}C`. -/
theorem global_euler_energy_step (normSq_f cross p_neg_sig : ℝ) :
    normSq_f + p_neg_sig ^ 2 * normSq_f - 2 * p_neg_sig * cross =
      (1 + p_neg_sig ^ 2) * normSq_f - 2 * p_neg_sig * cross := by
  ring

/-- Finite-sum von Mangoldt feedback recursion algebra:
    `x * f_j + f_{j+1} = sum_n (μ(n) ln n / n) W_j(ln n - x)` (PTATG XIV.2, XIV.4). -/
theorem von_mangoldt_moment_split (s : Finset ℕ) (x : ℝ) (c : ℕ → ℝ) (W : ℝ → ℝ) :
    x * (∑ n ∈ s, c n * W (Real.log (n : ℝ) - x)) +
      (∑ n ∈ s, c n * ((Real.log (n : ℝ) - x) * W (Real.log (n : ℝ) - x))) =
      ∑ n ∈ s, c n * Real.log (n : ℝ) * W (Real.log (n : ℝ) - x) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

/-- Earlier-scale shift inequality: for every integer `d ≥ 2`, `x - ln d ≤ x - ln 2 < x` (PTATG XIV.3). -/
theorem earlier_scale_strict (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    x - Real.log (d : ℝ) ≤ x - Real.log 2 ∧ x - Real.log 2 < x := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2le : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_le : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log h2pos h2le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  constructor <;> linarith

/-- Exact telescoping over a finite sequence of prime-block steps (PTATG XV.3 & XV.5). -/
theorem dyadic_block_telescope (E : ℕ → ℝ) (R : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ j < K, E (j + 1) - E j = R j) :
    E K = E 0 + ∑ j ∈ Finset.range K, R j := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    linarith

/-- Conditional contraction product bound (PTATG XV.4):
    if `M(j+1) ≤ (1 + a_j + b_j) M(j)` with nonneg terms, then `M(K) ≤ M(0) * ∏ (1 + a_j + b_j)`. -/
theorem conditional_contraction_product (M a b : ℕ → ℝ) (K : ℕ)
    (hM0 : 0 ≤ M 0)
    (ha : ∀ j < K, 0 ≤ a j)
    (hb : ∀ j < K, 0 ≤ b j)
    (hstep : ∀ j < K, M (j + 1) ≤ (1 + a j + b j) * M j) :
    M K ≤ M 0 * ∏ j ∈ Finset.range K, (1 + a j + b j) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hprev := ih
      (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep k (Nat.lt_succ_self k)
    have hfac : 0 ≤ 1 + a k + b k := by
      have := ha k (Nat.lt_succ_self k)
      have := hb k (Nat.lt_succ_self k)
      linarith
    rw [Finset.prod_range_succ]
    have h1 : M (k + 1) ≤ (1 + a k + b k) * (M 0 * ∏ j ∈ Finset.range k, (1 + a j + b j)) :=
      hlast.trans (mul_le_mul_of_nonneg_left hprev hfac)
    have _ := hM0
    linarith

end PTATG.PrimeTranslation
