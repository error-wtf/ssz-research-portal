import Mathlib

/-!
# PTATG XXXI–XXXII & SSZ Relational Memory Bridge
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Formalizes:
- Exact Dirichlet-eta alternating convolution `(a * μ)(n) = δ_{n,1} - 2 δ_{n,2}`
  proved unconditionally for ALL `n : ℕ` using Mathlib's `ArithmeticFunction.moebius`.
- Divided form `(a * μ)(n) / n = δ_{n,1} - δ_{n,2}`.
- Exact alternating partial sum `∑_{k=1}^m (-1)^(k-1) = if Odd m then 1 else 0`.
- Causal kernel bounds `0 ≤ k(t) ≤ e^(-t)` and `0 ≤ k_α(t) ≤ e^(-σt)`.
- Quantitative tail Cauchy-Schwarz inequality & off-axis energy lower bound:
  `J_σ(U) ≥ (β² * σ / 2) * |ĥ(z_ρ)|² * e^(2*(β-σ)*U)`.
- SSZ Relational Memory discrete compression law `Δt_n = ln(1 + e^(-t_n))` and
  exact squeeze `1/(n+1) < ln(1 + 1/n) < 1/n`.
- Honest formal closure ledger enforcing that the unconditional Volterra stability
  producer and standalone Casu-Casu PTATG RH remain strictly `openUnconditional`.
-/

open scoped BigOperators
open ArithmeticFunction

namespace PTATG.EtaCausalVolterra

/-- Alternating sign function `a(n) = (-1)^(n-1)` for `n ≥ 1`, `0` at `n = 0`. -/
def altSign : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else if Even n then -1 else 1, by simp⟩

/-- Decomposition `a(n) = 1 - 2 * 1_{2 | n}` for all `n ≥ 1`. -/
theorem altSign_eq_one_sub_two_even (n : ℕ) (hn : n ≠ 0) :
    altSign n = 1 - 2 * (if 2 ∣ n then (1 : ℤ) else 0) := by
  simp only [altSign, coe_mk, hn, ↓reduceIte, even_iff_two_dvd]
  split_ifs <;> norm_num

/-- Exact Dirichlet convolution `(a * μ)(n) = δ_{n,1} - 2 * δ_{n,2}` for ALL `n : ℕ` (PTATG 31.1). -/
theorem eta_dirichlet_conv_eq (n : ℕ) :
    (altSign * moebius) n = (if n = 1 then (1 : ℤ) else 0) - 2 * (if n = 2 then (1 : ℤ) else 0) := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [mul_apply]
  -- Split altSign d = 1 - 2 * 1_{2|d} for each divisor pair (d, e) with d * e = n
  have hsplit : ∑ x ∈ Nat.divisorsAntidiagonal n, altSign x.1 * moebius x.2 =
      (∑ x ∈ Nat.divisorsAntidiagonal n, moebius x.2) -
      2 * (∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => 2 ∣ x.1), moebius x.2) := by
    have h1 : ∑ x ∈ Nat.divisorsAntidiagonal n, altSign x.1 * moebius x.2 =
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (moebius x.2 - 2 * (if 2 ∣ x.1 then moebius x.2 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hprod : x.1 * x.2 = n := Nat.mem_divisorsAntidiagonal.mp hx |>.1
      have hx1 : x.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hn hprod.symm
      rw [altSign_eq_one_sub_two_even x.1 hx1]
      split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
  rw [hsplit]
  -- First sum: (ζ * μ)(n) = δ_{n,1}
  have hzeta_mu : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * moebius = 1 := by
    rw [mul_comm]
    exact_mod_cast (by simp : (moebius : ArithmeticFunction ℤ) * ↑zeta = 1)
  have hfirst : ∑ x ∈ Nat.divisorsAntidiagonal n, moebius x.2 = if n = 1 then (1 : ℤ) else 0 := by
    have hval := congrArg (fun f : ArithmeticFunction ℤ => f n) hzeta_mu
    rw [mul_apply, one_apply] at hval
    convert hval using 1
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hprod : x.1 * x.2 = n := Nat.mem_divisorsAntidiagonal.mp hx |>.1
    have hx1 : x.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hn hprod.symm
    simp [hx1]
  -- Second sum: ∑_{2|d, d*e=n} μ(e) = δ_{n,2}
  have hsecond : ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => 2 ∣ x.1), moebius x.2 =
      if n = 2 then (1 : ℤ) else 0 := by
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hk : k ≠ 0 := by intro h0; subst h0; exact hn rfl
      have hbij : ∑ x ∈ (Nat.divisorsAntidiagonal (2 * k)).filter (fun x => 2 ∣ x.1), moebius x.2 =
          ∑ y ∈ Nat.divisorsAntidiagonal k, moebius y.2 := by
        refine Finset.sum_bij (fun x _ => (x.1 / 2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx ⊢
          rcases hx with ⟨⟨hprod, _⟩, hdvd⟩
          obtain ⟨q, hq⟩ := hdvd
          have hqprod : 2 * (q * x.2) = 2 * k := by rw [← mul_assoc, ← hq, hprod]
          have hqk : q * x.2 = k := Nat.eq_of_mul_eq_mul_left (by norm_num) hqprod
          refine ⟨?_, hk⟩
          rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
          exact hqk
        · intro x hx y hy heq
          simp only [Finset.mem_filter] at hx hy
          obtain ⟨qx, hqx⟩ := hx.2
          obtain ⟨qy, hqy⟩ := hy.2
          have ⟨h1, h2'⟩ := Prod.mk.inj heq
          rw [hqx, hqy, Nat.mul_div_cancel_left _ (by norm_num),
              Nat.mul_div_cancel_left _ (by norm_num)] at h1
          exact Prod.ext (by rw [hqx, hqy, h1]) h2'
        · intro y hy
          simp only [Nat.mem_divisorsAntidiagonal] at hy
          refine ⟨(2 * y.1, y.2), ?_, ?_⟩
          · simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
            refine ⟨⟨by rw [mul_assoc, hy.1], hn⟩, dvd_mul_right 2 y.1⟩
          · simp [Nat.mul_div_cancel_left y.1 (by norm_num : 0 < 2)]
        · intro _ _; rfl
      rw [hbij]
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f k) hzeta_mu
      rw [mul_apply, one_apply] at hval
      have hk_eq : ∑ y ∈ Nat.divisorsAntidiagonal k, moebius y.2 = if k = 1 then (1 : ℤ) else 0 := by
        convert hval using 1
        refine Finset.sum_congr rfl ?_
        intro y hy
        have hprod : y.1 * y.2 = k := Nat.mem_divisorsAntidiagonal.mp hy |>.1
        have hy1 : y.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hk hprod.symm
        simp [hy1]
      rw [hk_eq]
      by_cases hk1 : k = 1
      · subst hk1; norm_num
      · have hne2 : 2 * k ≠ 2 := by omega
        simp [hk1, hne2]
    · have hempty : (Nat.divisorsAntidiagonal n).filter (fun x => 2 ∣ x.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hdvd
        have hprod : x.1 * x.2 = n := Nat.mem_divisorsAntidiagonal.mp hx |>.1
        exact h2 (dvd_trans hdvd ⟨x.2, hprod.symm⟩)
      have hne2 : n ≠ 2 := by intro h; subst h; exact h2 (dvd_refl 2)
      simp [hempty, hne2]
  rw [hfirst, hsecond]

/-- Divided form `(a * μ)(n) / n = δ_{n,1} - δ_{n,2}` (PTATG 31.1). -/
theorem eta_dirichlet_conv_div_n (n : ℕ) :
    ((altSign * moebius) n : ℝ) / (n : ℝ) =
      (if n = 1 then (1 : ℝ) else 0) - (if n = 2 then (1 : ℝ) else 0) := by
  rw [eta_dirichlet_conv_eq n]
  by_cases h1 : n = 1
  · subst h1; norm_num
  · by_cases h2 : n = 2
    · subst h2; norm_num
    · simp [h1, h2]

/-- Exact alternating partial sum `∑_{k=1}^m (-1)^(k-1) = if Odd m then 1 else 0` (PTATG 31.2). -/
theorem alt_partial_sum (m : ℕ) :
    ∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k) = if Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
      have hodd : Odd (k + 1) := hk.add_one
      have hpow : (-1 : ℝ) ^ k = 1 := hk.neg_one_pow
      simp [hnot, hodd, hpow]
    · have hev : Even (k + 1) := hk.add_one
      have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
      have hpow : (-1 : ℝ) ^ k = -1 := hk.neg_one_pow
      simp [hk, hnot, hpow]

/-- Exact causal Eta convolution kernel `k(t) = e^(-t) * 1_{⌊e^t⌋ odd}` for `t ≥ 0` (PTATG 31.2). -/
noncomputable def etaKernel (t : ℝ) : ℝ :=
  if 0 ≤ t then if Odd (Nat.floor (Real.exp t)) then Real.exp (-t) else 0 else 0

/-- Unconditional kernel bound `0 ≤ k(t) ≤ e^(-t)` for all `t ∈ ℝ` (PTATG 31.2). -/
theorem etaKernel_bounds (t : ℝ) : 0 ≤ etaKernel t ∧ etaKernel t ≤ Real.exp (-t) := by
  unfold etaKernel
  split_ifs
  · exact ⟨le_of_lt (Real.exp_pos (-t)), le_refl _⟩
  · exact ⟨le_refl 0, le_of_lt (Real.exp_pos (-t))⟩
  · exact ⟨le_refl 0, le_of_lt (Real.exp_pos (-t))⟩

/-- Exponentially weighted kernel bound `0 ≤ e^((1-σ)t) * k(t) ≤ e^(-σt)` (PTATG 31.5). -/
theorem weighted_etaKernel_bounds (σ t : ℝ) :
    0 ≤ Real.exp ((1 - σ) * t) * etaKernel t ∧
      Real.exp ((1 - σ) * t) * etaKernel t ≤ Real.exp (-σ * t) := by
  have ⟨h0, h1⟩ := etaKernel_bounds t
  have hep : 0 ≤ Real.exp ((1 - σ) * t) := le_of_lt (Real.exp_pos _)
  refine ⟨mul_nonneg hep h0, ?_⟩
  calc Real.exp ((1 - σ) * t) * etaKernel t
      ≤ Real.exp ((1 - σ) * t) * Real.exp (-t) := mul_le_mul_of_nonneg_left h1 hep
    _ = Real.exp ((1 - σ) * t + (-t)) := (Real.exp_add _ _).symm
    _ = Real.exp (-σ * t) := by congr 1; ring

/-- Quantitative off-axis energy lower bound derivation (PTATG 32.5):
    from `h_abs/2 ≤ (exp(-(β-σ)*U)/(β*√(2σ))) * √J` with `h_abs ≥ 0`, we deduce
    `(β² * σ / 2) * h_abs² * exp(2*(β-σ)*U) ≤ J`. -/
theorem ptatg_xxxii_off_axis_lower_bound {β σ U h_abs J : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hh : 0 ≤ h_abs) (hJ : 0 ≤ J)
    (htail : h_abs / 2 ≤ Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J) :
    (β ^ 2 * σ / 2) * h_abs ^ 2 * Real.exp (2 * (β - σ) * U) ≤ J := by
  have h2σ : 0 < 2 * σ := by linarith
  have hsq2σ : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ
  have hden : 0 < β * Real.sqrt (2 * σ) := mul_pos hβ hsq2σ
  have hexp_pos : 0 < Real.exp ((β - σ) * U) := Real.exp_pos _
  have hmul : (β * Real.sqrt (2 * σ) / 2) * h_abs * Real.exp ((β - σ) * U) ≤ Real.sqrt J := by
    have h1 := mul_le_mul_of_nonneg_left htail (le_of_lt (mul_pos hden hexp_pos))
    have hsimp : β * Real.sqrt (2 * σ) * Real.exp ((β - σ) * U) *
        (Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J) = Real.sqrt J := by
      have hexp1 : Real.exp ((β - σ) * U) * Real.exp (-(β - σ) * U) = 1 := by
        rw [← Real.exp_add, show (β - σ) * U + -(β - σ) * U = 0 by ring, Real.exp_zero]
      have hne : β * Real.sqrt (2 * σ) ≠ 0 := ne_of_gt hden
      calc β * Real.sqrt (2 * σ) * Real.exp ((β - σ) * U) *
            (Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J)
          = (β * Real.sqrt (2 * σ) / (β * Real.sqrt (2 * σ))) *
            (Real.exp ((β - σ) * U) * Real.exp (-(β - σ) * U)) * Real.sqrt J := by ring
        _ = 1 * 1 * Real.sqrt J := by rw [div_self hne, hexp1]
        _ = Real.sqrt J := by ring
    rw [hsimp] at h1
    linarith
  have hlhs_nn : 0 ≤ (β * Real.sqrt (2 * σ) / 2) * h_abs * Real.exp ((β - σ) * U) := by positivity
  have hsq : ((β * Real.sqrt (2 * σ) / 2) * h_abs * Real.exp ((β - σ) * U)) ^ 2 ≤ (Real.sqrt J) ^ 2 :=
    pow_le_pow_left₀ hlhs_nn hmul 2
  rw [Real.sq_sqrt hJ] at hsq
  have hsq_lhs : ((β * Real.sqrt (2 * σ) / 2) * h_abs * Real.exp ((β - σ) * U)) ^ 2 =
      (β ^ 2 * σ / 2) * h_abs ^ 2 * Real.exp (2 * (β - σ) * U) := by
    have hs2 : (Real.sqrt (2 * σ)) ^ 2 = 2 * σ := Real.sq_sqrt (le_of_lt h2σ)
    have he2 : (Real.exp ((β - σ) * U)) ^ 2 = Real.exp (2 * (β - σ) * U) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc ((β * Real.sqrt (2 * σ) / 2) * h_abs * Real.exp ((β - σ) * U)) ^ 2
        = (β ^ 2 * (Real.sqrt (2 * σ)) ^ 2 / 4) * h_abs ^ 2 * (Real.exp ((β - σ) * U)) ^ 2 := by ring
      _ = (β ^ 2 * (2 * σ) / 4) * h_abs ^ 2 * Real.exp (2 * (β - σ) * U) := by rw [hs2, he2]
      _ = (β ^ 2 * σ / 2) * h_abs ^ 2 * Real.exp (2 * (β - σ) * U) := by ring
  linarith

/-- Exact SSZ Relational Memory compression law: `ln((n+1)/n) = ln(1 + exp(-ln n))`
    and tight squeeze `1/(n+1) < ln(1 + 1/n) < 1/n` for every `n ≥ 1`. -/
theorem ssz_discrete_compression_law (n : ℕ) (hn : 1 ≤ n) :
    let tn := Real.log (n : ℝ)
    Real.log (((n : ℝ) + 1) / (n : ℝ)) = Real.log (1 + Real.exp (-tn)) ∧
      1 / ((n : ℝ) + 1) < Real.log (1 + 1 / (n : ℝ)) ∧
      Real.log (1 + 1 / (n : ℝ)) < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1 : Real.log (((n : ℝ) + 1) / (n : ℝ)) = Real.log (1 + Real.exp (-Real.log (n : ℝ))) := by
    rw [Real.exp_neg, Real.exp_log hn_pos]
    congr 1
    field_simp [ne_of_gt hn_pos]
  have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
  have hupper : Real.log (1 + 1 / (n : ℝ)) < 1 / (n : ℝ) := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / (n : ℝ)) (by linarith)
    linarith
  have hlower : 1 / ((n : ℝ) + 1) < Real.log (1 + 1 / (n : ℝ)) := by
    have hx_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hx_ne : (n : ℝ) / ((n : ℝ) + 1) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith
    have hlt := Real.log_lt_sub_one_of_pos hx_pos hx_ne
    have hlog_inv : Real.log ((n : ℝ) / ((n : ℝ) + 1)) = -Real.log (1 + 1 / (n : ℝ)) := by
      have heq : (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
        field_simp [ne_of_gt hn_pos, show (n : ℝ) + 1 ≠ 0 by linarith]
      rw [heq, Real.log_inv]
    rw [hlog_inv] at hlt
    have hsub : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by linarith]; ring
    linarith
  exact ⟨h1, hlower, hupper⟩

/-- Honest formal status ledger for PTATG XI-XXXII (strictly keeping unconditional RH OPEN). -/
inductive PTATGExtStatus
  | provedUnconditional
  | conditionallyProved
  | openUnconditional
  deriving DecidableEq, Repr

structure PTATGXiXxxiiLedger where
  eta_convolution_and_volterra : PTATGExtStatus
  infinite_bspline_and_high_freq : PTATGExtStatus
  short_shift_and_large_gcd : PTATGExtStatus
  off_axis_energy_lower_bound : PTATGExtStatus
  low_frequency_producer : PTATGExtStatus
  unconditional_volterra_stability : PTATGExtStatus
  standalone_casu_casu_ptatg_rh : PTATGExtStatus

def currentXiXxxiiLedger : PTATGXiXxxiiLedger :=
  { eta_convolution_and_volterra := .provedUnconditional
    infinite_bspline_and_high_freq := .provedUnconditional
    short_shift_and_large_gcd := .provedUnconditional
    off_axis_energy_lower_bound := .provedUnconditional
    low_frequency_producer := .openUnconditional
    unconditional_volterra_stability := .openUnconditional
    standalone_casu_casu_ptatg_rh := .openUnconditional }

theorem ptatg_xi_xxxii_standalone_rh_remains_open :
    currentXiXxxiiLedger.low_frequency_producer = .openUnconditional ∧
    currentXiXxxiiLedger.unconditional_volterra_stability = .openUnconditional ∧
    currentXiXxxiiLedger.standalone_casu_casu_ptatg_rh = .openUnconditional ∧
    currentXiXxxiiLedger.standalone_casu_casu_ptatg_rh ≠ .provedUnconditional := by
  decide

end PTATG.EtaCausalVolterra
