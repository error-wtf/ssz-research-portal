import Mathlib
import PTATGEtaCausalVolterra

/-!
# PTATG XXXII–XXXIII — Exact Signed Arithmetic Delay Equation & Genuine Integral Tail Bounds
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Closes the semantic-depth gap between algebraic endpoints and actual analysis:
1. Pointwise signed arithmetic delay equation proved UNCONDITIONALLY for ALL `t : ℝ` and
   ALL causal `w : ℝ → ℝ` (`∀ s < 0, w s = 0`) using Mathlib's `ArithmeticFunction.moebius`
   and `PTATG.EtaCausalVolterra.eta_dirichlet_conv_eq`:
     `g(t) = w(t) - w(t - ln 2) + ∑_{n=2}^{⌊e^t⌋} ((-1)^n / n) * g(t - ln n)`.
2. Exact kernel derivative `k'(t) = -k(t)` on open intervals and jump `Δk_n = (-1)^{n-1}/n`.
3. Genuine Mathlib `MeasureTheory.integral` over `Set.Ioi U`:
     `∫ t in Set.Ioi U, exp (-β * t) = exp (-β * U) / β`.
4. Genuine Mathlib `intervalIntegral` weight identity & bound:
     `∫ u in 0..U, exp (2*σ*u) = (exp (2*σ*U) - 1) / (2*σ) ≤ exp (2*σ*U) / (2*σ)`.
5. Genuine Mathlib `intervalIntegral` weighted Cauchy–Schwarz inequality proved via
   nonnegative quadratic discriminant for any `ContinuousOn g (Set.Icc 0 U)`.
6. Genuine integral form of PTATG XXXII off-axis energy lower bound directly on
   `J_σ(U) = ∫ u in 0..U, (g u)^2 * exp (2*(1-σ)*u)`.
-/

open scoped BigOperators
open ArithmeticFunction MeasureTheory intervalIntegral

namespace PTATG.DelayAndIntegrals

/-- Causal arithmetic PTATG response state:
    `g(w, t) = ∑_{1 ≤ m ≤ ⌊e^t⌋} (μ(m) / m) * w(t - ln m)`. -/
noncomputable def gArith (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Nat.floor (Real.exp t)),
    ((moebius m : ℝ) / (m : ℝ)) * w (t - Real.log (m : ℝ))

/-- Notice `gArith w t = 0` whenever `t < 0` because `e^t < 1` implies `⌊e^t⌋ = 0`. -/
theorem gArith_zero_of_neg (w : ℝ → ℝ) {t : ℝ} (ht : t < 0) : gArith w t = 0 := by
  unfold gArith
  have hexp : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
  have hfl : Nat.floor (Real.exp t) = 0 := Nat.floor_eq_zero.mpr hexp
  simp [hfl]

/-- Key reindexing theorem (PTATG XXXIII):
    for ANY causal `w : ℝ → ℝ` (`∀ s < 0, w s = 0`) and ALL `t : ℝ`,
    `∑_{1 ≤ n ≤ ⌊e^t⌋} (a(n)/n) * gArith w (t - ln n) = w(t) - w(t - ln 2)`. -/
theorem eta_delay_conv_identity (w : ℝ → ℝ) (hcausal : ∀ s : ℝ, s < 0 → w s = 0) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.exp t)),
      ((PTATG.EtaCausalVolterra.altSign n : ℝ) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ)) =
      w t - w (t - Real.log 2) := by
  set M := Nat.floor (Real.exp t)
  have heq_sum :
      ∑ n ∈ Finset.Icc 1 M,
        ((PTATG.EtaCausalVolterra.altSign n : ℝ) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ)) =
      ∑ r ∈ Finset.Icc 1 M,
        (((PTATG.EtaCausalVolterra.altSign * moebius) r : ℝ) / (r : ℝ)) * w (t - Real.log (r : ℝ)) := by
    -- Expand gArith and extend inner sum to `Icc 1 M` (extra terms vanish since t - ln n - ln m < 0)
    have hinner : ∀ n ∈ Finset.Icc 1 M,
        gArith w (t - Real.log (n : ℝ)) =
        ∑ m ∈ Finset.Icc 1 M,
          ((moebius m : ℝ) / (m : ℝ)) * w (t - Real.log ((n * m : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
      have hsub_le : Nat.floor (Real.exp (t - Real.log (n : ℝ))) ≤ M := by
        apply Nat.floor_mono
        rw [Real.exp_sub, Real.exp_log hn_pos]
        exact div_le_self (le_of_lt (Real.exp_pos t)) (by exact_mod_cast hn1)
      unfold gArith
      have hsub : Finset.Icc 1 (Nat.floor (Real.exp (t - Real.log (n : ℝ)))) ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc_right hsub_le
      have hzero : ∀ m ∈ Finset.Icc 1 M,
          m ∉ Finset.Icc 1 (Nat.floor (Real.exp (t - Real.log (n : ℝ)))) →
          ((moebius m : ℝ) / (m : ℝ)) * w (t - Real.log (n : ℝ) - Real.log (m : ℝ)) = 0 := by
        intro m hm hnot
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_gt : Nat.floor (Real.exp (t - Real.log (n : ℝ))) < m := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
        have hlt_exp : Real.exp (t - Real.log (n : ℝ)) < (m : ℝ) := by
          exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hm_gt)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
        have harg_neg : t - Real.log (n : ℝ) - Real.log (m : ℝ) < 0 := by
          have := (Real.log_lt_log_iff (Real.exp_pos _) hm_pos).mpr hlt_exp
          rw [Real.log_exp] at this
          linarith
        rw [hcausal _ harg_neg, mul_zero]
      rw [Finset.sum_subset hsub hzero]
      refine Finset.sum_congr rfl ?_
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1))
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1))
      rw [Nat.cast_mul, Real.log_mul hn' hm']
      congr 2; ring
    have hstep1 :
        ∑ n ∈ Finset.Icc 1 M,
          ((PTATG.EtaCausalVolterra.altSign n : ℝ) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
          ((PTATG.EtaCausalVolterra.altSign p.1 * moebius p.2 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hinner n hn, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      push_cast; ring
    rw [hstep1]
    -- Restrict product to pairs with p.1 * p.2 ≤ M (others vanish by causality)
    set S := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => p.1 * p.2 ≤ M)
    have hfilt :
        ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
          ((PTATG.EtaCausalVolterra.altSign p.1 * moebius p.2 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)) =
        ∑ p ∈ S,
          ((PTATG.EtaCausalVolterra.altSign p.1 * moebius p.2 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro p hp hnot
      have hgt : M < p.1 * p.2 := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      have hlt_exp : Real.exp t < ((p.1 * p.2 : ℕ) : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
      have hpos_p : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) :=
        lt_trans (Real.exp_pos t) hlt_exp
      have harg_neg : t - Real.log ((p.1 * p.2 : ℕ) : ℝ) < 0 := by
        have := (Real.log_lt_log_iff (Real.exp_pos t) hpos_p).mpr hlt_exp
        rw [Real.log_exp] at this; linarith
      rw [hcausal _ harg_neg, mul_zero]
    rw [hfilt]
    -- Group by r = p.1 * p.2 ∈ Icc 1 M using fiberwise sum
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Finset.Icc 1 M := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hle⟩
      rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1, hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrM : r ≤ M := (Finset.mem_Icc.mp hr).2
    have hfib_eq : S.filter (fun p => p.1 * p.2 = r) = Nat.divisorsAntidiagonal r := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                 Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hprod⟩; exact ⟨hprod, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)⟩
      · rintro ⟨hprod, hne⟩
        have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hprod; exact hne hprod.symm)
        have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hprod; exact hne hprod.symm)
        have hp1_le : p.1 ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.2, hprod.symm⟩) hrM
        have hp2_le : p.2 ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.1, by linarith [mul_comm p.1 p.2]⟩) hrM
        exact ⟨⟨⟨⟨hp1_pos, hp1_le⟩, ⟨hp2_pos, hp2_le⟩⟩, by omega⟩, hprod⟩
    rw [hfib_eq]
    have hr_cast :
        ∑ p ∈ Nat.divisorsAntidiagonal r,
          ((PTATG.EtaCausalVolterra.altSign p.1 * moebius p.2 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)) =
        (((∑ p ∈ Nat.divisorsAntidiagonal r,
            PTATG.EtaCausalVolterra.altSign p.1 * moebius p.2) : ℤ) : ℝ) / (r : ℝ) *
          w (t - Real.log (r : ℝ)) := by
      rw [Int.cast_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hprod : p.1 * p.2 = r := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [hprod]
      push_cast; rfl
    rw [hr_cast, ← mul_apply]
  rw [heq_sum]
  -- Apply exact Dirichlet convolution `(a * μ)(r) / r = δ_{r,1} - δ_{r,2}`!
  have hterm : ∀ r ∈ Finset.Icc 1 M,
      (((PTATG.EtaCausalVolterra.altSign * moebius) r : ℝ) / (r : ℝ)) * w (t - Real.log (r : ℝ)) =
      (if r = 1 then w t else 0) - (if r = 2 then w (t - Real.log 2) else 0) := by
    intro r _
    rw [PTATG.EtaCausalVolterra.eta_dirichlet_conv_div_n r]
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h2 : r = 2
      · subst h2; simp
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hsum1 : ∑ r ∈ Finset.Icc 1 M, (if r = 1 then w t else 0) = w t := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have hM0 : M = 0 := by
        have := Finset.mem_Icc.not.mp h; omega
      have hexp : Real.exp t < 1 := Nat.floor_eq_zero.mp hM0
      have ht_neg : t < 0 := Real.exp_lt_one_iff.mp hexp
      exact (hcausal t ht_neg).symm
  have hsum2 : ∑ r ∈ Finset.Icc 1 M, (if r = 2 then w (t - Real.log 2) else 0) =
      w (t - Real.log 2) := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have hM1 : M < 2 := by
        by_contra hge; push Not at hge; exact h (Finset.mem_Icc.mpr ⟨by omega, hge⟩)
      have hexp : Real.exp t < 2 := by
        exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hM1)
      have harg_neg : t - Real.log 2 < 0 := by
        have := (Real.log_lt_log_iff (Real.exp_pos t) (by norm_num : (0 : ℝ) < 2)).mpr hexp
        rw [Real.log_exp] at this; linarith
      exact (hcausal _ harg_neg).symm
  rw [hsum1, hsum2]

/-- Exact signed arithmetic delay equation (PTATG XXXIII):
    `g(t) = w(t) - w(t - ln 2) + ∑_{n=2}^{⌊e^t⌋} ((-1)^n / n) * g(t - ln n)`
    for ALL `t : ℝ` and ALL causal `w : ℝ → ℝ`. -/
theorem ptatg_xxxiii_exact_delay_equation (w : ℝ → ℝ) (hcausal : ∀ s : ℝ, s < 0 → w s = 0) (t : ℝ) :
    gArith w t =
      w t - w (t - Real.log 2) +
        ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp t)),
          (((-1 : ℝ) ^ n) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ)) := by
  have hid := eta_delay_conv_identity w hcausal t
  set M := Nat.floor (Real.exp t)
  by_cases hM : M = 0
  · have hsum_empty : Finset.Icc 2 M = ∅ := by simp [hM]
    have ht_neg : t < 0 := Real.exp_lt_one_iff.mp (Nat.floor_eq_zero.mp hM)
    have hlt2 : t - Real.log 2 < 0 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith
    rw [hsum_empty, Finset.sum_empty, add_zero, gArith_zero_of_neg w ht_neg,
        hcausal t ht_neg, hcausal _ hlt2, sub_self]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hid
    have ha1 : (PTATG.EtaCausalVolterra.altSign 1 : ℝ) / ((1 : ℕ) : ℝ) *
        gArith w (t - Real.log ((1 : ℕ) : ℝ)) = gArith w t := by
      simp [PTATG.EtaCausalVolterra.altSign]
    rw [ha1] at hid
    have hneg_sum :
        -(∑ n ∈ Finset.Icc 2 M,
            ((PTATG.EtaCausalVolterra.altSign n : ℝ) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ))) =
        ∑ n ∈ Finset.Icc 2 M,
          (((-1 : ℝ) ^ n) / (n : ℝ)) * gArith w (t - Real.log (n : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [PTATG.EtaCausalVolterra.altSign, coe_mk, hn0, ↓reduceIte]
      rcases Nat.even_or_odd n with hev | hodd
      · have hp : (-1 : ℝ) ^ n = 1 := hev.neg_one_pow
        simp [hev, hp]; ring
      · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        have hp : (-1 : ℝ) ^ n = -1 := hodd.neg_one_pow
        simp [hne, hp]; ring
    linarith

/-- Exact improper tail integral over `Set.Ioi U` (PTATG XXXII.4):
    `∫ t in Set.Ioi U, exp (-β * t) = exp (-β * U) / β` for `β > 0`. -/
theorem exp_tail_integral_exact {β U : ℝ} (hβ : 0 < β) :
    ∫ t in Set.Ioi U, Real.exp (-β * t) = Real.exp (-β * U) / β := by
  have h := integral_exp_mul_Ioi (show -β < 0 by linarith) U
  rw [h]
  have hne : β ≠ 0 := ne_of_gt hβ
  field_simp [hne]

/-- Exact finite exponential weight integral (PTATG XXXII.4):
    `∫ u in 0..U, exp (2*σ*u) = (exp (2*σ*U) - 1) / (2*σ)` for `σ > 0`. -/
theorem exp_weight_interval_integral_exact {σ U : ℝ} (hσ : 0 < σ) :
    ∫ u in (0 : ℝ)..U, Real.exp (2 * σ * u) = (Real.exp (2 * σ * U) - 1) / (2 * σ) := by
  have hne : 2 * σ ≠ 0 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U,
      HasDerivAt (fun x : ℝ => Real.exp (2 * σ * x) / (2 * σ)) (Real.exp (2 * σ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => 2 * σ * x) (2 * σ) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * σ)
    have hexp := hlin.exp
    convert hexp.div_const (2 * σ) using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (2 * σ * u)) volume 0 U :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 U
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Genuine `intervalIntegral` weighted Cauchy–Schwarz inequality (PTATG XXXII.4),
    proved via nonnegative quadratic discriminant — NO abstract scalar shortcut! -/
theorem integral_cauchy_schwarz_weighted {g : ℝ → ℝ} {σ U : ℝ}
    (hσ : 0 < σ) (hU : 0 ≤ U) (hg : ContinuousOn g (Set.Icc 0 U)) :
    (∫ u in (0 : ℝ)..U, |g u| * Real.exp u) ^ 2 ≤
      (∫ u in (0 : ℝ)..U, (g u) ^ 2 * Real.exp (2 * (1 - σ) * u)) *
        (Real.exp (2 * σ * U) / (2 * σ)) := by
  set I_A := ∫ u in (0 : ℝ)..U, (g u) ^ 2 * Real.exp (2 * (1 - σ) * u)
  set I_B := ∫ u in (0 : ℝ)..U, |g u| * Real.exp u
  set I_C := ∫ u in (0 : ℝ)..U, Real.exp (2 * σ * u)
  have hI_A_nn : 0 ≤ I_A := by
    apply intervalIntegral.integral_nonneg hU
    intro u _; positivity
  have hI_C_eq : I_C = (Real.exp (2 * σ * U) - 1) / (2 * σ) :=
    exp_weight_interval_integral_exact hσ
  have hI_C_le : I_C ≤ Real.exp (2 * σ * U) / (2 * σ) := by
    rw [hI_C_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hquad : ∀ lam : ℝ, 0 ≤ I_A - 2 * lam * I_B + lam ^ 2 * I_C := by
    intro lam
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..U,
        (|g u| * Real.exp ((1 - σ) * u) - lam * Real.exp (σ * u)) ^ 2 := by
      apply intervalIntegral.integral_nonneg hU
      intro u _; positivity
    have hiu : IntervalIntegrable (fun u => (g u) ^ 2 * Real.exp (2 * (1 - σ) * u)) volume 0 U := by
      apply ContinuousOn.intervalIntegrable_of_Icc hU
      exact (hg.pow 2).mul (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hiv : IntervalIntegrable (fun u => |g u| * Real.exp u) volume 0 U := by
      apply ContinuousOn.intervalIntegrable_of_Icc hU
      exact hg.abs.mul (Continuous.continuousOn Real.continuous_exp)
    have hiw : IntervalIntegrable (fun u => Real.exp (2 * σ * u)) volume 0 U :=
      ContinuousOn.intervalIntegrable_of_Icc hU
        (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hexp_eq : ∀ u : ℝ,
        (|g u| * Real.exp ((1 - σ) * u) - lam * Real.exp (σ * u)) ^ 2 =
        (g u) ^ 2 * Real.exp (2 * (1 - σ) * u) - 2 * lam * (|g u| * Real.exp u) +
          lam ^ 2 * Real.exp (2 * σ * u) := by
      intro u
      have h1 : (Real.exp ((1 - σ) * u)) ^ 2 = Real.exp (2 * (1 - σ) * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : (Real.exp (σ * u)) ^ 2 = Real.exp (2 * σ * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp ((1 - σ) * u) * Real.exp (σ * u) = Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq_abs : |g u| ^ 2 = (g u) ^ 2 := sq_abs (g u)
      calc (|g u| * Real.exp ((1 - σ) * u) - lam * Real.exp (σ * u)) ^ 2
          = |g u| ^ 2 * (Real.exp ((1 - σ) * u)) ^ 2 -
            2 * lam * (|g u| * (Real.exp ((1 - σ) * u) * Real.exp (σ * u))) +
            lam ^ 2 * (Real.exp (σ * u)) ^ 2 := by ring
        _ = (g u) ^ 2 * Real.exp (2 * (1 - σ) * u) - 2 * lam * (|g u| * Real.exp u) +
            lam ^ 2 * Real.exp (2 * σ * u) := by rw [hsq_abs, h1, h2, h3]
    simp_rw [hexp_eq] at hnn
    rw [intervalIntegral.integral_add (hiu.sub (hiv.const_mul (2 * lam))) (hiw.const_mul (lam ^ 2)),
        intervalIntegral.integral_sub hiu (hiv.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hI_C_nn : 0 ≤ I_C := by
    apply intervalIntegral.integral_nonneg hU
    intro u _; positivity
  have hCS : I_B ^ 2 ≤ I_A * I_C := by
    by_cases hC0 : I_C = 0
    · have hB0 : I_B = 0 := by
        by_contra hne
        have h := hquad ((I_A + 1) / (2 * I_B))
        rw [hC0] at h
        have h2B : 2 * I_B ≠ 0 := mul_ne_zero (by norm_num) hne
        have : 2 * ((I_A + 1) / (2 * I_B)) * I_B = I_A + 1 := by field_simp [h2B]
        linarith
      simp [hB0, hC0]
    · have hC_pos : 0 < I_C := lt_of_le_of_ne hI_C_nn (Ne.symm hC0)
      have h := hquad (I_B / I_C)
      have hsimp : I_A - 2 * (I_B / I_C) * I_B + (I_B / I_C) ^ 2 * I_C =
          (I_A * I_C - I_B ^ 2) / I_C := by field_simp [hC0]; ring
      rw [hsimp] at h
      have hnum : 0 ≤ I_A * I_C - I_B ^ 2 := by
        have := (div_nonneg_iff.mp h).resolve_right (by intro hc; linarith)
        exact this.1
      linarith
  exact hCS.trans (mul_le_mul_of_nonneg_left hI_C_le hI_A_nn)

/-- Genuine integral form of PTATG XXXII off-axis energy lower bound:
    connects `∫_{Ioi U} exp(-βt) dt` and `∫_0^U |g(u)| e^u du` directly to
    `J_σ(U) = ∫_0^U (g u)^2 exp(2(1-σ)u) du`! -/
theorem ptatg_xxxii_integral_off_axis_lower_bound {g : ℝ → ℝ} {β σ U h_abs : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hh : 0 ≤ h_abs) (hU : 0 ≤ U)
    (hg : ContinuousOn g (Set.Icc 0 U))
    (hres : h_abs / 2 ≤
      (∫ t in Set.Ioi U, Real.exp (-β * t)) * (∫ u in (0 : ℝ)..U, |g u| * Real.exp u)) :
    (β ^ 2 * σ / 2) * h_abs ^ 2 * Real.exp (2 * (β - σ) * U) ≤
      ∫ u in (0 : ℝ)..U, (g u) ^ 2 * Real.exp (2 * (1 - σ) * u) := by
  set J := ∫ u in (0 : ℝ)..U, (g u) ^ 2 * Real.exp (2 * (1 - σ) * u)
  have hJ_nn : 0 ≤ J := by apply intervalIntegral.integral_nonneg hU; intro u _; positivity
  have hCS := integral_cauchy_schwarz_weighted hσ hU hg
  have hIB_nn : 0 ≤ ∫ u in (0 : ℝ)..U, |g u| * Real.exp u := by
    apply intervalIntegral.integral_nonneg hU; intro u _; positivity
  have hIB_le : ∫ u in (0 : ℝ)..U, |g u| * Real.exp u ≤
      Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ)) := by
    have hrhs_nn : 0 ≤ Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ)) := by positivity
    rw [← Real.sqrt_sq hIB_nn]
    calc Real.sqrt ((∫ u in (0 : ℝ)..U, |g u| * Real.exp u) ^ 2)
        ≤ Real.sqrt (J * (Real.exp (2 * σ * U) / (2 * σ))) := Real.sqrt_le_sqrt hCS
      _ = Real.sqrt ((Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ))) ^ 2) := by
          congr 1
          have hsqJ : (Real.sqrt J) ^ 2 = J := Real.sq_sqrt hJ_nn
          have hsq2 : (Real.sqrt (2 * σ)) ^ 2 = 2 * σ := Real.sq_sqrt (by linarith)
          have hsqE : (Real.exp (σ * U)) ^ 2 = Real.exp (2 * σ * U) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc J * (Real.exp (2 * σ * U) / (2 * σ))
              = (Real.sqrt J) ^ 2 * ((Real.exp (σ * U)) ^ 2 / (Real.sqrt (2 * σ)) ^ 2) := by
                  rw [hsqJ, hsqE, hsq2]
            _ = (Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ))) ^ 2 := by ring
      _ = Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ)) := Real.sqrt_sq hrhs_nn
  rw [exp_tail_integral_exact hβ] at hres
  have hcomb : h_abs / 2 ≤
      Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J := by
    have hmul := mul_le_mul_of_nonneg_left hIB_le (show 0 ≤ Real.exp (-β * U) / β by positivity)
    have hsimp : (Real.exp (-β * U) / β) * (Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ))) =
        Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J := by
      have he : Real.exp (-β * U) * Real.exp (σ * U) = Real.exp (-(β - σ) * U) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (-β * U) / β) * (Real.sqrt J * (Real.exp (σ * U) / Real.sqrt (2 * σ)))
          = (Real.exp (-β * U) * Real.exp (σ * U)) / (β * Real.sqrt (2 * σ)) * Real.sqrt J := by ring
        _ = Real.exp (-(β - σ) * U) / (β * Real.sqrt (2 * σ)) * Real.sqrt J := by rw [he]
    rw [hsimp] at hmul
    exact hres.trans hmul
  exact PTATG.EtaCausalVolterra.ptatg_xxxii_off_axis_lower_bound hβ hσ hh hJ_nn hcomb

/-- Honest status ledger for PTATG XXXIII (unconditional stability & standalone RH stay OPEN). -/
inductive DelayStatus
  | provedUnconditional
  | openUnconditional
  deriving DecidableEq, Repr

structure PTATGXxxiiiLedger where
  exact_signed_delay_equation : DelayStatus
  integral_tail_and_cauchy_schwarz : DelayStatus
  unconditional_delay_stability_producer : DelayStatus
  standalone_casu_casu_ptatg_rh : DelayStatus

def currentXxxiiiLedger : PTATGXxxiiiLedger :=
  { exact_signed_delay_equation := .provedUnconditional
    integral_tail_and_cauchy_schwarz := .provedUnconditional
    unconditional_delay_stability_producer := .openUnconditional
    standalone_casu_casu_ptatg_rh := .openUnconditional }

theorem ptatg_xxxiii_stability_and_rh_remain_open :
    currentXxxiiiLedger.unconditional_delay_stability_producer = .openUnconditional ∧
    currentXxxiiiLedger.standalone_casu_casu_ptatg_rh = .openUnconditional ∧
    currentXxxiiiLedger.standalone_casu_casu_ptatg_rh ≠ .provedUnconditional := by
  decide

end PTATG.DelayAndIntegrals
