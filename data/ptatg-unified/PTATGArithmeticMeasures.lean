import Mathlib

/-!
# PTATGArithmeticMeasures — Locally Finite Causal Möbius & Eta Measures
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves unconditionally over Mathlib's `ArithmeticFunction.moebius`:
1. `altSign_mul_moebius_eq`: `(a * μ)(n) = δ_{n,1} - 2 δ_{n,2}` for ALL `n : ℕ`.
2. `eta_measure_conv_eq`: `((a * μ)(n) : ℝ) / n = δ_{n,1} - δ_{n,2}` for ALL `n : ℕ`,
   expressing the causal measure convolution `𝔞 * 𝔪 = δ_0 - δ_{ln 2}`.
3. `causal_dirichlet_action_exact`: for ANY causal `w : ℝ → ℝ` (`w s = 0` for `s < 0`)
   and ALL `t : ℝ`, applying the finite causal sum of `𝔞` to `g(t) = (𝔪 * w)(t)` yields
   exactly `w(t) - w(t - ln 2)`.
-/

open scoped BigOperators ArithmeticFunction

namespace PTATG.ArithmeticMeasures

/-- Alternating parity weight `a(n) = (-1)^{n-1}` for `n ≥ 1`, `0` for `n = 0`. -/
def altSign (n : ℕ) : ℤ :=
  if n = 0 then 0 else if Even n then -1 else 1

/-- Exact decomposition `a(n) = 1 - 2 * 1_{2 | n}` for all `n ≥ 1`. -/
theorem altSign_eq_one_sub_two_even {n : ℕ} (hn : n ≠ 0) :
    altSign n = 1 - (if 2 ∣ n then 2 else 0) := by
  unfold altSign
  simp only [hn, ↓reduceIte]
  by_cases h : Even n
  · have hd : 2 ∣ n := even_iff_two_dvd.mp h
    simp [h, hd]
  · have hd : ¬(2 ∣ n) := fun h2 => h (even_iff_two_dvd.mpr h2)
    simp [h, hd]

/-- Unconditional Dirichlet convolution over Mathlib `ArithmeticFunction.moebius`:
    `∑_{d | n} a(d) μ(n/d) = δ_{n,1} - 2 δ_{n,2}` for ALL `n : ℕ`. -/
theorem altSign_mul_moebius_eq (n : ℕ) :
    ∑ d ∈ n.divisors, altSign d * (ArithmeticFunction.moebius (n / d) : ℤ) =
      (if n = 1 then 1 else 0) - (if n = 2 then 2 else 0) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hsplit : ∀ d ∈ n.divisors,
      altSign d * (ArithmeticFunction.moebius (n / d) : ℤ) =
        (ArithmeticFunction.moebius (n / d) : ℤ) -
        (if 2 ∣ d then 2 * (ArithmeticFunction.moebius (n / d) : ℤ) else 0) := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
    rw [altSign_eq_one_sub_two_even hd0]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hsum1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) =
      if n = 1 then 1 else 0 := by
    have hbij : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) =
        ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ) :=
      Nat.sum_div_divisors n (fun k => (ArithmeticFunction.moebius k : ℤ))
    rw [hbij]
    have hzeta := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    have h1 := congrArg id hzeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    exact h1
  have hsum2 : ∑ d ∈ n.divisors,
      (if 2 ∣ d then 2 * (ArithmeticFunction.moebius (n / d) : ℤ) else 0) =
      if n = 2 then 2 else 0 := by
    by_cases h2n : 2 ∣ n
    · rcases h2n with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := by intro h; subst h; exact hn rfl
      rw [← Finset.sum_filter]
      have hbij : ∑ d ∈ (2 * m).divisors.filter (fun d => 2 ∣ d),
            2 * (ArithmeticFunction.moebius (2 * m / d) : ℤ) =
          ∑ k ∈ m.divisors, 2 * (ArithmeticFunction.moebius (m / k) : ℤ) := by
        refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          rcases hd.2 with ⟨k, rfl⟩
          refine ⟨?_, hm0⟩
          have hdvd : k ∣ m := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd.1.1
          simpa using hdvd
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          omega
        · intro k hk
          refine ⟨2 * k, ?_, by omega⟩
          simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
          exact ⟨⟨Nat.mul_dvd_mul_left 2 hk.1, by omega⟩, ⟨k, rfl⟩⟩
        · intro d hd
          simp only [Finset.mem_filter] at hd
          rcases hd.2 with ⟨k, rfl⟩
          congr 2
          rw [Nat.mul_div_cancel_left k (by omega : 0 < 2),
              Nat.mul_div_mul_left m k (by omega : 0 < 2)]
      rw [hbij, ← Finset.mul_sum]
      have hzeta : ∑ k ∈ m.divisors, (ArithmeticFunction.moebius (m / k) : ℤ) =
          if m = 1 then 1 else 0 := by
        have h := Nat.sum_div_divisors m (fun k => (ArithmeticFunction.moebius k : ℤ))
        rw [h]
        have hz := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
        exact hz
      rw [hzeta]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hne2 : 2 * m ≠ 2 := by omega
        simp [hm1, hne2]
    · have hne2 : n ≠ 2 := by intro h; subst h; exact h2n (dvd_refl 2)
      have hzero : ∀ d ∈ n.divisors,
          (if 2 ∣ d then 2 * (ArithmeticFunction.moebius (n / d) : ℤ) else 0) = 0 := by
        intro d hd
        have hdvd : ¬(2 ∣ d) := fun h2d => h2n (dvd_trans h2d (Nat.dvd_of_mem_divisors hd))
        simp [hdvd]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp [hne2]
  rw [hsum1, hsum2]

/-- Divided form of `𝔞 * 𝔪 = δ_0 - δ_{ln 2}` over `ℝ`:
    `∑_{d | n} (a(d) μ(n/d) : ℝ) / n = δ_{n,1} - δ_{n,2}` for ALL `n : ℕ`. -/
theorem eta_measure_conv_eq (n : ℕ) :
    (∑ d ∈ n.divisors, (altSign d : ℝ) * ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)) / (n : ℝ) =
      (if n = 1 then (1 : ℝ) else 0) - (if n = 2 then (1 : ℝ) else 0) := by
  have hint : (∑ d ∈ n.divisors, (altSign d : ℝ) * ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)) =
      ((∑ d ∈ n.divisors, altSign d * (ArithmeticFunction.moebius (n / d) : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hint, altSign_mul_moebius_eq n]
  by_cases h1 : n = 1
  · subst h1; norm_num
  · by_cases h2 : n = 2
    · subst h2; norm_num
    · simp [h1, h2]

/-- Finite causal discrete measure convolution `(𝔪 * w)(t)`. -/
noncomputable def gMeasure (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.exp t)),
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * w (t - Real.log (n : ℝ))

/-- Causal vanishing of `gMeasure w t` for all `t < 0`. -/
theorem gMeasure_zero_of_neg (w : ℝ → ℝ) {t : ℝ} (ht : t < 0) : gMeasure w t = 0 := by
  unfold gMeasure
  have hexp : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
  have hf : Nat.floor (Real.exp t) = 0 := Nat.floor_eq_zero.mpr hexp
  simp [hf]

/-- Exact locally finite measure action `(𝔞 * (𝔪 * w))(t) = ((δ_0 - δ_{ln 2}) * w)(t)`
    for ALL causal `w : ℝ → ℝ` and ALL `t : ℝ`. -/
theorem causal_dirichlet_action_exact (w : ℝ → ℝ) (hw : ∀ s < 0, w s = 0) (t : ℝ) :
    ∑ d ∈ Finset.Icc 1 (Nat.floor (Real.exp t)),
      (altSign d : ℝ) / (d : ℝ) * gMeasure w (t - Real.log (d : ℝ)) =
    w t - w (t - Real.log 2) := by
  let N := Nat.floor (Real.exp t)
  by_cases ht : t < 0
  · have hN : N = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr ht)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hsum0 : ∑ d ∈ Finset.Icc 1 N, (altSign d : ℝ) / (d : ℝ) * gMeasure w (t - Real.log (d : ℝ)) = 0 := by
      simp [hN]
    rw [hsum0, hw t ht, hw (t - Real.log 2) (by linarith), sub_self]
  push Not at ht
  -- Reindex sum over {(d, k) : d * k ≤ N} by n = d * k
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      (altSign d : ℝ) / (d : ℝ) * gMeasure w (t - Real.log (d : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N,
        if d * k ≤ N then
          ((altSign d : ℝ) * ((ArithmeticFunction.moebius k : ℤ) : ℝ)) / ((d * k : ℕ) : ℝ) *
            w (t - Real.log ((d * k : ℕ) : ℝ))
        else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    unfold gMeasure
    rw [Finset.mul_sum]
    have hfl_eq : Nat.floor (Real.exp (t - Real.log (d : ℝ))) = N / d := by
      have hexp_sub : Real.exp (t - Real.log (d : ℝ)) = Real.exp t / (d : ℝ) := by
        rw [Real.exp_sub, Real.exp_log hd_pos]
      rw [hexp_sub]
      apply Nat.floor_eq_iff (div_nonneg (le_of_lt (Real.exp_pos t)) (le_of_lt hd_pos)) |>.mpr
      constructor
      · have h1 : (N / d) * d ≤ N := Nat.div_mul_le_self N d
        have h2 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        have h3 : (N : ℝ) ≤ Real.exp t := Nat.floor_le (le_of_lt (Real.exp_pos t))
        exact (le_div_iff₀ hd_pos).mpr (h2.trans h3)
      · have h1 : N < (N / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := N) (by omega : 0 < d)
          linarith
        have h2 : Real.exp t < ((N + 1 : ℕ) : ℝ) := by
          simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.exp t)
        have h3 : ((N + 1 : ℕ) : ℝ) ≤ (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h1
        exact (div_lt_iff₀ hd_pos).mpr (h2.trans_le (by push_cast at h3 ⊢; linarith))
    have hsub : Finset.Icc 1 (N / d) = (Finset.Icc 1 N).filter (fun k => d * k ≤ N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨hk1, hkN⟩
        have hdk : d * k ≤ N := by
          have := Nat.mul_le_mul_left d hkN
          exact this.trans (by rw [mul_comm]; exact Nat.div_mul_le_self N d)
        exact ⟨⟨hk1, le_trans (Nat.le_mul_of_pos_left k (by omega : 0 < d)) hdk⟩, hdk⟩
      · rintro ⟨⟨hk1, _⟩, hdk⟩
        exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hdk)⟩
    rw [hfl_eq, hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_cases hdk : d * k ≤ N
    · simp only [hdk, ↓reduceIte]
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [show ((d * k : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) by push_cast; rfl,
          Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hk_pos)]
      ring_nf
    · simp [hdk]
  rw [Finset.sum_congr rfl hterm]
  -- Group by product n = d * k in Finset.Icc 1 N
  have hgroup : ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      (if d * k ≤ N then
        ((altSign d : ℝ) * ((ArithmeticFunction.moebius k : ℤ) : ℝ)) / ((d * k : ℕ) : ℝ) *
          w (t - Real.log ((d * k : ℕ) : ℝ))
      else 0) =
    ∑ n ∈ Finset.Icc 1 N,
      ((∑ d ∈ n.divisors, (altSign d : ℝ) * ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)) / (n : ℝ)) *
        w (t - Real.log (n : ℝ)) := by
    rw [← Finset.sum_product']
    have hfilt : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
        (if p.1 * p.2 ≤ N then
          ((altSign p.1 : ℝ) * ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ)) / ((p.1 * p.2 : ℕ) : ℝ) *
            w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ))
        else 0) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        ((altSign p.1 : ℝ) * ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ)) / ((p.1 * p.2 : ℕ) : ℝ) *
          w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N))
      (t := Finset.Icc 1 N)
      (g := fun p : ℕ × ℕ => p.1 * p.2)
      (f := fun p : ℕ × ℕ =>
        ((altSign p.1 : ℝ) * ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ)) / ((p.1 * p.2 : ℕ) : ℝ) *
          w (t - Real.log ((p.1 * p.2 : ℕ) : ℝ)))
      (by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos (by omega) (by omega), hp.2⟩)
    rw [← hfiber]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1 * p₁.2 = n := hp₁.2
      have h2 : p₂.1 * p₂.2 = n := hp₂.2
      have hp1_pos : 0 < p₁.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁.1.1).1).1
      have h2eq : p₁.2 = p₂.2 := by
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₂.1) (h1.trans h2.symm)
      exact Prod.ext heq h2eq
    · intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      refine ⟨(d, n / d), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      refine ⟨⟨⟨⟨hd_pos, le_trans (Nat.le_of_dvd (by omega) hdvd) hnN⟩,
        ⟨hq_pos, le_trans (Nat.div_le_self n d) hnN⟩⟩, by omega⟩, hmul⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hmul : p.1 * p.2 = n := hp.2
      have hp1_pos : 0 < p.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_product.mp hp.1.1).1).1
      have hq : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hp1_pos]
      rw [hmul, hq]
  rw [hgroup]
  have hconv : ∀ n ∈ Finset.Icc 1 N,
      ((∑ d ∈ n.divisors, (altSign d : ℝ) * ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ)) / (n : ℝ)) *
        w (t - Real.log (n : ℝ)) =
      (if n = 1 then w t else 0) - (if n = 2 then w (t - Real.log 2) else 0) := by
    intro n _
    rw [eta_measure_conv_eq n]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = 2
      · subst h2; simp
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hconv, Finset.sum_sub_distrib]
  have hN1 : 1 ∈ Finset.Icc 1 N := by
    refine Finset.mem_Icc.mpr ⟨le_refl 1, ?_⟩
    exact Nat.le_floor (by simpa using Real.one_le_exp ht)
  have hs1 : ∑ n ∈ Finset.Icc 1 N, (if n = 1 then w t else 0) = w t := by
    simp [Finset.sum_ite_eq', hN1]
  have hs2 : ∑ n ∈ Finset.Icc 1 N, (if n = 2 then w (t - Real.log 2) else 0) = w (t - Real.log 2) := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 2 (fun _ => w (t - Real.log 2))]
    split_ifs with hN2
    · rfl
    · have hlt2 : Real.exp t < 2 := by
        by_contra hge
        push Not at hge
        exact hN2 (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hge⟩)
      have ht_lt : t < Real.log 2 := by
        rw [← Real.log_exp t]; exact Real.log_lt_log (Real.exp_pos t) hlt2
      exact (hw (t - Real.log 2) (by linarith)).symm
  rw [hs1, hs2]

end PTATG.ArithmeticMeasures
