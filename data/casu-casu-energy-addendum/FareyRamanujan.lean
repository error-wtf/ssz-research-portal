import Mathlib

/-!
# FareyRamanujan — Shell Farey Discrepancy, Ramanujan Sums & Unconditional High-Frequency Tail
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Formalizes the Farey/Ramanujan arithmetic bridge from PR #2 (`research/casu-casu-energy-addendum-20261229`):
- `ramanujanSum q r` & `ramanujanSum_eq_sum_divisors`:
  `∑_{1 ≤ a ≤ q, gcd(a,q)=1} exp(2πi a r / q) = ∑_{d ∣ gcd(q, r)} d * μ(q / d)`.
- `reducedRootSum_eq_moebius`: specialization `r = 1` gives `∑_{gcd(a,q)=1} exp(2πi a / q) = μ(q)`.
- `shellFareyDiscrepancy h b u`:
  `D_b(u) = ∑_{h < q ≤ b} (∑_{1 ≤ a ≤ q, gcd(a,q)=1} 1_{a/q ≤ u} - φ(q) * u)`.
- `shellFareyDiscrepancy_endpoints`: `D_b(0) = 0 ∧ D_b(1) = 0` for `1 ≤ h ≤ b`.
- `ramanujanCoeff h b r = ∑_{d ∣ r, d ≤ b} d * (M(⌊b/d⌋) - M(⌊h/d⌋))`.
- `farey_fourier_eq_ramanujanCoeff`: exact interval integral for ALL `r ≥ 1`:
  `∫ u in 0..1, D_b(u) * exp(2πi r u) = -ramanujanCoeff h b r / (2πi r)`.
- `farey_first_fourier_norm_eq`: `‖∫ u in 0..1, D_b(u) * exp(2πi u)‖ = |M(b) - M(h)| / (2π)`.
- `mertens_diff_sq_le_farey_L2`: `(M(b) - M(h))² ≤ 4π² * ∫ u in 0..1, D_b(u)²`.
- `ramanujanCoeff_abs_le_three_h_tau`: for `1 ≤ h ≤ b ≤ 2h`, `|C_b(r)| ≤ 3 * h * τ(r)`.
- `divisor_count_le_rpow`: elementary pure-Mathlib bound `∀ δ > 0, ∃ K ≥ 1, ∀ r ≥ 1, τ(r) ≤ K * r^δ`.
- `farey_high_freq_tail_bound`: unconditional high-frequency tail:
  `∀ ε > 0, ∃ C ≥ 0, ∀ h ≥ 1, ∀ b ∈ [h, 2h], ∀ N, ∑_{h < r ≤ N} |C_b(r)|² / r² ≤ C * h^(1 + ε)`.

**Honesty note:** This establishes a concrete arithmetic test and unconditional high-frequency bound;
it does NOT control the low-frequency `r = 1` mode, does NOT equate the Fourier tail to the Gram tail,
and does NOT assert or prove RH.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral
set_option autoImplicit false

namespace CasuCasu.FareyRamanujan

/-- Mertens sum `M(n) = ∑_{1 ≤ k ≤ n} μ(k)`. -/
def mertens (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)

/-- Ramanujan sum `c_q(r) = ∑_{1 ≤ a ≤ q, gcd(a,q)=1} exp(2πi a r / q)`. -/
noncomputable def ramanujanSum (q r : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * ↑π * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ))

/-- Full roots-of-unity sum `∑_{1 ≤ k ≤ q} exp(2πi k r / q) = q` if `q ∣ r`, else `0`. -/
theorem sum_roots_of_unity {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    (∑ k ∈ Finset.Icc 1 q, Complex.exp (2 * ↑π * Complex.I * (k : ℂ) * (r : ℂ) / (q : ℂ))) =
    if q ∣ r then (q : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * ↑π * Complex.I * (r : ℂ) / (q : ℂ))
  have hterm : ∀ k ∈ Finset.Icc 1 q,
      Complex.exp (2 * ↑π * Complex.I * (k : ℂ) * (r : ℂ) / (q : ℂ)) = ω ^ k := by
    intro k _; dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hshift : ∑ k ∈ Finset.Icc 1 q, ω ^ k = ∑ j ∈ range q, ω ^ (j + 1) := by
    refine Finset.sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; exact mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro j _; omega
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; rw [show k - 1 + 1 = k by omega]
  rw [hshift]
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  by_cases hd : q ∣ r
  · rw [ite_eq_left hd]
    rcases hd with ⟨m, rfl⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [show 2 * ↑π * Complex.I * ((q * m : ℕ) : ℂ) / (q : ℂ) = (m : ℂ) * (2 * ↑π * Complex.I) by
        push_cast; field_simp [hq_ne]]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    simp [hω1]
  · rw [ite_eq_right hd]
    have hω_ne1 : ω ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨m, hm⟩
      have h2piI_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (r : ℂ) = (m : ℂ) * (q : ℂ) := by
        have h1 : (r : ℂ) / (q : ℂ) * (2 * ↑π * Complex.I) = (m : ℂ) * (2 * ↑π * Complex.I) := by
          linear_combination hm
        have h2 := mul_right_cancel₀ h2piI_ne h1
        exact (div_eq_iff hq_ne).mp h2
      have hreal : (r : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hrat
      have hm_nn : (0 : ℤ) ≤ m := by
        have : (0 : ℝ) ≤ (m : ℝ) := by
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        exact_mod_cast this
      exact hd ⟨m.toNat, by
        have : (r : ℤ) = (q : ℤ) * m := by exact_mod_cast (by linarith : (r : ℝ) = (q : ℝ) * (m : ℝ))
        have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
        rw [← hm_eq] at this; exact_mod_cast this⟩
    have hωq : ω ^ q = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      rw [show (q : ℂ) * (2 * ↑π * Complex.I * (r : ℂ) / (q : ℂ)) = (r : ℂ) * (2 * ↑π * Complex.I) by
        field_simp [hq_ne]]
      exact Complex.exp_nat_mul_two_pi_mul_I r
    have hsum : ∑ j ∈ range q, ω ^ (j + 1) = ω * ∑ j ∈ range q, ω ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum, geom_sum_eq hω_ne1, hωq]; simp

/-- Divisor partition of the full roots-of-unity sum:
`∑_{d ∣ q} ramanujanSum d r = if q ∣ r then q else 0`. -/
theorem sum_divisors_ramanujanSum {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    (∑ d ∈ q.divisors, ramanujanSum d r) = if q ∣ r then (q : ℂ) else 0 := by
  rw [← sum_roots_of_unity hq r]
  unfold ramanujanSum
  let S := q.divisors.sigma fun d => (Finset.Icc 1 d).filter fun a => Nat.Coprime a d
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => p.2 * (q / p.1))
    (fun k => ⟨q / Nat.gcd k q, k / Nat.gcd k q⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hd_dvd : p.1 ∣ q := Nat.dvd_of_mem_divisors hp.1
    have hd_pos : 1 ≤ p.1 := Nat.pos_of_mem_divisors hp.1
    have ha := Finset.mem_Icc.mp (mem_filter.mp hp.2).1
    have hmul : p.1 * (q / p.1) = q := Nat.mul_div_cancel' hd_dvd
    have hqp : 1 ≤ q / p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha.1 hqp, (Nat.mul_le_mul_right _ ha.2).trans hmul.le⟩
  · intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkq := (Finset.mem_Icc.mp hk).2
    set g := Nat.gcd k q
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right k hq
    have hg_q : g ∣ q := Nat.gcd_dvd_right k q
    have hg_k : g ∣ k := Nat.gcd_dvd_left k q
    have hmul_q : g * (q / g) = q := Nat.mul_div_cancel' hg_q
    have hmul_k : g * (k / g) = k := Nat.mul_div_cancel' hg_k
    have hd_dvd : q / g ∣ q := ⟨g, by rw [mul_comm, hmul_q]⟩
    have ha_pos : 1 ≤ k / g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_k; omega
    have ha_le : k / g ≤ q / g := Nat.div_le_div_right hkq
    have hcop : Nat.Coprime (k / g) (q / g) := by
      unfold Nat.Coprime
      have := Nat.gcd_mul_left g (k / g) (q / g)
      rw [hmul_k, hmul_q] at this
      have h1 : g * Nat.gcd (k / g) (q / g) = g * 1 := by rw [← this, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩,
      mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, hcop⟩⟩
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hd_dvd : p.1 ∣ q := Nat.dvd_of_mem_divisors hp.1
    have hd_pos : 1 ≤ p.1 := Nat.pos_of_mem_divisors hp.1
    have hcop : Nat.Coprime p.2 p.1 := (mem_filter.mp hp.2).2
    have hmul : p.1 * (q / p.1) = q := Nat.mul_div_cancel' hd_dvd
    have hqp_pos : 1 ≤ q / p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hgcd : Nat.gcd (p.2 * (q / p.1)) q = q / p.1 := by
      have h1 : Nat.gcd (p.2 * (q / p.1)) (p.1 * (q / p.1)) = q / p.1 := by
        rw [mul_comm p.2, mul_comm p.1, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      simpa [hmul] using h1
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only; rw [hgcd]; exact Nat.div_eq_of_eq_mul_left hqp_pos hmul.symm
    · dsimp only; rw [hgcd]; exact Nat.mul_div_cancel p.2 hqp_pos
  · intro k _
    dsimp only
    have hmul_q : Nat.gcd k q * (q / Nat.gcd k q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right k q)
    have hg_pos : 1 ≤ Nat.gcd k q := Nat.gcd_pos_of_pos_right k hq
    have hqp : 1 ≤ q / Nat.gcd k q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul_q; omega
    have h1 : q / (q / Nat.gcd k q) = Nat.gcd k q := Nat.div_eq_of_eq_mul_left hqp hmul_q.symm
    rw [h1, Nat.div_mul_cancel (Nat.gcd_dvd_left k q)]
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hd_dvd : p.1 ∣ q := Nat.dvd_of_mem_divisors hp.1
    have hd_pos : 1 ≤ p.1 := Nat.pos_of_mem_divisors hp.1
    have hmul : p.1 * (q / p.1) = q := Nat.mul_div_cancel' hd_dvd
    have hqp_pos : 1 ≤ q / p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hqp_ne : ((q / p.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q / p.1 ≠ 0)
    have hd_ne : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
    have hq_eq : (q : ℂ) = (p.1 : ℂ) * ((q / p.1 : ℕ) : ℂ) := by exact_mod_cast hmul.symm
    congr 1; rw [hq_eq]; push_cast; field_simp [hqp_ne, hd_ne]

/-- Exact Ramanujan sum identity via Möbius inversion:
`ramanujanSum q r = ∑_{d ∣ q, d ∣ r} d * μ(q / d)` for all `q ≥ 1`. -/
theorem ramanujanSum_eq_sum_divisors {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ramanujanSum q r = ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℂ) * (μ (q / d) : ℂ) := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else ramanujanSum n r, by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n => if n ∣ r then (n : ℂ) else 0, by simp⟩
  let ζC : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let μC : ArithmeticFunction ℂ := ⟨fun n => (μ n : ℂ), by simp⟩
  have hconv : f * ζC = g := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [f, g]
    · rw [ArithmeticFunction.mul_apply]
      have h1 : ∑ p ∈ n.divisorsAntidiagonal, f p.1 * ζC p.2 = ∑ d ∈ n.divisors, ramanujanSum d r := by
        refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
        · intro p hp; have h := Nat.mem_divisorsAntidiagonal.mp hp
          exact Nat.mem_divisors.mpr ⟨⟨p.2, h.1.symm⟩, hn⟩
        · intro a ha b hb heq
          have ha' := Nat.mem_divisorsAntidiagonal.mp ha
          have hb' := Nat.mem_divisorsAntidiagonal.mp hb
          have hpos : 0 < a.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at ha'; exact hn ha'.1.symm
          dsimp only at heq
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (ha'.1.trans (hb'.1.symm.trans (by rw [heq]))))
        · intro d hd; obtain ⟨⟨m, hm⟩, _⟩ := Nat.mem_divisors.mp hd
          exact ⟨(d, m), Nat.mem_divisorsAntidiagonal.mpr ⟨hm.symm, hn⟩, rfl⟩
        · intro p hp; have h := Nat.mem_divisorsAntidiagonal.mp hp
          have h1ne : p.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact hn h.1.symm
          have h2ne : p.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact hn h.1.symm
          simp [f, ζC, ArithmeticFunction.zeta_apply, h1ne, h2ne]
      rw [h1, sum_divisors_ramanujanSum (Nat.pos_of_ne_zero hn) r]; simp [g]
  have hζμ : ζC * μC = (1 : ArithmeticFunction ℂ) := by
    have hZ : (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * μ = 1 :=
      ArithmeticFunction.coe_zeta_mul_moebius
    ext n
    have hZn := congrArg (fun fn : ArithmeticFunction ℤ => (fn n : ℂ)) hZ
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hZn ⊢
    push_cast at hZn
    have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal, ζC x.1 * μC x.2 =
        ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.1 : ℂ) * (μ x.2 : ℂ) := by
      apply Finset.sum_congr rfl; intro x _; simp [ζC, μC, ArithmeticFunction.zeta_apply]
    rw [hsum_eq, hZn]
  have hinv : f = g * μC := by
    calc f = f * 1 := (mul_one f).symm
      _ = f * (ζC * μC) := by rw [hζμ]
      _ = (f * ζC) * μC := (mul_assoc _ _ _).symm
      _ = g * μC := by rw [hconv]
  have hq_eq := congrArg (fun fn : ArithmeticFunction ℂ => fn q) hinv
  have hq_ne : q ≠ 0 := by omega
  have hlhs : f q = ramanujanSum q r := by simp [f, hq_ne]
  rw [hlhs, ArithmeticFunction.mul_apply] at hq_eq
  rw [hq_eq, Finset.sum_filter]
  refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
  · intro p hp; have h := Nat.mem_divisorsAntidiagonal.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, h.1.symm⟩, hq_ne⟩
  · intro a ha b hb heq
    have ha' := Nat.mem_divisorsAntidiagonal.mp ha
    have hb' := Nat.mem_divisorsAntidiagonal.mp hb
    have hpos : 0 < a.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at ha'; exact hq_ne ha'.1.symm
    dsimp only at heq
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (ha'.1.trans (hb'.1.symm.trans (by rw [heq]))))
  · intro d hd; obtain ⟨⟨m, hm⟩, _⟩ := Nat.mem_divisors.mp hd
    exact ⟨(d, m), Nat.mem_divisorsAntidiagonal.mpr ⟨hm.symm, hq_ne⟩, rfl⟩
  · intro p hp; have h := Nat.mem_divisorsAntidiagonal.mp hp
    have hd_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; exact hq_ne h.1.symm
    have hp2 : p.2 = q / p.1 := (Nat.div_eq_of_eq_mul_right hd_pos h.1.symm).symm
    rw [hp2]; dsimp only [g, μC]
    split_ifs <;> simp

/-- Specialization at `r = 1`: `∑_{1 ≤ a ≤ q, gcd(a,q)=1} exp(2πi a / q) = μ(q)`. -/
theorem reducedRootSum_eq_moebius {q : ℕ} (hq : 1 ≤ q) :
    ramanujanSum q 1 = (μ q : ℂ) := by
  rw [ramanujanSum_eq_sum_divisors hq 1]
  have hfilt : q.divisors.filter (fun d => d ∣ 1) = {1} := by
    ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton, Nat.dvd_one]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨one_dvd q, by omega⟩, rfl⟩
  rw [hfilt]; simp

/-! ## 2. Shell Farey discrepancy & exact Fourier / Ramanujan coefficients -/

/-- Shell Farey discrepancy on `[0, 1]`:
`D_b(u) = ∑_{h < q ≤ b} (∑_{1 ≤ a ≤ q, gcd(a,q)=1} 1_{a/q ≤ u} - φ(q) * u)`. -/
noncomputable def shellFareyDiscrepancy (h b : ℕ) (u : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ioc h b,
    ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℝ) else 0) - (Nat.totient q : ℝ) * u)

theorem card_coprime_Icc_eq_totient {q : ℕ} (hq : 2 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => a) ?_ ?_ ?_
  · intro a ha; rcases mem_filter.mp ha with ⟨hI, hc⟩
    have ha1 := (Finset.mem_Icc.mp hI).1; have haq := (Finset.mem_Icc.mp hI).2
    have hlt : a < q := by
      by_contra hge; have heq : a = q := by omega
      subst heq; have := hc.gcd_eq_one; rw [Nat.gcd_self] at this; omega
    exact mem_filter.mpr ⟨mem_range.mpr hlt, hc.symm⟩
  · intro _ _ _ _ h; exact h
  · intro a ha; rcases mem_filter.mp ha with ⟨hr, hc⟩
    have hpos : 1 ≤ a := by
      by_contra h0; have : a = 0 := by omega
      subst this; have := (Nat.coprime_zero_right q).mp hc; omega
    exact ⟨a, mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (mem_range.mp hr).le⟩, hc.symm⟩, rfl⟩

/-- Boundary vanishing: for `1 ≤ h ≤ b`, `D_b(0) = 0 ∧ D_b(1) = 0`. -/
theorem shellFareyDiscrepancy_endpoints {h b : ℕ} (hh : 1 ≤ h) :
    shellFareyDiscrepancy h b 0 = 0 ∧ shellFareyDiscrepancy h b 1 = 0 := by
  unfold shellFareyDiscrepancy
  constructor
  · apply Finset.sum_eq_zero; intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    simp only [mul_zero, sub_zero]
    apply Finset.sum_eq_zero; intro a ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (mem_filter.mp ha).1).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact ite_eq_right (not_le.mpr (div_pos (by linarith) hq_pos))
  · apply Finset.sum_eq_zero; intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsum : (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        if (a : ℝ) / (q : ℝ) ≤ 1 then (1 : ℝ) else 0) =
        (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by
      have : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          (if (a : ℝ) / (q : ℝ) ≤ 1 then (1 : ℝ) else 0) = 1 := by
        intro a ha
        have haq : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (mem_filter.mp ha).1).2
        exact ite_eq_left ((div_le_one hq_pos).mpr haq)
      rw [Finset.sum_congr rfl this]; simp
    rw [hsum, card_coprime_Icc_eq_totient hq2]; ring

/-- Ramanujan Fourier coefficient:
`C_b(r) = ∑_{d ∣ r, d ≤ b} d * (M(b / d) - M(h / d))`. -/
def ramanujanCoeff (h b r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => d ≤ b), (d : ℝ) * (mertens (b / d) - mertens (h / d))

theorem sum_ramanujanSum_eq_ramanujanCoeff {h b r : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) (hr : 1 ≤ r) :
    (∑ q ∈ Finset.Ioc h b, ramanujanSum q r) = (ramanujanCoeff h b r : ℂ) := by
  have h1 : ∀ q ∈ Finset.Ioc h b,
      ramanujanSum q r = ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℂ) * (μ (q / d) : ℂ) :=
    fun q hq => ramanujanSum_eq_sum_divisors (by have := (Finset.mem_Ioc.mp hq).1; omega) r
  rw [Finset.sum_congr rfl h1]
  -- Swap sums over q ∈ (h, b] and d ∈ r.divisors with d ≤ b
  have hswap : (∑ q ∈ Finset.Ioc h b, ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℂ) * (μ (q / d) : ℂ)) =
      ∑ d ∈ r.divisors.filter (fun d => d ≤ b),
        (d : ℂ) * ∑ m ∈ Finset.Ioc (h / d) (b / d), (μ m : ℂ) := by
    have hL : (∑ q ∈ Finset.Ioc h b, ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℂ) * (μ (q / d) : ℂ)) =
        ∑ q ∈ Finset.Ioc h b, ∑ d ∈ r.divisors.filter (fun d => d ≤ b),
          if d ∣ q then (d : ℂ) * (μ (q / d) : ℂ) else 0 := by
      apply Finset.sum_congr rfl; intro q hq
      have hq_pos : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hqb : q ≤ b := (Finset.mem_Ioc.mp hq).2
      rw [← Finset.sum_filter]; congr 1; ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdq, _⟩, hdr⟩
        exact ⟨⟨⟨hdr, by omega⟩, (Nat.le_of_dvd hq_pos hdq).trans hqb⟩, hdq⟩
      · rintro ⟨⟨⟨hdr, _⟩, _⟩, hdq⟩; exact ⟨⟨hdq, hq_pos.ne'⟩, hdr⟩
    rw [hL, Finset.sum_comm]; apply Finset.sum_congr rfl; intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun q => q / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
    · intro q hq; rcases mem_filter.mp hq with ⟨hI, hdq⟩
      have hlo := (Finset.mem_Ioc.mp hI).1; have hhi := (Finset.mem_Ioc.mp hI).2
      have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩
      by_contra hle; push Not at hle
      have : d * (q / d) ≤ d * (h / d) := Nat.mul_le_mul_left d hle
      have := Nat.mul_div_le h d; omega
    · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨hlo, hhi⟩
      refine mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
      · have hdiv := Nat.div_add_mod h d; have hmod := Nat.mod_lt h hd_pos
        have : d * (h / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
        rw [mul_add, mul_one] at this; omega
      · exact (Nat.mul_le_mul_left d hhi).trans (Nat.mul_div_le b d)
    · intro q hq; exact Nat.mul_div_cancel' (mem_filter.mp hq).2
    · intro m _; exact Nat.mul_div_cancel_left m hd_pos
    · intro _ _; rfl
  rw [hswap]; unfold ramanujanCoeff; push_cast
  apply Finset.sum_congr rfl; intro d _
  congr 1
  have hle : h / d ≤ b / d := Nat.div_le_div_right hbh
  have hsub : mertens (b / d) - mertens (h / d) = ∑ m ∈ Finset.Ioc (h / d) (b / d), (μ m : ℝ) := by
    unfold mertens
    have hdiv_le : h / d ≤ b / d := Nat.div_le_div_right hbh
    have hu : Finset.Icc 1 (h / d) ∪ Finset.Ioc (h / d) (b / d) = Finset.Icc 1 (b / d) := by
      have h0 : 0 ≤ h / d := Nat.zero_le _
      ext m; simp only [mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 (h / d)) (Finset.Ioc (h / d) (b / d)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have := Finset.sum_union hd (f := fun m => (μ m : ℝ)); rw [hu] at this; linarith
  exact_mod_cast hsub.symm

/-! ## 3. Exact Fourier integrals on `[0, 1]` via elementary FTC -/

private theorem integral_indicator_exp_two_pi {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    (∫ u in (0 : ℝ)..1, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (2 * ↑π * Complex.I * (r : ℂ) * (u : ℂ))) =
    (1 - Complex.exp (2 * ↑π * Complex.I * (r : ℂ) * (c : ℂ))) / (2 * ↑π * Complex.I * (r : ℂ)) := by
  set α : ℂ := 2 * ↑π * Complex.I * (r : ℂ)
  have hα_ne : α ≠ 0 := by
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hr_ne
  have hsplit : (∫ u in (0 : ℝ)..1, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) =
      (∫ u in (0 : ℝ)..c, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) +
      (∫ u in c..1, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) := by
    symm; apply intervalIntegral.integral_add_adjacent_intervals
    · refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hc0).mpr ?_
      have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioo 0 c) volume := integrableOn_zero
      exact h0.congr_fun (fun u hu => by rw [ite_eq_right (not_le.mpr hu.2), zero_mul]) measurableSet_Ioo
    · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hc1).mpr ?_
      exact (Continuous.continuousOn (f := fun u : ℝ => Complex.exp (α * (u : ℂ))) (by fun_prop)
        |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun u hu => by simp [hu.1.le]) measurableSet_Ioc
  have hleft : (∫ u in (0 : ℝ)..c, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) = 0 := by
    rw [intervalIntegral.integral_of_le hc0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero; intro u hu
    rw [ite_eq_right (not_le.mpr hu.2), zero_mul]
  have hright : (∫ u in c..1, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) =
      (1 - Complex.exp (α * (c : ℂ))) / α := by
    have hcongr : (∫ u in c..1, (if c ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) =
        ∫ u in c..1, Complex.exp (α * (u : ℂ)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with u hu
      have hcu : c ≤ u := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le hc1] at hu)).1.le
      rw [ite_eq_left hcu, one_mul]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc c 1, HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α)
        (Complex.exp (α * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul α
      have h2 := h1.cexp.div_const α
      simpa [mul_div_cancel_right₀ _ hα_ne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) c 1)]
    have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
      dsimp only [α]
      rw [mul_one, show 2 * ↑π * Complex.I * (r : ℂ) = (r : ℂ) * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I r
    rw [Complex.ofReal_one, hexp1, sub_div]
  rw [hsplit, hleft, zero_add, hright]

private theorem integral_id_exp_two_pi {r : ℕ} (hr : 1 ≤ r) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) * Complex.exp (2 * ↑π * Complex.I * (r : ℂ) * (u : ℂ))) =
    1 / (2 * ↑π * Complex.I * (r : ℂ)) := by
  set α : ℂ := 2 * ↑π * Complex.I * (r : ℂ)
  have hα_ne : α ≠ 0 := by
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hr_ne
  let F : ℝ → ℂ := fun u => (u : ℂ) * Complex.exp (α * (u : ℂ)) / α - Complex.exp (α * (u : ℂ)) / α ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((u : ℂ) * Complex.exp (α * (u : ℂ))) u := by
    intro u _
    have hu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α u := by simpa using hu.const_mul α
    have he : HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Complex.exp (α * (u : ℂ)) * α) u := hmul.cexp
    have h1 := (hu.mul he).div_const α
    have h2 := he.div_const (α ^ 2)
    have hsub := h1.sub h2
    convert hsub using 1
    field_simp [hα_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
    dsimp only [α]
    rw [mul_one, show 2 * ↑π * Complex.I * (r : ℂ) = (r : ℂ) * (2 * ↑π * Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I r
  rw [Complex.ofReal_one, Complex.ofReal_zero, hexp1, mul_zero, Complex.exp_zero]
  field_simp [hα_ne]; ring

/-- Exact Fourier identity for ALL frequencies `r ≥ 1`:
`∫ u in 0..1, D_b(u) * exp(2πi r u) = -ramanujanCoeff h b r / (2πi r)`. -/
theorem farey_fourier_eq_ramanujanCoeff {h b r : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) (hr : 1 ≤ r) :
    (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u : ℂ) *
      Complex.exp (2 * ↑π * Complex.I * (r : ℂ) * (u : ℂ))) =
    -(ramanujanCoeff h b r : ℂ) / (2 * ↑π * Complex.I * (r : ℂ)) := by
  set α : ℂ := 2 * ↑π * Complex.I * (r : ℂ)
  have hterm_int : ∀ q ∈ Finset.Ioc h b,
      IntervalIntegrable (fun u : ℝ =>
        ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) - (Nat.totient q : ℂ) * (u : ℂ)) *
        Complex.exp (α * (u : ℂ))) volume 0 1 := by
    intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 : IntervalIntegrable (fun u : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) volume 0 1 := by
      refine (IntervalIntegrable.sum (f := fun a u => (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a ha => ?_))
        |>.congr (fun u _ => by simp [Finset.sum_apply])
      have ha_lo : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
      have ha_hi : (a : ℝ) / (q : ℝ) ≤ 1 :=
        (div_le_one hq_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp (mem_filter.mp ha).1).2)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
      have hmeas : Measurable (fun u : ℝ =>
          (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) :=
        (measurable_const.ite measurableSet_Ici measurable_const).mul (by fun_prop)
      refine Integrable.mono' (g := fun _ : ℝ => (1 : ℝ)) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp]
      have hre : (α * (u : ℂ)).re = 0 := by simp [α, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero, mul_one]; split_ifs <;> norm_num
    have h2 : IntervalIntegrable (fun u : ℝ => (Nat.totient q : ℂ) * ((u : ℂ) * Complex.exp (α * (u : ℂ))))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    refine (h1.sub h2).congr (fun u _ => ?_)
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
  have hexp_fn : ∀ u : ℝ, (shellFareyDiscrepancy h b u : ℂ) * Complex.exp (α * (u : ℂ)) =
      ∑ q ∈ Finset.Ioc h b,
        ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) - (Nat.totient q : ℂ) * (u : ℂ)) *
        Complex.exp (α * (u : ℂ)) := by
    intro u; unfold shellFareyDiscrepancy; push_cast
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _
    congr 1; congr 1; apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
  simp_rw [hexp_fn]
  rw [intervalIntegral.integral_finsetSum hterm_int]
  have hq_val : ∀ q ∈ Finset.Ioc h b,
      (∫ u in (0 : ℝ)..1,
        ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) - (Nat.totient q : ℂ) * (u : ℂ)) *
        Complex.exp (α * (u : ℂ))) = -ramanujanSum q r / α := by
    intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hind_int : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        IntervalIntegrable (fun u : ℝ =>
          (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) volume 0 1 := by
      intro a _
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
      have hmeas : Measurable (fun u : ℝ =>
          (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) :=
        (measurable_const.ite measurableSet_Ici measurable_const).mul (by fun_prop)
      refine Integrable.mono' (g := fun _ : ℝ => (1 : ℝ)) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable ?_
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp]
      have hre : (α * (u : ℂ)).re = 0 := by simp [α, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero, mul_one]; split_ifs <;> norm_num
    have heq_f : (fun u : ℝ =>
        ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) - (Nat.totient q : ℂ) * (u : ℂ)) *
        Complex.exp (α * (u : ℂ))) =
        fun u : ℝ =>
          (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) -
          (Nat.totient q : ℂ) * ((u : ℂ) * Complex.exp (α * (u : ℂ))) := by
      funext u; rw [sub_mul, Finset.sum_mul]; ring
    have hsum_int : IntervalIntegrable (fun u : ℝ => ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) volume 0 1 :=
      (IntervalIntegrable.sum _ hind_int).congr (fun u _ => by simp [Finset.sum_apply])
    rw [heq_f, intervalIntegral.integral_sub hsum_int
          (Continuous.intervalIntegrable (u := fun u : ℝ => (Nat.totient q : ℂ) * ((u : ℂ) * Complex.exp (α * (u : ℂ)))) (by fun_prop) 0 1),
        intervalIntegral.integral_finsetSum hind_int,
        intervalIntegral.integral_const_mul, integral_id_exp_two_pi hr]
    have hsum_val : (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ u in (0 : ℝ)..1, (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) =
        ((Nat.totient q : ℂ) - ramanujanSum q r) / α := by
      have ht : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          (∫ u in (0 : ℝ)..1, (if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℂ) else 0) * Complex.exp (α * (u : ℂ))) =
          (1 - Complex.exp (2 * ↑π * Complex.I * (a : ℂ) * (r : ℂ) / (q : ℂ))) / α := by
        intro a ha
        have ha_hi : (a : ℝ) / (q : ℝ) ≤ 1 :=
          (div_le_one hq_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp (mem_filter.mp ha).1).2)
        rw [integral_indicator_exp_two_pi (by positivity) ha_hi hr]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl ht, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, card_coprime_Icc_eq_totient hq2, nsmul_eq_mul, mul_one]
      rfl
    rw [hsum_val]; ring
  rw [Finset.sum_congr rfl hq_val, ← Finset.sum_div, Finset.sum_neg_distrib,
      sum_ramanujanSum_eq_ramanujanCoeff hh hbh hr]

/-- Exact norm of the first Fourier mode:
`‖∫ u in 0..1, D_b(u) * exp(2πi u)‖ = |M(b) - M(h)| / (2π)`. -/
theorem farey_first_fourier_norm_eq {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    ‖∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u : ℂ) *
      Complex.exp (2 * ↑π * Complex.I * (u : ℂ))‖ =
    |mertens b - mertens h| / (2 * π) := by
  have h1 := farey_fourier_eq_ramanujanCoeff hh hbh le_rfl
  simp only [Nat.cast_one, mul_one] at h1
  have hcoeff1 : ramanujanCoeff h b 1 = mertens b - mertens h := by
    unfold ramanujanCoeff
    have hfilt : (1 : ℕ).divisors.filter (fun d => d ≤ b) = {1} := by
      ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton, Nat.dvd_one]
      constructor
      · rintro ⟨⟨rfl, _⟩, _⟩; rfl
      · rintro rfl; exact ⟨⟨rfl, by norm_num⟩, by omega⟩
    rw [hfilt]; simp
  rw [h1, hcoeff1, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_den : ‖(2 * ↑π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hnorm_den]

/-- **Unconditional Farey–Mertens `L²` inequality:**
`(M(b) - M(h))² ≤ 4π² * ∫ u in 0..1, (D_b(u))²` for `1 ≤ h ≤ b`. -/
theorem mertens_diff_sq_le_farey_L2 {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (mertens b - mertens h) ^ 2 ≤ 4 * π ^ 2 * ∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2 := by
  set D : ℝ → ℝ := shellFareyDiscrepancy h b
  have hD_meas : Measurable D := by
    unfold D shellFareyDiscrepancy
    exact Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun a _ => measurable_const.ite measurableSet_Ici measurable_const).sub
        (measurable_const.mul measurable_id)
  have hD_bd : ∃ M : ℝ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, |D u| ≤ M := by
    refine ⟨∑ q ∈ Finset.Ioc h b, (2 * (q : ℝ)), fun u hu => ?_⟩
    unfold D shellFareyDiscrepancy
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hs1 : |∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℝ) else 0| ≤ (q : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by simp
        _ = (Nat.totient q : ℝ) := by exact_mod_cast card_coprime_Icc_eq_totient hq2
        _ ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hs2 : |(Nat.totient q : ℝ) * u| ≤ (q : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hu.1]
      calc (Nat.totient q : ℝ) * u ≤ (q : ℝ) * 1 :=
            mul_le_mul (by exact_mod_cast Nat.totient_le q) hu.2 hu.1.le (Nat.cast_nonneg _)
        _ = (q : ℝ) := mul_one _
    exact (abs_sub _ _).trans (by linarith)
  rcases hD_bd with ⟨M, hM⟩
  have hD_abs_int : IntervalIntegrable (fun u : ℝ => |D u|) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
    refine Integrable.mono' (g := fun _ : ℝ => M) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hD_meas.abs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_abs]; exact hM u hu
  have hD_sq_int : IntervalIntegrable (fun u : ℝ => (D u) ^ 2) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr ?_
    refine Integrable.mono' (g := fun _ : ℝ => M ^ 2) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hD_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hM u hu) 2; rwa [sq_abs] at this
  have hnorm_le : |mertens b - mertens h| / (2 * π) ≤ ∫ u in (0 : ℝ)..1, |D u| := by
    rw [← farey_first_fourier_norm_eq hh hbh]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    apply le_of_eq; apply intervalIntegral.integral_congr_ae; filter_upwards with u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (2 * ↑π * Complex.I * (u : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [hre, Real.exp_zero, mul_one]
  -- Cauchy-Schwarz on [0, 1]: (∫ |D|)² ≤ ∫ D²
  set c : ℝ := ∫ u in (0 : ℝ)..1, |D u|
  have hcs : c ^ 2 ≤ ∫ u in (0 : ℝ)..1, (D u) ^ 2 := by
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, (|D u| - c) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun _ _ => sq_nonneg _
    have hexp : (fun u : ℝ => (|D u| - c) ^ 2) = fun u : ℝ => (D u) ^ 2 - 2 * c * |D u| + c ^ 2 := by
      funext u; rw [sub_sq, sq_abs]; ring
    rw [hexp, intervalIntegral.integral_add (hD_sq_int.sub (hD_abs_int.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hD_sq_int (hD_abs_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
    simp only [sub_zero, one_smul] at hnn
    dsimp only [c] at hnn ⊢; linarith
  have hsq : (|mertens b - mertens h| / (2 * π)) ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_le 2
  rw [div_pow, sq_abs] at hsq
  have h4pi : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hsq.trans hcs) h4pi.le
  calc (mertens b - mertens h) ^ 2
      = 4 * π ^ 2 * ((mertens b - mertens h) ^ 2 / (2 * π) ^ 2) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ 4 * π ^ 2 * ∫ u in (0 : ℝ)..1, (D u) ^ 2 := hmul

/-! ## 4. Unconditional high-frequency Ramanujan tail bound -/

/-- Exact trivial bound: for `1 ≤ h ≤ b ≤ 2h` and any `r : ℕ`,
`|ramanujanCoeff h b r| ≤ 3 * h * τ(r)` (where `τ(r) = r.divisors.card`). -/
theorem ramanujanCoeff_abs_le_three_h_tau {h b r : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) (hb2 : b ≤ 2 * h) :
    |ramanujanCoeff h b r| ≤ 3 * (h : ℝ) * (r.divisors.card : ℝ) := by
  unfold ramanujanCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ d ∈ r.divisors.filter (fun d => d ≤ b), |(d : ℝ) * (mertens (b / d) - mertens (h / d))|)
      ≤ ∑ _d ∈ r.divisors.filter (fun d => d ≤ b), (3 * (h : ℝ)) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
          have hd_le_2h : d ≤ 2 * h := le_trans (mem_filter.mp hd).2 hb2
          have hdiff : mertens (b / d) - mertens (h / d) = ∑ m ∈ Finset.Ioc (h / d) (b / d), (μ m : ℝ) := by
            unfold mertens
            have hdiv_le : h / d ≤ b / d := Nat.div_le_div_right hbh
            have hu : Finset.Icc 1 (h / d) ∪ Finset.Ioc (h / d) (b / d) = Finset.Icc 1 (b / d) := by
              have h0 : 0 ≤ h / d := Nat.zero_le _
              ext m; simp only [mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
            have hd' : Disjoint (Finset.Icc 1 (h / d)) (Finset.Ioc (h / d) (b / d)) := by
              rw [Finset.disjoint_left]; intro m h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
            have := Finset.sum_union hd' (f := fun m => (μ m : ℝ)); rw [hu] at this; linarith
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hdiff]
          have hsum_le : |∑ m ∈ Finset.Ioc (h / d) (b / d), (μ m : ℝ)| ≤ ((b / d - h / d : ℕ) : ℝ) := by
            calc _ ≤ ∑ m ∈ Finset.Ioc (h / d) (b / d), |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m ∈ Finset.Ioc (h / d) (b / d), (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
              _ = ((b / d - h / d : ℕ) : ℝ) := by simp [Nat.card_Ioc]
          have hcnt : d * (b / d - h / d) ≤ 3 * h := by
            have h1 : d * (b / d) ≤ b := Nat.mul_div_le b d
            have h2 : d * (h / d) + h % d = h := Nat.div_add_mod h d
            have h3 : h % d < d := Nat.mod_lt h hd_pos
            rw [Nat.mul_sub_left_distrib]
            have hbd_le : d * (b / d) ≤ d * (h / d) + 3 * h := by omega
            omega
          calc (d : ℝ) * |∑ m ∈ Finset.Ioc (h / d) (b / d), (μ m : ℝ)|
              ≤ (d : ℝ) * ((b / d - h / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg d)
            _ ≤ 3 * (h : ℝ) := by exact_mod_cast hcnt
    _ = ((r.divisors.filter (fun d => d ≤ b)).card : ℝ) * (3 * (h : ℝ)) := by simp
    _ ≤ (r.divisors.card : ℝ) * (3 * (h : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    _ = 3 * (h : ℝ) * (r.divisors.card : ℝ) := by ring

/-- Elementary pure-Mathlib divisor bound:
`∀ δ > 0, ∃ K ≥ 1, ∀ r ≥ 1, τ(r) ≤ K * r^δ`. -/
theorem divisor_count_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℕ, 1 ≤ r → (r.divisors.card : ℝ) ≤ K * (r : ℝ) ^ δ := by
  set P0 : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ))
  set C : ℝ := max 1 (1 / (δ * Real.log 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C ^ P0, one_le_pow₀ hC1, fun r hr => ?_⟩
  have hr_ne : r ≠ 0 := by omega
  have hcard_prod : (r.divisors.card : ℝ) = ∏ p ∈ r.primeFactors, ((r.factorization p + 1 : ℕ) : ℝ) := by
    have hnat := Nat.card_divisors hr_ne
    rw [hnat]; push_cast; rfl
  have hr_prod : (r : ℝ) ^ δ = ∏ p ∈ r.primeFactors, ((p : ℝ) ^ δ) ^ (r.factorization p) := by
    have hnat : r = ∏ p ∈ r.primeFactors, p ^ r.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hr_ne).symm
    conv_lhs => rw [hnat]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    apply Finset.prod_congr rfl; intro p _
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ δ),
        ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; ring
  have hbig : ∀ p ∈ r.primeFactors, P0 ≤ p →
      ((r.factorization p + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ δ) ^ (r.factorization p) := by
    intro p _ hp
    have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hp)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
    calc ((r.factorization p + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (r.factorization p) := by exact_mod_cast (Nat.lt_two_pow_self (n := r.factorization p))
      _ ≤ ((p : ℝ) ^ δ) ^ (r.factorization p) := pow_le_pow_left₀ (by norm_num) h2_le _
  have hsmall : ∀ p ∈ r.primeFactors, p < P0 →
      ((r.factorization p + 1 : ℕ) : ℝ) ≤ C * ((p : ℝ) ^ δ) ^ (r.factorization p) := by
    intro p hp _
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set e : ℕ := r.factorization p
    have hexp : 1 + (e : ℝ) * (δ * Real.log 2) ≤ (2 : ℝ) ^ ((e : ℝ) * δ) := by
      calc 1 + (e : ℝ) * (δ * Real.log 2)
          ≤ Real.exp ((e : ℝ) * δ * Real.log 2) := by
              have := Real.add_one_le_exp ((e : ℝ) * δ * Real.log 2); linarith
        _ = (2 : ℝ) ^ ((e : ℝ) * δ) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    have h2_le_p : (2 : ℝ) ^ ((e : ℝ) * δ) ≤ ((p : ℝ) ^ δ) ^ e := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ δ) e, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ p), mul_comm δ]
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have hC_ge : 1 / (δ * Real.log 2) ≤ C := le_max_right _ _
    have hC_mul : 1 ≤ C * (δ * Real.log 2) := (div_le_iff₀ (mul_pos hδ hlog2_pos)).mp hC_ge
    calc ((e + 1 : ℕ) : ℝ) = 1 + (e : ℝ) := by push_cast; ring
      _ ≤ C * (1 + (e : ℝ) * (δ * Real.log 2)) := by nlinarith [Nat.cast_nonneg (α := ℝ) e]
      _ ≤ C * ((p : ℝ) ^ δ) ^ e := mul_le_mul_of_nonneg_left (hexp.trans h2_le_p) (by linarith)
  rw [hcard_prod, hr_prod]
  calc (∏ p ∈ r.primeFactors, ((r.factorization p + 1 : ℕ) : ℝ))
      ≤ ∏ p ∈ r.primeFactors, (if p < P0 then C else 1) * ((p : ℝ) ^ δ) ^ (r.factorization p) := by
          have hprod_ind : ∀ S : Finset ℕ, S ⊆ r.primeFactors →
              (∏ p ∈ S, ((r.factorization p + 1 : ℕ) : ℝ)) ≤
              ∏ p ∈ S, (if p < P0 then C else 1) * ((p : ℝ) ^ δ) ^ (r.factorization p) := by
            intro S hS; induction S using Finset.cons_induction with
            | empty => simp
            | cons p T hpT ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              have hp : p ∈ r.primeFactors := hS (Finset.mem_cons_self p T)
              have hT : T ⊆ r.primeFactors := fun x hx => hS (Finset.mem_cons_of_mem hx)
              have h1 : ((r.factorization p + 1 : ℕ) : ℝ) ≤
                  (if p < P0 then C else 1) * ((p : ℝ) ^ δ) ^ (r.factorization p) := by
                split_ifs with hlt
                · exact hsmall p hp hlt
                · rw [one_mul]; exact hbig p hp (le_of_not_gt hlt)
              exact mul_le_mul h1 (ih hT) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
                (by split_ifs <;> positivity)
          exact hprod_ind r.primeFactors (Subset.refl _)

    _ = (∏ p ∈ r.primeFactors, if p < P0 then C else 1) *
          (∏ p ∈ r.primeFactors, ((p : ℝ) ^ δ) ^ (r.factorization p)) := Finset.prod_mul_distrib
    _ ≤ C ^ P0 * ∏ p ∈ r.primeFactors, ((p : ℝ) ^ δ) ^ (r.factorization p) := by
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
          rw [← Finset.prod_filter]
          calc (∏ _p ∈ r.primeFactors.filter (fun p => p < P0), C)
              = C ^ (r.primeFactors.filter (fun p => p < P0)).card := by simp
            _ ≤ C ^ P0 := pow_le_pow_right₀ hC1 (by
                  have hsub : r.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 :=
                    fun p hp => mem_range.mpr (mem_filter.mp hp).2
                  exact (Finset.card_le_card hsub).trans (by simp))

/-- **Unconditional high-frequency Ramanujan tail bound:**
For every `ε > 0`, there exists `C ≥ 0` such that for all `h ≥ 1`, `b ∈ [h, 2h]`, and `N : ℕ`:
`∑_{h < r ≤ N} |C_b(r)|² / r² ≤ C * h^(1 + ε)`. -/
theorem farey_high_freq_tail_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h b N : ℕ, 1 ≤ h → h ≤ b → b ≤ 2 * h →
      (∑ r ∈ Finset.Ioc h N, (ramanujanCoeff h b r) ^ 2 / (r : ℝ) ^ 2) ≤
      C * (h : ℝ) ^ (1 + ε) := by
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have h2δ_lt1 : 2 * δ < 1 := by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
  have h2δ_le_ε : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
  obtain ⟨K, hK1, htau⟩ := divisor_count_le_rpow hδ_pos
  refine ⟨9 * K ^ 2 / (1 - 2 * δ), div_nonneg (by positivity) (by linarith), fun h b N hh hbh hb2 => ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hterm : ∀ r ∈ Finset.Ioc h N,
      (ramanujanCoeff h b r) ^ 2 / (r : ℝ) ^ 2 ≤
      9 * K ^ 2 * (h : ℝ) ^ 2 * ((r : ℝ) ^ (2 * δ - 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have h1 := ramanujanCoeff_abs_le_three_h_tau hh hbh hb2 (r := r)
    have h2 := htau r hr1
    have h3 : |ramanujanCoeff h b r| ≤ 3 * (h : ℝ) * K * (r : ℝ) ^ δ := by
      calc _ ≤ 3 * (h : ℝ) * (r.divisors.card : ℝ) := h1
        _ ≤ 3 * (h : ℝ) * (K * (r : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 3 * (h : ℝ) * K * (r : ℝ) ^ δ := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at hsq
    calc (ramanujanCoeff h b r) ^ 2 / (r : ℝ) ^ 2
        ≤ (3 * (h : ℝ) * K * (r : ℝ) ^ δ) ^ 2 / (r : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 9 * K ^ 2 * (h : ℝ) ^ 2 * (((r : ℝ) ^ δ) ^ 2 / (r : ℝ) ^ 2) := by ring
      _ = 9 * K ^ 2 * (h : ℝ) ^ 2 * (r : ℝ) ^ (2 * δ - 2) := by
            congr 1
            rw [← Real.rpow_natCast ((r : ℝ) ^ δ) 2, ← Real.rpow_mul hr_pos.le,
                ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr_pos]; congr 1; ring
  have hsum_rpow : (∑ r ∈ Finset.Ioc h N, (r : ℝ) ^ (2 * δ - 2)) ≤
      (h : ℝ) ^ (2 * δ - 1) / (1 - 2 * δ) := by
    have hstep : ∀ r ∈ Finset.Ioc h N,
        (r : ℝ) ^ (2 * δ - 2) ≤
        (((r - 1 : ℕ) : ℝ) ^ (2 * δ - 1) - (r : ℝ) ^ (2 * δ - 1)) / (1 - 2 * δ) := by
      intro r hr
      have hr_gt_h : h < r := (Finset.mem_Ioc.mp hr).1
      have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hle_int : (r : ℝ) ^ (2 * δ - 2) ≤
          ∫ t in ((r - 1 : ℕ) : ℝ)..(r : ℝ), t ^ (2 * δ - 2) := by
        have hcon : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.sub_le r 1)
        calc (r : ℝ) ^ (2 * δ - 2)
            = ∫ _t in ((r - 1 : ℕ) : ℝ)..(r : ℝ), (r : ℝ) ^ (2 * δ - 2) := by
                rw [intervalIntegral.integral_const]
                have : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
                rw [this, one_smul]
          _ ≤ ∫ t in ((r - 1 : ℕ) : ℝ)..(r : ℝ), t ^ (2 * δ - 2) := by
                apply intervalIntegral.integral_mono_on hcon intervalIntegrable_const
                  (ContinuousOn.intervalIntegrable (by
                    rw [Set.uIcc_of_le hcon]
                    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hrm1_pos ht.1).ne'))
                intro t ht
                exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hrm1_pos ht.1) ht.2 (by linarith)
      have hval : (∫ t in ((r - 1 : ℕ) : ℝ)..(r : ℝ), t ^ (2 * δ - 2)) =
          (((r - 1 : ℕ) : ℝ) ^ (2 * δ - 1) - (r : ℝ) ^ (2 * δ - 1)) / (1 - 2 * δ) := by
        rw [integral_rpow (Or.inr ⟨by linarith, by
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le r 1)]
          intro h0; linarith [h0.1]⟩)]
        have hexp : 2 * δ - 2 + 1 = 2 * δ - 1 := by ring
        rw [hexp, show 2 * δ - 1 = -(1 - 2 * δ) by ring, div_neg]
        ring
      linarith
    have htel : ∀ M : ℕ, h ≤ M →
        (∑ r ∈ Finset.Ioc h M, (((r - 1 : ℕ) : ℝ) ^ (2 * δ - 1) - (r : ℝ) ^ (2 * δ - 1))) =
        (h : ℝ) ^ (2 * δ - 1) - (M : ℝ) ^ (2 * δ - 1) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Finset.Ioc h (k + 1) = insert (k + 1) (Finset.Ioc h k) := by
          ext x; simp only [Finset.mem_Ioc, mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ioc]), ih, Nat.add_sub_cancel]; ring
    by_cases hN : h ≤ N
    · calc (∑ r ∈ Finset.Ioc h N, (r : ℝ) ^ (2 * δ - 2))
          ≤ ∑ r ∈ Finset.Ioc h N,
              (((r - 1 : ℕ) : ℝ) ^ (2 * δ - 1) - (r : ℝ) ^ (2 * δ - 1)) / (1 - 2 * δ) :=
              Finset.sum_le_sum hstep
        _ = ((h : ℝ) ^ (2 * δ - 1) - (N : ℝ) ^ (2 * δ - 1)) / (1 - 2 * δ) := by
              rw [← Finset.sum_div, htel N hN]
        _ ≤ (h : ℝ) ^ (2 * δ - 1) / (1 - 2 * δ) :=
              div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (2 * δ - 1)]) (by linarith)
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg hh_pos.le _) (by linarith)
  calc (∑ r ∈ Finset.Ioc h N, (ramanujanCoeff h b r) ^ 2 / (r : ℝ) ^ 2)
      ≤ ∑ r ∈ Finset.Ioc h N, 9 * K ^ 2 * (h : ℝ) ^ 2 * (r : ℝ) ^ (2 * δ - 2) := Finset.sum_le_sum hterm
    _ = 9 * K ^ 2 * (h : ℝ) ^ 2 * ∑ r ∈ Finset.Ioc h N, (r : ℝ) ^ (2 * δ - 2) := by rw [← Finset.mul_sum]
    _ ≤ 9 * K ^ 2 * (h : ℝ) ^ 2 * ((h : ℝ) ^ (2 * δ - 1) / (1 - 2 * δ)) :=
          mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
    _ = (9 * K ^ 2 / (1 - 2 * δ)) * (h : ℝ) ^ (1 + 2 * δ) := by
          have hp : (h : ℝ) ^ 2 * (h : ℝ) ^ (2 * δ - 1) = (h : ℝ) ^ (1 + 2 * δ) := by
            rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_add hh_pos]; congr 1; ring
          calc 9 * K ^ 2 * (h : ℝ) ^ 2 * ((h : ℝ) ^ (2 * δ - 1) / (1 - 2 * δ))
              = (9 * K ^ 2 / (1 - 2 * δ)) * ((h : ℝ) ^ 2 * (h : ℝ) ^ (2 * δ - 1)) := by ring
            _ = (9 * K ^ 2 / (1 - 2 * δ)) * (h : ℝ) ^ (1 + 2 * δ) := by rw [hp]
    _ ≤ (9 * K ^ 2 / (1 - 2 * δ)) * (h : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by linarith))
            (div_nonneg (by positivity) (by linarith))

end CasuCasu.FareyRamanujan
