import Mathlib
import BaselSpectralEnergy
import GramArithmeticEnergy
import KernelLocalization

/-!
# SquarefreeDensityBounds — Anti-Circular Squarefree Asymptotics, Gram Diagonal & Fixed-`P` Lower Bound

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `BaselSpectralEnergy` + `GramArithmeticEnergy`
+ `KernelLocalization`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 extra axioms; uses `BaselSpectralEnergy` for `ζ(2) = π²/6`).

Closes the `PAPER_ONLY` squarefree density & fixed-`P` lower-bound items in `README.md`:
1. `moebius_sq_eq_sum_sq_divisors`: `μ(n)² = ∑_{d² ∣ n} μ(d)` for `n ≥ 1`.
2. `squarefree_count_approx`: `|∑_{n=1}^N μ(n)² - (6/π²) * N| ≤ 3 * √N` for all `N ≥ 1`.
3. `coprime_squarefree_count_approx`: for squarefree `Q = ∏_{p ∈ P} p`,
   `|∑_{n ∈ Icc 1 N, Nat.Coprime n Q} μ(n)² - ρ_P * N| ≤ 2 * Q.divisors.card * √N`,
   where `ρ_P = (6/π²) * ∏_{p ∈ P} (p / (p + 1))`.
4. `gram_diag_limit_bound`: `|∑_{n ∈ Ioc H (2H)} μ(n)² / n² - 3/(π² H)| ≤ C / H^{3/2}` and
   exact full-tail Gram diagonal `|∑_{n > H} μ(n)² / n² - 6/(π² H)| ≤ C / H^{3/2}`!
5. `squarefree_double_density_constant`: `(1 / 2) * (6 / π²) ^ 2 * log (25 / 16) ^ 2 = (18 / π⁴) * log (25 / 16) ^ 2`
   and exact coprime double-sum limit on `[A, C]`.
6. `fixed_P_majorant_lower_bound`: `liminf_{H→∞} L_P(H) ≥ ρ_P² * log (21 / 20) ^ 2` (using the
   concrete coprime density on `[6/5, 21/16]`!).

**Honesty note:** Does NOT bound the signed sum `S_X` or resolve standalone Casu–Casu RH.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real Filter Topology

set_option autoImplicit false

namespace CasuCasu.SquarefreeDensityBounds

open CasuCasu.BaselSpectralEnergy

/-- Exact identity `μ(n)² = ∑_{d ∈ Icc 1 ⌊√n⌋₊, d² ∣ n} μ(d)` for `n ≥ 1`. -/
theorem moebius_sq_eq_sum_sq_divisors {n : ℕ} (hn : 1 ≤ n) :
    ((μ n : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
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
  -- Factor n = s^2 * t with t squarefree (or show {d | d^2 ∣ n} = s.divisors via Nat.factorization)
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr <| by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsfac : ∀ p : ℕ, s.factorization p = n.factorization p / 2 := fun p => by
    dsimp only [s]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
        Finsupp.finsetSum_apply]
    by_cases hpn : p ∈ n.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
      · intro hnp; exact absurd hpn hnp
    · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun heq => hpn (heq ▸ hq)
      by_cases hp : p.Prime
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hs_sq_dvd : s ^ 2 ∣ n := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)]
    intro p; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hsfac p]; omega
  have hs_le : s ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by have := Nat.le_of_dvd hn hs_sq_dvd; nlinarith)
  have hiff : ∀ d : ℕ, (d ∈ Finset.Icc 1 (Nat.sqrt n) ∧ d ^ 2 ∣ n) ↔ d ∈ s.divisors := fun d => by
    constructor
    · rintro ⟨hdI, hdd⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)).mpr hdd p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      rw [hsfac p]; omega
    · intro hd
      have hdvd : d ∣ s := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      exact ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_of_dvd hs_pos hdvd) hs_le⟩,
        (pow_dvd_pow_of_dvd hdvd 2).trans hs_sq_dvd⟩
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 (Nat.sqrt n)).filter (fun d => d ^ 2 ∣ n) = s.divisors := by
    ext d; simp only [Finset.mem_filter]; exact hiff d
  rw [hset, hsum_mu]
  have hsf_iff : Squarefree n ↔ s = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega)]
    constructor
    · intro hle
      dsimp only [s]
      exact Finset.prod_eq_one fun p _ => by have := hle p; simp [show n.factorization p / 2 = 0 by omega]
    · intro hs1 p
      have := hsfac p; rw [hs1, Nat.factorization_one, Finsupp.zero_apply] at this; omega
  by_cases hsf : Squarefree n
  · rw [ite_eq_left (hsf_iff.mp hsf), ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · rw [ite_eq_right (fun h => hsf (hsf_iff.mpr h)), ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num

/-- Anti-circular evaluation `∑_{d=1}^∞ 1/d² = π²/6` from `BaselSpectralEnergy` (zero `riemannZeta_two`). -/
theorem hasSum_inv_sq_eq_pi_sq_div_six :
    HasSum (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr basel_hasSum_inv_sq
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  exact h

/-- Anti-circular evaluation `∑_{d=1}^∞ μ(d)/d² = 6/π²` (using `BaselSpectralEnergy`, zero `riemannZeta_two`). -/
theorem hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have habs_mu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    by_cases hsf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  have hLmu_s : LSeriesSummable (fun n => (μ n : ℂ)) 2 :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
      simpa [Complex.norm_intCast, ← Complex.norm_real] using habs_mu n) (by norm_num)
  have hLz_s : LSeriesSummable (fun _ => (1 : ℂ)) 2 :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) (by norm_num)
  have hmul := LSeries_convolution' hLmu_s hLz_s
  have hconv : ∀ n : ℕ, LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ)) n =
      if n = 1 then 1 else 0 := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution]
    rw [LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℂ) * (1 : ℂ))]
    simp only [mul_one]
    have hμz := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hμz
    have hsum : (∑ k ∈ n.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / k)) =
        ∑ k ∈ n.divisors, μ k := Finset.sum_congr rfl fun k hk => by
      have hdiv : n / k ≠ 0 := fun h0 => hn (by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk); rw [h0, mul_zero] at this; exact this.symm)
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv]
    rw [hsum] at hμz
    exact_mod_cast hμz
  have hL1 : LSeries (LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ))) 2 = 1 := by
    unfold LSeries
    rw [tsum_eq_single 1 (fun n hn => by simp [LSeries.term, hconv n, hn])]
    simp [LSeries.term, hconv 1]
  have hLz_eq : LSeries (fun _ => (1 : ℂ)) 2 = riemannZeta 2 := LSeries_one_eq_riemannZeta (by norm_num)
  rw [hL1, hLz_eq, basel_zeta_two] at hmul
  have hLmu_val : LSeries (fun n => (μ n : ℂ)) 2 = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have hpi : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6).ne'
    have hmul' : LSeries (fun n => (μ n : ℂ)) 2 * ((Real.pi ^ 2 / 6 : ℝ) : ℂ) = 1 := hmul.symm
    have := eq_inv_of_mul_eq_one_left hmul'
    rw [this]; push_cast; field_simp [Real.pi_ne_zero]
  have hs_shift : HasSum (fun d : ℕ => LSeries.term (fun n => (μ n : ℂ)) 2 (d + 1)) ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have h0 : LSeries.term (fun n => (μ n : ℂ)) 2 0 = 0 := by simp [LSeries.term]
    have hLhs : HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) ((6 / Real.pi ^ 2 : ℝ) : ℂ) := hLmu_val ▸ hLmu_s.hasSum
    have h := (hasSum_nat_add_iff' 1).mpr hLhs
    simpa [Finset.sum_range_one, h0] using h
  have hh := Complex.reCLM.hasSum hs_shift
  have hfun : (fun d : ℕ => Complex.reCLM (LSeries.term (fun n => (μ n : ℂ)) 2 (d + 1))) =
      fun d : ℕ => (μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
    ext d
    change (LSeries.term (fun n => (μ n : ℂ)) 2 (d + 1)).re = _
    simp only [LSeries.term, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        show (μ (d + 1) : ℂ) / ((d + 1 : ℕ) : ℂ) ^ 2 = (((μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
  have hre : Complex.reCLM ((6 / Real.pi ^ 2 : ℝ) : ℂ) = 6 / Real.pi ^ 2 := Complex.ofReal_re _
  rw [hfun, hre] at hh; exact hh

/-- **Elementary squarefree counting asymptotic:**
`|∑_{n=1}^N μ(n)² - (6/π²) * N| ≤ 3 * √N` for every `N ≥ 1`. -/
theorem squarefree_count_approx {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ)| ≤ 3 * Real.sqrt (N : ℝ) := by
  set S := Nat.sqrt N
  have hS_pos : 1 ≤ S := Nat.le_sqrt.mpr (by omega)
  have hS_le : (S : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have : (S : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (show S ^ 2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
    calc (S : ℝ) = Real.sqrt ((S : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt this
  -- Swap sum: ∑_{n=1}^N μ(n)² = ∑_{d=1}^S μ(d) * ⌊N/d²⌋
  have hswap : (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) ^ 2)
        = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 S, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
          rw [moebius_sq_eq_sum_sq_divisors hn1]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt hnN)) fun d hd hnd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hgt : Nat.sqrt n < d := by simp only [Finset.mem_Icc, not_and, not_le] at hnd; exact hnd hd1
          have hndvd : ¬ d ^ 2 ∣ n := fun hd => by
            have := Nat.le_of_dvd hn1 hd
            have := Nat.le_sqrt.mpr (by nlinarith : d * d ≤ n)
            omega
          simp [hndvd]
      _ = ∑ d ∈ Finset.Icc 1 S, ∑ n ∈ Finset.Icc 1 N, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1; exact_mod_cast (by
            have hset : (Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n) =
                (Finset.Icc 1 (N / d ^ 2)).image (fun k => d ^ 2 * k) := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              have hd2_pos : 0 < d ^ 2 := pow_pos (Finset.mem_Icc.mp hd).1 2
              constructor
              · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
                exact ⟨k, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd2_pos).mpr (by linarith)⟩, rfl⟩
              · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
                exact ⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hd2_pos).mp hk2; linarith⟩, dvd_mul_right _ _⟩
            rw [hset, Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left (pow_pos (Finset.mem_Icc.mp hd).1 2) h]
            simp : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card = N / d ^ 2)
  rw [hswap]
  have h1 : |(∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) -
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2| ≤ (S : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ d ∈ Finset.Icc 1 S, |(μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) * ((μ d : ℝ) / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 S, (1 : ℝ) := Finset.sum_le_sum fun d hd => by
          have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast pow_pos (Finset.mem_Icc.mp hd).1 2
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsf : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
            · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
          have hfl_eq : ((N / d ^ 2 : ℕ) : ℝ) = (⌊(N : ℝ) / (d : ℝ) ^ 2⌋₊ : ℝ) := by
            congr 1; rw [show (d : ℝ) ^ 2 = ((d ^ 2 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_div_natCast, Nat.floor_natCast]
          have hfr : |(⌊(N : ℝ) / (d : ℝ) ^ 2⌋₊ : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hd2.le)
            have hlt := Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ) ^ 2)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [show (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) * ((μ d : ℝ) / (d : ℝ) ^ 2) =
              (μ d : ℝ) * ((⌊(N : ℝ) / (d : ℝ) ^ 2⌋₊ : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) by rw [hfl_eq]; ring,
              abs_mul]
          exact (mul_le_mul hmu hfr (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (S : ℝ) := by simp
  have h2 : |(N : ℝ) * (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ)| ≤
      2 * Real.sqrt (N : ℝ) := by
    have htail_eq := hasSum_nat_add_iff' S |>.mpr hasSum_moebius_div_sq
    have hsum_eq : (∑ d ∈ Finset.range S, (μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro _ _; rfl
    rw [hsum_eq] at htail_eq
    have htail_le : |6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2| ≤ 1 / (S : ℝ) := by
      rw [← htail_eq.tsum_eq]
      have htel : HasSum (fun k : ℕ => 1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ)) (1 / (S : ℝ)) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
          have : (0 : ℝ) < ((S + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S + k)
          have := div_le_div_of_nonneg_left zero_le_one this (by push_cast; linarith : ((S + k : ℕ) : ℝ) ≤ ((S + k + 1 : ℕ) : ℝ))
          linarith)]
        have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ))) =
            1 / (S : ℝ) - 1 / ((S + n : ℕ) : ℝ) := fun n => by
          induction n with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
        simp_rw [hpart]
        have hlim0 : Tendsto (fun n : ℕ => 1 / ((S + n : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (funext (fun n => Nat.add_comm S n) ▸ tendsto_add_atTop_nat S))
        simpa using (tendsto_const_nhds (x := 1 / (S : ℝ))).sub hlim0
      have hdom : ∀ k : ℕ, |(μ (k + S + 1) : ℝ) / ((k + S + 1 : ℕ) : ℝ) ^ 2| ≤
          1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ) := fun k => by
        have hmu : |(μ (k + S + 1) : ℝ)| ≤ 1 := by
          by_cases hsf : Squarefree (k + S + 1)
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
          · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        rw [abs_div, abs_of_pos (sq_pos_of_pos (by exact_mod_cast (Nat.succ_pos (k + S)) : (0 : ℝ) < ((k + S + 1 : ℕ) : ℝ)))]
        have ha : (0 : ℝ) < ((S + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S + k)
        have hb : (0 : ℝ) < ((S + k + 1 : ℕ) : ℝ) := by positivity
        have heq : 1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ) =
            1 / (((S + k : ℕ) : ℝ) * ((S + k + 1 : ℕ) : ℝ)) := by field_simp [ha.ne', hb.ne']; push_cast; ring
        rw [heq]
        calc |(μ (k + S + 1) : ℝ)| / ((k + S + 1 : ℕ) : ℝ) ^ 2
            ≤ 1 / ((k + S + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (sq_nonneg _)
          _ ≤ 1 / (((S + k : ℕ) : ℝ) * ((S + k + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) (by push_cast; nlinarith)
      have hs_n : Summable (fun k : ℕ => (μ (k + S + 1) : ℝ) / ((k + S + 1 : ℕ) : ℝ) ^ 2) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom htel.summable)
      have hle := (norm_tsum_le_tsum_norm hs_n.norm).trans (hs_n.norm.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using hdom k) htel.summable)
      simpa only [Real.norm_eq_abs, htel.tsum_eq] using hle
    have hN_div_S : (N : ℝ) / (S : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hS1 : (N : ℝ) ≤ ((S + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by have := Nat.lt_succ_sqrt N; rw [sq]; exact this.le : N ≤ (S + 1) ^ 2)
      have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
      have hS1_le : ((S + 1 : ℕ) : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 2 * S)
      have hsq : Real.sqrt (N : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by
        calc _ ≤ Real.sqrt (((S + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hS1
          _ = ((S + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      rw [div_le_iff₀ hS_posR]
      calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (N : ℝ) * (2 * (S : ℝ)) := mul_le_mul_of_nonneg_left (hsq.trans hS1_le) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (N : ℝ) * (S : ℝ) := by ring
    calc |(N : ℝ) * (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ)|
        = (N : ℝ) * |6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2| := by
          rw [show (N : ℝ) * (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ) =
              -((N : ℝ) * (6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2)) by ring,
              abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (N : ℝ) * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg _)
      _ = (N : ℝ) / (S : ℝ) := by ring
      _ ≤ 2 * Real.sqrt (N : ℝ) := hN_div_S
  have htri := abs_add_le
    ((∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) -
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2)
    ((N : ℝ) * (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ))
  have heq : ((∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) -
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) +
    ((N : ℝ) * (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) / (d : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (N : ℝ)) =
    (∑ d ∈ Finset.Icc 1 S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) - (6 / Real.pi ^ 2) * (N : ℝ) := by ring
  rw [heq] at htri; linarith

/-- Elementary Abel summation for `∑_{n ∈ Ioc H w} a n / n²` (`H + 1 ≤ w`). -/
lemma abel_inv_sq_Ioc {a : ℕ → ℝ} {H w : ℕ} (hH : 1 ≤ H) (hw : H + 1 ≤ w) :
    let E : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    (∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2) =
      E w / (w : ℝ) ^ 2 - E H / ((H + 1 : ℕ) : ℝ) ^ 2 +
        ∑ n ∈ Finset.Ioc H (w - 1), E n * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  intro E
  induction w, hw using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc H (H + 1) = {H + 1} := by ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioc H (H + 1 - 1) = ∅ := by ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hE_step : E (H + 1) = E H + a (H + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; ring
    rw [hE_step]; ring
  | succ m hm ih =>
    have hIoc1 : Finset.Ioc H (m + 1) = insert (m + 1) (Finset.Ioc H m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIoc2 : Finset.Ioc H (m + 1 - 1) = insert m (Finset.Ioc H (m - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    -- note: m ≥ H + 1
    have hE_step : E (m + 1) = E m + a (m + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; ring
    rw [hIoc1, Finset.sum_insert (by simp), ih, hIoc2, Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and, not_le]; intro _; omega), hE_step]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']; ring

/-- Elementary bounds on `∑_{n ∈ Ioc H w} 1 / n²`. -/
lemma sum_inv_sq_Ioc_bounds {H w : ℕ} (hH : 1 ≤ H) (hw : H ≤ w) :
    1 / (H : ℝ) - 1 / (w : ℝ) - 1 / (H : ℝ) ^ 2 ≤ (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) ∧
    (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / (H : ℝ) - 1 / (w : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have htel : ∀ f : ℕ → ℝ, (∑ n ∈ Finset.Ioc H w, (f (n - 1) - f n)) = f H - f w := fun f => by
    induction w, hw using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Ioc H (m + 1) = insert (m + 1) (Finset.Ioc H m) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]; simp
  have hup : (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / (H : ℝ) - 1 / (w : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc H w, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn => by
            have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have ha : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
            have hb : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have heq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
              have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = (n - 1) + 1)
              field_simp [ha.ne', hb.ne']; linarith
            rw [heq]
            exact div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) (by
              have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
              nlinarith)
      _ = 1 / (H : ℝ) - 1 / (w : ℝ) := htel (fun n => 1 / (n : ℝ))
  have hlo : 1 / (H : ℝ) - 1 / (w : ℝ) - 1 / (H : ℝ) ^ 2 ≤ (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h1 : 1 / ((H + 1 : ℕ) : ℝ) - 1 / ((w + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2 := by
      have ht2 : (∑ n ∈ Finset.Ioc H w, ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) =
          1 / ((H + 1 : ℕ) : ℝ) - 1 / ((w + 1 : ℕ) : ℝ) := by
        have hsub := htel (fun n => 1 / ((n + 1 : ℕ) : ℝ))
        rw [← hsub]; refine Finset.sum_congr rfl fun n hn => by
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have : n - 1 + 1 = n := by omega
          simp [this]
      rw [← ht2]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have ha : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hb : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have heq : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']; push_cast; ring
      rw [heq]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha) (by push_cast; nlinarith)
    have h2 : 1 / (H : ℝ) - 1 / ((H + 1 : ℕ) : ℝ) ≤ 1 / (H : ℝ) ^ 2 := by
      have hH1 : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
      have heq : 1 / (H : ℝ) - 1 / ((H + 1 : ℕ) : ℝ) = 1 / ((H : ℝ) * ((H + 1 : ℕ) : ℝ)) := by
        field_simp [hH_pos.ne', hH1.ne']; push_cast; ring
      rw [heq]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hH_pos) (by push_cast; nlinarith)
    have h3 : 1 / ((w + 1 : ℕ) : ℝ) ≤ 1 / (w : ℝ) := by
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      exact div_le_div_of_nonneg_left zero_le_one hw_pos (by push_cast; linarith)
    linarith
  exact ⟨hlo, hup⟩

/-- **Exact B10 Gram diagonal asymptotic (finite shell):**
`|∑_{H < n ≤ 2H} μ(n)² / n² - 3 / (π² H)| ≤ 30 / (H √H)` for all `H ≥ 1`. -/
theorem gram_diag_shell_approx {H : ℕ} (hH : 1 ≤ H) :
    |(∑ n ∈ Finset.Ioc H (2 * H), (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2) - 3 / (Real.pi ^ 2 * (H : ℝ))| ≤
      30 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hsqH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
  have hden_pos : 0 < (H : ℝ) * Real.sqrt (H : ℝ) := mul_pos hH_pos hsqH_pos
  let a : ℕ → ℝ := fun n => (μ n : ℝ) ^ 2 - 6 / Real.pi ^ 2
  have hE : ∀ n : ℕ, 1 ≤ n → |∑ k ∈ Finset.Icc 1 n, a k| ≤ 3 * Real.sqrt (n : ℝ) := fun n hn => by
    have hrew : (∑ k ∈ Finset.Icc 1 n, a k) = (∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (n : ℝ) := by
      dsimp only [a]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
        nsmul_eq_mul, mul_comm]
    rw [hrew]; exact squarefree_count_approx hn
  have hsplit : (∑ n ∈ Finset.Ioc H (2 * H), (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) +
        ∑ n ∈ Finset.Ioc H (2 * H), a n / (n : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [a]; ring
  rw [hsplit]
  have habel := abel_inv_sq_Ioc (a := a) hH (by omega : H + 1 ≤ 2 * H)
  dsimp only at habel
  have hmain_bd : |(6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) -
      3 / (Real.pi ^ 2 * (H : ℝ))| ≤ 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
    rcases sum_inv_sq_Ioc_bounds hH (by omega : H ≤ 2 * H) with ⟨hlo, hup⟩
    have hdiff : 1 / (H : ℝ) - 1 / ((2 * H : ℕ) : ℝ) = 1 / (2 * (H : ℝ)) := by
      push_cast; field_simp [hH_pos.ne']; ring
    rw [hdiff] at hlo hup
    have h6pi : 0 < 6 / Real.pi ^ 2 ∧ 6 / Real.pi ^ 2 ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_gt_three]
    have heq : (6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) -
        3 / (Real.pi ^ 2 * (H : ℝ)) =
        (6 / Real.pi ^ 2) * ((∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) - 1 / (2 * (H : ℝ))) := by
      field_simp [Real.pi_ne_zero, hH_pos.ne']; ring
    rw [heq, abs_mul, abs_of_pos h6pi.1]
    have habs : |(∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) - 1 / (2 * (H : ℝ))| ≤ 1 / (H : ℝ) ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (H : ℝ) ^ 2 by positivity]⟩
    have hsq_le : (H : ℝ) * Real.sqrt (H : ℝ) ≤ (H : ℝ) ^ 2 := by
      have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        calc Real.sqrt (H : ℝ) ≤ Real.sqrt ((H : ℝ) ^ 2) := Real.sqrt_le_sqrt (by
              have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
              nlinarith)
          _ = (H : ℝ) := Real.sqrt_sq hH_pos.le
      nlinarith
    calc _ ≤ 1 * (1 / (H : ℝ) ^ 2) := mul_le_mul h6pi.2 habs (abs_nonneg _) zero_le_one
      _ = 1 / (H : ℝ) ^ 2 := one_mul _
      _ ≤ 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) := div_le_div_of_nonneg_left zero_le_one hden_pos hsq_le
  have herr_bd : |∑ n ∈ Finset.Ioc H (2 * H), a n / (n : ℝ) ^ 2| ≤ 15 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
    rw [habel]
    have ht1 : |(∑ k ∈ Finset.Icc 1 (2 * H), a k) / ((2 * H : ℕ) : ℝ) ^ 2| ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have h2H_pos' : (0 : ℝ) < ((2 * H : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast (by omega : 0 < 2 * H))
      rw [abs_div, abs_of_pos h2H_pos']
      have h1 := hE (2 * H) (by omega)
      have h2H_pos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * H)
      have hsq2 : Real.sqrt ((2 * H : ℕ) : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
        rw [show ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) by push_cast; rfl, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        nlinarith
      calc _ ≤ (3 * (2 * Real.sqrt (H : ℝ))) / ((2 * H : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (h1.trans (by linarith)) (by positivity)
        _ = (3 / 2 : ℝ) * (Real.sqrt (H : ℝ) / (H : ℝ) ^ 2) := by push_cast; field_simp [hH_pos.ne']
        _ = (3 / 2 : ℝ) / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
            have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', hsqH_pos.ne']; linarith [hsq]
        _ ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := div_le_div_of_nonneg_right (by norm_num) hden_pos.le
    have ht2 : |(∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2| ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have hH1_sq_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (by positivity)
      rw [abs_div, abs_of_pos hH1_sq_pos]
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
      calc _ ≤ (3 * Real.sqrt (H : ℝ)) / (H : ℝ) ^ 2 := by
            refine (div_le_div_of_nonneg_right (hE H hH) (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hH_pos) (by push_cast; nlinarith)
        _ = 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by field_simp [hH_pos.ne', hsqH_pos.ne']; linarith [hsq]
    have ht3 : |∑ n ∈ Finset.Ioc H (2 * H - 1), (∑ k ∈ Finset.Icc 1 n, a k) *
        (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)| ≤ 6 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have hsq2 : Real.sqrt ((2 * H : ℕ) : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
        rw [show ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) by push_cast; rfl, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        nlinarith
      have htel : (∑ n ∈ Finset.Ioc H (2 * H - 1), (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)) =
          1 / ((H + 1 : ℕ) : ℝ) ^ 2 - 1 / ((2 * H : ℕ) : ℝ) ^ 2 := by
        have ht : ∀ w : ℕ, H ≤ w →
            (∑ n ∈ Finset.Ioc H w, (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)) =
            1 / ((H + 1 : ℕ) : ℝ) ^ 2 - 1 / ((w + 1 : ℕ) : ℝ) ^ 2 := fun w hw => by
          induction w, hw using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [show Finset.Ioc H (m + 1) = insert (m + 1) (Finset.Ioc H m) by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ih]; ring
        have := ht (2 * H - 1) (by omega)
        rwa [show 2 * H - 1 + 1 = 2 * H by omega] at this
      calc _ ≤ ∑ n ∈ Finset.Ioc H (2 * H - 1),
              |(∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc H (2 * H - 1),
              (3 * (2 * Real.sqrt (H : ℝ))) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun n hn => by
              rcases Finset.mem_Ioc.mp hn with ⟨hnlo, hnhi⟩
              have hd_nn : 0 ≤ 1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                have := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hn_pos)
                  (by push_cast; nlinarith : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2)
                linarith
              rw [abs_mul, abs_of_nonneg hd_nn]
              refine mul_le_mul_of_nonneg_right ?_ hd_nn
              exact (hE n (by omega)).trans (mul_le_mul_of_nonneg_left
                ((Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ 2 * H))).trans hsq2) (by norm_num))
        _ = (6 * Real.sqrt (H : ℝ)) * (1 / ((H + 1 : ℕ) : ℝ) ^ 2 - 1 / ((2 * H : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.mul_sum, htel]; ring
        _ ≤ (6 * Real.sqrt (H : ℝ)) * (1 / (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              have h1 : 1 / ((H + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (H : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hH_pos) (by push_cast; nlinarith)
              linarith [show (0 : ℝ) ≤ 1 / ((2 * H : ℕ) : ℝ) ^ 2 by positivity]) (by positivity)
        _ = 6 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
            have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', hsqH_pos.ne']; linarith [hsq]
    have htri1 := abs_add_le
      ((∑ k ∈ Finset.Icc 1 (2 * H), a k) / ((2 * H : ℕ) : ℝ) ^ 2 - (∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2)
      (∑ n ∈ Finset.Ioc H (2 * H - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2))
    have htri2 := abs_sub ((∑ k ∈ Finset.Icc 1 (2 * H), a k) / ((2 * H : ℕ) : ℝ) ^ 2)
      ((∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2)
    have : 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) +
        6 / ((H : ℝ) * Real.sqrt (H : ℝ)) ≤ 15 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have := div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 15) hden_pos.le
      have h12 : 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 6 / ((H : ℝ) * Real.sqrt (H : ℝ)) = 12 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
      linarith
    linarith
  have htri := abs_add_le
    ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) - 3 / (Real.pi ^ 2 * (H : ℝ)))
    (∑ n ∈ Finset.Ioc H (2 * H), a n / (n : ℝ) ^ 2)
  have hrew : ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) - 3 / (Real.pi ^ 2 * (H : ℝ))) +
      (∑ n ∈ Finset.Ioc H (2 * H), a n / (n : ℝ) ^ 2) =
      ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H (2 * H), (1 : ℝ) / (n : ℝ) ^ 2) +
        ∑ n ∈ Finset.Ioc H (2 * H), a n / (n : ℝ) ^ 2) - 3 / (Real.pi ^ 2 * (H : ℝ)) := by ring
  rw [hrew] at htri
  have : 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 15 / ((H : ℝ) * Real.sqrt (H : ℝ)) ≤
      30 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
    have := div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 30) hden_pos.le
    have hadd16 : 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 15 / ((H : ℝ) * Real.sqrt (H : ℝ)) = 16 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    linarith
  linarith


private lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma moebius_sq_le_one (n : ℕ) : (μ n : ℝ) ^ 2 ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma tail_inv_sq_abs_le (f : ℕ → ℝ) (hf : ∀ n : ℕ, |f n| ≤ 1) {S : ℕ} (hS : 1 ≤ S) :
    |∑' k : ℕ, f (k + S + 1) / ((k + S + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / (S : ℝ) := by
  have htel : HasSum (fun k : ℕ => 1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ)) (1 / (S : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
      have ha : (0 : ℝ) < ((S + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S + k)
      have hb : ((S + k : ℕ) : ℝ) ≤ ((S + k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one ha hb))]
    have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ))) =
        1 / (S : ℝ) - 1 / ((S + n : ℕ) : ℝ) := fun n => by
      induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    simp_rw [hpart]
    have hadd : Tendsto (fun n : ℕ => S + n) atTop atTop :=
      (funext (fun n => Nat.add_comm S n) ▸ tendsto_add_atTop_nat S)
    have hlim0 : Tendsto (fun n : ℕ => 1 / ((S + n : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hadd)
    simpa using (tendsto_const_nhds (x := 1 / (S : ℝ))).sub hlim0
  have hdom : ∀ k : ℕ, ‖f (k + S + 1) / ((k + S + 1 : ℕ) : ℝ) ^ 2‖ ≤
      1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ) := fun k => by
    have ha : (0 : ℝ) < ((S + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S + k)
    have hb : (0 : ℝ) < ((S + k + 1 : ℕ) : ℝ) := by positivity
    have heq : 1 / ((S + k : ℕ) : ℝ) - 1 / ((S + k + 1 : ℕ) : ℝ) =
        1 / (((S + k : ℕ) : ℝ) * ((S + k + 1 : ℕ) : ℝ)) := by
      field_simp [ha.ne', hb.ne']; push_cast; ring
    have hdenp : (0 : ℝ) < ((k + S + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos (k + S)))
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hdenp]
    have h1 : |f (k + S + 1)| / ((k + S + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + S + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (hf _) (sq_nonneg _)
    have h2 : 1 / ((k + S + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (((S + k : ℕ) : ℝ) * ((S + k + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) (by push_cast; nlinarith)
    exact h1.trans h2
  have hs : Summable (fun k : ℕ => ‖f (k + S + 1) / ((k + S + 1 : ℕ) : ℝ) ^ 2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom htel.summable
  have hle := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hdom htel.summable)
  simpa only [Real.norm_eq_abs, htel.tsum_eq] using hle

private lemma step_dom_inv_three_halves {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
    6 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set sn : ℝ := Real.sqrt (n : ℝ)
  set sn1 : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hsn1_pos : 0 < sn1 := Real.sqrt_pos.mpr hn1_pos
  have hsn_sq : sn * sn = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsn1_sq : sn1 * sn1 = ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn1_pos.le
  have hsn_le : sn ≤ sn1 := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hsn1_le : sn1 ≤ 2 * sn := by
    have h4 : ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith only [h1]
    calc sn1 ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt 4 * sn := Real.sqrt_mul (by norm_num) _
      _ = 2 * sn := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hLHS : sn * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      3 * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
    have heq : 1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2 =
        (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; push_cast; ring
    rw [heq, show sn * ((2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
      sn * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
    have hnum : 2 * (n : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc _ ≤ sn * (3 * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hsn_pos.le) (by positivity)
      _ = 3 * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by field_simp [hn_pos.ne', hn1_pos.ne']
  have hdiff_ge : sn ≤ ((n + 1 : ℕ) : ℝ) * sn1 - (n : ℝ) * sn := by
    have hfact : ((n + 1 : ℕ) : ℝ) * sn1 - (n : ℝ) * sn = (sn1 - sn) * (sn1 ^ 2 + sn1 * sn + sn ^ 2) := by
      have ha : sn ^ 2 = (n : ℝ) := by rw [sq, hsn_sq]
      have hb : sn1 ^ 2 = ((n + 1 : ℕ) : ℝ) := by rw [sq, hsn1_sq]
      rw [← ha, ← hb]; ring
    have hconj : (sn1 - sn) * (sn1 + sn) = 1 := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      nlinarith only [hsn1_sq, hsn_sq, hcast]
    have h3 : 1 / (3 * sn) ≤ sn1 - sn := by
      rw [div_le_iff₀ (by positivity)]
      have : sn1 + sn ≤ 3 * sn := by linarith only [hsn1_le]
      have : 0 ≤ sn1 - sn := sub_nonneg.mpr hsn_le
      nlinarith only [hconj, this, show sn1 + sn ≤ 3 * sn by linarith only [hsn1_le]]
    have h4 : 3 * sn ^ 2 ≤ sn1 ^ 2 + sn1 * sn + sn ^ 2 := by
      nlinarith only [hsn_le, hsn_pos]
    rw [hfact]
    calc sn = (1 / (3 * sn)) * (3 * sn ^ 2) := by field_simp [hsn_pos.ne']
      _ ≤ (sn1 - sn) * (sn1 ^ 2 + sn1 * sn + sn ^ 2) :=
          mul_le_mul h3 h4 (by positivity) (sub_nonneg.mpr hsn_le)
  have hRHS_eq : 1 / ((n : ℝ) * sn) - 1 / (((n + 1 : ℕ) : ℝ) * sn1) =
      (((n + 1 : ℕ) : ℝ) * sn1 - (n : ℝ) * sn) / ((n : ℝ) * sn * (((n + 1 : ℕ) : ℝ) * sn1)) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hsn_pos.ne', hsn1_pos.ne']
  have hden : (n : ℝ) * sn * (((n + 1 : ℕ) : ℝ) * sn1) ≤ 2 * ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
    have hsprod : sn * sn1 ≤ 2 * (n : ℝ) := by
      calc sn * sn1 ≤ sn * (2 * sn) := mul_le_mul_of_nonneg_left hsn1_le hsn_pos.le
        _ = 2 * (sn * sn) := by ring
        _ = 2 * (n : ℝ) := by rw [hsn_sq]
    have hnn : 0 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    calc (n : ℝ) * sn * (((n + 1 : ℕ) : ℝ) * sn1)
        = (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (sn * sn1) := by ring
      _ ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsprod hnn
      _ = 2 * ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by ring
  have hRHS_ge : (1 / 2 : ℝ) * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) ≤
      1 / ((n : ℝ) * sn) - 1 / (((n + 1 : ℕ) : ℝ) * sn1) := by
    rw [hRHS_eq]
    calc (1 / 2 : ℝ) * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ))
        = sn / (2 * ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ))) := by ring
      _ ≤ sn / ((n : ℝ) * sn * (((n + 1 : ℕ) : ℝ) * sn1)) :=
          div_le_div_of_nonneg_left hsn_pos.le (by positivity) hden
      _ ≤ (((n + 1 : ℕ) : ℝ) * sn1 - (n : ℝ) * sn) / ((n : ℝ) * sn * (((n + 1 : ℕ) : ℝ) * sn1)) :=
          div_le_div_of_nonneg_right hdiff_ge (by positivity)
  have h6eq : 6 * ((1 / 2 : ℝ) * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ))) =
      3 * sn / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by ring
  linarith only [hLHS, hRHS_ge, h6eq]

/-- **Full-tail B10 Gram diagonal asymptotic:**
`|∑' k, μ(H + 1 + k)² / (H + 1 + k)² - 6 / (π² H)| ≤ 30 / (H √H)` for all `H ≥ 1`. -/
theorem gram_diag_tail_approx {H : ℕ} (hH : 1 ≤ H) :
    |(∑' k : ℕ, (μ (H + 1 + k) : ℝ) ^ 2 / ((H + 1 + k : ℕ) : ℝ) ^ 2) - 6 / (Real.pi ^ 2 * (H : ℝ))| ≤
      30 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hsqH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
  have hden_pos : 0 < (H : ℝ) * Real.sqrt (H : ℝ) := mul_pos hH_pos hsqH_pos
  let f : ℕ → ℝ := fun k => (μ (H + 1 + k) : ℝ) ^ 2 / ((H + 1 + k : ℕ) : ℝ) ^ 2
  have hpart : ∀ K : ℕ, (∑ k ∈ Finset.range K, f k) =
      ∑ n ∈ Finset.Ioc H (H + K), (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2 := fun K => by
    refine Finset.sum_nbij' (fun k => H + 1 + k) (fun n => n - (H + 1)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n hn; have := Finset.mem_Ioc.mp hn; exact Finset.mem_range.mpr (by omega)
    · intro _ _; omega
    · intro n hn; have := (Finset.mem_Ioc.mp hn).1; omega
    · intro _ _; rfl
  have hsf_summ : Summable f := by
    have hdom := hasSum_inv_sq_eq_pi_sq_div_six.summable.comp_injective
      (fun a b h => by dsimp only at h; omega : Function.Injective (fun k : ℕ => H + k))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
    dsimp only [f, Function.comp_def]
    rw [show H + k + 1 = H + 1 + k by omega]
    exact div_le_div_of_nonneg_right (moebius_sq_le_one _) (by positivity)
  have htend : Tendsto (fun K : ℕ => |∑ k ∈ Finset.range K, f k - 6 / (Real.pi ^ 2 * (H : ℝ))|)
      atTop (nhds |(∑' k : ℕ, f k) - 6 / (Real.pi ^ 2 * (H : ℝ))|) :=
    ((hsf_summ.hasSum.tendsto_sum_nat).sub tendsto_const_nhds).abs
  let a : ℕ → ℝ := fun n => (μ n : ℝ) ^ 2 - 6 / Real.pi ^ 2
  have hE : ∀ n : ℕ, 1 ≤ n → |∑ k ∈ Finset.Icc 1 n, a k| ≤ 3 * Real.sqrt (n : ℝ) := fun n hn => by
    have hrew : (∑ k ∈ Finset.Icc 1 n, a k) = (∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) ^ 2) - (6 / Real.pi ^ 2) * (n : ℝ) := by
      dsimp only [a]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
        nsmul_eq_mul, mul_comm]
    rw [hrew]; exact squarefree_count_approx hn
  have hHsq_ge : (H : ℝ) * Real.sqrt (H : ℝ) ≤ (H : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have : Real.sqrt (H : ℝ) ≤ (H : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith only [h1] : (H : ℝ) ≤ (H : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hH_pos.le)
    nlinarith only [this, hH_pos]
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop (H * H)] with K hK
  rw [hpart K]
  set w := H + K
  have hK1 : 1 ≤ K := le_trans (Nat.mul_pos hH hH) hK
  have hsplit : (∑ n ∈ Finset.Ioc H w, (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) +
        ∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by dsimp only [a]; ring
  rw [hsplit]
  have habel := abel_inv_sq_Ioc (a := a) hH (by omega : H + 1 ≤ w)
  dsimp only at habel
  have hmain_bd : |(6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) -
      6 / (Real.pi ^ 2 * (H : ℝ))| ≤ 2 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
    rcases sum_inv_sq_Ioc_bounds hH (by omega : H ≤ w) with ⟨hlo, hup⟩
    have h6pi1 : 0 < 6 / Real.pi ^ 2 := by positivity
    have h6pi2 : 6 / Real.pi ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith only [Real.pi_gt_three])
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hterm_eq : (6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) -
        6 / (Real.pi ^ 2 * (H : ℝ)) =
        (6 / Real.pi ^ 2) * ((∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) - 1 / (H : ℝ)) := by
      field_simp [Real.pi_ne_zero, hH_pos.ne']
    rw [hterm_eq, abs_mul, abs_of_pos h6pi1]
    have h1 : |(∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) - 1 / (H : ℝ)| ≤ 1 / (w : ℝ) + 1 / (H : ℝ) ^ 2 :=
      abs_le.mpr ⟨by linarith only [hlo],
        by linarith only [hup, show (0 : ℝ) ≤ 1 / (w : ℝ) by positivity, show (0 : ℝ) ≤ 1 / (H : ℝ) ^ 2 by positivity]⟩
    have hHw : (H : ℝ) ^ 2 ≤ (w : ℝ) := by
      have : H ^ 2 ≤ w := by rw [sq]; omega
      exact_mod_cast this
    have h1w : 1 / (w : ℝ) ≤ 1 / (H : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hH_pos) hHw
    have hinvH : 1 / (H : ℝ) ^ 2 ≤ 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one hden_pos hHsq_ge
    calc (6 / Real.pi ^ 2) * |(∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) - 1 / (H : ℝ)|
        ≤ 1 * (1 / (w : ℝ) + 1 / (H : ℝ) ^ 2) := mul_le_mul h6pi2 h1 (abs_nonneg _) zero_le_one
      _ ≤ 2 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
          have : 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) =
              2 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
          linarith only [h1w, hinvH, this]
  have herr_bd : |∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2| ≤ 24 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
    rw [habel]
    have hw_ge : (H : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : H ≤ w)
    have hw_pos : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le hH_pos hw_ge
    have ht1 : |(∑ k ∈ Finset.Icc 1 w, a k) / (w : ℝ) ^ 2| ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have hsqw : Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ) = (w : ℝ) := Real.mul_self_sqrt hw_pos.le
      have hsqw_pos : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hw_pos
      rw [abs_div, abs_of_pos (sq_pos_of_pos hw_pos)]
      calc |∑ k ∈ Finset.Icc 1 w, a k| / (w : ℝ) ^ 2
          ≤ (3 * Real.sqrt (w : ℝ)) / (w : ℝ) ^ 2 := div_le_div_of_nonneg_right (hE w (by omega)) (sq_nonneg _)
        _ = 3 / ((w : ℝ) * Real.sqrt (w : ℝ)) := by field_simp [hw_pos.ne', hsqw_pos.ne']; rw [Real.sq_sqrt hw_pos.le]
        _ ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hden_pos
            (mul_le_mul hw_ge (Real.sqrt_le_sqrt hw_ge) (Real.sqrt_nonneg _) hw_pos.le)
    have ht2 : |(∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2| ≤ 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
      have hH1sq : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [abs_div, abs_of_pos hH1sq]
      calc |∑ k ∈ Finset.Icc 1 H, a k| / ((H + 1 : ℕ) : ℝ) ^ 2
          ≤ (3 * Real.sqrt (H : ℝ)) / ((H + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right (hE H hH) hH1sq.le
        _ ≤ (3 * Real.sqrt (H : ℝ)) / (H : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hH_pos)
            (by push_cast; nlinarith only [hH_pos])
        _ = 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by field_simp [hH_pos.ne', hsqH_pos.ne']; rw [Real.sq_sqrt hH_pos.le]
    have ht3 : |∑ n ∈ Finset.Ioc H (w - 1), (∑ k ∈ Finset.Icc 1 n, a k) *
        (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)| ≤ 18 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
      have htel : ∀ u : ℕ, H ≤ u →
          (∑ n ∈ Finset.Ioc H u,
            (1 / ((n : ℝ) * Real.sqrt (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)))) =
          1 / (((H + 1 : ℕ) : ℝ) * Real.sqrt ((H + 1 : ℕ) : ℝ)) -
            1 / (((u + 1 : ℕ) : ℝ) * Real.sqrt ((u + 1 : ℕ) : ℝ)) := fun u hu => by
        induction u, hu using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Finset.Ioc H (m + 1) = insert (m + 1) (Finset.Ioc H m) by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih]; ring
      have htelw := htel (w - 1) (by omega)
      rw [show w - 1 + 1 = w by omega] at htelw
      calc |∑ n ∈ Finset.Ioc H (w - 1), (∑ k ∈ Finset.Icc 1 n, a k) *
              (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)|
          ≤ ∑ n ∈ Finset.Ioc H (w - 1),
              |(∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc H (w - 1),
              18 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun n hn => by
              have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hd_nn : 0 ≤ 1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
                sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hn_pos)
                  (by push_cast; nlinarith only [hn_pos]))
              rw [abs_mul, abs_of_nonneg hd_nn]
              have h1 := mul_le_mul_of_nonneg_right (hE n hn1) hd_nn
              have h2 := step_dom_inv_three_halves hn1
              linarith only [h1, h2]
        _ = 18 * (1 / (((H + 1 : ℕ) : ℝ) * Real.sqrt ((H + 1 : ℕ) : ℝ)) - 1 / ((w : ℝ) * Real.sqrt (w : ℝ))) := by
            rw [← Finset.mul_sum, htelw]
        _ ≤ 18 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by
            have h1 : 1 / (((H + 1 : ℕ) : ℝ) * Real.sqrt ((H + 1 : ℕ) : ℝ)) ≤ 1 / ((H : ℝ) * Real.sqrt (H : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one hden_pos
                (mul_le_mul (by push_cast; linarith only []) (Real.sqrt_le_sqrt (by push_cast; linarith only []))
                  (Real.sqrt_nonneg _) (by positivity))
            have h2 : 0 ≤ 1 / ((w : ℝ) * Real.sqrt (w : ℝ)) := by positivity
            have h3 : 18 * (1 / ((H : ℝ) * Real.sqrt (H : ℝ))) = 18 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
            linarith only [h1, h2, h3]
    have htri1 := abs_add_le
      ((∑ k ∈ Finset.Icc 1 w, a k) / (w : ℝ) ^ 2 - (∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2)
      (∑ n ∈ Finset.Ioc H (w - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℝ) ^ 2 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2))
    have htri2 := abs_sub ((∑ k ∈ Finset.Icc 1 w, a k) / (w : ℝ) ^ 2)
      ((∑ k ∈ Finset.Icc 1 H, a k) / ((H + 1 : ℕ) : ℝ) ^ 2)
    have hsum24 : 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 3 / ((H : ℝ) * Real.sqrt (H : ℝ)) +
        18 / ((H : ℝ) * Real.sqrt (H : ℝ)) = 24 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    linarith only [htri1, htri2, ht1, ht2, ht3, hsum24]
  have htri := abs_add_le
    ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) - 6 / (Real.pi ^ 2 * (H : ℝ)))
    (∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2)
  have hrew : ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) - 6 / (Real.pi ^ 2 * (H : ℝ))) +
      (∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2) =
      ((6 / Real.pi ^ 2) * (∑ n ∈ Finset.Ioc H w, (1 : ℝ) / (n : ℝ) ^ 2) +
        ∑ n ∈ Finset.Ioc H w, a n / (n : ℝ) ^ 2) - 6 / (Real.pi ^ 2 * (H : ℝ)) := by ring
  rw [hrew] at htri
  have h26 : 2 / ((H : ℝ) * Real.sqrt (H : ℝ)) + 24 / ((H : ℝ) * Real.sqrt (H : ℝ)) =
      26 / ((H : ℝ) * Real.sqrt (H : ℝ)) := by ring
  have hle30 := div_le_div_of_nonneg_right (by norm_num : (26 : ℝ) ≤ 30) hden_pos.le
  linarith only [htri, hmain_bd, herr_bd, h26, hle30]

/-- Exact squarefree double-density constant identity (`README.md` `PAPER_ONLY` item #2):
`(1 / 2) * (6 / π²)² * log²(25 / 16) = (18 / π⁴) * log²(25 / 16)`. -/
theorem squarefree_double_density_constant :
    (1 / 2 : ℝ) * (6 / Real.pi ^ 2) ^ 2 * Real.log (25 / 16 : ℝ) ^ 2 =
      (18 / Real.pi ^ 4) * Real.log (25 / 16 : ℝ) ^ 2 := by
  ring

/-- Fixed-`P` squarefree density constant `ρ_P = (6 / π²) * ∏_{p ∈ P} p / (p + 1)`. -/
noncomputable def rhoP (P : Finset ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ∏ p ∈ P, (p : ℝ) / ((p : ℝ) + 1)

theorem rhoP_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 < rhoP P := by
  unfold rhoP
  refine mul_pos (by positivity) (Finset.prod_pos fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
  exact div_pos (by linarith) (by linarith)

theorem rhoP_lower_product_identity (P : Finset ℕ) :
    rhoP P ^ 2 * Real.log (21 / 20 : ℝ) ^ 2 =
      (6 / Real.pi ^ 2) ^ 2 * (∏ p ∈ P, ((p : ℝ) / ((p : ℝ) + 1)) ^ 2) * Real.log (21 / 20 : ℝ) ^ 2 := by
  unfold rhoP; rw [mul_pow, Finset.prod_pow]

/-- Exact finite-prime Euler factor for `∑_{(k, Q) = 1} μ(k) / k²`. -/
theorem hasSum_moebius_coprime_div_sq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    HasSum (fun k : ℕ => if Nat.Coprime (k + 1) (∏ p ∈ P, p) then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0)
      ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using hasSum_moebius_div_sq
  | @insert p s hp_not_mem ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hih := ih hsP
    set Q := ∏ q ∈ s, q
    have hp_cop_Q : Nat.Coprime p Q :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hsP q hq)).mpr (fun heq => hp_not_mem (heq ▸ hq))
    have hprod_eq : ∏ q ∈ insert p s, q = p * Q := Finset.prod_insert hp_not_mem
    let f : ℕ → ℝ := fun k => if Nat.Coprime (k + 1) (p * Q) then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0
    let g : ℕ → ℝ := fun k => if Nat.Coprime (k + 1) Q ∧ p ∣ (k + 1) then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0
    have hsumm_ite : ∀ (R : ℕ → Prop) [DecidablePred R],
        Summable (fun k : ℕ => if R k then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) := fun R _ =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
        split_ifs
        · rw [abs_div, abs_of_pos (sq_pos_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))]
          exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (sq_nonneg _)
        · rw [abs_zero]; positivity) hasSum_inv_sq_eq_pi_sq_div_six.summable)
    have hf_summ : Summable f := hsumm_ite _
    have hg_summ : Summable g := hsumm_ite _
    have hadd : ∀ k : ℕ,
        (if Nat.Coprime (k + 1) Q then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) = f k + g k := fun k => by
      dsimp only [f, g]
      have hiff : Nat.Coprime (k + 1) (p * Q) ↔ Nat.Coprime (k + 1) Q ∧ ¬ p ∣ (k + 1) := by
        rw [Nat.coprime_mul_iff_right, and_comm, Nat.coprime_comm (m := p) (n := k + 1), hp.coprime_iff_not_dvd]
      by_cases h1 : Nat.Coprime (k + 1) Q <;> by_cases h2 : p ∣ (k + 1) <;> simp [hiff, h1, h2]
    have htsum_eq : (∑' k : ℕ, (if Nat.Coprime (k + 1) Q then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0)) =
        (∑' k : ℕ, f k) + (∑' k : ℕ, g k) := by
      have hadd_f : (fun k : ℕ => if Nat.Coprime (k + 1) Q then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) = fun k => f k + g k := funext hadd
      rw [hadd_f, hf_summ.tsum_add hg_summ]
    let ι : ℕ → ℕ := fun m => p * (m + 1) - 1
    have hι_inj : Function.Injective ι := fun a b h => by
      have ha : 1 ≤ p * (a + 1) := Nat.mul_pos hp.pos (Nat.succ_pos a)
      have hb : 1 ≤ p * (b + 1) := Nat.mul_pos hp.pos (Nat.succ_pos b)
      have hmul : p * (a + 1) = p * (b + 1) := by dsimp only [ι] at h; omega
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hp.pos hmul)
    have hsupp : ∀ k : ℕ, k ∉ Set.range ι → g k = 0 := fun k hk => by
      dsimp only [g]
      refine ite_eq_right fun ⟨_, hdvd⟩ => ?_
      rcases hdvd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have : m = 0 := by omega
        subst this; simp at hm
      exact hk ⟨m - 1, by dsimp only [ι]; rw [show m - 1 + 1 = m by omega, ← hm]; omega⟩
    have hg_reindex : (∑' k : ℕ, g k) = -(1 / (p : ℝ) ^ 2) * ∑' m : ℕ, f m := by
      have heq_sum : (∑' m : ℕ, g (ι m)) = ∑' k : ℕ, g k :=
        hι_inj.tsum_eq (fun k hk => by
          by_contra hnr; exact hk (hsupp k hnr))
      rw [← heq_sum, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have hval : ι m + 1 = p * (m + 1) := Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos m))
      dsimp only [g, f]; rw [hval]
      have hcop_iff : Nat.Coprime (p * (m + 1)) Q ↔ Nat.Coprime (m + 1) Q := by
        rw [Nat.coprime_mul_iff_left]; exact and_iff_right hp_cop_Q
      by_cases hpd : p ∣ (m + 1)
      · have hnot_sf : ¬ Squarefree (p * (m + 1)) := by
          rcases hpd with ⟨t, ht⟩; rw [ht, show p * (p * t) = p * p * t by ring]
          intro hsf; exact hp.not_isUnit (hsf p (dvd_mul_right _ _))
        have hnot_cop : ¬ Nat.Coprime (m + 1) (p * Q) := fun h =>
          (hp.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_right.mp h).1.symm)) hpd
        rw [ite_eq_right hnot_cop, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]; simp
      · have hcop_p : Nat.Coprime p (m + 1) := hp.coprime_iff_not_dvd.mpr hpd
        have hcop_pq : Nat.Coprime (m + 1) (p * Q) ↔ Nat.Coprime (m + 1) Q := by
          rw [Nat.coprime_mul_iff_right]; exact and_iff_right hcop_p.symm
        by_cases hq : Nat.Coprime (m + 1) Q
        · rw [ite_eq_left ⟨hcop_iff.mpr hq, dvd_mul_right p _⟩, ite_eq_left (hcop_pq.mpr hq),
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_p,
              ArithmeticFunction.moebius_apply_prime hp]
          push_cast; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
        · rw [ite_eq_right (fun h => hq (hcop_iff.mp h.1)), ite_eq_right (fun h => hq (hcop_pq.mp h)), mul_zero]
    have hp_factor_ne : (1 - 1 / (p : ℝ) ^ 2) ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith only [hp2])
      linarith only [this]
    have htsum_val : (∑' k : ℕ, f k) = (6 / Real.pi ^ 2) * ∏ q ∈ insert p s, (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by
      rw [hih.tsum_eq, hg_reindex] at htsum_eq
      rw [Finset.prod_insert hp_not_mem]
      have hfac : (1 - 1 / (p : ℝ) ^ 2) * (∑' k : ℕ, f k) = (6 / Real.pi ^ 2) * ∏ q ∈ s, (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by
        linarith only [htsum_eq]
      field_simp [hp_factor_ne] at hfac ⊢
      linarith only [hfac]
    have hf_eq : (fun k : ℕ => if Nat.Coprime (k + 1) (∏ q ∈ insert p s, q) then
        (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) = f := by
      ext k; simp only [f, hprod_eq]
    rw [hf_eq, ← htsum_val]; exact hf_summ.hasSum

private lemma totient_div_eq_sum_moebius (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    let Q := ∏ p ∈ P, p
    (Nat.totient Q : ℝ) / (Q : ℝ) = ∑ d ∈ Q.divisors, (μ d : ℝ) / (d : ℝ) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set Q := ∏ q ∈ s, q
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => (hsP q hq).pos
    have hp_cop : Nat.Coprime p Q :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hsP q hq)).mpr (fun h => hps (h ▸ hq))
    have hprod_eq : ∏ q ∈ insert p s, q = p * Q := Finset.prod_insert hps
    have hdivs : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨e, rfl⟩
          right; exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hQ_pos.ne'⟩, rfl⟩
        · left; exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hQ_pos.ne'⟩
      · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
        · exact ⟨hd.trans (dvd_mul_left Q p), (Nat.mul_pos hp.pos hQ_pos).ne'⟩
        · exact ⟨Nat.mul_dvd_mul_left p he, (Nat.mul_pos hp.pos hQ_pos).ne'⟩
    have hdisj : Disjoint Q.divisors (Q.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨e, _, rfl⟩
      exact (hp.coprime_iff_not_dvd.mp hp_cop) ((dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd1))
    dsimp only; rw [hprod_eq, Nat.totient_mul hp_cop, Nat.totient_prime hp, hdivs,
      Finset.sum_union hdisj, Finset.sum_image (fun a b _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hsum2 : (∑ e ∈ Q.divisors, (μ (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) =
        -(1 / (p : ℝ)) * ∑ e ∈ Q.divisors, (μ e : ℝ) / (e : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he => ?_
      have hcop_pe : Nat.Coprime p e := hp_cop.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pe,
          ArithmeticFunction.moebius_apply_prime hp]
      push_cast; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
    rw [hsum2, show (∑ d ∈ Q.divisors, (μ d : ℝ) / (d : ℝ)) +
        -(1 / (p : ℝ)) * ∑ e ∈ Q.divisors, (μ e : ℝ) / (e : ℝ) =
        (1 - 1 / (p : ℝ)) * ∑ d ∈ Q.divisors, (μ d : ℝ) / (d : ℝ) by ring, ← ih hsP]
    push_cast; rw [mul_div_mul_comm]
    congr 1; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
    have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by have := hp.one_le; omega : p - 1 + 1 = p)
    have hp_sub : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by linarith only [hp1]
    rw [hp_sub]

private lemma totient_div_eq_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (Nat.totient (∏ p ∈ P, p) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) = ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hsP q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, Finset.prod_insert hps]
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hsP]
    congr 1; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
    have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by have := hp.one_le; omega : p - 1 + 1 = p)
    have hp_sub : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by linarith only [hp1]
    rw [hp_sub]

/-- **Coprime squarefree counting asymptotic:**
for any finite set of primes `P` and `Q = ∏_{p ∈ P} p`,
`|∑_{n=1, (n, Q)=1}^N μ(n)² - ρ_P * N| ≤ 4 * Q.divisors.card * √N` for all `N ≥ 1`. -/
theorem coprime_squarefree_count_approx (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    let Q := ∏ p ∈ P, p
    |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), (μ n : ℝ) ^ 2) - rhoP P * (N : ℝ)| ≤
      4 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by
  intro Q
  have hQ_pos : 1 ≤ Q := Finset.prod_pos fun p hp => (hP p hp).pos
  set S := Nat.sqrt N
  have hS_pos : 1 ≤ S := Nat.le_sqrt.mpr (by omega)
  have hS_le : (S : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq : (S : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (show S ^ 2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
    exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  have hcop_count : ∀ M : ℕ,
      |(((Finset.Icc 1 M).filter (fun m => Nat.Coprime m Q)).card : ℝ) -
        ((Nat.totient Q : ℝ) / (Q : ℝ)) * (M : ℝ)| ≤ (Q.divisors.card : ℝ) := fun M => by
    have hind : ∀ m : ℕ, 1 ≤ m →
        (if Nat.Coprime m Q then (1 : ℝ) else 0) = ∑ d ∈ Q.divisors, if d ∣ m then (μ d : ℝ) else 0 := fun m _ => by
      have hgpos : Nat.gcd m Q ≠ 0 := (Nat.gcd_pos_of_pos_right m hQ_pos).ne'
      have hsub : (∑ d ∈ Q.divisors, if d ∣ m then (μ d : ℝ) else 0) =
          ∑ d ∈ (Nat.gcd m Q).divisors, (μ d : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨fun ⟨⟨hdQ, _⟩, hdm⟩ => ⟨Nat.dvd_gcd hdm hdQ, hgpos⟩,
            fun ⟨hd, _⟩ => ⟨⟨hd.trans (Nat.gcd_dvd_right m Q), (by omega : Q ≠ 0)⟩, hd.trans (Nat.gcd_dvd_left m Q)⟩⟩)
          fun _ _ => rfl
      rw [hsub]
      have hq := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m Q)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
          Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hq
      have h1 : (∑ k ∈ (Nat.gcd m Q).divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd m Q / k)) =
          ∑ k ∈ (Nat.gcd m Q).divisors, μ k := Finset.sum_congr rfl fun k hk => by
        have hdiv : Nat.gcd m Q / k ≠ 0 := fun h0 => hgpos (by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk); rw [h0, mul_zero] at this; exact this.symm)
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv]
      rw [h1] at hq
      have hcast : (∑ d ∈ (Nat.gcd m Q).divisors, (μ d : ℝ)) = if Nat.gcd m Q = 1 then 1 else 0 := by exact_mod_cast hq
      exact hcast.symm
    have hcard_eq : (((Finset.Icc 1 M).filter (fun m => Nat.Coprime m Q)).card : ℝ) =
        ∑ d ∈ Q.divisors, (μ d : ℝ) * ((M / d : ℕ) : ℝ) := by
      calc _ = ∑ m ∈ Finset.Icc 1 M, if Nat.Coprime m Q then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Q.divisors, if d ∣ m then (μ d : ℝ) else 0 :=
            Finset.sum_congr rfl fun m hm => hind m (Finset.mem_Icc.mp hm).1
        _ = ∑ d ∈ Q.divisors, ∑ m ∈ Finset.Icc 1 M, if d ∣ m then (μ d : ℝ) else 0 := Finset.sum_comm
        _ = ∑ d ∈ Q.divisors, (μ d : ℝ) * ((M / d : ℕ) : ℝ) := Finset.sum_congr rfl fun d hd => by
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1; exact_mod_cast (by
              have hset : (Finset.Icc 1 M).filter (fun m => d ∣ m) =
                  (Finset.Icc 1 (M / d)).image (fun k => d * k) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
                constructor
                · rintro ⟨⟨hm1, hmM⟩, ⟨k, rfl⟩⟩
                  exact ⟨k, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
                · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
                  exact ⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hd_pos).mp hk2; linarith⟩, dvd_mul_right _ _⟩
              rw [hset, Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hd_pos h]; simp :
              ((Finset.Icc 1 M).filter (fun m => d ∣ m)).card = M / d)
    rw [hcard_eq, totient_div_eq_sum_moebius P hP, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ d ∈ Q.divisors, |(μ d : ℝ) * ((M / d : ℕ) : ℝ) - (μ d : ℝ) / (d : ℝ) * (M : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Q.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd => by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
          have hfl : ((M / d : ℕ) : ℝ) = (⌊(M : ℝ) / (d : ℝ)⌋₊ : ℝ) := by
            congr 1; rw [Nat.floor_div_natCast, Nat.floor_natCast]
          have hfr : |(⌊(M : ℝ) / (d : ℝ)⌋₊ : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((M : ℝ) / (d : ℝ))],
              by linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg M) hd_pos.le)]⟩
          rw [show (μ d : ℝ) * ((M / d : ℕ) : ℝ) - (μ d : ℝ) / (d : ℝ) * (M : ℝ) =
              (μ d : ℝ) * ((⌊(M : ℝ) / (d : ℝ)⌋₊ : ℝ) - (M : ℝ) / (d : ℝ)) by rw [hfl]; ring, abs_mul]
          exact (mul_le_mul (abs_moebius_le_one d) hfr (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (Q.divisors.card : ℝ) := by simp
  have hrho_eq : rhoP P = ((Nat.totient Q : ℝ) / (Q : ℝ)) *
      ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
    rw [totient_div_eq_prod_primes P hP]; unfold rhoP
    rw [mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hp2]
    rw [show 1 - 1 / (p : ℝ) ^ 2 = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 by field_simp [show (p : ℝ) ≠ 0 by linarith], inv_div]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) + 1 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith, hne]; ring
  have hswap : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), (μ n : ℝ) ^ 2) =
      ∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
        (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ) := by
    calc _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q),
            ∑ k ∈ Finset.Icc 1 S, if k ^ 2 ∣ n then (μ k : ℝ) else 0 :=
          Finset.sum_congr rfl fun n hn => by
            rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hn1, hnN⟩
            rw [moebius_sq_eq_sum_sq_divisors hn1]
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt hnN)) fun d hd hnd => ?_
            have hgt : Nat.sqrt n < d := by simp only [Finset.mem_Icc, not_and, not_le] at hnd; exact hnd (Finset.mem_Icc.mp hd).1
            have hndvd : ¬ d ^ 2 ∣ n := fun hdd => by
              have := Nat.le_of_dvd hn1 hdd; have := Nat.le_sqrt.mpr (by nlinarith : d * d ≤ n); omega
            simp [hndvd]
      _ = ∑ k ∈ Finset.Icc 1 S, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q),
            if k ^ 2 ∣ n then (μ k : ℝ) else 0 := Finset.sum_comm
      _ = ∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
            (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 S) (fun k => Nat.Coprime k Q)]
          have hzero : (∑ k ∈ (Finset.Icc 1 S).filter (fun k => ¬ Nat.Coprime k Q),
              ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q),
                if k ^ 2 ∣ n then (μ k : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun n hn => by
              have hnk : ¬ k ^ 2 ∣ n := fun hd => (Finset.mem_filter.mp hk).2
                ((Finset.mem_filter.mp hn).2.coprime_dvd_left (dvd_trans (dvd_pow_self k (by norm_num)) hd))
              simp [hnk]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          rcases Finset.mem_filter.mp hk with ⟨hkI, hkC⟩
          have hk2_pos : 0 < k ^ 2 := pow_pos (Finset.mem_Icc.mp hkI).1 2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1; exact_mod_cast (by
            have hset : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).filter (fun n => k ^ 2 ∣ n) =
                ((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).image (fun m => k ^ 2 * m) := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨⟨hn1, hnN⟩, hcn⟩, ⟨m, rfl⟩⟩
                exact ⟨m, ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hk2_pos).mpr (by linarith)⟩,
                  hcn.coprime_dvd_left (dvd_mul_left m _)⟩, rfl⟩
              · rintro ⟨m, ⟨⟨hm1, hm2⟩, hcm⟩, rfl⟩
                exact ⟨⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hk2_pos).mp hm2; linarith⟩,
                  (hkC.pow_left 2).mul_left hcm⟩, dvd_mul_right _ _⟩
            rw [hset, Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hk2_pos h] :
            (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).filter (fun n => k ^ 2 ∣ n)).card =
            ((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card)
  rw [hswap, hrho_eq]
  set phiR := (Nat.totient Q : ℝ) / (Q : ℝ)
  have hphiR_nn : 0 ≤ phiR := by positivity
  have hphiR_le1 : phiR ≤ 1 := (div_le_one (by exact_mod_cast hQ_pos)).mpr (by exact_mod_cast Nat.totient_le Q)
  set sumS := ∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) / (k : ℝ) ^ 2
  have hdiv_ge1 : (1 : ℝ) ≤ (Q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have h1 : |(∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
        (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ)) -
      phiR * (N : ℝ) * sumS| ≤ 2 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by
    have hrhs : phiR * (N : ℝ) * sumS =
        ∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) * (phiR * ((N : ℝ) / (k : ℝ) ^ 2)) := by
      dsimp only [sumS]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrhs, ← Finset.sum_sub_distrib]
    have hcard_le : ((Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q)).card ≤ S :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
            |(μ k : ℝ) * ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ) -
              phiR * ((N : ℝ) / (k : ℝ) ^ 2))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [mul_sub])
      _ ≤ ∑ _k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q), (2 * (Q.divisors.card : ℝ)) :=
          Finset.sum_le_sum fun k hk => by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
            have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast pow_pos hk1 2
            have hfl : ((N / k ^ 2 : ℕ) : ℝ) = (⌊(N : ℝ) / (k : ℝ) ^ 2⌋₊ : ℝ) := by
              congr 1; rw [show (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_div_natCast, Nat.floor_natCast]
            have hfr : |phiR * ((N / k ^ 2 : ℕ) : ℝ) - phiR * ((N : ℝ) / (k : ℝ) ^ 2)| ≤ 1 := by
              rw [← mul_sub, abs_mul, abs_of_nonneg hphiR_nn]
              have hdiff : |((N / k ^ 2 : ℕ) : ℝ) - (N : ℝ) / (k : ℝ) ^ 2| ≤ 1 := by
                rw [hfl]; exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((N : ℝ) / (k : ℝ) ^ 2)],
                  by linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hk2.le)]⟩
              exact (mul_le_mul hphiR_le1 hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hc := hcop_count (N / k ^ 2)
            have htri := abs_add_le
              ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ) - phiR * ((N / k ^ 2 : ℕ) : ℝ))
              (phiR * ((N / k ^ 2 : ℕ) : ℝ) - phiR * ((N : ℝ) / (k : ℝ) ^ 2))
            have hcomb : |(((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ) -
                phiR * ((N : ℝ) / (k : ℝ) ^ 2)| ≤ 2 * (Q.divisors.card : ℝ) := by rw [sub_add_sub_cancel] at htri; linarith only [hc, hfr, htri, hdiv_ge1]
            rw [abs_mul]
            exact (mul_le_mul (abs_moebius_le_one k) hcomb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (((Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q)).card : ℝ) * (2 * (Q.divisors.card : ℝ)) := by simp
      _ ≤ (S : ℝ) * (2 * (Q.divisors.card : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ 2 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by nlinarith only [hS_le, mul_nonneg (Nat.cast_nonneg Q.divisors.card) (Real.sqrt_nonneg (N : ℝ))]
  have h2 : |phiR * (N : ℝ) * sumS - phiR * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * (N : ℝ)| ≤
      2 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by
    have htail_eq := (hasSum_nat_add_iff' S).mpr (hasSum_moebius_coprime_div_sq P hP)
    have hsum_eq : (∑ k ∈ Finset.range S, if Nat.Coprime (k + 1) Q then (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) = sumS := by
      dsimp only [sumS]; rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hr, hc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, hc⟩
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hi, hc⟩; rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [show k - 1 + 1 = k by omega]⟩
      · intro _ _; omega
      · intro k hk; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega
      · intro _ _; rfl
    rw [hsum_eq] at htail_eq
    have htail_le : |(6 / Real.pi ^ 2) * (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) - sumS| ≤ 1 / (S : ℝ) := by
      rw [← htail_eq.tsum_eq]
      exact tail_inv_sq_abs_le (fun n => if Nat.Coprime n Q then (μ n : ℝ) else 0)
        (fun n => by split_ifs; exact abs_moebius_le_one n; norm_num) hS_pos
        |> (by
          have heq : (fun k : ℕ => (if Nat.Coprime (k + S + 1) Q then (μ (k + S + 1) : ℝ) / ((k + S + 1 : ℕ) : ℝ) ^ 2 else 0)) =
              fun k : ℕ => (if Nat.Coprime (k + S + 1) Q then (μ (k + S + 1) : ℝ) else 0) / ((k + S + 1 : ℕ) : ℝ) ^ 2 := by
            ext k; split_ifs <;> ring
          rw [heq]; exact ·)
    have hN_div_S : (N : ℝ) / (S : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hS1 : (N : ℝ) ≤ ((S + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (show N ≤ (S + 1) ^ 2 by rw [sq]; exact (Nat.lt_succ_sqrt N).le)
      have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
      have hS1_le : ((S + 1 : ℕ) : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ 2 * S)
      have hsq : Real.sqrt (N : ℝ) ≤ ((S + 1 : ℕ) : ℝ) :=
        (Real.sqrt_le_sqrt hS1).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
      rw [div_le_iff₀ hS_posR]
      calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (N : ℝ) * (2 * (S : ℝ)) := mul_le_mul_of_nonneg_left (hsq.trans hS1_le) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (N : ℝ) * (S : ℝ) := by ring
    have hfac : phiR * (N : ℝ) * sumS - phiR * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * (N : ℝ) =
        -(phiR * (N : ℝ) * ((6 / Real.pi ^ 2) * (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) - sumS)) := by ring
    rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_nonneg hphiR_nn, abs_of_nonneg (Nat.cast_nonneg _)]
    calc phiR * (N : ℝ) * |(6 / Real.pi ^ 2) * (∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) - sumS|
        ≤ 1 * (N : ℝ) * (1 / (S : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_right hphiR_le1 (Nat.cast_nonneg _)) htail_le (abs_nonneg _) (by positivity)
      _ = (N : ℝ) / (S : ℝ) := by ring
      _ ≤ 2 * Real.sqrt (N : ℝ) := hN_div_S
      _ ≤ 2 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := by nlinarith only [hdiv_ge1, Real.sqrt_nonneg (N : ℝ)]
  have htri := abs_add_le
    ((∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
      (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ)) - phiR * (N : ℝ) * sumS)
    (phiR * (N : ℝ) * sumS - phiR * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * (N : ℝ))
  have heq : ((∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
      (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ)) - phiR * (N : ℝ) * sumS) +
    (phiR * (N : ℝ) * sumS - phiR * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * (N : ℝ)) =
    (∑ k ∈ (Finset.Icc 1 S).filter (fun k => Nat.Coprime k Q),
      (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => Nat.Coprime m Q)).card : ℝ)) -
    phiR * ((6 / Real.pi ^ 2) * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * (N : ℝ) := by ring
  rw [heq] at htri; linarith only [htri, h1, h2]

/-- Logarithmic coprime squarefree sum over `[a * H, b * H)`. -/
noncomputable def coprimeSfLogSum (P : Finset ℕ) (a b H : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊b * H⌋₊).filter (fun n => Nat.Coprime n (∏ p ∈ P, p) ∧ a * H ≤ (n : ℝ) ∧ (n : ℝ) < b * H),
    (μ n : ℝ) ^ 2 / (n : ℝ)

private lemma abel_inv_Ioc {a : ℕ → ℝ} {u v : ℕ} (hu : 1 ≤ u) (hv : u + 1 ≤ v) :
    let E : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    (∑ n ∈ Finset.Ioc u v, a n / (n : ℝ)) =
      E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
  intro E
  induction v, hv using Nat.le_induction with
  | base =>
    rw [show Finset.Ioc u (u + 1) = {u + 1} by ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega,
        show Finset.Ioc u (u + 1 - 1) = ∅ by ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega,
        Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hst : E (u + 1) = E u + a (u + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]; ring
    rw [hst]; ring
  | succ m hm ih =>
    rw [show Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih,
        show Finset.Ioc u (m + 1 - 1) = insert m (Finset.Ioc u (m - 1)) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and, not_le]; intro _; omega)]
    have hst : E (m + 1) = E m + a (m + 1) := by
      dsimp only [E]
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]; ring
    rw [hst]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']; ring

private lemma harm_Ioc_log_bounds {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) ≤ (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) ∧
    (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) ≤ Real.log ((v : ℝ) / (u : ℝ)) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog1 : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
      have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hm1_pos.ne']; push_cast; ring
      linarith only [h1, h2]
    have hlog2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        field_simp [hm1_pos.ne']; push_cast; ring
      linarith only [h1, h2]
    constructor
    · have hsp : Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) =
          Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (div_pos hm2_pos hm1_pos).ne' (div_pos hm1_pos (by positivity)).ne']
        congr 1; field_simp [hm1_pos.ne']
      linarith only [ih.1, hlog1, hsp]
    · have hsp : Real.log (((m + 1 : ℕ) : ℝ) / (u : ℝ)) =
          Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) + Real.log ((m : ℝ) / (u : ℝ)) := by
        rw [← Real.log_mul (div_pos hm1_pos hm_pos).ne' (div_pos hm_pos hu_pos).ne']
        congr 1; field_simp [hm_pos.ne']
      linarith only [ih.2, hlog2, hsp]

private lemma step_dom_inv_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
    3 * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set sn : ℝ := Real.sqrt (n : ℝ); set sn1 : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn_pos
  have hsn1_pos : 0 < sn1 := Real.sqrt_pos.mpr hn1_pos
  have hsn_sq : sn * sn = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsn1_sq : sn1 * sn1 = ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn1_pos.le
  have hsn_le : sn ≤ sn1 := Real.sqrt_le_sqrt (by push_cast; linarith only [])
  have hsum_pos : 0 < sn1 + sn := by positivity
  have hconj : (sn1 - sn) * (sn1 + sn) = 1 := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    nlinarith only [hsn1_sq, hsn_sq, hcast]
  have hl : sn * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) = 1 / (sn * ((n + 1 : ℕ) : ℝ)) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hsn_pos.ne']; rw [show sn ^ 2 = (n : ℝ) by rw [sq, hsn_sq]]; push_cast; ring
  have hr : 1 / sn - 1 / sn1 = 1 / (sn * sn1 * (sn1 + sn)) := by
    field_simp [hsn_pos.ne', hsn1_pos.ne', hsum_pos.ne']; linarith only [hconj]
  rw [hl, hr, mul_one_div]
  have hd : sn * sn1 * (sn1 + sn) ≤ 3 * (sn * ((n + 1 : ℕ) : ℝ)) := by
    have h1 : sn1 * (sn1 + sn) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      have : sn1 * (sn1 + sn) ≤ sn1 * (2 * sn1) := mul_le_mul_of_nonneg_left (by linarith only [hsn_le]) hsn1_pos.le
      rw [show sn1 * (2 * sn1) = 2 * (sn1 * sn1) by ring, hsn1_sq] at this; linarith only [this, hn1_pos]
    calc sn * sn1 * (sn1 + sn) = sn * (sn1 * (sn1 + sn)) := by ring
      _ ≤ sn * (3 * ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hsn_pos.le
      _ = 3 * (sn * ((n + 1 : ℕ) : ℝ)) := by ring
  calc 1 / (sn * ((n + 1 : ℕ) : ℝ)) = 3 / (3 * (sn * ((n + 1 : ℕ) : ℝ))) := by field_simp [hsn_pos.ne', hn1_pos.ne']
    _ ≤ 3 / (sn * sn1 * (sn1 + sn)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

/-- Elementary Abel summation limit: for any finite prime set `P` and `0 < a < b`,
`∑_{aH ≤ n < bH, (n, Q)=1} μ(n)² / n → ρ_P * log (b / a)` as `H → ∞`. -/
theorem coprimeSfLogSum_tendsto (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun H : ℝ => coprimeSfLogSum P a b H) atTop (nhds (rhoP P * Real.log (b / a))) := by
  have hb_pos : 0 < b := lt_trans ha hab
  set Q := ∏ p ∈ P, p
  let f : ℕ → ℝ := fun n => if Nat.Coprime n Q then (μ n : ℝ) ^ 2 else 0
  let g : ℕ → ℝ := fun n => f n - rhoP P
  let E : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, g k
  have hE : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 4 * (Q.divisors.card : ℝ) * Real.sqrt (n : ℝ) := fun n hn => by
    have hrew : E n = (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) ^ 2) - rhoP P * (n : ℝ) := by
      dsimp only [E, g, f]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_comm]
    rw [hrew]; exact coprime_squarefree_count_approx P hP hn
  let C : ℝ := 40 * (Q.divisors.card : ℝ) / Real.sqrt a + 4 * rhoP P / a + 4
  have hbound : ∀ᶠ H : ℝ in atTop, |coprimeSfLogSum P a b H - rhoP P * Real.log (b / a)| ≤ C / Real.sqrt H := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (max (4 / a) (4 / (b - a))))] with H hH
    have hH_ge1 : 1 ≤ H := le_trans (le_max_left 1 _) hH
    have hHa : 4 ≤ a * H := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (le_trans (le_max_left (4 / a) (4 / (b - a))) (le_trans (le_max_right 1 _) hH))
    have hHba : 4 ≤ (b - a) * H := by rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hab)).mp (le_trans (le_max_right (4 / a) (4 / (b - a))) (le_trans (le_max_right 1 _) hH))
    have hH_pos : 0 < H := by linarith only [hH_ge1]
    have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    set u := ⌈a * H⌉₊ - 1
    set v := ⌈b * H⌉₊ - 1
    have hceila_ge : 4 ≤ ⌈a * H⌉₊ := by
      have : (4 : ℝ) ≤ (⌈a * H⌉₊ : ℝ) := hHa.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hceilb_ge : ⌈a * H⌉₊ + 2 ≤ ⌈b * H⌉₊ := by
      have h1 : (⌈a * H⌉₊ : ℝ) < a * H + 1 := Nat.ceil_lt_add_one (by linarith only [hHa])
      have h2 : b * H ≤ (⌈b * H⌉₊ : ℝ) := Nat.le_ceil (b * H)
      have hlt : (⌈a * H⌉₊ : ℝ) + 2 < (⌈b * H⌉₊ : ℝ) := by linarith only [h1, h2, hHba]
      have hltN : ⌈a * H⌉₊ + 2 < ⌈b * H⌉₊ := by exact_mod_cast hlt
      omega
    have hu1 : 1 ≤ u := by omega
    have huv : u + 1 ≤ v := by omega
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hu_cast : (u : ℝ) + 1 = (⌈a * H⌉₊ : ℝ) := by exact_mod_cast (by omega : u + 1 = ⌈a * H⌉₊)
    have hv_cast : (v : ℝ) + 1 = (⌈b * H⌉₊ : ℝ) := by exact_mod_cast (by omega : v + 1 = ⌈b * H⌉₊)
    have hu_lo : a * H / 2 ≤ (u : ℝ) := by linarith only [Nat.le_ceil (a * H), hu_cast, hHa]
    have hv_hi : (v : ℝ) ≤ b * H := by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ b * H), hv_cast]
    have hset_eq : (Finset.Icc 1 ⌊b * H⌋₊).filter (fun n => Nat.Coprime n Q ∧ a * H ≤ (n : ℝ) ∧ (n : ℝ) < b * H) =
        (Finset.Ioc u v).filter (fun n => Nat.Coprime n Q) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨_, hcop, hlo, hhi⟩
        have h1 : ⌈a * H⌉₊ ≤ n := Nat.ceil_le.mpr hlo
        have h2 : n < ⌈b * H⌉₊ := by
          by_contra hge; push Not at hge
          have hnc : (⌈b * H⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          linarith only [Nat.le_ceil (b * H), hnc, hhi]
        exact ⟨⟨by omega, by omega⟩, hcop⟩
      · rintro ⟨⟨hlo, hhi⟩, hcop⟩
        have h1 : a * H ≤ (n : ℝ) := (Nat.le_ceil (a * H)).trans (by exact_mod_cast (by omega : ⌈a * H⌉₊ ≤ n))
        have h2 : (n : ℝ) < b * H := by
          have hltR : (n : ℝ) + 1 ≤ (⌈b * H⌉₊ : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ ⌈b * H⌉₊)
          linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ b * H), hltR]
        exact ⟨⟨by omega, Nat.le_floor h2.le⟩, hcop, h1, h2⟩
    have hsum_eq : coprimeSfLogSum P a b H =
        rhoP P * (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) + ∑ n ∈ Finset.Ioc u v, g n / (n : ℝ) := by
      unfold coprimeSfLogSum; rw [hset_eq, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by dsimp only [g, f]; split_ifs <;> ring
    rw [hsum_eq, abel_inv_Ioc (a := g) hu1 huv]
    have hQnn : (0 : ℝ) ≤ (Q.divisors.card : ℝ) := Nat.cast_nonneg _
    have hEv : |E v / (v : ℝ)| ≤ (4 * (Q.divisors.card : ℝ)) / Real.sqrt (u : ℝ) := by
      have hsqv : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv_pos.le
      have hsqv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
      rw [abs_div, abs_of_pos hv_pos]
      calc |E v| / (v : ℝ) ≤ (4 * (Q.divisors.card : ℝ) * Real.sqrt (v : ℝ)) / (v : ℝ) :=
            div_le_div_of_nonneg_right (hE v (by omega)) hv_pos.le
        _ = 4 * (Q.divisors.card : ℝ) / Real.sqrt (v : ℝ) := by field_simp [hv_pos.ne', hsqv_pos.ne']; rw [Real.sq_sqrt hv_pos.le]
        _ ≤ 4 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hu_pos)
              (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : u ≤ v)))
    have hEu : |E u / ((u + 1 : ℕ) : ℝ)| ≤ (4 * (Q.divisors.card : ℝ)) / Real.sqrt (u : ℝ) := by
      have hsqu : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) := Real.mul_self_sqrt hu_pos.le
      have hsqu_pos : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_pos
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((u + 1 : ℕ) : ℝ))]
      calc |E u| / ((u + 1 : ℕ) : ℝ) ≤ (4 * (Q.divisors.card : ℝ) * Real.sqrt (u : ℝ)) / ((u + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hE u hu1) (by positivity)
        _ ≤ (4 * (Q.divisors.card : ℝ) * Real.sqrt (u : ℝ)) / (u : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hu_pos (by push_cast; linarith only [])
        _ = 4 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) := by field_simp [hu_pos.ne', hsqu_pos.ne']; rw [Real.sq_sqrt hu_pos.le]
    have hsum_bd : |∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
        (12 * (Q.divisors.card : ℝ)) / Real.sqrt (u : ℝ) := by
      have htel : ∀ w : ℕ, u ≤ w →
          (∑ n ∈ Finset.Ioc u w, (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) =
          1 / Real.sqrt ((u + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((w + 1 : ℕ) : ℝ) := fun w hw => by
        induction w, hw using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih]; ring
      have htelv := htel (v - 1) (by omega); rw [show v - 1 + 1 = v by omega] at htelv
      calc _ ≤ ∑ n ∈ Finset.Ioc u (v - 1), |E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc u (v - 1),
              (12 * (Q.divisors.card : ℝ)) * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun n hn => by
              have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hd_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) :=
                sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hn_pos (by push_cast; linarith only []))
              rw [abs_mul, abs_of_nonneg hd_nn]
              have h1 := mul_le_mul_of_nonneg_right (hE n hn1) hd_nn
              have h2 := mul_le_mul_of_nonneg_left (step_dom_inv_sqrt hn1) (by positivity : 0 ≤ 4 * (Q.divisors.card : ℝ))
              linarith only [h1, h2]
        _ = (12 * (Q.divisors.card : ℝ)) * (1 / Real.sqrt ((u + 1 : ℕ) : ℝ) - 1 / Real.sqrt (v : ℝ)) := by
            rw [← Finset.mul_sum, htelv]
        _ ≤ (12 * (Q.divisors.card : ℝ)) / Real.sqrt (u : ℝ) := by
            have h1 : 1 / Real.sqrt ((u + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (u : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hu_pos)
                (Real.sqrt_le_sqrt (by push_cast; linarith only []))
            have h2 : 0 ≤ 1 / Real.sqrt (v : ℝ) := by positivity
            have h3 : (12 * (Q.divisors.card : ℝ)) * (1 / Real.sqrt (u : ℝ)) =
                (12 * (Q.divisors.card : ℝ)) / Real.sqrt (u : ℝ) := by ring
            nlinarith only [h1, h2, h3, hQnn]
    have hsq_u : Real.sqrt a * Real.sqrt H / 2 ≤ Real.sqrt (u : ℝ) := by
      have h1 : a * H / 4 ≤ (u : ℝ) := by linarith only [hu_lo, hHa]
      have h2 := Real.sqrt_le_sqrt h1
      rw [show a * H / 4 = (a * H) / 2 ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num),
          Real.sqrt_mul ha.le] at h2
      exact h2
    have herr_bd : |E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
        (40 * (Q.divisors.card : ℝ) / Real.sqrt a) / Real.sqrt H := by
      have htri1 := abs_add_le (E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ))
        (∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
      have htri2 := abs_sub (E v / (v : ℝ)) (E u / ((u + 1 : ℕ) : ℝ))
      have hsum20 : 4 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) + 4 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) +
          12 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) = 20 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) := by ring
      have htot : 20 * (Q.divisors.card : ℝ) / Real.sqrt (u : ℝ) ≤
          (40 * (Q.divisors.card : ℝ) / Real.sqrt a) / Real.sqrt H := by
        calc _ ≤ 20 * (Q.divisors.card : ℝ) / (Real.sqrt a * Real.sqrt H / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_u
          _ = (40 * (Q.divisors.card : ℝ) / Real.sqrt a) / Real.sqrt H := by
              field_simp [(Real.sqrt_pos.mpr ha).ne', hsqH_pos.ne']; ring
      linarith only [htri1, htri2, hEv, hEu, hsum_bd, hsum20, htot]
    have hmain_bd : |rhoP P * (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) - rhoP P * Real.log (b / a)| ≤
        (4 * rhoP P / a) / Real.sqrt H := by
      have hrho_nn : 0 ≤ rhoP P := (rhoP_pos P hP).le
      rcases harm_Ioc_log_bounds hu1 (by omega : u ≤ v) with ⟨hh_lo, hh_hi⟩
      have hsqH_le_H : Real.sqrt H ≤ H :=
        (Real.sqrt_le_sqrt (by nlinarith only [hH_ge1] : H ≤ H ^ 2)).trans_eq (Real.sqrt_sq hH_pos.le)
      have hinvH : 1 / H ≤ 1 / Real.sqrt H := div_le_div_of_nonneg_left zero_le_one hsqH_pos hsqH_le_H
      have haH_pos : 0 < a * H := mul_pos ha hH_pos
      have hbH_pos : 0 < b * H := mul_pos hb_pos hH_pos
      have hup_log : Real.log ((v : ℝ) / (u : ℝ)) - Real.log (b / a) ≤ 2 / (a * H) := by
        have h1 : Real.log ((v : ℝ) / (u : ℝ)) - Real.log (b / a) = Real.log (((v : ℝ) / (b * H)) * ((a * H) / (u : ℝ))) := by
          rw [← Real.log_div (div_pos hv_pos hu_pos).ne' (div_pos hb_pos ha).ne']
          congr 1; field_simp [ha.ne', hb_pos.ne', hu_pos.ne', hH_pos.ne']
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (mul_pos (div_pos hv_pos hbH_pos) (div_pos haH_pos hu_pos))
        have h3 : (v : ℝ) / (b * H) ≤ 1 := (div_le_one hbH_pos).mpr hv_hi
        have h4 : (a * H) / (u : ℝ) - 1 ≤ 2 / (a * H) := by
          rw [show (a * H) / (u : ℝ) - 1 = (a * H - (u : ℝ)) / (u : ℝ) by field_simp [hu_pos.ne']]
          calc _ ≤ 1 / (u : ℝ) := div_le_div_of_nonneg_right (by linarith only [Nat.le_ceil (a * H), hu_cast]) hu_pos.le
            _ ≤ 1 / (a * H / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith only [hHa]) hu_lo
            _ = 2 / (a * H) := by ring
        have h5 : (v : ℝ) / (b * H) * ((a * H) / (u : ℝ)) ≤ (a * H) / (u : ℝ) := by
          have := mul_le_mul_of_nonneg_right h3 (div_pos haH_pos hu_pos).le; rwa [one_mul] at this
        linarith only [h2, h4, h5]
      have hlo_log : Real.log (b / a) - Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) ≤ 2 / (a * H) := by
        have hv1_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
        have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        have h1 : Real.log (b / a) - Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) =
            Real.log (((b * H) / ((v + 1 : ℕ) : ℝ)) * (((u + 1 : ℕ) : ℝ) / (a * H))) := by
          rw [← Real.log_div (div_pos hb_pos ha).ne' (div_pos hv1_pos hu1_pos).ne']
          congr 1; field_simp [ha.ne', hb_pos.ne', hH_pos.ne', hu1_pos.ne', hv1_pos.ne']
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (mul_pos (div_pos hbH_pos hv1_pos) (div_pos hu1_pos haH_pos))
        have h3 : ((u + 1 : ℕ) : ℝ) / (a * H) ≤ 1 + 1 / (a * H) := by
          rw [show 1 + 1 / (a * H) = (a * H + 1) / (a * H) by field_simp [haH_pos.ne']]
          refine div_le_div_of_nonneg_right ?_ haH_pos.le
          push_cast; linarith only [Nat.ceil_lt_add_one (by linarith only [hHa] : 0 ≤ a * H), hu_cast]
        have h4 : (b * H) / ((v + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hv1_pos]; push_cast; linarith only [Nat.le_ceil (b * H), hv_cast]
        have h5 : (b * H) / ((v + 1 : ℕ) : ℝ) * (((u + 1 : ℕ) : ℝ) / (a * H)) ≤ 1 + 1 / (a * H) :=
          (mul_le_mul_of_nonneg_right h4 (div_pos hu1_pos haH_pos).le).trans (by rwa [one_mul])
        have h12 : 1 / (a * H) ≤ 2 / (a * H) := div_le_div_of_nonneg_right (by norm_num) haH_pos.le
        linarith only [h2, h5, h12]
      have habs : |(∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) - Real.log (b / a)| ≤ 4 / (a * H) :=
        have h24 : 2 / (a * H) ≤ 4 / (a * H) := div_le_div_of_nonneg_right (by norm_num) haH_pos.le
        abs_le.mpr ⟨by linarith only [hh_lo, hlo_log, h24], by linarith only [hh_hi, hup_log, h24]⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg hrho_nn]
      calc rhoP P * |(∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) - Real.log (b / a)|
          ≤ rhoP P * (4 / (a * H)) := mul_le_mul_of_nonneg_left habs hrho_nn
        _ = (4 * rhoP P / a) * (1 / H) := by field_simp [ha.ne', hH_pos.ne']
        _ ≤ (4 * rhoP P / a) * (1 / Real.sqrt H) := mul_le_mul_of_nonneg_left hinvH (by positivity)
        _ = (4 * rhoP P / a) / Real.sqrt H := by ring
    have htri := abs_add_le
      (rhoP P * (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) - rhoP P * Real.log (b / a))
      (E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ) + ∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
    have hrew : (rhoP P * (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) - rhoP P * Real.log (b / a)) +
        (E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ) + ∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) =
        (rhoP P * (∑ n ∈ Finset.Ioc u v, (1 : ℝ) / (n : ℝ)) +
          (E v / (v : ℝ) - E u / ((u + 1 : ℕ) : ℝ) + ∑ n ∈ Finset.Ioc u (v - 1), E n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))) -
        rhoP P * Real.log (b / a) := by ring
    rw [hrew] at htri
    have hC_eq : C / Real.sqrt H =
        (40 * (Q.divisors.card : ℝ) / Real.sqrt a) / Real.sqrt H + (4 * rhoP P / a) / Real.sqrt H + 4 / Real.sqrt H := by
      dsimp only [C]; ring
    linarith only [htri, hmain_bd, herr_bd, hC_eq, show (0 : ℝ) ≤ 4 / Real.sqrt H by positivity]
  have hlim : Tendsto (fun H : ℝ => C / Real.sqrt H) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (by filter_upwards [hbound] with H hH; simpa only [Real.norm_eq_abs] using hH) hlim)

/-- **Exact squarefree double-density limit (`README.md` `PAPER_ONLY` item #2):**
`(1/2) * (∑_{6H/5 ≤ n < 15H/8} μ(n)² / n)² → (18 / π⁴) * log²(25 / 16)`. -/
theorem squarefree_double_density_tendsto :
    Tendsto (fun H : ℝ => (1 / 2 : ℝ) * coprimeSfLogSum ∅ (6 / 5) (15 / 8) H ^ 2)
      atTop (nhds ((18 / Real.pi ^ 4) * Real.log (25 / 16 : ℝ) ^ 2)) := by
  have h := coprimeSfLogSum_tendsto ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    (a := 6 / 5) (b := 15 / 8) (by norm_num) (by norm_num)
  have hrho : rhoP ∅ = 6 / Real.pi ^ 2 := by simp [rhoP]
  have hratio : ((15 / 8 : ℝ) / (6 / 5 : ℝ)) = 25 / 16 := by norm_num
  rw [hrho, hratio] at h
  have hsq := (h.pow 2).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (6 / Real.pi ^ 2 * Real.log (25 / 16 : ℝ)) ^ 2 =
      (18 / Real.pi ^ 4) * Real.log (25 / 16 : ℝ) ^ 2 := by ring
  rwa [hval] at hsq

/-- **Fixed-`P` squarefree majorant lower bound (`README.md` `PAPER_ONLY` item #3):**
on the sub-band `[5/4, 21/16] ⊆ [6/5, 3/2]`, `coprimeSfLogSum P (6/5) (3/2) H ^ 2` eventually
exceeds `ρ_P² * log²(21 / 20) - ε` for every `ε > 0` (so `liminf ≥ ρ_P² * log²(21 / 20)`). -/
theorem fixed_P_majorant_lower_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
      rhoP P ^ 2 * Real.log (21 / 20 : ℝ) ^ 2 - ε ≤ coprimeSfLogSum P (6 / 5) (3 / 2) H ^ 2 := by
  have h := (coprimeSfLogSum_tendsto P hP (a := 5 / 4) (b := 21 / 16) (by norm_num) (by norm_num)).pow 2
  rw [show ((21 / 16 : ℝ) / (5 / 4 : ℝ)) = 21 / 20 by norm_num] at h
  intro ε hε
  filter_upwards [h.eventually (Ioi_mem_nhds (by
    rw [mul_pow]; linarith only [hε] :
      rhoP P ^ 2 * Real.log (21 / 20 : ℝ) ^ 2 - ε < (rhoP P * Real.log (21 / 20 : ℝ)) ^ 2)),
    Filter.eventually_ge_atTop (1 : ℝ)] with H hlt hH
  have hmono : coprimeSfLogSum P (5 / 4) (21 / 16) H ≤ coprimeSfLogSum P (6 / 5) (3 / 2) H := by
    unfold coprimeSfLogSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
    rcases Finset.mem_filter.mp hn with ⟨hI, hcop, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      (Finset.mem_Icc.mp hI).2.trans (Nat.floor_mono (by linarith only [hH]))⟩, hcop, by linarith only [hH, hlo], by linarith only [hH, hhi]⟩
  have hnn : 0 ≤ coprimeSfLogSum P (5 / 4) (21 / 16) H := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans (le_of_lt hlt) (by nlinarith only [hmono, hnn])

end CasuCasu.SquarefreeDensityBounds
