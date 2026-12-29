import Mathlib
import SquarefreeDensityBounds

/-!
# B15SquarefreeCoprimeDensity — Coprime Squarefree Counting & Local Tensor Factors

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `SquarefreeDensityBounds`.

Formalizes the coprime squarefree counting bound (B15.10) and local prime-tensor factors
for the Casu–Casu B15 density-transfer chain:
1. `sfCoprimeCount n t`: `∑_{1 ≤ g ≤ ⌊t⌋, (g, n) = 1} μ(g)²`.
2. `sfDensity n`: `ρ_{primeFactors(n)} = (6 / π²) * ∏_{p ∣ n} p / (p + 1)`.
3. `localTensorFactor p`: `-p / (p + 1)`.
4. `sfCoprimeCount_approx`: `|sfCoprimeCount n t - sfDensity n * t| ≤ 5 * τ(n) * √t`
   for all `n ≥ 1` and `t ≥ 1`.
5. `moebius_mul_sfDensity_eq`: for squarefree `n ≥ 1`,
   `μ(n) * sfDensity n = (6 / π²) * ∏_{p ∣ n} localTensorFactor p`.
6. `abs_localTensorFactor_lt_one` and `abs_localTensorFactor_tendsto_one`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real Filter

set_option autoImplicit false

namespace CasuCasu.B15SquarefreeCoprimeDensity

open CasuCasu.SquarefreeDensityBounds

/-- Count of squarefree integers `1 ≤ g ≤ ⌊t⌋₊` coprime to `n`. -/
noncomputable def sfCoprimeCount (n : ℕ) (t : ℝ) : ℝ :=
  ∑ g ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun g => Nat.Coprime g n), (μ g : ℝ) ^ 2

/-- Local coprime squarefree density `δ(n) = (6 / π²) * ∏_{p ∣ n} p / (p + 1)`. -/
noncomputable def sfDensity (n : ℕ) : ℝ :=
  rhoP n.primeFactors

/-- Local signed tensor factor `θ_p = -p / (p + 1)`. -/
noncomputable def localTensorFactor (p : ℕ) : ℝ :=
  -((p : ℝ) / ((p : ℝ) + 1))

theorem sfDensity_eq_prod (n : ℕ) :
    sfDensity n = (6 / Real.pi ^ 2) * ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) :=
  rfl

theorem sfDensity_pos (n : ℕ) : 0 < sfDensity n :=
  rhoP_pos n.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem sfDensity_le_one (n : ℕ) : sfDensity n ≤ 1 := by
  rw [sfDensity_eq_prod]
  have h6pi : 6 / Real.pi ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith [Real.pi_gt_three])
  have hprod_le : ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
    have haux : ∀ s : Finset ℕ, ∏ p ∈ s, (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hf_nn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) := div_nonneg (Nat.cast_nonneg p) (by positivity)
        have hf_le : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hs_nn : 0 ≤ ∏ q ∈ s, (q : ℝ) / ((q : ℝ) + 1) :=
          Finset.prod_nonneg fun q _ => div_nonneg (Nat.cast_nonneg q) (by positivity)
        nlinarith
    exact haux n.primeFactors
  exact (mul_le_mul h6pi hprod_le
    (Finset.prod_nonneg fun p _ => div_nonneg (Nat.cast_nonneg p) (by positivity))
    zero_le_one).trans_eq (one_mul 1)

private lemma coprime_iff_coprime_rad {n g : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime g n ↔ Nat.Coprime g (∏ p ∈ n.primeFactors, p) := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro h
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact h.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
  · intro h
    by_contra hnc
    obtain ⟨q, hq_p, hq_gcd⟩ := Nat.exists_prime_and_dvd hnc
    have hqg : q ∣ g := hq_gcd.trans (Nat.gcd_dvd_left g n)
    have hqn : q ∣ n := hq_gcd.trans (Nat.gcd_dvd_right g n)
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hqn, hn0⟩
    have hqQ : q ∣ ∏ p ∈ n.primeFactors, p := Finset.dvd_prod_of_mem _ hq_mem
    exact hq_p.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hqg hqQ)))

private lemma rad_dvd_self {n : ℕ} :
    (∏ p ∈ n.primeFactors, p) ∣ n := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ n) → (∏ p ∈ s, p) ∣ n := by
    intro s hsP hsd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : p.Prime := hsP p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp (hsP q (Finset.mem_insert_of_mem hq))).mpr fun heq => hps (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd (hsd p (Finset.mem_insert_self p s))
        (ih (fun q hq => hsP q (Finset.mem_insert_of_mem hq))
          (fun q hq => hsd q (Finset.mem_insert_of_mem hq)))
  exact haux n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp)

/-- **B15.10 Coprime squarefree counting bound:**
`|sfCoprimeCount n t - sfDensity n * t| ≤ 5 * τ(n) * √t` for all `n ≥ 1` and `t ≥ 1`. -/
theorem sfCoprimeCount_approx {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    |sfCoprimeCount n t - sfDensity n * t| ≤ 5 * (n.divisors.card : ℝ) * Real.sqrt t := by
  set Q : ℕ := ∏ p ∈ n.primeFactors, p
  set N : ℕ := ⌊t⌋₊
  have hn0 : n ≠ 0 := by omega
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using ht)
  have hN_le_t : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt hN_le_t
  have hsqrt_ge1 : 1 ≤ Real.sqrt t := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hQ_div_le : (Q.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    have hsub : Q.divisors ⊆ n.divisors := fun d hd =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans rad_dvd_self, hn0⟩
    exact_mod_cast Finset.card_le_card hsub
  have hdiv_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  have hcount_eq : sfCoprimeCount n t =
      ∑ g ∈ (Finset.Icc 1 N).filter (fun g => Nat.Coprime g Q), (μ g : ℝ) ^ 2 := by
    unfold sfCoprimeCount
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g
    simp only [Finset.mem_filter, coprime_iff_coprime_rad hn]
    rfl
  have h1 : |sfCoprimeCount n t - sfDensity n * (N : ℝ)| ≤
      4 * (n.divisors.card : ℝ) * Real.sqrt t := by
    rw [hcount_eq]
    have hraw := coprime_squarefree_count_approx n.primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) hN1
    have hQ_nn : (0 : ℝ) ≤ (Q.divisors.card : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n.divisors.card : ℝ) := Nat.cast_nonneg _
    calc |(∑ g ∈ (Finset.Icc 1 N).filter (fun g => Nat.Coprime g Q), (μ g : ℝ) ^ 2) -
            rhoP n.primeFactors * (N : ℝ)|
        ≤ 4 * (Q.divisors.card : ℝ) * Real.sqrt (N : ℝ) := hraw
      _ ≤ 4 * (n.divisors.card : ℝ) * Real.sqrt t :=
          mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have h2 : |sfDensity n * (N : ℝ) - sfDensity n * t| ≤ (n.divisors.card : ℝ) * Real.sqrt t := by
    have hδ_pos : 0 < sfDensity n := sfDensity_pos n
    have hδ_le1 : sfDensity n ≤ 1 := sfDensity_le_one n
    have hfrac : |((N : ℝ) - t)| ≤ 1 := by
      have hlt : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show sfDensity n * (N : ℝ) - sfDensity n * t = sfDensity n * ((N : ℝ) - t) by ring,
        abs_mul, abs_of_pos hδ_pos]
    calc sfDensity n * |(N : ℝ) - t|
        ≤ 1 * 1 := mul_le_mul hδ_le1 hfrac (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ (n.divisors.card : ℝ) * Real.sqrt t := by nlinarith
  have htri := abs_add_le
    (sfCoprimeCount n t - sfDensity n * (N : ℝ))
    (sfDensity n * (N : ℝ) - sfDensity n * t)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- For squarefree `n ≥ 1`, `μ(n) * δ(n) = (6 / π²) * ∏_{p ∣ n} (-p / (p + 1))`. -/
theorem moebius_mul_sfDensity_eq {n : ℕ} (hn : 1 ≤ n) (hsf : Squarefree n) :
    (μ n : ℝ) * sfDensity n = (6 / Real.pi ^ 2) * ∏ p ∈ n.primeFactors, localTensorFactor p := by
  have hn0 : n ≠ 0 := by omega
  have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_apply]
    have hnd : n.primeFactorsList.Nodup := by
      by_contra hnot
      have hge := (List.nodup_iff_count_le_one.not).mp hnot
      push Not at hge
      obtain ⟨p, hp_gt⟩ := hge
      have hp_mem : p ∈ n.primeFactorsList := List.count_pos_iff.mp (by omega)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hsub : List.Sublist (List.replicate 2 p) n.primeFactorsList :=
        List.replicate_sublist_iff.mpr (by omega)
      have hdvd : (List.replicate 2 p).prod ∣ n.primeFactorsList.prod :=
        hsub.prod_dvd_prod
      rw [Nat.prod_primeFactorsList hn0] at hdvd
      simp only [List.replicate_succ, List.replicate_zero, List.prod_cons, List.prod_nil,
        mul_one] at hdvd
      exact hp_prime.not_isUnit (hsf p hdvd)
    have hset : n.primeFactorsList.toFinset = n.primeFactors := by
      ext p; simp [Nat.mem_primeFactors, hn0]
    rw [← hset, List.toFinset_card_of_nodup hnd]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, hcard, sfDensity_eq_prod]
  push_cast
  have hneg : ((-1 : ℝ) ^ n.primeFactors.card) *
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) =
      ∏ p ∈ n.primeFactors, localTensorFactor p := by
    rw [show ((-1 : ℝ) ^ n.primeFactors.card) = ∏ _p ∈ n.primeFactors, (-1 : ℝ) by simp,
        ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by unfold localTensorFactor; ring
  rw [mul_left_comm, hneg]

theorem abs_localTensorFactor_lt_one {p : ℕ} (hp : p.Prime) :
    |localTensorFactor p| < 1 := by
  unfold localTensorFactor
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [abs_neg, abs_of_pos (div_pos hp_pos (by linarith))]
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem abs_localTensorFactor_tendsto_one :
    Tendsto (fun p : ℕ => |localTensorFactor p|) Filter.atTop (𝓝 1) := by
  have heq : (fun p : ℕ => |localTensorFactor p|) = fun p : ℕ => 1 - 1 / ((p : ℝ) + 1) := by
    ext p
    unfold localTensorFactor
    rw [abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg p) (by positivity))]
    field_simp [show (p : ℝ) + 1 ≠ 0 by positivity]
    ring
  rw [heq]
  have hden : Tendsto (fun p : ℕ => (p : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim0 : Tendsto (fun p : ℕ => 1 / ((p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim0

end CasuCasu.B15SquarefreeCoprimeDensity
