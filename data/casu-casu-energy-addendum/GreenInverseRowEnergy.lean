import Mathlib
import NaturalCutoffGreenInverse
import LiouvilleGreenParity

/-!
# GreenInverseRowEnergy — Exact `ℓ¹` Row Sums, Asymptotic `12 ∏_{p∣d}(1+1/p) log(b/d) + O_d(1)` & Divergence

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `NaturalCutoffGreenInverse`
+ `LiouvilleGreenParity`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 extra axioms).

Exact row-energy formulas and elementary asymptotics for the natural-cutoff Green inverse `G_b⁻¹`:
- `natGreenInv_abs_row_sum_eq`:
  `∑_{j} |(G_b⁻¹)_{i,j}| = 12 d ∑_{r=1}^{⌊b/d⌋} μ(r)² / φ(d r)` for `d = i + 1`.
- `natGreenInv_row_one_sum_eq`:
  `∑_{j} |(G_b⁻¹)_{1,j}| = 12 ∑_{r=1}^b μ(r)² / φ(r)`.
- `natGreenInv_row_sum_log_lower` and `natGreenInv_row_sum_log_upper`:
  for every fixed `d ≥ 1`,
  `∑_{j} |(G_b⁻¹)_{d,j}| = 12 (∏_{p ∣ d} (1 + 1 / p)) log(b / d) + O_d(1)` (completely elementary,
  zero `riemannZeta_two`, zero Perron, zero RH).
- `natGreenInv_row_one_tendsto_atTop`:
  `∑_{j} |(G_{b+1}⁻¹)_{1,j}| → +∞` as `b → ∞`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius
open Finset Filter Topology

set_option autoImplicit false

namespace CasuCasu.GreenInverseRowEnergy

open CasuCasu.SawtoothFareyGram
open CasuCasu.NaturalCutoffGreenInverse
open CasuCasu.LiouvilleGreenParity
open PTATGLiouvilleParityTensor

/-! ### 1. Exact `ℓ¹` row sum identity -/

private lemma liouville_sq_real (n : ℕ) : (liouville n : ℝ) ^ 2 = 1 := by
  unfold liouville; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma liouville_mul_moebius_real (n : ℕ) :
    (liouville n : ℝ) * (μ n : ℝ) = (μ n : ℝ) ^ 2 := by
  by_cases hsq : Squarefree n
  · have hmu := ArithmeticFunction.moebius_apply_of_squarefree hsq
    have hlm : (liouville n : ℝ) = (μ n : ℝ) := by
      unfold liouville; rw [hmu]
    rw [hlm]; ring
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

private lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p U hpU ih =>
    rw [Finset.prod_insert hpU]
    have hp := hT p (Finset.mem_insert_self p U)
    have hcop : Nat.Coprime p (∏ q ∈ U, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q (Finset.mem_insert_of_mem hq))).mpr fun h => hpU (h ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr
      ⟨hp.squarefree, ih fun q hq => hT q (Finset.mem_insert_of_mem hq)⟩

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p U hpU ih =>
    have hp := hT p (Finset.mem_insert_self p U)
    have hU_ne : ∏ q ∈ U, q ≠ 0 :=
      (Finset.prod_pos fun q hq => (hT q (Finset.mem_insert_of_mem hq)).pos).ne'
    rw [Finset.prod_insert hpU, Nat.primeFactors_mul hp.ne_zero hU_ne, hp.primeFactors,
        ih fun q hq => hT q (Finset.mem_insert_of_mem hq)]
    simp

private lemma prod_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hm0 : m ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hm)
  have h1 := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at h1
  conv_rhs => rw [← h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hle1 : m.factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact hpr.not_isUnit (hm p (by
      rw [show p * p = p ^ 2 by ring]
      exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd m p)))
  have hpos : 1 ≤ m.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hm0 (Nat.dvd_of_mem_primeFactors hp)
  simp [le_antisymm hle1 hpos]

private lemma divisors_sqf_eq_powerset_image {k : ℕ} (hk : 1 ≤ k) :
    k.divisors.filter Squarefree = k.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hmk, _⟩, hsq⟩
    refine ⟨m.primeFactors, fun p hp => ?_, prod_primeFactors_of_squarefree hsq⟩
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 hmk, by omega⟩
  · rintro ⟨T, hT, rfl⟩
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
    refine ⟨⟨Finset.prod_primes_dvd k (fun p hp => (hTpr p hp).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors (hT hp)), by omega⟩,
      squarefree_prod_primes hTpr⟩

private lemma injOn_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  dsimp only at heq
  rw [← primeFactors_prod_primes (fun p hp => hS p (Finset.mem_powerset.mp hT₁ hp)),
      ← primeFactors_prod_primes (fun p hp => hS p (Finset.mem_powerset.mp hT₂ hp)), heq]

/-- Helper: `∑_{e ∣ k} e μ(k / e)² = k ∏_{p ∣ k} (1 + 1 / p)`. -/
private lemma sum_divisors_mul_moebius_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ e ∈ k.divisors, (e : ℝ) * (μ (k / e) : ℝ) ^ 2) =
      (k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)) := by
  have hre : (∑ e ∈ k.divisors, (e : ℝ) * (μ (k / e) : ℝ) ^ 2) =
      (k : ℝ) * ∑ m ∈ k.divisors, (μ m : ℝ) ^ 2 / (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun e => k / e) (fun m => k / m) ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hed := Nat.dvd_of_mem_divisors he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, by omega⟩
    · intro m hm
      have hmd := Nat.dvd_of_mem_divisors hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmd, by omega⟩
    · intro e he
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) (by omega)
    · intro m hm
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hm) (by omega)
    · intro e he
      have hed := Nat.dvd_of_mem_divisors he
      have hke : k = e * (k / e) := (Nat.mul_div_cancel' hed).symm
      have hq_pos : 1 ≤ k / e := Nat.div_pos (Nat.le_of_dvd hk hed) (Nat.pos_of_mem_divisors he)
      have hq_ne : ((k / e : ℕ) : ℝ) ≠ 0 := by positivity
      have hk_cast : (k : ℝ) = (e : ℝ) * ((k / e : ℕ) : ℝ) := by exact_mod_cast hke
      rw [hk_cast]; field_simp [hq_ne]
  rw [hre]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not k.divisors Squarefree]
  have hzero : ∑ m ∈ k.divisors.filter (fun m => ¬ Squarefree m), (μ m : ℝ) ^ 2 / (m : ℝ) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp hm).2]
  rw [hzero, add_zero, divisors_sqf_eq_powerset_image hk,
      Finset.sum_image (injOn_prod_primes k.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp),
      Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTpr : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  have hmu : (μ (∏ p ∈ T, p) : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree (squarefree_prod_primes hTpr)]
    push_cast; simp [← pow_mul]
  rw [hmu, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Helper: `(Nat.totient k : ℝ) = k * ∏_{p ∣ k} (1 - 1 / p)` for `k ≥ 1`. -/
private lemma totient_cast_eq_prod {k : ℕ} (_hk : 1 ≤ k) :
    (Nat.totient k : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hnat := Nat.totient_mul_prod_primeFactors k
  have hcast : (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors, (p : ℝ) =
      (k : ℝ) * ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    refine hc.trans ?_
    congr 1; refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hp1
  have hprod_ne : (∏ p ∈ k.primeFactors, (p : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hdiv : (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)) / (∏ p ∈ k.primeFactors, (p : ℝ)) =
      ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp [hp_ne]
  rw [← hdiv, mul_div_assoc', ← hcast, mul_div_cancel_right₀ _ hprod_ne]

/-- Helper: `J₂(k) = k * φ(k) * ∏_{p ∣ k} (1 + 1 / p)` for `k ≥ 1`. -/
private lemma jordanTotient2_eq_mul_totient_mul_prod {k : ℕ} (hk : 1 ≤ k) :
    jordanTotient2 k =
      (k : ℝ) * (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)) := by
  rw [jordanTotient2_eq_prod hk, totient_cast_eq_prod hk]
  have hfac : (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ))) =
      ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ => by ring
  calc (k : ℝ) ^ 2 * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
      = (k : ℝ) ^ 2 * ((∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)))) := by rw [hfac]
    _ = (k : ℝ) * ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)) := by ring

/-- Exact `ℓ¹` row sum of the natural-cutoff Green inverse:
`∑_j |(G_b⁻¹)_{i,j}| = 12 d ∑_{r=1}^{⌊b/d⌋} μ(r)² / φ(d r)` with `d = i + 1`. -/
theorem natGreenInv_abs_row_sum_eq (b : ℕ) (i : Fin b) :
    let d := i.1 + 1
    ∑ j : Fin b, |natGreenInvMatrix b i j| =
      12 * (d : ℝ) * ∑ r ∈ Finset.Icc 1 (b / d), (μ r : ℝ) ^ 2 / (Nat.totient (d * r) : ℝ) := by
  intro d
  have hd1 : 1 ≤ d := Nat.succ_pos i.1
  have habs_eq : ∀ j : Fin b, |natGreenInvMatrix b i j| =
      (liouville d : ℝ) * (liouville (j.1 + 1) : ℝ) * natGreenInvMatrix b i j := fun j => by
    have hnn := liouville_green_inv_nonneg b i j
    simp only [liouvilleDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hnn
    have hsq1 : ((liouville d : ℝ) * (liouville (j.1 + 1) : ℝ)) ^ 2 = 1 := by
      rw [mul_pow, liouville_sq_real, liouville_sq_real, one_mul]
    have habs_s : |(liouville d : ℝ) * (liouville (j.1 + 1) : ℝ)| = 1 := by
      have := sq_abs ((liouville d : ℝ) * (liouville (j.1 + 1) : ℝ))
      nlinarith [abs_nonneg ((liouville d : ℝ) * (liouville (j.1 + 1) : ℝ))]
    calc |natGreenInvMatrix b i j|
        = |(liouville d : ℝ) * (liouville (j.1 + 1) : ℝ)| * |natGreenInvMatrix b i j| := by
            rw [habs_s, one_mul]
      _ = |(liouville d : ℝ) * (liouville (j.1 + 1) : ℝ) * natGreenInvMatrix b i j| :=
            (abs_mul _ _).symm
      _ = (liouville d : ℝ) * (liouville (j.1 + 1) : ℝ) * natGreenInvMatrix b i j :=
            abs_of_nonneg (by linarith)
  rw [Finset.sum_congr rfl fun j _ => habs_eq j]
  have htoIcc : (∑ j : Fin b, (liouville d : ℝ) * (liouville (j.1 + 1) : ℝ) *
        natGreenInvMatrix b i j) =
      12 * (d : ℝ) * ∑ e ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b,
        if d ∣ k ∧ e ∣ k then
          (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
            jordanTotient2 k
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j.1 + 1)
      (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ heq => Fin.ext (by omega))
      (fun e he => by
        have := Finset.mem_Icc.mp he
        exact ⟨⟨e - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun j _ => by
        unfold natGreenInvMatrix; dsimp only
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring)
  rw [htoIcc, Finset.sum_comm]; congr 1
  have hk_filt :
      (∑ k ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
        if d ∣ k ∧ e ∣ k then
          (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
            jordanTotient2 k
        else 0) =
      ∑ k ∈ (Finset.Icc 1 b).filter (d ∣ ·),
        ∑ e ∈ k.divisors,
          (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
            jordanTotient2 k := by
    have hstep1 :
        (∑ k ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
          if d ∣ k ∧ e ∣ k then
            (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
              jordanTotient2 k
          else 0) =
        ∑ k ∈ (Finset.Icc 1 b).filter (d ∣ ·), ∑ e ∈ Finset.Icc 1 b,
          if d ∣ k ∧ e ∣ k then
            (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
              jordanTotient2 k
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      have hnd : ¬ d ∣ k := fun hdk => hnot (Finset.mem_filter.mpr ⟨hk, hdk⟩)
      exact Finset.sum_eq_zero fun _ _ => by simp [hnd]
    rw [hstep1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdk := (Finset.mem_filter.mp hk).2
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hkb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    rw [← Finset.sum_filter]
    congr 1; ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hek⟩; exact ⟨hek, by omega⟩
    · rintro ⟨hek, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hek hk1, le_trans (Nat.le_of_dvd hk1 hek) hkb⟩, hdk, hek⟩
  rw [hk_filt]
  have hreindex :
      (∑ k ∈ (Finset.Icc 1 b).filter (d ∣ ·),
        ∑ e ∈ k.divisors,
          (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ (k / d) : ℝ) * (μ (k / e) : ℝ)) /
            jordanTotient2 k) =
      ∑ r ∈ Finset.Icc 1 (b / d),
        ∑ e ∈ (d * r).divisors,
          (e : ℝ) * ((liouville d : ℝ) * (liouville e : ℝ) * (μ r : ℝ) * (μ (d * r / e) : ℝ)) /
            jordanTotient2 (d * r) := by
    refine Finset.sum_nbij' (fun k => k / d) (fun r => d * r) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hd1, Nat.div_le_div_right hk.1.2⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨Nat.mul_pos hd1 hr.1, le_trans (Nat.mul_le_mul_left d hr.2) (Nat.mul_div_le b d)⟩,
        dvd_mul_right d r⟩
    · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
    · intro r _; exact Nat.mul_div_cancel_left r hd1
    · intro k hk
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hk).2
      rw [Nat.mul_div_cancel_left r hd1]
  rw [hreindex]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  set k := d * r
  have hk1 : 1 ≤ k := Nat.mul_pos hd1 hr1
  have hsign : ∀ e ∈ k.divisors,
      (liouville d : ℝ) * (liouville e : ℝ) * (μ r : ℝ) * (μ (k / e) : ℝ) =
      (μ r : ℝ) ^ 2 * (μ (k / e) : ℝ) ^ 2 := fun e he => by
    have hed := Nat.dvd_of_mem_divisors he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hq1 : 1 ≤ k / e := Nat.div_pos (Nat.le_of_dvd hk1 hed) he1
    have hke : k = e * (k / e) := (Nat.mul_div_cancel' hed).symm
    have hl1 : (liouville k : ℝ) = (liouville d : ℝ) * (liouville r : ℝ) := by
      exact_mod_cast liouville_mul (by omega) (by omega)
    have hl2 : (liouville k : ℝ) = (liouville e : ℝ) * (liouville (k / e) : ℝ) := by
      conv_lhs => rw [hke]
      exact_mod_cast liouville_mul (by omega) (by omega)
    have he_eq : (liouville e : ℝ) = (liouville k : ℝ) * (liouville (k / e) : ℝ) := by
      rw [hl2]
      calc (liouville e : ℝ) = (liouville e : ℝ) * (liouville (k / e) : ℝ) ^ 2 := by
              rw [liouville_sq_real, mul_one]
        _ = _ := by ring
    calc (liouville d : ℝ) * (liouville e : ℝ) * (μ r : ℝ) * (μ (k / e) : ℝ)
        = (liouville d : ℝ) * ((liouville d : ℝ) * (liouville r : ℝ) * (liouville (k / e) : ℝ)) *
            (μ r : ℝ) * (μ (k / e) : ℝ) := by rw [he_eq, hl1]
      _ = (liouville d : ℝ) ^ 2 * ((liouville r : ℝ) * (μ r : ℝ)) *
            ((liouville (k / e) : ℝ) * (μ (k / e) : ℝ)) := by ring
      _ = (μ r : ℝ) ^ 2 * (μ (k / e) : ℝ) ^ 2 := by
            rw [liouville_sq_real, liouville_mul_moebius_real, liouville_mul_moebius_real]; ring
  rw [← Finset.sum_div]
  have hnum : (∑ e ∈ k.divisors, (e : ℝ) *
        ((liouville d : ℝ) * (liouville e : ℝ) * (μ r : ℝ) * (μ (k / e) : ℝ))) =
      (μ r : ℝ) ^ 2 * ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ))) := by
    rw [← sum_divisors_mul_moebius_sq hk1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => by rw [hsign e he]; ring
  rw [hnum, jordanTotient2_eq_mul_totient_mul_prod hk1]
  have hkp_ne : (k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)) ≠ 0 :=
    (mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)).ne'
  have hphi_ne : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk1).ne'
  calc (μ r : ℝ) ^ 2 * ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ))) /
        ((k : ℝ) * (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)))
      = (μ r : ℝ) ^ 2 * ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ))) /
        ((Nat.totient k : ℝ) * ((k : ℝ) * ∏ p ∈ k.primeFactors, (1 + 1 / (p : ℝ)))) := by ring
    _ = (μ r : ℝ) ^ 2 / (Nat.totient k : ℝ) := mul_div_mul_right _ _ hkp_ne

/-- Exact first-row `ℓ¹` sum: `∑_j |(G_b⁻¹)_{1,j}| = 12 ∑_{r=1}^b μ(r)² / φ(r)`. -/
theorem natGreenInv_row_one_sum_eq (b : ℕ) (hb : 1 ≤ b) :
    ∑ j : Fin b, |natGreenInvMatrix b ⟨0, hb⟩ j| =
      12 * ∑ r ∈ Finset.Icc 1 b, (μ r : ℝ) ^ 2 / (Nat.totient r : ℝ) := by
  simpa using natGreenInv_abs_row_sum_eq b ⟨0, hb⟩

/-! ### 2. Elementary asymptotic for `∑_{r ≤ x} μ(r)² / φ(d r)` -/

private lemma harmonic_bounds_sharp {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ∧
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
        div_one, Real.log_one, zero_add, le_refl, and_true]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢; exact this
    · obtain ⟨hlo, hhi⟩ := ih (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hn2_pos.ne' hn1_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)).trans_eq ?_
        push_cast; field_simp [hn1_pos.ne']; ring
      have h2 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h
        have hcalc : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        rw [hcalc, neg_div] at h; linarith
      exact ⟨by linarith, by linarith⟩

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
  rw [Real.log_rpow hx_pos] at h; linarith

private lemma sum_inv_sq_tail_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ s ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hMN : N ≤ M
  · have hemp : Finset.Icc (M + 1) N = ∅ := by
      ext s; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hstrong : ∀ K : ℕ, M ≤ K →
        ∑ s ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ihk =>
        by_cases hkM : k < M
        · have heq : k + 1 = M := by omega
          have hemp : Finset.Icc (M + 1) (k + 1) = ∅ := by
            ext s; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, heq, sub_self]
        · by_cases hkEq : k = M
          · rw [hkEq, Finset.Icc_self, Finset.sum_singleton]
            have h1 : (0 : ℝ) < (M : ℝ) := by positivity
            have h2 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            have hc : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
                1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [h1.ne', h2.ne']; ring
            rw [hc]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
          · rw [Finset.sum_Icc_succ_top (by omega)]
            have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have hc : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                  1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp [h1.ne', h2.ne']; ring
              rw [hc]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
            linarith [ihk (by omega)]
    linarith [hstrong N (by omega), show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one]
    have ht := sum_inv_sq_tail_le (M := 1) le_rfl N
    simp only [Nat.cast_one, div_one, one_div] at ht ⊢; linarith

private lemma sum_inv_rpow_three_half_le (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.one_rpow, div_one]
    have htail : ∀ K : ℕ, 1 ≤ K →
        ∑ s ∈ Finset.Icc 2 K, (1 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ) ≤ 2 - 2 / Real.sqrt (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        by_cases hk1 : k = 1
        · subst hk1
          simp only [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton,
            Nat.reduceAdd, Nat.cast_ofNat]
          have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
                Real.rpow_one, Real.sqrt_eq_rpow]
          rw [hpow]
          have : 1 / (2 * Real.sqrt 2) + 2 / Real.sqrt 2 = 5 / (2 * Real.sqrt 2) := by
            field_simp [hs_pos.ne']; ring
          have hs_gt : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
            have : (5 / 4 : ℝ) ^ 2 ≤ 2 := by norm_num
            exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr this
          have : 5 / (2 * Real.sqrt 2) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
          have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
              2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            have hpow : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
                ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos,
                  Real.rpow_one, Real.sqrt_eq_rpow]
            have hrat : 2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
                2 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
              field_simp [hsk.ne', hsk1.ne', (add_pos hsk1 hsk).ne']
              have h1 := Real.sq_sqrt hk1_pos.le
              have h2 := Real.sq_sqrt hk_pos.le
              have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
              nlinarith
            rw [hpow, hrat]
            have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq1 := Real.sq_sqrt hk1_pos.le
            have hsq0 := Real.sq_sqrt hk_pos.le
            have hmul_le : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ)),
              mul_le_mul_of_nonneg_right hmul_le (add_pos hsk1 hsk).le]
          linarith [ih (by omega)]
    linarith [htail N (by omega), show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]

private lemma sum_moebius_divisors (q : ℕ) :
    (∑ m ∈ q.divisors, (μ m : ℝ)) = if q = 1 then 1 else 0 := by
  have hq : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q) = (1 : ArithmeticFunction ℤ) q :=
    congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hq
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hq
    have hsum : (∑ k ∈ q.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q / k)) =
        ∑ k ∈ q.divisors, μ k :=
      Finset.sum_congr rfl fun k hk => by
        have hdiv : q / k ≠ 0 := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
          intro h0; rw [h0, mul_zero] at this; exact hq0 this.symm
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv]
    rw [hsum] at hq; exact_mod_cast hq

private lemma coprime_indicator_eq_sum_moebius {u Q : ℕ} (hQ : 1 ≤ Q) :
    (if Nat.Coprime u Q then (1 : ℝ) else 0) =
      ∑ t ∈ Q.divisors, if t ∣ u then (μ t : ℝ) else 0 := by
  have hrew : (∑ t ∈ Q.divisors, if t ∣ u then (μ t : ℝ) else 0) =
      ∑ t ∈ (Nat.gcd u Q).divisors, (μ t : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1; ext t
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨htQ, _⟩, htu⟩; exact ⟨⟨htu, htQ⟩, (Nat.gcd_pos_of_pos_right u hQ).ne'⟩
    · rintro ⟨⟨htu, htQ⟩, _⟩; exact ⟨⟨htQ, by omega⟩, htu⟩
  rw [hrew, sum_moebius_divisors]

private lemma moebius_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (μ (∏ p ∈ T, p) : ℝ) = (-1 : ℝ) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p U hpU ih =>
    have hp := hT p (Finset.mem_insert_self p U)
    have hU : ∀ q ∈ U, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ U, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hU q hq)).mpr fun h => hpU (h ▸ hq)
    rw [Finset.prod_insert hpU, Finset.card_insert_of_notMem hpU,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp]
    push_cast; rw [ih hU, pow_succ]; ring

private lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p U hpU ih =>
    have hp := hT p (Finset.mem_insert_self p U)
    have hU : ∀ q ∈ U, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ U, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hU q hq)).mpr fun h => hpU (h ▸ hq)
    rw [Finset.prod_insert hpU, Finset.prod_insert hpU,
        Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
        Nat.cast_sub hp.pos, Nat.cast_one, ih hU]

private lemma sum_moebius_div_eq_totient_div {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ t ∈ Q.divisors, (μ t : ℝ) / (t : ℝ)) = (Nat.totient Q : ℝ) / (Q : ℝ) := by
  rw [totient_cast_eq_prod hQ, mul_div_cancel_left₀ _ (by positivity : (Q : ℝ) ≠ 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Q.divisors Squarefree]
  have hzero : ∑ t ∈ Q.divisors.filter (fun t => ¬ Squarefree t), (μ t : ℝ) / (t : ℝ) = 0 :=
    Finset.sum_eq_zero fun t ht => by
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp ht).2]
  rw [hzero, add_zero, divisors_sqf_eq_powerset_image hQ,
      Finset.sum_image (injOn_prod_primes Q.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  rw [show (∏ p ∈ Q.primeFactors, (1 - 1 / (p : ℝ))) =
      ∏ p ∈ Q.primeFactors, (1 + (-(1 / (p : ℝ)))) from Finset.prod_congr rfl fun _ _ => by ring,
      Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTpr : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  have hmu : (μ (∏ p ∈ T, p) : ℝ) = (-1 : ℝ) ^ T.card := moebius_prod_primes hTpr
  rw [hmu, Nat.cast_prod, Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one]; ring

/-- Coprime harmonic sum approximation with error uniform in `w` and explicit in `d(Q)`. -/
private lemma coprime_harmonic_approx {Q w : ℕ} (hQ : 1 ≤ Q) (hw : 1 ≤ w) :
    |(∑ u ∈ (Finset.Icc 1 w).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ)) -
      ((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (w : ℝ)| ≤ 6 * (Q.divisors.card : ℝ) := by
  have hswap : (∑ u ∈ (Finset.Icc 1 w).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ)) =
      ∑ t ∈ Q.divisors, ((μ t : ℝ) / (t : ℝ)) * ∑ v ∈ Finset.Icc 1 (w / t), (1 : ℝ) / (v : ℝ) := by
    have h1 : (∑ u ∈ (Finset.Icc 1 w).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ)) =
        ∑ u ∈ Finset.Icc 1 w, (∑ t ∈ Q.divisors, if t ∣ u then (μ t : ℝ) else 0) * (1 / (u : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← coprime_indicator_eq_sum_moebius hQ]; split_ifs <;> ring
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
    have hfilt : (∑ u ∈ Finset.Icc 1 w, (if t ∣ u then (μ t : ℝ) else 0) * (1 / (u : ℝ))) =
        ∑ u ∈ (Finset.Icc 1 w).filter (t ∣ ·), (μ t : ℝ) * (1 / (u : ℝ)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_nbij' (fun u => u / t) (fun v => t * v) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hu.1.1 hu.2) ht1, Nat.div_le_div_right hu.1.2⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
      exact ⟨⟨Nat.mul_pos ht1 hv.1, le_trans (Nat.mul_le_mul_left t hv.2) (Nat.mul_div_le w t)⟩,
        dvd_mul_right t v⟩
    · intro u hu; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hu).2
    · intro v _; exact Nat.mul_div_cancel_left v ht1
    · intro u hu
      obtain ⟨v, rfl⟩ := (Finset.mem_filter.mp hu).2
      rw [Nat.mul_div_cancel_left v ht1]; push_cast; ring
  rw [hswap, ← sum_moebius_div_eq_totient_div hQ, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Q.divisors, |((μ t : ℝ) / (t : ℝ)) * (∑ v ∈ Finset.Icc 1 (w / t), (1 : ℝ) / (v : ℝ)) -
          ((μ t : ℝ) / (t : ℝ)) * Real.log (w : ℝ)|
      ≤ ∑ _t ∈ Q.divisors, (6 : ℝ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have hmu_le : |(μ t : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree t
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
          · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        have hlog_t : Real.log (t : ℝ) ≤ 4 * (t : ℝ) := by
          have h1 := log_le_four_rpow_quarter (by exact_mod_cast ht1 : (1 : ℝ) ≤ (t : ℝ))
          have h2 : (t : ℝ) ^ (1 / 4 : ℝ) ≤ (t : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (t : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1) (by norm_num)
          linarith
        have hdiff : |(∑ v ∈ Finset.Icc 1 (w / t), (1 : ℝ) / (v : ℝ)) - Real.log (w : ℝ)| ≤
            6 * (t : ℝ) := by
          by_cases htw : t ≤ w
          · set k := w / t
            have hk1 : 1 ≤ k := Nat.div_pos htw ht1
            have hH := harmonic_bounds_sharp hk1
            have hlk_le_lw : Real.log (k : ℝ) ≤ Real.log (w : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by
                calc k ≤ k * t := Nat.le_mul_of_pos_right k ht1
                  _ ≤ w := Nat.div_mul_le_self w t))
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hlog_step : Real.log (w : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (t : ℝ) := by
              rw [← Real.log_div (by positivity) hk1_pos.ne']
              refine Real.log_le_log (by positivity) ?_
              rw [div_le_iff₀ hk1_pos]
              have hlt : w < (k + 1) * t := by
                have h1 : t * k + w % t = w := Nat.div_add_mod w t
                have h2 : w % t < t := Nat.mod_lt w ht1
                nlinarith
              have hc : (w : ℝ) ≤ (((k + 1) * t : ℕ) : ℝ) := by exact_mod_cast hlt.le
              push_cast at hc ⊢; linarith
            have hlog_gap : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
              rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
              have hl := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
              have hfrac : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
                push_cast; field_simp [hk_pos.ne']; ring
              have h1k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) hk_pos.le
              linarith
            have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have h0 : w / t = 0 := Nat.div_eq_of_lt (by omega)
            rw [h0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_sub, abs_neg,
                abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hw))]
            have hlt : Real.log (w : ℝ) ≤ Real.log (t : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by omega : w ≤ t))
            linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
        rw [← mul_sub, abs_mul, abs_div, abs_of_pos ht_pos]
        calc |(μ t : ℝ)| / (t : ℝ) *
              |(∑ v ∈ Finset.Icc 1 (w / t), (1 : ℝ) / (v : ℝ)) - Real.log (w : ℝ)|
            ≤ (1 / (t : ℝ)) * (6 * (t : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_right hmu_le ht_pos.le) hdiff (abs_nonneg _) (by positivity)
          _ = 6 := by field_simp [ht_pos.ne']
    _ = 6 * (Q.divisors.card : ℝ) := by simp [mul_comm]

private lemma moebius_sq_eq_sum_sq_divisors {n : ℕ} (hn : 1 ≤ n) :
    (μ n : ℝ) ^ 2 = ∑ s ∈ Finset.Icc 1 (Nat.sqrt n), if s ^ 2 ∣ n then (μ s : ℝ) else 0 := by
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hr_pos : 1 ≤ r := Finset.one_le_prod fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hr_fac : ∀ p : ℕ, r.factorization p = n.factorization p / 2 := fun p => by
    dsimp only [r]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
        Finsupp.finsetSum_apply]
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp), Finsupp.single_eq_same]
      · intro q hq hqp
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq), Finsupp.single_apply,
            ite_eq_right hqp]
      · intro h; exact absurd hp h
    · have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0]; simp only [Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq), Finsupp.single_apply,
          ite_eq_right (fun h : q = p => hp (h ▸ hq))]
  have hiff : ∀ s : ℕ, (s ∈ Finset.Icc 1 (Nat.sqrt n) ∧ s ^ 2 ∣ n) ↔ s ∈ r.divisors := fun s => by
    constructor
    · rintro ⟨hsI, hsqd⟩
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsI).1
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)).mpr hsqd p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      rw [hr_fac p]; omega
    · intro hs
      have hsr := Nat.dvd_of_mem_divisors hs
      have hs1 := Nat.pos_of_mem_divisors hs
      have hsqd : s ^ 2 ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega)]
        intro p
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hsr p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        rw [hr_fac p] at hle; omega
      exact ⟨Finset.mem_Icc.mpr ⟨hs1, Nat.le_sqrt.mpr (by nlinarith [Nat.le_of_dvd hn hsqd])⟩, hsqd⟩
  have hsum_eq : (∑ s ∈ Finset.Icc 1 (Nat.sqrt n), if s ^ 2 ∣ n then (μ s : ℝ) else 0) =
      ∑ s ∈ r.divisors, (μ s : ℝ) := by
    rw [← Finset.sum_filter]; congr 1; ext s
    simp only [Finset.mem_filter]; exact hiff s
  rw [hsum_eq, sum_moebius_divisors]
  have hr1_iff : r = 1 ↔ Squarefree n := by
    constructor
    · intro hr1
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have h2 : 2 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by rw [sq]; exact hpp)
      have h0 : r.factorization p = 0 := by rw [hr1]; simp
      rw [hr_fac p] at h0; omega
    · intro hsq
      apply Nat.eq_of_factorization_eq (by omega) one_ne_zero
      intro p; rw [hr_fac p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hp : p.Prime
      · have hle1 : n.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          exact hp.not_isUnit (hsq p (by
            rw [show p * p = p ^ 2 by ring]
            exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd n p)))
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime n hp]
  by_cases hsq : Squarefree n
  · rw [ite_eq_left (hr1_iff.mpr hsq), ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; simp [← pow_mul]
  · rw [ite_eq_right (fun h => hsq (hr1_iff.mp h)),
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- Local constant `α_Q = ∑'_{s, (s, Q)=1} μ(s) / s²`. -/
private noncomputable def alphaQ (Q : ℕ) : ℝ :=
  ∑' s : ℕ, if Nat.Coprime s Q then (μ s : ℝ) / (s : ℝ) ^ 2 else 0

private lemma summable_inv_sq : Summable (fun s : ℕ => (1 : ℝ) / (s : ℝ) ^ 2) := by
  simpa only [one_div, show ∀ s : ℕ, (s : ℝ) ^ (2 : ℝ) = (s : ℝ) ^ 2 by intro s; norm_cast] using
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)

private lemma summable_alphaQ (Q : ℕ) :
    Summable (fun s : ℕ => if Nat.Coprime s Q then (μ s : ℝ) / (s : ℝ) ^ 2 else 0) := by
  refine Summable.of_norm_bounded summable_inv_sq fun s => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    have hmu : |(μ s : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree s
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
  · simp

private lemma abs_alphaQ_le_two (Q : ℕ) : |alphaQ Q| ≤ 2 := by
  have h1 : |alphaQ Q| ≤ ∑' s : ℕ, (1 : ℝ) / (s : ℝ) ^ 2 := by
    refine (norm_tsum_le_tsum_norm (summable_alphaQ Q).norm).trans ?_
    refine (summable_alphaQ Q).norm.tsum_le_tsum (fun s => ?_) summable_inv_sq
    split_ifs
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
      have hmu : |(μ s : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree s
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
        · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
    · simp
  have h2 : ∑' s : ℕ, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
    refine le_of_tendsto summable_inv_sq.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    by_cases hN : N = 0
    · subst hN; simp
    · have heq : ∑ s ∈ Finset.range N, (1 : ℝ) / (s : ℝ) ^ 2 =
          ∑ s ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (s : ℝ) ^ 2 := by
        rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.pos_of_ne_zero hN),
            Finset.sum_insert (by simp)]
        simp [show Finset.Ico 1 N = Finset.Icc 1 (N - 1) by ext k; simp; omega]
      rw [heq]; exact sum_inv_sq_le_two (N - 1)
  exact h1.trans h2

/-- Coprime squarefree harmonic sum approximation:
`∑_{k ≤ z, (k, Q)=1} μ(k)² / k = (φ(Q)/Q) α_Q log z + O(d(Q))`. -/
private lemma coprime_sqf_harmonic_approx {Q z : ℕ} (hQ : 1 ≤ Q) (hz : 1 ≤ z) :
    |(∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) ^ 2 / (k : ℝ)) -
      (((Nat.totient Q : ℝ) / (Q : ℝ)) * alphaQ Q) * Real.log (z : ℝ)| ≤
      48 * (Q.divisors.card : ℝ) := by
  have hswap :
      (∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) ^ 2 / (k : ℝ)) =
      ∑ s ∈ (Finset.Icc 1 (Nat.sqrt z)).filter (fun s => Nat.Coprime s Q),
        ((μ s : ℝ) / (s : ℝ) ^ 2) *
          ∑ u ∈ (Finset.Icc 1 (z / s ^ 2)).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ) := by
    have h1 :
        (∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q), (μ k : ℝ) ^ 2 / (k : ℝ)) =
        ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q),
          ∑ s ∈ Finset.Icc 1 (Nat.sqrt z), if s ^ 2 ∣ k then (μ s : ℝ) / (k : ℝ) else 0 :=
      Finset.sum_congr rfl fun k hk => by
        have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hkz := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        rw [moebius_sq_eq_sum_sq_divisors hk1, Finset.sum_div]
        have hsub : Finset.Icc 1 (Nat.sqrt k) ⊆ Finset.Icc 1 (Nat.sqrt z) :=
          Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt hkz)
        rw [← Finset.sum_subset hsub fun s hs_mem hnot => by
          simp only [Finset.mem_Icc, not_and, not_le] at hnot
          have hgt : Nat.sqrt k < s := hnot (Finset.mem_Icc.mp hs_mem).1
          have hnotd : ¬ s ^ 2 ∣ k := fun hd => by
            have := Nat.le_sqrt.mpr (show s * s ≤ k by rw [← sq]; exact Nat.le_of_dvd hk1 hd); omega
          simp [hnotd]]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 := (Finset.mem_Icc.mp hs).1
    by_cases hscop : Nat.Coprime s Q
    · rw [ite_eq_left hscop]
      rw [Finset.mul_sum]
      have hfilt :
          (∑ k ∈ (Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q),
            if s ^ 2 ∣ k then (μ s : ℝ) / (k : ℝ) else 0) =
          ∑ k ∈ ((Finset.Icc 1 z).filter (fun k => Nat.Coprime k Q)).filter (s ^ 2 ∣ ·),
            (μ s : ℝ) / (k : ℝ) := (Finset.sum_filter _ _).symm
      rw [hfilt]
      refine Finset.sum_nbij' (fun k => k / s ^ 2) (fun u => s ^ 2 * u) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        obtain ⟨u, rfl⟩ := hk.2
        have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
        rw [Nat.mul_div_cancel_left u (pow_pos hs1 2)]
        exact ⟨⟨hu1, (Nat.le_div_iff_mul_le (pow_pos hs1 2)).mpr (by linarith [hk.1.1.2])⟩,
          hk.1.2.coprime_dvd_left (dvd_mul_left u (s ^ 2))⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
        exact ⟨⟨⟨Nat.mul_pos (pow_pos hs1 2) hu.1.1,
          le_trans (Nat.mul_le_mul_left (s ^ 2) hu.1.2) (Nat.mul_div_le z (s ^ 2))⟩,
          (hscop.pow_left 2).mul_left hu.2⟩, dvd_mul_right (s ^ 2) u⟩
      · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
      · intro u _; exact Nat.mul_div_cancel_left u (pow_pos hs1 2)
      · intro k hk
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hk).2
        rw [Nat.mul_div_cancel_left u (pow_pos hs1 2)]; push_cast; ring
    · rw [ite_eq_right hscop]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkcop := (Finset.mem_filter.mp hk).2
      have hnotd : ¬ s ^ 2 ∣ k := fun hd =>
        hscop (hkcop.coprime_dvd_left (dvd_trans (dvd_pow_self s (by decide)) hd))
      simp [hnotd]
  rw [hswap]
  set S_s := (Finset.Icc 1 (Nat.sqrt z)).filter (fun s => Nat.Coprime s Q)
  set fQ : ℝ := (Nat.totient Q : ℝ) / (Q : ℝ)
  have hfQ_nn : 0 ≤ fQ := by positivity
  have hfQ_le : fQ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le Q) (by positivity)
  have hdQ_pos : (1 : ℝ) ≤ (Q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  -- Step 1: replace H_Q(z/s²) with fQ * log(z/s²)
  have h1 :
      |(∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) *
          ∑ u ∈ (Finset.Icc 1 (z / s ^ 2)).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ)) -
        ∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) * (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2))| ≤
      14 * (Q.divisors.card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ S_s, |((μ s : ℝ) / (s : ℝ) ^ 2) * _ - ((μ s : ℝ) / (s : ℝ) ^ 2) * _|
        ≤ ∑ s ∈ S_s, (7 * (Q.divisors.card : ℝ)) * ((1 : ℝ) / (s : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          have hsr : s ≤ Nat.sqrt z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
          have hsq_le : s ^ 2 ≤ z := by have := Nat.mul_le_mul hsr hsr; linarith [Nat.sqrt_le z]
          have hw1 : 1 ≤ z / s ^ 2 := Nat.div_pos hsq_le (pow_pos hs1 2)
          have hHQ := coprime_harmonic_approx hQ hw1
          have hlog_gap : |Real.log ((z / s ^ 2 : ℕ) : ℝ) - Real.log ((z : ℝ) / (s : ℝ) ^ 2)| ≤ 1 := by
            have hk_le : ((z / s ^ 2 : ℕ) : ℝ) ≤ (z : ℝ) / (s : ℝ) ^ 2 :=
              (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self z (s ^ 2))
            have hle0 : Real.log ((z / s ^ 2 : ℕ) : ℝ) ≤ Real.log ((z : ℝ) / (s : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) hk_le
            have hup : Real.log ((z : ℝ) / (s : ℝ) ^ 2) - Real.log ((z / s ^ 2 : ℕ) : ℝ) ≤ 1 := by
              rw [← Real.log_div (by positivity) (by positivity)]
              refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
              have hlt : z < (z / s ^ 2 + 1) * s ^ 2 := by
                have h1 : s ^ 2 * (z / s ^ 2) + z % s ^ 2 = z := Nat.div_add_mod z (s ^ 2)
                have h2 : z % s ^ 2 < s ^ 2 := Nat.mod_lt z (pow_pos hs1 2)
                nlinarith
              have hc : (z : ℝ) ≤ (((z / s ^ 2 + 1) * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlt.le
              push_cast at hc
              rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
              have hk1r : (1 : ℝ) ≤ ((z / s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hw1
              nlinarith
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hmu_le : |(μ s : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree s
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
            · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          have htri := abs_sub_le
            (∑ u ∈ (Finset.Icc 1 (z / s ^ 2)).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ))
            (fQ * Real.log ((z / s ^ 2 : ℕ) : ℝ))
            (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2))
          have hmid : |fQ * Real.log ((z / s ^ 2 : ℕ) : ℝ) - fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2)| ≤ 1 := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hfQ_nn]
            nlinarith
          rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
          calc |(μ s : ℝ)| / (s : ℝ) ^ 2 * _
              ≤ (1 / (s : ℝ) ^ 2) * (6 * (Q.divisors.card : ℝ) + 1) :=
                mul_le_mul (div_le_div_of_nonneg_right hmu_le (sq_nonneg _))
                  (by linarith) (abs_nonneg _) (by positivity)
            _ ≤ (7 * (Q.divisors.card : ℝ)) * ((1 : ℝ) / (s : ℝ) ^ 2) := by
                nlinarith [show (0 : ℝ) ≤ 1 / (s : ℝ) ^ 2 by positivity]
      _ ≤ (7 * (Q.divisors.card : ℝ)) * ∑ s ∈ Finset.Icc 1 (Nat.sqrt z), (1 : ℝ) / (s : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
              (by positivity)
      _ ≤ 14 * (Q.divisors.card : ℝ) := by
            nlinarith [sum_inv_sq_le_two (Nat.sqrt z)]
  -- Step 2: expand log(z / s²) = log z - 2 log s; bound log s term by 24
  have h2 :
      |(∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) * (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2))) -
        fQ * (∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) * Real.log (z : ℝ)| ≤ 24 := by
    have hrew : (∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) * (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2))) -
        fQ * (∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) * Real.log (z : ℝ) =
        -(2 * fQ * ∑ s ∈ S_s, ((μ s : ℝ) * Real.log (s : ℝ)) / (s : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [hrew, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * fQ)]
    have hsum_log : |∑ s ∈ S_s, ((μ s : ℝ) * Real.log (s : ℝ)) / (s : ℝ) ^ 2| ≤ 12 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s ∈ S_s, |((μ s : ℝ) * Real.log (s : ℝ)) / (s : ℝ) ^ 2|
          ≤ ∑ s ∈ Finset.Icc 1 (Nat.sqrt z), 4 * ((1 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ)) := by
            refine (Finset.sum_le_sum fun s hs => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
            have hmu_le : |(μ s : ℝ)| ≤ 1 := by
              by_cases hsq : Squarefree s
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
              · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            have hl := log_le_four_rpow_quarter (by exact_mod_cast hs1 : (1 : ℝ) ≤ (s : ℝ))
            have hsplit : (s : ℝ) ^ 2 = (s : ℝ) ^ (1 / 2 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hs_pos]; norm_num
            have hq : (s : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) (by norm_num)
            rw [abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hs1)),
                abs_of_nonneg (sq_nonneg (s : ℝ))]
            calc |(μ s : ℝ)| * Real.log (s : ℝ) / (s : ℝ) ^ 2
                ≤ 1 * (4 * (s : ℝ) ^ (1 / 2 : ℝ)) / ((s : ℝ) ^ (1 / 2 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)) := by
                  rw [hsplit]; exact div_le_div_of_nonneg_right
                    (mul_le_mul hmu_le (by linarith) (Real.log_nonneg (by exact_mod_cast hs1)) zero_le_one)
                    (by positivity)
              _ = 4 * ((1 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ)) := by
                  have hne : (s : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
                  field_simp [hne]
        _ = 4 * ∑ s ∈ Finset.Icc 1 (Nat.sqrt z), (1 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 12 := by linarith [sum_inv_rpow_three_half_le (Nat.sqrt z)]
    nlinarith
  -- Step 3: tail ∑_{s > √z} |μ(s)| / s² ≤ 1 / √z ≤ 2 / √(z) so times log z ≤ 4
  have h3 : |fQ * (∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) * Real.log (z : ℝ) -
      (fQ * alphaQ Q) * Real.log (z : ℝ)| ≤ 4 := by
    have hrew : fQ * (∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) * Real.log (z : ℝ) -
        (fQ * alphaQ Q) * Real.log (z : ℝ) =
        fQ * Real.log (z : ℝ) * ((∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) - alphaQ Q) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hfQ_nn (Real.log_nonneg (by exact_mod_cast hz)))]
    set M := Nat.sqrt z
    have hM1 : 1 ≤ M := Nat.le_sqrt.mpr (by omega)
    have htail : |(∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) - alphaQ Q| ≤ 1 / (M : ℝ) := by
      have hsp := ((summable_alphaQ Q).sum_add_tsum_nat_add (M + 1)).symm
      have hfin : ∑ s ∈ Finset.range (M + 1), (if Nat.Coprime s Q then (μ s : ℝ) / (s : ℝ) ^ 2 else 0) =
          ∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2 := by
        rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos M),
            Finset.sum_insert (by simp)]
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          div_zero, ite_self, zero_add]
        rw [show Finset.Ico 1 M.succ = Finset.Icc 1 M by ext k; simp]
        dsimp only [S_s, M]; rw [Finset.sum_filter]
      change |(∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) -
        ∑' s : ℕ, (if Nat.Coprime s Q then (μ s : ℝ) / (s : ℝ) ^ 2 else 0)| ≤ 1 / (M : ℝ)
      rw [hsp, hfin, sub_add_cancel_left, abs_neg]
      have hsh : Summable (fun s : ℕ =>
          if Nat.Coprime (s + (M + 1)) Q then (μ (s + (M + 1)) : ℝ) / ((s + (M + 1) : ℕ) : ℝ) ^ 2 else 0) :=
        (summable_alphaQ Q).comp_injective (add_left_injective (M + 1))
      have hsh_b : Summable (fun s : ℕ => (1 : ℝ) / ((s + (M + 1) : ℕ) : ℝ) ^ 2) :=
        summable_inv_sq.comp_injective (add_left_injective (M + 1))
      rw [← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hsh.norm).trans ?_
      refine (hsh.norm.tsum_le_tsum (fun s => ?_) hsh_b).trans ?_
      · split_ifs
        · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
          have hmu : |(μ (s + (M + 1)) : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree (s + (M + 1))
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
            · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
        · simp; positivity
      · refine le_of_tendsto hsh_b.hasSum.tendsto_sum_nat (Eventually.of_forall fun K => ?_)
        have heq : (∑ s ∈ Finset.range K, (1 : ℝ) / ((s + (M + 1) : ℕ) : ℝ) ^ 2) =
            ∑ n ∈ Finset.Icc (M + 1) (M + K), (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_bij (fun s _ => s + (M + 1))
            (fun s hs => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun n hn => ⟨n - (M + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun _ _ => rfl)
        rw [heq]; exact sum_inv_sq_tail_le hM1 (M + K)
    have hlog_z : Real.log (z : ℝ) ≤ 4 * (M : ℝ) := by
      have hsq : Real.sqrt (z : ℝ) ≤ (M + 1 : ℕ) := by
        have hlt : z < (M + 1) ^ 2 := Nat.lt_succ_sqrt' z
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hlt.le⟩
      have hl : Real.log (z : ℝ) = 2 * Real.log (Real.sqrt (z : ℝ)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h1 : Real.log (Real.sqrt (z : ℝ)) ≤ Real.sqrt (z : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (z : ℝ)))]
      have hM_cast : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        have : M + 1 ≤ 2 * M := by omega
        exact_mod_cast this
      linarith
    have hprod : fQ * Real.log (z : ℝ) * (1 / (M : ℝ)) ≤ 4 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      calc fQ * Real.log (z : ℝ) * (1 / (M : ℝ))
          ≤ 1 * (4 * (M : ℝ)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hfQ_le hlog_z (Real.log_nonneg (by exact_mod_cast hz)) zero_le_one)
              (by positivity)
        _ = 4 := by field_simp [hM_pos.ne']
    exact (mul_le_mul_of_nonneg_left htail (mul_nonneg hfQ_nn (Real.log_nonneg (by exact_mod_cast hz)))).trans hprod
  have ht1 := abs_sub_le
    (∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) *
      ∑ u ∈ (Finset.Icc 1 (z / s ^ 2)).filter (fun u => Nat.Coprime u Q), (1 : ℝ) / (u : ℝ))
    (∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) * (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2)))
    ((fQ * alphaQ Q) * Real.log (z : ℝ))
  have ht2 := abs_sub_le
    (∑ s ∈ S_s, ((μ s : ℝ) / (s : ℝ) ^ 2) * (fQ * Real.log ((z : ℝ) / (s : ℝ) ^ 2)))
    (fQ * (∑ s ∈ S_s, (μ s : ℝ) / (s : ℝ) ^ 2) * Real.log (z : ℝ))
    ((fQ * alphaQ Q) * Real.log (z : ℝ))
  linarith

/-- For squarefree `r ≥ 1`, `1 / φ(r) = (1 / r) * ∑_{m ∣ r} 1 / φ(m)`. -/
private lemma inv_totient_sqf_decomp {r : ℕ} (hr : 1 ≤ r) (hsq : Squarefree r) :
    (1 : ℝ) / (Nat.totient r : ℝ) =
      (1 / (r : ℝ)) * ∑ m ∈ r.divisors, (1 : ℝ) / (Nat.totient m : ℝ) := by
  have hsum : (∑ m ∈ r.divisors, (1 : ℝ) / (Nat.totient m : ℝ)) =
      ∏ p ∈ r.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have hf : r.divisors.filter Squarefree = r.divisors :=
      Finset.filter_true_of_mem fun m hm => hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hm)
    rw [← hf, divisors_sqf_eq_powerset_image hr,
        Finset.sum_image (injOn_prod_primes r.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp),
        Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    have hphi : (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := totient_prod_primes hTpr
    rw [hphi, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hsum, totient_cast_eq_prod hr]
  have hprod : (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ r.primeFactors, (1 + 1 / ((p : ℝ) - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
  have hne1 : (r : ℝ) ≠ 0 := by positivity
  have hne2 : (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith).ne'
  rw [div_mul_eq_mul_div, one_mul, eq_comm, div_eq_div_iff hne1 (mul_ne_zero hne1 hne2)]
  nlinarith

/-- Elementary bound `2^{ω(m)} / (m φ(m)) ≤ 4^16 / m^{3/2}` for squarefree `m ≥ 1`. -/
private lemma sqf_divisors_div_mul_totient_le {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) :
    (m.divisors.card : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ)) ≤
      (4 : ℝ) ^ 16 / (m : ℝ) ^ (3 / 2 : ℝ) := by
  have hd_eq : m.divisors.card = 2 ^ m.primeFactors.card := by
    have hf : m.divisors.filter Squarefree = m.divisors :=
      Finset.filter_true_of_mem fun d hd => hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [← hf, divisors_sqf_eq_powerset_image hm,
        Finset.card_image_of_injOn (injOn_prod_primes m.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp),
        Finset.card_powerset]
  have hphi_ge : (m : ℝ) / (2 : ℝ) ^ m.primeFactors.card ≤ (Nat.totient m : ℝ) := by
    rw [totient_cast_eq_prod hm, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_const, ← Finset.prod_inv_distrib]
    gcongr with p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h4_le : (4 : ℝ) ^ m.primeFactors.card ≤ (4 : ℝ) ^ 16 * Real.sqrt (m : ℝ) := by
    set S_s := m.primeFactors.filter (· < 16)
    set S_b := m.primeFactors.filter (16 ≤ ·)
    have hcard : m.primeFactors.card = S_s.card + S_b.card := by
      have hd : Disjoint S_s S_b := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hu : S_s ∪ S_b = m.primeFactors := by
        ext p; simp only [S_s, S_b, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : p < 16; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, by omega⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hs_le : S_s.card ≤ 16 :=
      (Finset.card_le_card (s := S_s) (t := Finset.range 16) fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans (by simp)
    have hb_le : (4 : ℝ) ^ S_b.card ≤ Real.sqrt (m : ℝ) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
      have hnat : 16 ^ S_b.card ≤ m :=
        (by rw [← Finset.prod_const]; gcongr with p hp; exact (Finset.mem_filter.mp hp).2 :
          16 ^ S_b.card ≤ ∏ p ∈ S_b, p).trans
          (Nat.le_of_dvd hm (Finset.prod_primes_dvd m
            (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
            (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)))
      calc ((4 : ℝ) ^ S_b.card) ^ 2 = (16 : ℝ) ^ S_b.card := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (m : ℝ) := by exact_mod_cast hnat
    rw [hcard, pow_add]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hs_le)
      hb_le (by positivity) (by positivity)
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hdiv_step : (m.divisors.card : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ)) ≤
      (4 : ℝ) ^ m.primeFactors.card / (m : ℝ) ^ 2 := by
    rw [hd_eq, Nat.cast_pow, Nat.cast_ofNat]
    have h4eq : ((2 : ℝ) ^ m.primeFactors.card) * ((2 : ℝ) ^ m.primeFactors.card) =
        (4 : ℝ) ^ m.primeFactors.card := by rw [← mul_pow]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ (Nat.totient m : ℝ) * (2 : ℝ) ^ m.primeFactors.card :=
      (div_le_iff₀ (by positivity)).mp hphi_ge
    have h1 : (m : ℝ) ^ 2 ≤ (Nat.totient m : ℝ) * (2 : ℝ) ^ m.primeFactors.card * (m : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    calc (2 : ℝ) ^ m.primeFactors.card * (m : ℝ) ^ 2
        ≤ (2 : ℝ) ^ m.primeFactors.card * ((Nat.totient m : ℝ) * (2 : ℝ) ^ m.primeFactors.card * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) * (Nat.totient m : ℝ)) := by rw [← h4eq]; ring
  refine hdiv_step.trans ?_
  have hsplit : (m : ℝ) ^ 2 = Real.sqrt (m : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ))]; norm_num
  rw [hsplit]
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
  calc (4 : ℝ) ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ))
      ≤ ((4 : ℝ) ^ 16 * Real.sqrt (m : ℝ)) / (Real.sqrt (m : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right h4_le (by positivity)
    _ = (4 : ℝ) ^ 16 / (m : ℝ) ^ (3 / 2 : ℝ) := by field_simp [hsm.ne']

private lemma summable_inv_rpow_three_half :
    Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
  simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)

private lemma summable_sqf_divisors_div_mul_totient :
    Summable (fun m : ℕ => (μ m : ℝ) ^ 2 * (m.divisors.card : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    (summable_inv_rpow_three_half.mul_left ((4 : ℝ) ^ 16))
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hsq : Squarefree m
    · have hmu1 : (μ m : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp [← pow_mul]
      rw [hmu1, one_mul, mul_one_div]
      exact sqf_divisors_div_mul_totient_le (Nat.pos_of_ne_zero hm) hsq
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; positivity

private lemma summable_sqf_div_mul_totient :
    Summable (fun m : ℕ => (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    summable_sqf_divisors_div_mul_totient
  by_cases hm : m = 0
  · subst hm; simp
  · have h1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1) (by positivity)

private lemma summable_sqf_log_div_mul_totient :
    Summable (fun m : ℕ => (μ m : ℝ) ^ 2 * Real.log (m : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) := by
  have h54 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (5 / 4 : ℝ)) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  refine Summable.of_nonneg_of_le (fun m => by
    by_cases hm : m = 0
    · subst hm; simp
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm)))
        (by positivity)) (fun m => ?_) (h54.mul_left (4 * (4 : ℝ) ^ 16))
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hsq : Squarefree m
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have h1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
      have hb := sqf_divisors_div_mul_totient_le hm1 hsq
      have hb' : (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ)) ≤
          (4 : ℝ) ^ 16 / (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        have h1sq : ((-1 : ℝ) ^ ArithmeticFunction.cardFactors m) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h1sq]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hb
      have hl := log_le_four_rpow_quarter (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
      have hsplit : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ))]; norm_num
      calc (μ m : ℝ) ^ 2 * Real.log (m : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))
          = ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * Real.log (m : ℝ) := by ring
        _ ≤ ((4 : ℝ) ^ 16 / (m : ℝ) ^ (3 / 2 : ℝ)) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hb' hl (Real.log_nonneg (by exact_mod_cast hm1)) (by positivity)
        _ = 4 * (4 : ℝ) ^ 16 * ((1 : ℝ) / (m : ℝ) ^ (5 / 4 : ℝ)) := by
            rw [hsplit]
            have hne : (m : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; positivity

/-- Exact constant identity (zero `ζ(2)` value required):
`∑'_{m, (m, Q)=1} (μ(m)² / (m φ(m))) * (φ(Q m) / (Q m)) * α_{Q m} = φ(Q) / Q`
for squarefree `Q ≥ 1`. -/
private lemma alpha_totient_sum_eq {Q : ℕ} (hQ : 1 ≤ Q) (_hQsq : Squarefree Q) :
    (∑' m : ℕ,
      if Nat.Coprime m Q then
        ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
          (((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) * alphaQ (Q * m))
      else 0) = (Nat.totient Q : ℝ) / (Q : ℝ) := by
  let g : ℕ → ℝ := fun m =>
    if Nat.Coprime m Q then
      ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
        (((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) * alphaQ (Q * m))
    else 0
  have hg_bound : ∀ m : ℕ, |g m| ≤ 2 * ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) := fun m => by
    dsimp only [g]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hphi_le : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) ≤ 1 := by
        by_cases h0 : Q * m = 0
        · simp [h0]
        · exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
      have ha := abs_alphaQ_le_two (Q * m)
      have hprod : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) * |alphaQ (Q * m)| ≤ 2 := by
        calc (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) * |alphaQ (Q * m)|
            ≤ 1 * 2 := mul_le_mul hphi_le ha (abs_nonneg _) zero_le_one
          _ = 2 := by norm_num
      nlinarith [show 0 ≤ (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ)) by positivity]
    · simp; positivity
  have hg_summ : Summable g :=
    Summable.of_norm_bounded (summable_sqf_div_mul_totient.mul_left 2) hg_bound
  -- Approximate by finite prime set S_N = (primes ≤ N) \ Q.primeFactors
  have happrox : ∀ N : ℕ, Q ≤ N →
      |(∑' m : ℕ, g m) - (Nat.totient Q : ℝ) / (Q : ℝ)| ≤
        (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) +
        2 * ∑' m : ℕ,
          (μ (m + (N + 1)) : ℝ) ^ 2 / (((m + (N + 1) : ℕ) : ℝ) * (Nat.totient (m + (N + 1)) : ℝ)) := by
    intro N hQN
    have hN1 : 1 ≤ N := le_trans hQ hQN
    set S_N := ((Finset.range (N + 1)).filter Nat.Prime) \ Q.primeFactors
    have hSN_pr : ∀ p ∈ S_N, p.Prime := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    -- Exact finite identity:
    have hfin_id :
        (∑ T ∈ S_N.powerset,
          let m := ∏ p ∈ T, p
          ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
            ((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) *
            ∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) =
        (Nat.totient Q : ℝ) / (Q : ℝ) := by
      have hterm : ∀ T ∈ S_N.powerset,
          ((1 : ℝ) / (((∏ p ∈ T, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ T, p) : ℝ))) *
            ((Nat.totient (Q * ∏ p ∈ T, p) : ℝ) / ((Q * ∏ p ∈ T, p : ℕ) : ℝ)) *
            (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) =
          ((Nat.totient Q : ℝ) / (Q : ℝ)) *
            (∏ p ∈ S_N, (1 - 1 / (p : ℝ) ^ 2)) *
            (∏ p ∈ T, (1 / ((p : ℝ) ^ 2 - 1))) := fun T hT => by
        have hTS := Finset.mem_powerset.mp hT
        have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hSN_pr p (hTS hp)
        set m := ∏ p ∈ T, p
        have hcop : Nat.Coprime Q m :=
          Nat.Coprime.prod_right fun p hp =>
            ((hTpr p hp).coprime_iff_not_dvd.mpr fun hpd =>
              (Finset.mem_sdiff.mp (hTS hp)).2 (Nat.mem_primeFactors.mpr ⟨hTpr p hp, hpd, by omega⟩)).symm
        have hphi_m : (Nat.totient m : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := totient_prod_primes hTpr
        have hphi_Qm : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) =
            ((Nat.totient Q : ℝ) / (Q : ℝ)) * ((Nat.totient m : ℝ) / (m : ℝ)) := by
          rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]; ring
        have hsplit_SN : ∏ p ∈ S_N, (1 - 1 / (p : ℝ) ^ 2) =
            (∏ p ∈ T, (1 - 1 / (p : ℝ) ^ 2)) * (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not S_N (· ∈ T)]
          have hf1 : S_N.filter (· ∈ T) = T := by
            ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTS h, h⟩⟩
          have hf2 : S_N.filter (fun p => p ∉ T) = S_N \ T := by ext p; simp [Finset.mem_sdiff]
          rw [hf1, hf2]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast Finset.prod_pos fun p hp => (hTpr p hp).pos
        have hT_eq : ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) * ((Nat.totient m : ℝ) / (m : ℝ)) =
            (∏ p ∈ T, (1 - 1 / (p : ℝ) ^ 2)) * (∏ p ∈ T, (1 / ((p : ℝ) ^ 2 - 1))) := by
          have hphi_ne : (Nat.totient m : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun p hp => (hTpr p hp).pos)).ne'
          rw [show ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) * ((Nat.totient m : ℝ) / (m : ℝ)) =
              1 / (m : ℝ) ^ 2 by field_simp [hm_pos.ne', hphi_ne],
              ← Finset.prod_mul_distrib]
          have hm_cast : (m : ℝ) ^ 2 = ∏ p ∈ T, (p : ℝ) ^ 2 := by
            dsimp only [m]; rw [Nat.cast_prod, Finset.prod_pow]
          rw [hm_cast, show (1 : ℝ) / ∏ p ∈ T, (p : ℝ) ^ 2 = ∏ p ∈ T, (1 / (p : ℝ) ^ 2) by
            rw [Finset.prod_div_distrib, Finset.prod_const_one]]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hTpr p hp).two_le
          field_simp [(by linarith : (p : ℝ) ≠ 0), (by nlinarith : (p : ℝ) ^ 2 - 1 ≠ 0)]
        rw [hphi_Qm, hsplit_SN]
        calc ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
              (((Nat.totient Q : ℝ) / (Q : ℝ)) * ((Nat.totient m : ℝ) / (m : ℝ))) *
              (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2))
            = ((Nat.totient Q : ℝ) / (Q : ℝ)) *
              (((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) * ((Nat.totient m : ℝ) / (m : ℝ))) *
              (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) := by ring
          _ = ((Nat.totient Q : ℝ) / (Q : ℝ)) *
              ((∏ p ∈ T, (1 - 1 / (p : ℝ) ^ 2)) * (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2))) *
              (∏ p ∈ T, (1 / ((p : ℝ) ^ 2 - 1))) := by rw [hT_eq]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add, mul_assoc]
      suffices h1 : (∏ p ∈ S_N, (1 - 1 / (p : ℝ) ^ 2)) *
          (∏ p ∈ S_N, (1 + 1 / ((p : ℝ) ^ 2 - 1))) = 1 by rw [h1, mul_one]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSN_pr p hp).two_le
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by nlinarith : (p : ℝ) ^ 2 - 1 ≠ 0)]; ring
    -- Compare each finite term's Euler product with alphaQ (Q * m):
    have hprod_alpha : ∀ T ∈ S_N.powerset,
        |(∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) - alphaQ (Q * ∏ p ∈ T, p)| ≤ 2 / (N : ℝ) := by
      intro T hT
      have hTS := Finset.mem_powerset.mp hT
      set U := S_N \ T
      set m := ∏ p ∈ T, p
      have hU_pr : ∀ p ∈ U, p.Prime := fun p hp => hSN_pr p (Finset.mem_sdiff.mp hp).1
      -- Expand ∏_{p ∈ U} (1 - 1/p²) as sum over s ∈ U.powerset.image (∏)
      have hprod_sum : (∏ p ∈ U, (1 - 1 / (p : ℝ) ^ 2)) =
          ∑ s ∈ U.powerset.image (fun V => ∏ p ∈ V, p), (μ s : ℝ) / (s : ℝ) ^ 2 := by
        rw [Finset.sum_image (injOn_prod_primes U hU_pr),
            show (∏ p ∈ U, (1 - 1 / (p : ℝ) ^ 2)) =
              ∏ p ∈ U, (1 + (-(1 / (p : ℝ) ^ 2))) from Finset.prod_congr rfl fun _ _ => by ring,
            Finset.prod_one_add]
        refine Finset.sum_congr rfl fun V hV => ?_
        have hVpr : ∀ p ∈ V, p.Prime := fun p hp => hU_pr p (Finset.mem_powerset.mp hV hp)
        have hmu : (μ (∏ p ∈ V, p) : ℝ) = (-1 : ℝ) ^ V.card := moebius_prod_primes hVpr
        rw [hmu, Nat.cast_prod, Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one,
            Finset.prod_pow]; ring
      -- Split both sums at s ≤ N; they agree identically for s ∈ Icc 1 N!
      set A := U.powerset.image (fun V => ∏ p ∈ V, p)
      set f := fun s : ℕ => if Nat.Coprime s (Q * m) then (μ s : ℝ) / (s : ℝ) ^ 2 else 0
      have hA_cop : ∀ s ∈ A, Squarefree s ∧ Nat.Coprime s (Q * m) := fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨V, hV, rfl⟩
        have hVU := Finset.mem_powerset.mp hV
        have hVpr : ∀ p ∈ V, p.Prime := fun p hp => hU_pr p (hVU hp)
        refine ⟨squarefree_prod_primes hVpr, Nat.Coprime.prod_left fun p hp => ?_⟩
        have hpU := hVU hp
        have hpSN := (Finset.mem_sdiff.mp hpU).1
        have hpnotT := (Finset.mem_sdiff.mp hpU).2
        have hpnotQ := (Finset.mem_sdiff.mp hpSN).2
        have hcQ : Nat.Coprime p Q := (hVpr p hp).coprime_iff_not_dvd.mpr fun hpd =>
          hpnotQ (Nat.mem_primeFactors.mpr ⟨hVpr p hp, hpd, by omega⟩)
        have hcm : Nat.Coprime p m := Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes (hVpr p hp) (hSN_pr q (hTS hq))).mpr fun heq => hpnotT (heq ▸ hq)
        exact hcQ.mul_right hcm
      have hagree : (∑ s ∈ A.filter (· ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2) =
          ∑ s ∈ Finset.range (N + 1), f s := by
        have hsub : A.filter (· ≤ N) =
            (Finset.range (N + 1)).filter (fun s => Squarefree s ∧ Nat.Coprime s (Q * m)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hsA, hsN⟩; exact ⟨by omega, hA_cop s hsA⟩
          · rintro ⟨hsN, hsq, hcop⟩
            have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => not_squarefree_zero (h0 ▸ hsq)
            refine ⟨Finset.mem_image.mpr ⟨s.primeFactors, Finset.mem_powerset.mpr ?_,
              prod_primeFactors_of_squarefree hsq⟩, by omega⟩
            intro p hp
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hps := Nat.dvd_of_mem_primeFactors hp
            have hple : p ≤ N := le_trans (Nat.le_of_dvd hs1 hps) (by omega)
            have hndQ : ¬ p ∣ Q := fun h => hpr.not_dvd_one
              (hcop ▸ Nat.dvd_gcd hps (dvd_mul_of_dvd_left h m))
            have hndm : ¬ p ∣ m := fun h => hpr.not_dvd_one
              (hcop ▸ Nat.dvd_gcd hps (dvd_mul_of_dvd_right h Q))
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩,
                fun h => hndQ (Nat.dvd_of_mem_primeFactors h)⟩,
              fun hpT => hndm (Finset.dvd_prod_of_mem _ hpT)⟩
        rw [hsub]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun s => Squarefree s ∧ Nat.Coprime s (Q * m))]
        have hz : ∑ s ∈ (Finset.range (N + 1)).filter (fun s => ¬ (Squarefree s ∧ Nat.Coprime s (Q * m))), f s = 0 :=
          Finset.sum_eq_zero fun s hs => by
            have hnot := (Finset.mem_filter.mp hs).2
            dsimp only [f]
            by_cases hc : Nat.Coprime s (Q * m)
            · have hnsq : ¬ Squarefree s := fun hsq => hnot ⟨hsq, hc⟩
              simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
            · simp [hc]
        rw [hz, add_zero]
        exact Finset.sum_congr rfl fun s hs => by simp [f, (Finset.mem_filter.mp hs).2.2]
      have htail1 : |∑ s ∈ A.filter (fun s => ¬ s ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2| ≤ 1 / (N : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        set K := max N (A.sup id)
        have hsub : A.filter (fun s => ¬ s ≤ N) ⊆ Finset.Icc (N + 1) K := fun s hs => by
          have hsA := (Finset.mem_filter.mp hs).1
          have hgt := (Finset.mem_filter.mp hs).2
          exact Finset.mem_Icc.mpr ⟨by omega, le_trans (Finset.le_sup (f := id) hsA) (le_max_right _ _)⟩
        calc ∑ s ∈ A.filter (fun s => ¬ s ≤ N), |(μ s : ℝ) / (s : ℝ) ^ 2|
            ≤ ∑ s ∈ A.filter (fun s => ¬ s ≤ N), (1 : ℝ) / (s : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
              have hmu : |(μ s : ℝ)| ≤ 1 := by
                by_cases hsq : Squarefree s
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
                · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
              exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
          _ ≤ ∑ s ∈ Finset.Icc (N + 1) K, (1 : ℝ) / (s : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 1 / (N : ℝ) := sum_inv_sq_tail_le hN1 K
      have htail2 : |∑' s : ℕ, f (s + (N + 1))| ≤ 1 / (N : ℝ) := by
        have hsh : Summable (fun s : ℕ => f (s + (N + 1))) :=
          (summable_alphaQ (Q * m)).comp_injective (add_left_injective (N + 1))
        have hsb : Summable (fun s : ℕ => (1 : ℝ) / ((s + (N + 1) : ℕ) : ℝ) ^ 2) :=
          summable_inv_sq.comp_injective (add_left_injective (N + 1))
        rw [← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hsh.norm).trans ?_
        refine (hsh.norm.tsum_le_tsum (fun s => ?_) hsb).trans ?_
        · dsimp only [f]; split_ifs
          · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (_ : ℝ))]
            have hmu : |(μ (s + (N + 1)) : ℝ)| ≤ 1 := by
              by_cases hsq : Squarefree (s + (N + 1))
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
              · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
          · simp; positivity
        · refine le_of_tendsto hsb.hasSum.tendsto_sum_nat (Eventually.of_forall fun K => ?_)
          have heq : (∑ s ∈ Finset.range K, (1 : ℝ) / ((s + (N + 1) : ℕ) : ℝ) ^ 2) =
              ∑ n ∈ Finset.Icc (N + 1) (N + K), (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_bij (fun s _ => s + (N + 1))
              (fun s hs => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
              (fun _ _ _ _ h => by omega)
              (fun n hn => ⟨n - (N + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
                by have := Finset.mem_Icc.mp hn; omega⟩)
              (fun _ _ => rfl)
          rw [heq]; exact sum_inv_sq_tail_le hN1 (N + K)
      rw [hprod_sum, ← Finset.sum_filter_add_sum_filter_not A (· ≤ N), hagree]
      change |(∑ s ∈ Finset.range (N + 1), f s) + (∑ s ∈ A.filter (fun s => ¬ s ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2) -
        ∑' s : ℕ, f s| ≤ 2 / (N : ℝ)
      rw [← (summable_alphaQ (Q * m)).sum_add_tsum_nat_add (N + 1)]
      have hrew : (∑ s ∈ Finset.range (N + 1), f s) + (∑ s ∈ A.filter (fun s => ¬ s ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2) -
          ((∑ s ∈ Finset.range (N + 1), f s) + ∑' s : ℕ, f (s + (N + 1))) =
          (∑ s ∈ A.filter (fun s => ¬ s ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2) -
          ∑' s : ℕ, f (s + (N + 1)) := by ring
      rw [hrew]
      have htri := abs_sub (∑ s ∈ A.filter (fun s => ¬ s ≤ N), (μ s : ℝ) / (s : ℝ) ^ 2)
        (∑' s : ℕ, f (s + (N + 1)))
      linarith [show (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
    -- Combine finite sum comparison + tail of g beyond N
    set Mset := S_N.powerset.image (fun T => ∏ p ∈ T, p)
    have hMset_sub : ∀ m : ℕ, m ≤ N → g m ≠ 0 → m ∈ Mset := fun m hmN hgm => by
      have hcop : Nat.Coprime m Q := by
        by_contra hnc; apply hgm; simp [g, hnc]
      have hsq : Squarefree m := by
        by_contra hnsq; apply hgm; simp [g, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => not_squarefree_zero (h0 ▸ hsq)
      refine Finset.mem_image.mpr ⟨m.primeFactors, Finset.mem_powerset.mpr ?_,
        prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ N := le_trans (Nat.le_of_dvd hm1 hpm) hmN
      have hndQ : ¬ p ∣ Q := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩,
        fun h => hndQ (Nat.dvd_of_mem_primeFactors h)⟩
    have hpart_diff : |(∑ m ∈ Mset, g m) - (Nat.totient Q : ℝ) / (Q : ℝ)| ≤
        (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) := by
      rw [← hfin_id, Finset.sum_image (injOn_prod_primes S_N hSN_pr), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ T ∈ S_N.powerset,
          |g (∏ p ∈ T, p) -
            ((1 : ℝ) / (((∏ p ∈ T, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ T, p) : ℝ))) *
              ((Nat.totient (Q * ∏ p ∈ T, p) : ℝ) / ((Q * ∏ p ∈ T, p : ℕ) : ℝ)) *
              (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2))| ≤
          ((μ (∏ p ∈ T, p) : ℝ) ^ 2 / (((∏ p ∈ T, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ T, p) : ℝ))) *
            (2 / (N : ℝ)) := fun T hT => by
        have hTS := Finset.mem_powerset.mp hT
        have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hSN_pr p (hTS hp)
        set m := ∏ p ∈ T, p
        have hcop : Nat.Coprime m Q := Nat.Coprime.prod_left fun p hp =>
          (hTpr p hp).coprime_iff_not_dvd.mpr fun hpd =>
            (Finset.mem_sdiff.mp (hTS hp)).2 (Nat.mem_primeFactors.mpr ⟨hTpr p hp, hpd, by omega⟩)
        have hmu1 : (μ m : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree (squarefree_prod_primes hTpr)]
          push_cast; simp [← pow_mul]
        have hphi_le : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) ≤ 1 := by
          have hm1 : 1 ≤ m := Finset.one_le_prod fun p hp => (hTpr p hp).pos
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
        dsimp only [g]; rw [ite_eq_left hcop, hmu1]
        have hrew : ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
            (((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) * alphaQ (Q * m)) -
            ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
            ((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) *
            (∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) =
            -((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
            ((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) *
            ((∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) - alphaQ (Q * m)) := by ring
        rw [hrew, neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) *
              ((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) *
              |(∏ p ∈ S_N \ T, (1 - 1 / (p : ℝ) ^ 2)) - alphaQ (Q * m)|
            ≤ ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) * 1 * (2 / (N : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hphi_le (by positivity))
                (hprod_alpha T hT) (abs_nonneg _) (by positivity)
          _ = ((1 : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) := by ring
      calc ∑ T ∈ S_N.powerset, _
          ≤ ∑ T ∈ S_N.powerset,
              ((μ (∏ p ∈ T, p) : ℝ) ^ 2 / (((∏ p ∈ T, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ T, p) : ℝ))) *
                (2 / (N : ℝ)) := Finset.sum_le_sum hterm_le
        _ = (∑ m ∈ Mset, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) := by
              rw [← Finset.sum_mul, Finset.sum_image (injOn_prod_primes S_N hSN_pr)]
        _ ≤ (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (summable_sqf_div_mul_totient.sum_le_tsum Mset fun _ _ => by positivity)
                (by positivity)
    -- Bound |∑' g - ∑_{m ∈ Mset} g| ≤ 2 * ∑' m, μ(m+N+1)² / ((m+N+1) φ(m+N+1))
    have htail_g : |(∑' m : ℕ, g m) - ∑ m ∈ Mset, g m| ≤
        2 * ∑' m : ℕ,
          (μ (m + (N + 1)) : ℝ) ^ 2 / (((m + (N + 1) : ℕ) : ℝ) * (Nat.totient (m + (N + 1)) : ℝ)) := by
      have hhas := hg_summ.hasSum
      have hsub_sum : Summable (fun m : ℕ => if m ∉ Mset then g m else 0) :=
        Summable.of_norm_bounded hg_summ.norm fun m => by split_ifs <;> simp
      have hsplit_eq : (∑' m : ℕ, g m) - ∑ m ∈ Mset, g m =
          ∑' m : ℕ, if m ∉ Mset then g m else 0 := by
        have h1 : g = (fun m => if m ∈ Mset then g m else 0) + (fun m => if m ∉ Mset then g m else 0) := by
          funext m; simp only [Pi.add_apply]; by_cases h : m ∈ Mset <;> simp [h]
        have hs1 : Summable (fun m : ℕ => if m ∈ Mset then g m else 0) :=
          summable_of_ne_finset_zero (s := Mset) fun m hm => ite_eq_right hm
        have hts1 : (∑' m : ℕ, if m ∈ Mset then g m else 0) = ∑ m ∈ Mset, g m := by
          rw [tsum_eq_sum (s := Mset) fun m hm => by simp [hm]]
          exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
        have hadd : (∑' m : ℕ, g m) = (∑' m : ℕ, if m ∈ Mset then g m else 0) +
            (∑' m : ℕ, if m ∉ Mset then g m else 0) := by
          conv_lhs => rw [h1]
          exact hs1.tsum_add hsub_sum
        calc (∑' m : ℕ, g m) - ∑ m ∈ Mset, g m
            = (∑' m : ℕ, if m ∈ Mset then g m else 0) + (∑' m : ℕ, if m ∉ Mset then g m else 0) -
                ∑ m ∈ Mset, g m := by rw [hadd]
          _ = ∑' m : ℕ, if m ∉ Mset then g m else 0 := by rw [hts1]; ring
      rw [hsplit_eq]
      have hsh_b : Summable (fun m : ℕ =>
          2 * ((μ (m + (N + 1)) : ℝ) ^ 2 / (((m + (N + 1) : ℕ) : ℝ) * (Nat.totient (m + (N + 1)) : ℝ)))) :=
        (summable_sqf_div_mul_totient.comp_injective (add_left_injective (N + 1))).mul_left 2
      have hshift_eq : (∑' m : ℕ, if m ∉ Mset then g m else 0) =
          ∑' m : ℕ, if m + (N + 1) ∉ Mset then g (m + (N + 1)) else 0 := by
        rw [← hsub_sum.sum_add_tsum_nat_add (N + 1)]
        have hz : ∑ m ∈ Finset.range (N + 1), (if m ∉ Mset then g m else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            by_cases hgm : g m = 0
            · simp [hgm]
            · simp [hMset_sub m (by have := Finset.mem_range.mp hm; omega) hgm]
        rw [hz, zero_add]
      rw [hshift_eq]
      have hsh_sub : Summable (fun m : ℕ => if m + (N + 1) ∉ Mset then g (m + (N + 1)) else 0) :=
        hsub_sum.comp_injective (add_left_injective (N + 1))
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hsh_sub.norm).trans ?_
      rw [← tsum_mul_left]
      refine hsh_sub.norm.tsum_le_tsum (fun m => ?_) hsh_b
      split_ifs
      · rw [norm_zero]; positivity
      · rw [Real.norm_eq_abs]; exact hg_bound (m + (N + 1))
    linarith [abs_sub_le (∑' m : ℕ, g m) (∑ m ∈ Mset, g m) ((Nat.totient Q : ℝ) / (Q : ℝ))]
  -- Send N → ∞!
  have htend_rhs : Tendsto (fun N : ℕ =>
      (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)) +
      2 * ∑' m : ℕ,
        (μ (m + (N + 1)) : ℝ) ^ 2 / (((m + (N + 1) : ℕ) : ℝ) * (Nat.totient (m + (N + 1)) : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ =>
        (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) * (2 / (N : ℝ)))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.mul ht
    have h2 : Tendsto (fun N : ℕ => ∑' m : ℕ,
        (μ (m + (N + 1)) : ℝ) ^ 2 / (((m + (N + 1) : ℕ) : ℝ) * (Nat.totient (m + (N + 1)) : ℝ)))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun K : ℕ => ∑' m : ℕ,
          (μ (m + K) : ℝ) ^ 2 / (((m + K : ℕ) : ℝ) * (Nat.totient (m + K) : ℝ))) atTop (𝓝 0) := by
        have hsub : ∀ K : ℕ, (∑' m : ℕ,
            (μ (m + K) : ℝ) ^ 2 / (((m + K : ℕ) : ℝ) * (Nat.totient (m + K) : ℝ))) =
            (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) -
            ∑ m ∈ Finset.range K, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ)) := fun K => by
          linarith [summable_sqf_div_mul_totient.sum_add_tsum_nat_add K]
        simp_rw [hsub]
        have ht0 : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K,
            (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) atTop
            (𝓝 (∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ)))) :=
          summable_sqf_div_mul_totient.hasSum.tendsto_sum_nat
        have ht1 := (tendsto_const_nhds (x := ∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ)))).sub ht0
        rw [sub_self] at ht1; exact ht1
      exact ht.comp (tendsto_add_atTop_nat 1)
    simpa using h1.add (tendsto_const_nhds.mul h2)
  have hle0 : |(∑' m : ℕ, g m) - (Nat.totient Q : ℝ) / (Q : ℝ)| ≤ 0 :=
    ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨Q, happrox⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Elementary asymptotic for the coprime squarefree totient harmonic sum:
for squarefree `Q ≥ 1`, `∑_{r ≤ y, (r, Q)=1} μ(r)² / φ(r) = (φ(Q)/Q) log y + O_Q(1)`. -/
private lemma sum_moebius_sq_div_totient_coprime_approx {Q : ℕ} (hQ : 1 ≤ Q) (hQsq : Squarefree Q) :
    ∃ C : ℝ, ∀ y : ℕ, 1 ≤ y →
      |(∑ r ∈ (Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q),
          (μ r : ℝ) ^ 2 / (Nat.totient r : ℝ)) -
        ((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (y : ℝ)| ≤ C := by
  set S_d : ℝ := ∑' m : ℕ, (μ m : ℝ) ^ 2 * (m.divisors.card : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))
  set S_1 : ℝ := ∑' m : ℕ, (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))
  set S_l : ℝ := ∑' m : ℕ, (μ m : ℝ) ^ 2 * Real.log (m : ℝ) / ((m : ℝ) * (Nat.totient m : ℝ))
  set S54 : ℝ := ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (5 / 4 : ℝ)
  refine ⟨50 * (Q.divisors.card : ℝ) * S_d + 2 * S_l + 8 * (4 : ℝ) ^ 16 * S54, fun y hy => ?_⟩
  -- Rewrite via r = m * k with (m, k) = 1:
  have hrew :
      (∑ r ∈ (Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q),
        (μ r : ℝ) ^ 2 / (Nat.totient r : ℝ)) =
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m Q),
        ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
          ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)),
            (μ k : ℝ) ^ 2 / (k : ℝ) := by
    have h1 :
        (∑ r ∈ (Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q),
          (μ r : ℝ) ^ 2 / (Nat.totient r : ℝ)) =
        ∑ r ∈ (Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q),
          ∑ m ∈ Finset.Icc 1 y,
            if m ∣ r then
              ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
                ((μ (r / m) : ℝ) ^ 2 / ((r / m : ℕ) : ℝ)) *
                (if Nat.Coprime (r / m) m then 1 else 0)
            else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hry := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
      by_cases hsq : Squarefree r
      · have hmu1 : (μ r : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp [← pow_mul]
        rw [hmu1, inv_totient_sqf_decomp hr1 hsq, Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 y).filter (· ∣ r) = r.divisors := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hr1,
            le_trans (Nat.le_of_dvd hr1 h.1) hry⟩, h.1⟩⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmd := Nat.dvd_of_mem_divisors hm
        have hm1 := Nat.pos_of_mem_divisors hm
        have hq1 : 1 ≤ r / m := Nat.div_pos (Nat.le_of_dvd hr1 hmd) hm1
        have hrm : m * (r / m) = r := Nat.mul_div_cancel' hmd
        have hsq_m : Squarefree m := hsq.squarefree_of_dvd hmd
        have hsq_q : Squarefree (r / m) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmd)
        have hcop_qm : Nat.Coprime (r / m) m := by
          by_contra hnc
          obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          exact hp.not_isUnit (hsq p (by rw [← hrm]; exact mul_dvd_mul h2 h1))
        have hmu_m : (μ m : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_m]; push_cast; simp [← pow_mul]
        have hmu_q : (μ (r / m) : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_q]; push_cast; simp [← pow_mul]
        have hr_cast : (r : ℝ) = (m : ℝ) * ((r / m : ℕ) : ℝ) := by exact_mod_cast hrm.symm
        rw [hmu_m, hmu_q, ite_eq_left hcop_qm, hr_cast]; ring
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hmd hcop
        · have hrm : m * (r / m) = r := Nat.mul_div_cancel' hmd
          have hnot : ¬ Squarefree m ∨ ¬ Squarefree (r / m) := by
            by_contra h; push Not at h
            exact hsq (by rw [← hrm]; exact (Nat.squarefree_mul hcop.symm).mpr h)
          rcases hnot with hn1 | hn2 <;>
            simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by assumption)]
        · ring
        · rfl
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    by_cases hmcop : Nat.Coprime m Q
    · rw [ite_eq_left hmcop, Finset.mul_sum]
      have hfilt :
          (∑ r ∈ (Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q),
            if m ∣ r then
              ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
                ((μ (r / m) : ℝ) ^ 2 / ((r / m : ℕ) : ℝ)) *
                (if Nat.Coprime (r / m) m then 1 else 0)
            else 0) =
          ∑ r ∈ ((Finset.Icc 1 y).filter (fun r => Nat.Coprime r Q)).filter
            (fun r => m ∣ r ∧ Nat.Coprime (r / m) m),
            ((μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))) *
              ((μ (r / m) : ℝ) ^ 2 / ((r / m : ℕ) : ℝ)) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h0 : Nat.Coprime r Q <;> by_cases h1 : m ∣ r <;> by_cases h2 : Nat.Coprime (r / m) m <;>
          simp [h0, h1, h2]
      rw [hfilt]
      refine Finset.sum_nbij' (fun r => r / m) (fun k => m * k) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        obtain ⟨k, rfl⟩ := hr.2.1
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hr
        rw [Nat.mul_div_cancel_left k hm1] at hr ⊢
        exact ⟨⟨hk1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith [hr.1.1.2])⟩,
          Nat.Coprime.mul_right (hr.1.2.coprime_dvd_left (dvd_mul_left k m)) hr.2.2⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        rw [Nat.mul_div_cancel_left k hm1]
        exact ⟨⟨⟨Nat.mul_pos hm1 hk.1.1,
          le_trans (Nat.mul_le_mul_left m hk.1.2) (Nat.mul_div_le y m)⟩,
          hmcop.mul_left (hk.2.coprime_dvd_right (dvd_mul_right Q m))⟩,
          dvd_mul_right m k, hk.2.coprime_dvd_right (dvd_mul_left m Q)⟩
      · intro r hr; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2.1
      · intro k _; exact Nat.mul_div_cancel_left k hm1
      · intro _ _; rfl
    · rw [ite_eq_right hmcop]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrcop := (Finset.mem_filter.mp hr).2
      have hnd : ¬ m ∣ r := fun h => hmcop (hrcop.coprime_dvd_left h)
      simp [hnd]
  rw [hrew]
  set Mset := (Finset.Icc 1 y).filter (fun m => Nat.Coprime m Q)
  let cQm : ℕ → ℝ := fun m => ((Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ)) * alphaQ (Q * m)
  let w : ℕ → ℝ := fun m => (μ m : ℝ) ^ 2 / ((m : ℝ) * (Nat.totient m : ℝ))
  let g : ℕ → ℝ := fun m => if Nat.Coprime m Q then w m * cQm m else 0
  have hg_eq : ∑' m : ℕ, g m = (Nat.totient Q : ℝ) / (Q : ℝ) := alpha_totient_sum_eq hQ hQsq
  have hS1 : ∀ s : Finset ℕ, ∑ m ∈ s, w m ≤ S_1 :=
    fun s => summable_sqf_div_mul_totient.sum_le_tsum s fun _ _ => by positivity
  have hSd : ∀ s : Finset ℕ, ∑ m ∈ s, w m * (m.divisors.card : ℝ) ≤ S_d := fun s => by
    have h1 := summable_sqf_divisors_div_mul_totient.sum_le_tsum s fun _ _ => by positivity
    refine (Finset.sum_congr rfl fun m _ => ?_).le.trans h1
    dsimp only [w]; ring
  -- Error 1: replace coprime squarefree harmonic sum with cQm m * log(y/m)
  have hE1 : |(∑ m ∈ Mset, w m *
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)),
          (μ k : ℝ) ^ 2 / (k : ℝ)) -
      ∑ m ∈ Mset, w m * (cQm m * Real.log ((y : ℝ) / (m : ℝ)))| ≤
      50 * (Q.divisors.card : ℝ) * S_d := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Mset, |w m * _ - w m * _|
        ≤ ∑ m ∈ Mset, (50 * (Q.divisors.card : ℝ)) * (w m * (m.divisors.card : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hmy := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have hcop := (Finset.mem_filter.mp hm).2
          have hkm1 : 1 ≤ y / m := Nat.div_pos hmy hm1
          have hQmc := coprime_sqf_harmonic_approx (Nat.mul_pos hQ hm1) hkm1
          have hcard_le : ((Q * m).divisors.card : ℝ) ≤ (Q.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
            have hdiv : (Q * m).divisors.card = Q.divisors.card * m.divisors.card :=
              hcop.symm.card_divisors_mul
            exact_mod_cast hdiv.le
          have hlog_gap : |Real.log ((y / m : ℕ) : ℝ) - Real.log ((y : ℝ) / (m : ℝ))| ≤ 1 := by
            have hk_le : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
              (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self y m)
            have hle0 := Real.log_le_log (by positivity) hk_le
            have hup : Real.log ((y : ℝ) / (m : ℝ)) - Real.log ((y / m : ℕ) : ℝ) ≤ 1 := by
              rw [← Real.log_div (by positivity) (by positivity)]
              refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
              have hlt : y < (y / m + 1) * m := by
                have h1 : m * (y / m) + y % m = y := Nat.div_add_mod y m
                have h2 : y % m < m := Nat.mod_lt y hm1
                nlinarith
              have hc : (y : ℝ) ≤ (((y / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt.le
              push_cast at hc
              rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
              have hk1r : (1 : ℝ) ≤ ((y / m : ℕ) : ℝ) := by exact_mod_cast hkm1
              nlinarith
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hcQm_le : |cQm m| ≤ 2 := by
            dsimp only [cQm]; rw [abs_mul, abs_of_nonneg (by positivity)]
            have h1 : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
            exact (mul_le_mul h1 (abs_alphaQ_le_two (Q * m)) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          have htri := abs_sub_le
            (∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)), (μ k : ℝ) ^ 2 / (k : ℝ))
            (cQm m * Real.log ((y / m : ℕ) : ℝ))
            (cQm m * Real.log ((y : ℝ) / (m : ℝ)))
          have hmid : |cQm m * Real.log ((y / m : ℕ) : ℝ) - cQm m * Real.log ((y : ℝ) / (m : ℝ))| ≤ 2 := by
            rw [← mul_sub, abs_mul]
            exact (mul_le_mul hcQm_le hlog_gap (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
          have hdQm_ge1 : (1 : ℝ) ≤ (Q.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
            have h1 : (1 : ℝ) ≤ (Q.divisors.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
            have h2 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
            nlinarith
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w m)]
          have herr_le : |((∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)),
              (μ k : ℝ) ^ 2 / (k : ℝ)) - cQm m * Real.log ((y : ℝ) / (m : ℝ)))| ≤
              50 * (Q.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
            have h48 : (48 : ℝ) * ((Q * m).divisors.card : ℝ) ≤
                48 * ((Q.divisors.card : ℝ) * (m.divisors.card : ℝ)) := by linarith
            linarith
          calc w m * |(∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)),
                (μ k : ℝ) ^ 2 / (k : ℝ)) - cQm m * Real.log ((y : ℝ) / (m : ℝ))|
              ≤ w m * (50 * (Q.divisors.card : ℝ) * (m.divisors.card : ℝ)) :=
                mul_le_mul_of_nonneg_left herr_le (by positivity)
            _ = (50 * (Q.divisors.card : ℝ)) * (w m * (m.divisors.card : ℝ)) := by ring
      _ = (50 * (Q.divisors.card : ℝ)) * ∑ m ∈ Mset, w m * (m.divisors.card : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ 50 * (Q.divisors.card : ℝ) * S_d :=
            mul_le_mul_of_nonneg_left (hSd Mset) (by positivity)
  -- Error 2: log m term
  have hE2 : |∑ m ∈ Mset, w m * (cQm m * Real.log (m : ℝ))| ≤ 2 * S_l := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Mset, |w m * (cQm m * Real.log (m : ℝ))|
        ≤ ∑ m ∈ Mset, 2 * (w m * Real.log (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hcQm_le : |cQm m| ≤ 2 := by
            dsimp only [cQm]; rw [abs_mul, abs_of_nonneg (by positivity)]
            have h1 : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
            exact (mul_le_mul h1 (abs_alphaQ_le_two (Q * m)) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w m),
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
          nlinarith [show 0 ≤ w m * Real.log (m : ℝ) by
            exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hm1))]
      _ = 2 * ∑ m ∈ Mset, w m * Real.log (m : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * S_l := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsum_le := summable_sqf_log_div_mul_totient.sum_le_tsum Mset fun m _ => by
              by_cases hm : m = 0
              · subst hm; simp
              · exact div_nonneg (mul_nonneg (sq_nonneg _)
                  (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm))) (by positivity)
            refine (Finset.sum_congr rfl fun m _ => ?_).le.trans hsum_le
            dsimp only [w]; ring
  -- Error 3: tail m > y times log y
  have hE3 : |(∑ m ∈ Mset, g m - ∑' m : ℕ, g m) * Real.log (y : ℝ)| ≤ 8 * (4 : ℝ) ^ 16 * S54 := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hy))]
    have hg_summ : Summable g :=
      Summable.of_norm_bounded (summable_sqf_div_mul_totient.mul_left 2) fun m => by
        dsimp only [g]; split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w m)]
          have h1 : (Nat.totient (Q * m) : ℝ) / ((Q * m : ℕ) : ℝ) ≤ 1 := by
            by_cases h0 : Q * m = 0
            · simp [h0]
            · exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
          have h2 : |cQm m| ≤ 2 := by
            dsimp only [cQm]; rw [abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul h1 (abs_alphaQ_le_two (Q * m)) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          nlinarith [show 0 ≤ w m by positivity]
        · simp; positivity
    have hfin : ∑ m ∈ Mset, g m = ∑ m ∈ Finset.range (y + 1), g m := by
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos y),
          Finset.sum_insert (by simp)]
      have h0 : g 0 = 0 := by simp [g, w]
      rw [h0, zero_add, show Finset.Ico (0 + 1) y.succ = Finset.Icc 1 y by ext k; simp,
          Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ => by
        dsimp only [g]; by_cases hc : Nat.Coprime m Q <;> simp [hc]
    rw [hfin, ← hg_summ.sum_add_tsum_nat_add (y + 1), sub_add_cancel_left, abs_neg]
    have hsh : Summable (fun m : ℕ => g (m + (y + 1))) :=
      hg_summ.comp_injective (add_left_injective (y + 1))
    have hsh_b : Summable (fun m : ℕ =>
        (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) *
          ((1 : ℝ) / ((m + (y + 1) : ℕ) : ℝ) ^ (5 / 4 : ℝ))) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).comp_injective
        (add_left_injective (y + 1)) |>.congr fun m => by simp [one_div]).mul_left _
    have h54_summ : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (5 / 4 : ℝ)) := by
      simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
    have h54_le : ∑' m : ℕ, (1 : ℝ) / ((m + (y + 1) : ℕ) : ℝ) ^ (5 / 4 : ℝ) ≤ S54 := by
      have := h54_summ.sum_add_tsum_nat_add (y + 1)
      have hnn : 0 ≤ ∑ m ∈ Finset.range (y + 1), (1 : ℝ) / (m : ℝ) ^ (5 / 4 : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have htail : |∑' m : ℕ, g (m + (y + 1))| ≤
        2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ) * ∑' m : ℕ, (1 : ℝ) / ((m + (y + 1) : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← tsum_mul_left]
      rw [← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hsh.norm).trans ?_
      refine hsh.norm.tsum_le_tsum (fun m => ?_) hsh_b
      set n := m + (y + 1)
      have hn1 : 1 ≤ n := by omega
      dsimp only [g]; split_ifs
      · by_cases hsq : Squarefree n
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w n)]
          have hc_le : |cQm n| ≤ 2 := by
            dsimp only [cQm]; rw [abs_mul, abs_of_nonneg (by positivity)]
            have h1 : (Nat.totient (Q * n) : ℝ) / ((Q * n : ℕ) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
            exact (mul_le_mul h1 (abs_alphaQ_le_two (Q * n)) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
          have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          have hw_le : w n ≤ (4 : ℝ) ^ 16 / (n : ℝ) ^ (3 / 2 : ℝ) := by
            dsimp only [w]
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
            have h1sq : ((-1 : ℝ) ^ ArithmeticFunction.cardFactors n) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h1sq]
            exact (div_le_div_of_nonneg_right hd1 (by positivity)).trans
              (sqf_divisors_div_mul_totient_le hn1 hsq)
          have hsp : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]; norm_num
          have hyn : (y : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : y ≤ n)) (by norm_num)
          calc w n * |cQm n|
              ≤ ((4 : ℝ) ^ 16 / (n : ℝ) ^ (3 / 2 : ℝ)) * 2 :=
                mul_le_mul hw_le hc_le (abs_nonneg _) (by positivity)
            _ = (2 * (4 : ℝ) ^ 16 / (n : ℝ) ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by
                rw [hsp]; ring
            _ ≤ (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hyn)
                  (by positivity)
        · simp [w, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; positivity
      · simp; positivity
    have hl := log_le_four_rpow_quarter (by exact_mod_cast hy : (1 : ℝ) ≤ (y : ℝ))
    have hprod : (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) * Real.log (y : ℝ) ≤ 8 * (4 : ℝ) ^ 16 := by
      have hne : (y : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      calc (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) * Real.log (y : ℝ)
          ≤ (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) * (4 * (y : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = 8 * (4 : ℝ) ^ 16 := by field_simp [hne]; ring
    have hS54_nn : 0 ≤ S54 := tsum_nonneg fun _ => by positivity
    calc |∑' m : ℕ, g (m + (y + 1))| * Real.log (y : ℝ)
        ≤ (2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ) * S54) * Real.log (y : ℝ) :=
          mul_le_mul_of_nonneg_right
            (htail.trans (mul_le_mul_of_nonneg_left h54_le (by positivity)))
            (Real.log_nonneg (by exact_mod_cast hy))
      _ = ((2 * (4 : ℝ) ^ 16 / (y : ℝ) ^ (1 / 4 : ℝ)) * Real.log (y : ℝ)) * S54 := by ring
      _ ≤ (8 * (4 : ℝ) ^ 16) * S54 := mul_le_mul_of_nonneg_right hprod hS54_nn
  have hexp :
      (∑ m ∈ Mset, w m * (cQm m * Real.log ((y : ℝ) / (m : ℝ)))) -
      ((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (y : ℝ) =
      (∑ m ∈ Mset, g m - ∑' m : ℕ, g m) * Real.log (y : ℝ) -
      ∑ m ∈ Mset, w m * (cQm m * Real.log (m : ℝ)) := by
    rw [← hg_eq, sub_mul, Finset.sum_mul]
    have h1 : (∑ m ∈ Mset, w m * (cQm m * Real.log ((y : ℝ) / (m : ℝ)))) =
        (∑ m ∈ Mset, g m * Real.log (y : ℝ)) -
        ∑ m ∈ Mset, w m * (cQm m * Real.log (m : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hcop := (Finset.mem_filter.mp hm).2
      dsimp only [g]; rw [ite_eq_left hcop, Real.log_div (by exact_mod_cast (by omega : y ≠ 0)) hm_pos.ne']; ring
    rw [h1]; ring
  have ht := abs_sub_le
    (∑ m ∈ Mset, w m *
      ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k => Nat.Coprime k (Q * m)),
        (μ k : ℝ) ^ 2 / (k : ℝ))
    (∑ m ∈ Mset, w m * (cQm m * Real.log ((y : ℝ) / (m : ℝ))))
    (((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (y : ℝ))
  rw [hexp] at ht
  linarith [abs_sub ((∑ m ∈ Mset, g m - ∑' m : ℕ, g m) * Real.log (y : ℝ))
    (∑ m ∈ Mset, w m * (cQm m * Real.log (m : ℝ)))]

/-- Combined elementary asymptotic for `∑_{r=1}^x μ(r)² / φ(d r)`. -/
theorem sum_moebius_sq_div_totient_mul_approx {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_d : ℝ, ∀ x : ℕ, 1 ≤ x →
      |(∑ r ∈ Finset.Icc 1 x, (μ r : ℝ) ^ 2 / (Nat.totient (d * r) : ℝ)) -
        ((1 / (d : ℝ)) * ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))) * Real.log (x : ℝ)| ≤ C_d := by
  set Q := ∏ p ∈ d.primeFactors, p
  have hQ_pr : ∀ p ∈ d.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hQ1 : 1 ≤ Q := Finset.one_le_prod fun p hp => (hQ_pr p hp).pos
  have hQsq : Squarefree Q := squarefree_prod_primes hQ_pr
  have hQpf : Q.primeFactors = d.primeFactors := primeFactors_prod_primes hQ_pr
  obtain ⟨C0, hC0⟩ := sum_moebius_sq_div_totient_coprime_approx hQ1 hQsq
  have hC0_nn : 0 ≤ C0 := by
    have := hC0 1 le_rfl; exact le_trans (abs_nonneg _) this
  set P1 : ℝ := ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))
  refine ⟨(1 / (Nat.totient d : ℝ)) * (P1 * (C0 + Real.log (Q : ℝ) + 1)), fun x hx => ?_⟩
  -- Factor every squarefree r ∈ Icc 1 x uniquely as r = r₁ * r₂ with r₁ ∣ Q and (r₂, Q) = 1
  have hfac :
      (∑ r ∈ Finset.Icc 1 x, (μ r : ℝ) ^ 2 / (Nat.totient (d * r) : ℝ)) =
      (1 / (Nat.totient d : ℝ)) *
        ∑ T ∈ d.primeFactors.powerset,
          (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            ∑ r₂ ∈ (Finset.Icc 1 (x / ∏ p ∈ T, p)).filter (fun r₂ => Nat.Coprime r₂ Q),
              (μ r₂ : ℝ) ^ 2 / (Nat.totient r₂ : ℝ) := by
    have hsplit : ∀ r ∈ Finset.Icc 1 x,
        (μ r : ℝ) ^ 2 / (Nat.totient (d * r) : ℝ) =
        ∑ T ∈ d.primeFactors.powerset,
          if (∏ p ∈ T, p) ∣ r ∧ Nat.Coprime (r / ∏ p ∈ T, p) Q then
            (1 / (Nat.totient d : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
              ((μ (r / ∏ p ∈ T, p) : ℝ) ^ 2 / (Nat.totient (r / ∏ p ∈ T, p) : ℝ))
          else 0 := fun r hr => by
      have hr1 := (Finset.mem_Icc.mp hr).1
      by_cases hsq : Squarefree r
      · set T0 := d.primeFactors.filter (· ∣ r)
        have hT0_mem : T0 ∈ d.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have honly : ∀ T ∈ d.primeFactors.powerset, T ≠ T0 →
            (if (∏ p ∈ T, p) ∣ r ∧ Nat.Coprime (r / ∏ p ∈ T, p) Q then
              (1 / (Nat.totient d : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
                ((μ (r / ∏ p ∈ T, p) : ℝ) ^ 2 / (Nat.totient (r / ∏ p ∈ T, p) : ℝ))
            else 0) = 0 := fun T hT hne => by
          refine ite_eq_right ?_
          rintro ⟨hdvd, hcop⟩
          apply hne; ext p
          have hTS := Finset.mem_powerset.mp hT
          simp only [T0, Finset.mem_filter]
          constructor
          · intro hpT; exact ⟨hTS hpT, dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd⟩
          · rintro ⟨hpd, hpr⟩
            by_contra hpnotT
            have hprime := hQ_pr p hpd
            have hnd : ¬ p ∣ ∏ q ∈ T, q := fun h => by
              obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp h
              exact hpnotT ((Nat.prime_dvd_prime_iff_eq hprime (hQ_pr q (hTS hq))).mp hpq ▸ hq)
            have hpdq : p ∣ r / ∏ q ∈ T, q := by
              have hmul : p ∣ (∏ q ∈ T, q) * (r / ∏ q ∈ T, q) := by rwa [Nat.mul_div_cancel' hdvd]
              exact (hprime.dvd_mul.mp hmul).resolve_left hnd
            exact hprime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpdq (Finset.dvd_prod_of_mem _ hpd))
        rw [Finset.sum_eq_single T0 honly (fun h => absurd hT0_mem h)]
        set r1 := ∏ p ∈ T0, p
        have hr1_dvd : r1 ∣ r := Finset.prod_primes_dvd r
          (fun p hp => (hQ_pr p (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => (Finset.mem_filter.mp hp).2)
        set r2 := r / r1
        have hr_eq : r1 * r2 = r := Nat.mul_div_cancel' hr1_dvd
        have hr1_pos : 1 ≤ r1 := Finset.one_le_prod fun p hp => (hQ_pr p (Finset.mem_filter.mp hp).1).pos
        have hr2_pos : 1 ≤ r2 := Nat.div_pos (Nat.le_of_dvd hr1 hr1_dvd) hr1_pos
        have hcop_r2Q : Nat.Coprime r2 Q := by
          by_contra hnc
          obtain ⟨p, hp, hpr2, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpQ
          have hpd : p ∈ d.primeFactors := (Nat.prime_dvd_prime_iff_eq hp (hQ_pr q hq)).mp hpq ▸ hq
          have hpT0 : p ∈ T0 := Finset.mem_filter.mpr ⟨hpd, dvd_trans hpr2 (Nat.div_dvd_of_dvd hr1_dvd)⟩
          have hpr1 : p ∣ r1 := Finset.dvd_prod_of_mem _ hpT0
          exact hp.not_isUnit (hsq p (by rw [← hr_eq]; exact mul_dvd_mul hpr1 hpr2))
        rw [ite_eq_left ⟨hr1_dvd, hcop_r2Q⟩]
        have hcop_r2dr1 : Nat.Coprime (d * r1) r2 := by
          have hc1 : Nat.Coprime d r2 := by
            by_contra hnc; obtain ⟨p, hp, hpd, hpr2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
            have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
            exact hp.not_dvd_one (hcop_r2Q ▸ Nat.dvd_gcd hpr2 hpQ)
          have hc2 : Nat.Coprime r1 r2 := Nat.Coprime.prod_left fun p hp =>
            (hQ_pr p (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr fun h =>
              (hQ_pr p (Finset.mem_filter.mp hp).1).not_dvd_one
                (hcop_r2Q ▸ Nat.dvd_gcd h (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mp hp).1))
          exact hc1.mul_left hc2
        have hphi_dr1 : (Nat.totient (d * r1) : ℝ) = (Nat.totient d : ℝ) * (r1 : ℝ) := by
          rw [totient_cast_eq_prod (Nat.mul_pos hd hr1_pos), totient_cast_eq_prod hd]
          have hpf_eq : (d * r1).primeFactors = d.primeFactors := by
            ext p; simp only [Nat.mem_primeFactors, ne_eq, Nat.mul_eq_zero, not_or]
            constructor
            · rintro ⟨hp, hdvd, h1, h2⟩
              rcases hp.dvd_mul.mp hdvd with h | h
              · exact ⟨hp, h, h1⟩
              · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
                have hq1 := (Finset.mem_filter.mp hq).1
                have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hQ_pr q hq1)).mp hpq
                rw [heq]; exact Nat.mem_primeFactors.mp hq1
            · rintro ⟨hp, h, h1⟩; exact ⟨hp, dvd_mul_of_dvd_left h r1, h1, by omega⟩
          rw [hpf_eq, Nat.cast_mul]; ring
        have hphi_all : (Nat.totient (d * r) : ℝ) =
            (Nat.totient d : ℝ) * (r1 : ℝ) * (Nat.totient r2 : ℝ) := by
          rw [show d * r = (d * r1) * r2 by rw [← hr_eq]; ring,
              Nat.totient_mul hcop_r2dr1, Nat.cast_mul, hphi_dr1]
        have hmu_r : (μ r : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp [← pow_mul]
        have hmu_r2 : (μ r2 : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hr1_dvd))]
          push_cast; simp [← pow_mul]
        rw [hmu_r, hmu_r2, hphi_all]; ring
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
        symm
        refine Finset.sum_eq_zero fun T hT => ?_
        split_ifs with h
        · have hTS := Finset.mem_powerset.mp hT
          set r1 := ∏ p ∈ T, p
          have hcop : Nat.Coprime r1 (r / r1) := Nat.Coprime.prod_left fun p hp =>
            (hQ_pr p (hTS hp)).coprime_iff_not_dvd.mpr fun hpr2 =>
              (hQ_pr p (hTS hp)).not_dvd_one
                (h.2 ▸ Nat.dvd_gcd hpr2 (Finset.dvd_prod_of_mem _ (hTS hp)))
          have hnsq2 : ¬ Squarefree (r / r1) := fun hsq2 =>
            hsq (by rw [← Nat.mul_div_cancel' h.1]
                    exact (Nat.squarefree_mul hcop).mpr ⟨squarefree_prod_primes (fun p hp => hQ_pr p (hTS hp)), hsq2⟩)
          simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq2]
        · rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS := Finset.mem_powerset.mp hT
    set r1 := ∏ p ∈ T, p
    have hr1_pos : 1 ≤ r1 := Finset.one_le_prod fun p hp => (hQ_pr p (hTS hp)).pos
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun r => r / r1) (fun r2 => r1 * r2) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2.1) hr1_pos, Nat.div_le_div_right hr.1.2⟩, hr.2.2⟩
    · intro r2 hr2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr2 ⊢
      rw [Nat.mul_div_cancel_left r2 hr1_pos]
      exact ⟨⟨Nat.mul_pos hr1_pos hr2.1.1,
        le_trans (Nat.mul_le_mul_left r1 hr2.1.2) (Nat.mul_div_le x r1)⟩,
        dvd_mul_right r1 r2, hr2.2⟩
    · intro r hr; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2.1
    · intro r2 _; exact Nat.mul_div_cancel_left r2 hr1_pos
    · intro _ _; ring
  rw [hfac]
  have hmain_eq : ((1 / (d : ℝ)) * P1) * Real.log (x : ℝ) =
      (1 / (Nat.totient d : ℝ)) *
        ∑ T ∈ d.primeFactors.powerset,
          (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) * (((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (x : ℝ)) := by
    have hsumT : ∑ T ∈ d.primeFactors.powerset, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) = P1 := by
      dsimp only [P1]; rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun _ _ => by
        rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [← Finset.sum_mul, hsumT]
    have hphi_ratio : (Nat.totient Q : ℝ) / (Q : ℝ) = (Nat.totient d : ℝ) / (d : ℝ) := by
      rw [totient_cast_eq_prod hQ1, totient_cast_eq_prod hd, hQpf,
          mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
    rw [hphi_ratio]
    have hphi_ne : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    field_simp [hphi_ne, (by positivity : (d : ℝ) ≠ 0)]
  rw [hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Nat.totient d : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsumT : ∑ T ∈ d.primeFactors.powerset, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) = P1 := by
    dsimp only [P1]; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun _ _ => by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [← hsumT, Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTS := Finset.mem_powerset.mp hT
  set r1 := ∏ p ∈ T, p
  have hr1_pos : 1 ≤ r1 := Finset.one_le_prod fun p hp => (hQ_pr p (hTS hp)).pos
  have hr1_le_Q : r1 ≤ Q := Nat.le_of_dvd hQ1 (Finset.prod_dvd_prod_of_subset _ _ id hTS)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (r1 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfQ_le : (Nat.totient Q : ℝ) / (Q : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le Q) (by positivity)
  by_cases hrx : r1 ≤ x
  · have hy1 : 1 ≤ x / r1 := Nat.div_pos hrx hr1_pos
    have h0 := hC0 (x / r1) hy1
    have hlgap : |Real.log ((x / r1 : ℕ) : ℝ) - Real.log (x : ℝ)| ≤ Real.log (Q : ℝ) + 1 := by
      have hle : Real.log ((x / r1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self x r1)
      have hup : Real.log (x : ℝ) - Real.log ((x / r1 : ℕ) : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hlt : x < (x / r1 + 1) * r1 := by
          have h1 : r1 * (x / r1) + x % r1 = x := Nat.div_add_mod x r1
          have h2 : x % r1 < r1 := Nat.mod_lt x hr1_pos
          nlinarith
        have h2 : (x : ℝ) / ((x / r1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hc : (x : ℝ) ≤ (((x / r1 + 1) * r1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
          push_cast at hc
          have hr1Q : (r1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr1_le_Q
          have hyr : (1 : ℝ) ≤ ((x / r1 : ℕ) : ℝ) := by exact_mod_cast hy1
          nlinarith
        calc Real.log ((x : ℝ) / ((x / r1 : ℕ) : ℝ))
            ≤ Real.log (2 * (Q : ℝ)) := Real.log_le_log (by positivity) h2
          _ = Real.log 2 + Real.log (Q : ℝ) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ 1 + Real.log (Q : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = Real.log (Q : ℝ) + 1 := by ring
      exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by exact_mod_cast hQ1 : (1 : ℝ) ≤ (Q : ℝ))]⟩
    have ht := abs_sub_le
      (∑ r2 ∈ (Finset.Icc 1 (x / r1)).filter (fun r2 => Nat.Coprime r2 Q), (μ r2 : ℝ) ^ 2 / (Nat.totient r2 : ℝ))
      (((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log ((x / r1 : ℕ) : ℝ))
      (((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (x : ℝ))
    have hmid : |((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log ((x / r1 : ℕ) : ℝ) -
        ((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (x : ℝ)| ≤ Real.log (Q : ℝ) + 1 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hfQ_le hlgap (abs_nonneg _) zero_le_one).trans_eq (by ring)
    linarith
  · have h0 : x / r1 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0, show Finset.Icc 1 0 = ∅ by decide, Finset.filter_empty, Finset.sum_empty,
        zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hx)))]
    have hle : Real.log (x : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : x ≤ Q))
    calc ((Nat.totient Q : ℝ) / (Q : ℝ)) * Real.log (x : ℝ)
        ≤ 1 * Real.log (Q : ℝ) := mul_le_mul hfQ_le hle (Real.log_nonneg (by exact_mod_cast hx)) zero_le_one
      _ ≤ C0 + Real.log (Q : ℝ) + 1 := by linarith

/-- Lower bound: for every fixed `d ≥ 1`, there exists `C_d` such that for all `b ≥ d`,
`12 (∏_{p ∣ d} (1 + 1/p)) log(b / d) - C_d ≤ ∑_j |(G_b⁻¹)_{d,j}|`. -/
theorem natGreenInv_row_sum_log_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_d : ℝ, ∀ b : ℕ, ∀ hdb : d ≤ b,
      12 * (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))) * Real.log ((b : ℝ) / (d : ℝ)) - C_d ≤
        ∑ j : Fin b, |natGreenInvMatrix b ⟨d - 1, by omega⟩ j| := by
  obtain ⟨C0, hC0⟩ := sum_moebius_sq_div_totient_mul_approx hd
  set P1 : ℝ := ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))
  refine ⟨12 * (d : ℝ) * C0 + 12 * P1, fun b hdb => ?_⟩
  rw [natGreenInv_abs_row_sum_eq]
  simp only [show d - 1 + 1 = d by omega]
  have hx1 : 1 ≤ b / d := Nat.div_pos hdb hd
  have h1 := (abs_le.mp (hC0 (b / d) hx1)).1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlgap : Real.log ((b : ℝ) / (d : ℝ)) - Real.log ((b / d : ℕ) : ℝ) ≤ 1 := by
    rw [← Real.log_div (div_pos hb_pos hd_pos).ne' (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have hlt : b < (b / d + 1) * d := by
      have h1 : d * (b / d) + b % d = b := Nat.div_add_mod b d
      have h2 : b % d < d := Nat.mod_lt b hd
      nlinarith
    have hc : (b : ℝ) ≤ (((b / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at hc
    have h2 : (b : ℝ) / (d : ℝ) / ((b / d : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      have hxr : (1 : ℝ) ≤ ((b / d : ℕ) : ℝ) := by exact_mod_cast hx1
      nlinarith
    linarith
  have hd_pos' : (0 : ℝ) < (d : ℝ) := by positivity
  have hP1_nn : 0 ≤ P1 := Finset.prod_nonneg fun _ _ => by positivity
  have hcancel : 12 * (d : ℝ) * ((1 / (d : ℝ)) * P1) = 12 * P1 := by field_simp [hd_pos'.ne']
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))
  have hm_eq : 12 * (d : ℝ) * ((1 / (d : ℝ)) * P1 * Real.log ((b / d : ℕ) : ℝ)) =
      12 * P1 * Real.log ((b / d : ℕ) : ℝ) := by rw [← mul_assoc, hcancel]
  nlinarith

/-- Matching upper bound: for every fixed `d ≥ 1`, there exists `C_d` such that for all `b ≥ d`,
`∑_j |(G_b⁻¹)_{d,j}| ≤ 12 (∏_{p ∣ d} (1 + 1/p)) log(b / d) + C_d`. -/
theorem natGreenInv_row_sum_log_upper {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_d : ℝ, ∀ b : ℕ, ∀ hdb : d ≤ b,
      ∑ j : Fin b, |natGreenInvMatrix b ⟨d - 1, by omega⟩ j| ≤
        12 * (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))) * Real.log ((b : ℝ) / (d : ℝ)) + C_d := by
  obtain ⟨C0, hC0⟩ := sum_moebius_sq_div_totient_mul_approx hd
  set P1 : ℝ := ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ))
  refine ⟨12 * (d : ℝ) * C0, fun b hdb => ?_⟩
  rw [natGreenInv_abs_row_sum_eq]
  simp only [show d - 1 + 1 = d by omega]
  have hx1 : 1 ≤ b / d := Nat.div_pos hdb hd
  have h1 := (abs_le.mp (hC0 (b / d) hx1)).2
  have hle_log : Real.log ((b / d : ℕ) : ℝ) ≤ Real.log ((b : ℝ) / (d : ℝ)) :=
    Real.log_le_log (by positivity)
      ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self b d))
  have hd_pos' : (0 : ℝ) < (d : ℝ) := by positivity
  have hP1_nn : 0 ≤ P1 := Finset.prod_nonneg fun _ _ => by positivity
  have hcancel : 12 * (d : ℝ) * ((1 / (d : ℝ)) * P1) = 12 * P1 := by field_simp [hd_pos'.ne']
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))
  have hm_eq : 12 * (d : ℝ) * ((1 / (d : ℝ)) * P1 * Real.log ((b / d : ℕ) : ℝ)) =
      12 * P1 * Real.log ((b / d : ℕ) : ℝ) := by rw [← mul_assoc, hcancel]
  nlinarith

/-- Divergence of the first-row `ℓ¹` energy of `G_{b+1}⁻¹` to `+∞`. -/
theorem natGreenInv_row_one_tendsto_atTop :
    Tendsto
      (fun b : ℕ => ∑ j : Fin (b + 1), |natGreenInvMatrix (b + 1) ⟨0, Nat.succ_pos b⟩ j|)
      atTop atTop := by
  obtain ⟨C1, hC1⟩ := natGreenInv_row_sum_log_lower (d := 1) le_rfl
  have hle : ∀ b : ℕ, 12 * Real.log ((b + 1 : ℕ) : ℝ) - C1 ≤
      ∑ j : Fin (b + 1), |natGreenInvMatrix (b + 1) ⟨0, Nat.succ_pos b⟩ j| := fun b => by
    simpa using hC1 (b + 1) (Nat.succ_pos b)
  have ht : Tendsto (fun b : ℕ => 12 * Real.log ((b + 1 : ℕ) : ℝ) - C1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-C1)
      (Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  exact tendsto_atTop_mono hle ht

end CasuCasu.GreenInverseRowEnergy
