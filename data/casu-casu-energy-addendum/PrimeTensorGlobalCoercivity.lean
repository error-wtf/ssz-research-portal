import Mathlib
import NaturalCutoffGreenInverse
import PrimeTensorGreenOperator
import GreenDualEnergy

/-!
# PrimeTensorGlobalCoercivity — Primorial Eigenvector & Unbounded Global Inverse Norm

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `NaturalCutoffGreenInverse`
+ `PrimeTensorGreenOperator` + `GreenDualEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 extra axioms).

Contrasts the uniform diagonal inverse bound `(G_b⁻¹)_{d,d} ≤ 30` (from `GreenDualEnergy`)
with the divergence of the global operator norm `‖G_b⁻¹‖_{2→2}` along primorial cutoffs
`b = primorial y`:
- `primorial_eigenvector`: on the divisors of any squarefree `m`, `v_d = μ(d)` is an exact
  eigenvector of `G(d, e) = gcd(d, e)² / (12 d e)` with eigenvalue
  `(1 / 12) * ∏_{p ∣ m} (1 - 1 / p)`.
- `natGreenInv_opNorm_lower_bound`: for any `b ≥ 1` and squarefree `m ∣ b`, every operator-norm
  bound `‖G_b⁻¹ y‖₂ ≤ M ‖y‖₂` satisfies `12 * (∏_{p ∣ m} (1 - 1 / p))⁻¹ ≤ M` (proved via the
  exact SPD factorization from `NaturalCutoffGreenInverse` and Cauchy–Schwarz, with zero
  spectral-theorem dependency).
- `primorial_inv_norm_tendsto_atTop`: the lower bound diverges to `+∞` as `y → ∞` by
  `Nat.Primes.not_summable_one_div`.
- `local_diag_bounded_global_unbounded`: combines the uniform diagonal bound `≤ 30` with the
  unboundedness of `‖G_b⁻¹‖_{2→2}`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius
open Finset Filter Topology

set_option autoImplicit false

namespace CasuCasu.PrimeTensorGlobalCoercivity

open CasuCasu.SawtoothFareyGram
open CasuCasu.NaturalCutoffGreenInverse
open CasuCasu.PrimeTensorGreenOperator
open CasuCasu.GreenDualEnergy

/-- The primorial `p_y# = ∏_{p ≤ y, p prime} p`. -/
def primorial (y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p

theorem primorial_pos (y : ℕ) : 1 ≤ primorial y := by
  unfold primorial
  exact Finset.one_le_prod fun p hp => (Finset.mem_filter.mp hp).2.pos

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

theorem primorial_squarefree (y : ℕ) : Squarefree (primorial y) :=
  squarefree_prod_primes fun _ hp => (Finset.mem_filter.mp hp).2

theorem primorial_primeFactors (y : ℕ) :
    (primorial y).primeFactors = (Finset.range (y + 1)).filter Nat.Prime :=
  primeFactors_prod_primes fun _ hp => (Finset.mem_filter.mp hp).2

private lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (p : ℕ) :
    (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := by
  have hne : ∀ q ∈ T, q ≠ 0 := fun q hq => (hT q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  by_cases hp : p ∈ T
  · rw [ite_eq_left hp, Finset.sum_eq_single p]
    · exact (hT p hp).factorization_self
    · intro q hq hqp
      rw [Nat.factorization_eq_zero_of_not_dvd]
      exact fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq (hT p hp) (hT q hq)).mp hdvd).symm
    · intro hnp; exact absurd hp hnp
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun q hq => ?_
    by_cases hp' : p.Prime
    · rw [Nat.factorization_eq_zero_of_not_dvd]
      exact fun hdvd => hp (((Nat.prime_dvd_prime_iff_eq hp' (hT q hq)).mp hdvd) ▸ hq)
    · exact Nat.factorization_eq_zero_of_not_prime q hp'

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
    push_cast
    rw [ih hU, pow_succ]; ring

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

private lemma divisors_eq_powerset_image {m : ℕ} (hm : Squarefree m) :
    m.divisors = m.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) := by
  have hm0 : m ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hm)
  ext e
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hem, _⟩
    have hsqe : Squarefree e := hm.squarefree_of_dvd hem
    refine ⟨e.primeFactors, fun p hp => ?_, prod_primeFactors_of_squarefree hsqe⟩
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 hem, hm0⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, hm0⟩
    rw [← prod_primeFactors_of_squarefree hm]
    exact Finset.prod_dvd_prod_of_subset _ _ id hT

/-- Exact eigenvector identity on divisors of any squarefree `m`:
`∑_{e ∣ m} (gcd(d, e)² / (12 d e)) μ(e) = ((1 / 12) ∏_{p ∣ m} (1 - 1 / p)) μ(d)` for all `d ∣ m`. -/
theorem primorial_eigenvector {m : ℕ} (hm : Squarefree m) {d : ℕ} (hd : d ∈ m.divisors) :
    (∑ e ∈ m.divisors, ((Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ))) * (μ e : ℝ)) =
      ((1 / 12 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))) * (μ d : ℝ) := by
  set S := m.primeFactors
  have hSprime : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hm)
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hsqd : Squarefree d := hm.squarefree_of_dvd hdm
  set D := d.primeFactors
  have hDS : D ⊆ S := fun p hp => by
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 hdm, hm0⟩
  have hDprime : ∀ p ∈ D, p.Prime := fun p hp => hSprime p (hDS hp)
  have hd_eq : ∏ p ∈ D, p = d := prod_primeFactors_of_squarefree hsqd
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := primeFactors_prod_primes (fun p hp => hSprime p (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp => hSprime p (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  have hsum_pow :
      (∑ e ∈ m.divisors, ((Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ))) * (μ e : ℝ)) =
      (1 / 12 : ℝ) * ∑ T ∈ S.powerset,
        ∏ p ∈ S, (if p ∈ T then -(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹)
                  else (if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ))) := by
    rw [divisors_eq_powerset_image hm, Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hSprime p (hTS hp)
    set e := ∏ p ∈ T, p
    have he_pos : 1 ≤ e := Finset.one_le_prod fun p hp => (hTprime p hp).pos
    have he_sub : e.primeFactors ⊆ S := by rwa [primeFactors_prod_primes hTprime]
    have hG := twelve_mul_sawtooth_gram_eq_prod_prime hd_pos he_pos S hDS he_sub hSprime
    have hrew : (Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ)) =
        (1 / 12 : ℝ) * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) := by ring
    rw [hrew, hG, mul_assoc]
    congr 1
    have hmu : (μ e : ℝ) = ∏ p ∈ S, (if p ∈ T then (-1 : ℝ) else 1) := by
      rw [moebius_prod_primes hTprime]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTS, Finset.prod_const]
    rw [hmu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hfd : d.factorization p = if p ∈ D then 1 else 0 := by
      rw [← hd_eq]; exact factorization_prod_primes hDprime p
    have hfe : e.factorization p = if p ∈ T then 1 else 0 :=
      factorization_prod_primes hTprime p
    rw [hfd, hfe]
    by_cases hpT : p ∈ T <;> by_cases hpD : p ∈ D <;> simp [hpT, hpD]
  rw [hsum_pow]
  have hprod_fact :
      (∑ T ∈ S.powerset,
        ∏ p ∈ S, (if p ∈ T then -(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹)
                  else (if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ)))) =
      ∏ p ∈ S, ((if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ)) +
                (-(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹))) := by
    have hcomm : (∏ p ∈ S, ((if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ)) +
                  (-(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹)))) =
        ∏ p ∈ S, ((-(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹)) +
                  (if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ))) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ T)]
    have hf1 : S.filter (fun p => p ∈ T) = T := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTS h, h⟩⟩
    have hf2 : S.filter (fun p => p ∉ T) = S \ T := by ext p; simp [Finset.mem_sdiff]
    rw [hf1, hf2]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => by simp [hp]
    · exact Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]
  rw [hprod_fact]
  have heval :
      (∏ p ∈ S, ((if p ∈ D then (p : ℝ)⁻¹ else (1 : ℝ)) +
                (-(if p ∈ D then (1 : ℝ) else (p : ℝ)⁻¹)))) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (μ d : ℝ) := by
    have hmu_d : (μ d : ℝ) = ∏ p ∈ S, (if p ∈ D then (-1 : ℝ) else 1) := by
      rw [← hd_eq, moebius_prod_primes hDprime]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hDS, Finset.prod_const]
    rw [hmu_d, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hpD : p ∈ D <;> simp [hpD, one_div] <;> ring
  rw [heval]; ring

/-- Lower bound on the `ℓ² → ℓ²` operator norm of `natGreenInvMatrix b` from any squarefree
divisor `m ∣ b`: `12 * (∏_{p ∣ m} (1 - 1 / p))⁻¹ ≤ M`. -/
theorem natGreenInv_opNorm_lower_bound {b m : ℕ} (hb : 1 ≤ b) (hm : Squarefree m)
    (hmb : m ∣ b) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y : Fin b → ℝ,
      (∑ i : Fin b, (natGreenInvMatrix b *ᵥ y) i ^ 2) ≤ M ^ 2 * ∑ i : Fin b, y i ^ 2) :
    12 * (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ ≤ M := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => not_squarefree_zero (h0 ▸ hm)
  set lam : ℝ := (1 / 12 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have hlam_pos : 0 < lam := mul_pos (by norm_num) hprod_pos
  -- Test vector v supported on divisors of m: v_d = μ(d) if d ∣ m, else 0.
  let v : Fin b → ℝ := fun i => if (i.1 + 1) ∣ m then (μ (i.1 + 1) : ℝ) else 0
  have hv_sq_pos : 0 < dotProduct v v := by
    have h0 : v ⟨0, hb⟩ = 1 := by simp [v]
    have hnn : ∀ i : Fin b, 0 ≤ v i * v i := fun i => mul_self_nonneg (v i)
    have hle := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (⟨0, hb⟩ : Fin b))
    simp only [h0, mul_one] at hle
    exact lt_of_lt_of_le one_pos hle
  -- Quadratic form ⟨v, G v⟩ = lam * ⟨v, v⟩ via primorial_eigenvector.
  have hquad_G : dotProduct v (natGreenMatrix b *ᵥ v) = lam * dotProduct v v := by
    change (∑ i : Fin b, v i * (natGreenMatrix b *ᵥ v) i) = lam * ∑ i : Fin b, v i * v i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hid : (i.1 + 1) ∣ m
    · have hmem_d : i.1 + 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨hid, by omega⟩
      have hGv : (natGreenMatrix b *ᵥ v) i = lam * (μ (i.1 + 1) : ℝ) := by
        rw [← primorial_eigenvector hm hmem_d]
        rw [Matrix.mulVec, dotProduct]
        have hrew :
            (∑ j : Fin b, natGreenMatrix b i j * v j) =
            ∑ j : Fin b, if (j.1 + 1) ∣ m then
              ((Nat.gcd (i.1 + 1) (j.1 + 1) : ℝ) ^ 2 /
                (12 * ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ))) * (μ (j.1 + 1) : ℝ)
            else 0 :=
          Finset.sum_congr rfl fun j _ => by
            dsimp only [v, natGreenMatrix]
            by_cases hjd : (j.1 + 1) ∣ m <;> simp [hjd]
        rw [hrew, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1 + 1)
          (fun j hj => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, by omega⟩)
          (fun j₁ _ j₂ _ heq => Fin.ext (by omega))
          (fun e he => by
            have hem : e ∣ m := Nat.dvd_of_mem_divisors he
            have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
            have heb : e ≤ b := le_trans (Nat.le_of_dvd hm_pos hem) (Nat.le_of_dvd hb hmb)
            exact ⟨⟨e - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [show e - 1 + 1 = e by omega] using hem⟩,
              by dsimp only; omega⟩)
          (fun _ _ => rfl)
      rw [hGv]; dsimp only [v]; rw [ite_eq_left hid]; ring
    · simp [v, hid]
  -- SPD factorization pairing: ⟨v, v⟩² ≤ ⟨v, G v⟩ * ⟨v, G⁻¹ v⟩.
  let u : Fin b → ℝ := fun k =>
    Real.sqrt (jordanTotient2 (k.1 + 1) / 12) * ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v)) k
  let t : Fin b → ℝ := fun k =>
    Real.sqrt (12 / jordanTotient2 (k.1 + 1)) * (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)) k
  have hut : ∑ k : Fin b, u k * t k = dotProduct v v := by
    have h1 : ∀ k : Fin b, u k * t k =
        ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v)) k *
        (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)) k := fun k => by
      dsimp only [u, t]
      have hJ : 0 < jordanTotient2 (k.1 + 1) := jordanTotient2_pos (Nat.succ_pos k.1)
      have hsq : Real.sqrt (jordanTotient2 (k.1 + 1) / 12) *
          Real.sqrt (12 / jordanTotient2 (k.1 + 1)) = 1 := by
        rw [← Real.sqrt_mul (by positivity),
            show jordanTotient2 (k.1 + 1) / 12 * (12 / jordanTotient2 (k.1 + 1)) = 1 by
              field_simp [hJ.ne'], Real.sqrt_one]
      calc Real.sqrt (jordanTotient2 (k.1 + 1) / 12) *
            ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v)) k *
            (Real.sqrt (12 / jordanTotient2 (k.1 + 1)) *
              (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)) k)
          = (Real.sqrt (jordanTotient2 (k.1 + 1) / 12) *
              Real.sqrt (12 / jordanTotient2 (k.1 + 1))) *
              (((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v)) k *
                (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)) k) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    change dotProduct ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v))
      (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)) = dotProduct v v
    calc dotProduct ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v))
          (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v))
        = dotProduct (diagDInv b *ᵥ v)
            (divisorZetaMatrix b *ᵥ (divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v))) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = dotProduct (diagDInv b *ᵥ v)
            ((divisorZetaMatrix b * divisorMoebiusMatrix b) *ᵥ (diagD b *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec]
      _ = dotProduct (diagDInv b *ᵥ v) (diagD b *ᵥ v) := by
            rw [divisorZeta_mul_divisorMoebius, Matrix.one_mulVec]
      _ = dotProduct v v := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                show (diagDInv b)ᵀ = diagDInv b from Matrix.diagonal_transpose _,
                Matrix.mulVec_mulVec, diagDInv_mul_diagD, Matrix.one_mulVec]
  have hu_sq : ∑ k : Fin b, u k ^ 2 = dotProduct v (natGreenMatrix b *ᵥ v) := by
    rw [natGreenMatrix_quad_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u]
    have hJ : 0 < jordanTotient2 (k.1 + 1) := jordanTotient2_pos (Nat.succ_pos k.1)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hterm : ((divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ v)) k =
        ∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then v i / ((i.1 + 1 : ℕ) : ℝ) else 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.transpose_apply, divisorZetaMatrix, diagDInv, Matrix.mulVec_diagonal]
      by_cases h : (k.1 + 1) ∣ (i.1 + 1) <;> simp [h, div_eq_inv_mul]
    rw [hterm]; ring
  have ht_sq : ∑ k : Fin b, t k ^ 2 = dotProduct v (natGreenInvMatrix b *ᵥ v) := by
    rw [natGreenInvMatrix_eq_factorization]
    let w : Fin b → ℝ := divisorMoebiusMatrix b *ᵥ (diagD b *ᵥ v)
    have hsym : dotProduct v
        (((12 : ℝ) •
          (diagD b * (divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b * diagD b)) *ᵥ v) =
        12 * dotProduct w (diagJInv b *ᵥ w) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      have hmul :
          (diagD b * (divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b * diagD b) *ᵥ v =
          (diagD b * (divisorMoebiusMatrix b)ᵀ) *ᵥ (diagJInv b *ᵥ w) := by
        dsimp only [w]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul, Matrix.dotProduct_mulVec]
      have htr : v ᵥ* (diagD b * (divisorMoebiusMatrix b)ᵀ) = w := by
        dsimp only [w]
        rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
            show (diagD b)ᵀ = diagD b from Matrix.diagonal_transpose _, Matrix.mulVec_mulVec]
      rw [htr]
    rw [hsym]
    simp only [dotProduct, diagJInv, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [t, w]
    have hJ : 0 < jordanTotient2 (k.1 + 1) := jordanTotient2_pos (Nat.succ_pos k.1)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Cauchy-Schwarz 1: ⟨v, v⟩² ≤ ⟨v, G v⟩ * ⟨v, G⁻¹ v⟩.
  have hcs1 : (dotProduct v v) ^ 2 ≤
      dotProduct v (natGreenMatrix b *ᵥ v) * dotProduct v (natGreenInvMatrix b *ᵥ v) := by
    rw [← hut, ← hu_sq, ← ht_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u t
  -- Cauchy-Schwarz 2: ⟨v, G⁻¹ v⟩ ≤ M * ⟨v, v⟩.
  have hcs2 : dotProduct v (natGreenInvMatrix b *ᵥ v) ≤ M * dotProduct v v := by
    have hsq : (dotProduct v (natGreenInvMatrix b *ᵥ v)) ^ 2 ≤
        (dotProduct v v) * (∑ i : Fin b, (natGreenInvMatrix b *ᵥ v) i ^ 2) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (natGreenInvMatrix b *ᵥ v)
      simpa only [dotProduct, sq] using this
    have hle : (dotProduct v (natGreenInvMatrix b *ᵥ v)) ^ 2 ≤ (M * dotProduct v v) ^ 2 := by
      calc (dotProduct v (natGreenInvMatrix b *ᵥ v)) ^ 2
          ≤ dotProduct v v * ∑ i : Fin b, (natGreenInvMatrix b *ᵥ v) i ^ 2 := hsq
        _ ≤ dotProduct v v * (M ^ 2 * ∑ i : Fin b, v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hbound v) hv_sq_pos.le
        _ = (M * dotProduct v v) ^ 2 := by
            simp only [dotProduct, sq]; ring
    nlinarith [mul_nonneg hM hv_sq_pos.le]
  have hfinal : (dotProduct v v) ^ 2 ≤ lam * M * (dotProduct v v) ^ 2 := by
    calc (dotProduct v v) ^ 2
        ≤ dotProduct v (natGreenMatrix b *ᵥ v) * dotProduct v (natGreenInvMatrix b *ᵥ v) := hcs1
      _ = (lam * dotProduct v v) * dotProduct v (natGreenInvMatrix b *ᵥ v) := by rw [hquad_G]
      _ ≤ (lam * dotProduct v v) * (M * dotProduct v v) :=
          mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hlam_pos.le hv_sq_pos.le)
      _ = lam * M * (dotProduct v v) ^ 2 := by ring
  have h1le : 1 ≤ M * lam := by nlinarith [sq_pos_of_pos hv_sq_pos]
  have hinv_eq : 12 * (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ = lam⁻¹ := by
    dsimp only [lam]; field_simp [hprod_pos.ne']
  rw [hinv_eq]
  exact (inv_le_iff_one_le_mul₀ hlam_pos).mpr h1le

private lemma one_add_sum_le_prod_one_add {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a U haU ih =>
    rw [Finset.sum_insert haU, Finset.prod_insert haU]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a U)
    have hU : 0 ≤ ∑ x ∈ U, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hih := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

/-- Divergence of the primorial inverse-norm lower bound to `+∞`. -/
theorem primorial_inv_norm_tendsto_atTop :
    Tendsto
      (fun y : ℕ => 12 * (∏ p ∈ (primorial y).primeFactors, (1 - 1 / (p : ℝ)))⁻¹)
      atTop atTop := by
  have hsum_tend : Tendsto (fun y : ℕ => ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      atTop atTop := by
    have hns : ¬ Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / (n : ℝ) else 0) := by
      intro hsumm
      apply Nat.Primes.not_summable_one_div
      exact (hsumm.comp_injective Subtype.val_injective).congr fun p => by
        simp [p.2]
    have hnn : ∀ n : ℕ, 0 ≤ if n.Prime then (1 : ℝ) / (n : ℝ) else 0 := fun n => by
      split_ifs <;> positivity
    have htd := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns
    have hcomp := htd.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun y => ?_
    simp [Finset.sum_filter]
  have hle : ∀ y : ℕ,
      12 * (1 + ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      12 * (∏ p ∈ (primorial y).primeFactors, (1 - 1 / (p : ℝ)))⁻¹ := fun y => by
    rw [primorial_primeFactors]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := one_add_sum_le_prod_one_add (S := (Finset.range (y + 1)).filter Nat.Prime)
      (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    refine h1.trans ?_
    rw [← Finset.prod_inv_distrib]
    gcongr with p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpos1 : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    rw [inv_eq_one_div, le_div_iff₀ hpos1]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  exact tendsto_atTop_mono hle
    (Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_left atTop 1 hsum_tend))

/-- Contrast theorem: the diagonal entries of `G_b⁻¹` are uniformly bounded by `30` (hence every
coordinate satisfies `A_d² ≤ 30 Aᵀ G_b A`), whereas the global `ℓ² → ℓ²` operator norm of `G_b⁻¹`
is unbounded along primorial cutoffs `b = primorial y`. -/
theorem local_diag_bounded_global_unbounded :
    (∀ (b : ℕ) (i : Fin b), natGreenInvMatrix b i i ≤ 30) ∧
    (∀ (b : ℕ) (A : Fin b → ℝ) (i : Fin b),
      (A i) ^ 2 ≤ 30 * dotProduct A (natGreenMatrix b *ᵥ A)) ∧
    (∀ M : ℝ, 0 ≤ M → ∃ y : ℕ, ∃ v : Fin (primorial y) → ℝ,
      M ^ 2 * (∑ i : Fin (primorial y), v i ^ 2) <
        ∑ i : Fin (primorial y), (natGreenInvMatrix (primorial y) *ᵥ v) i ^ 2) := by
  refine ⟨natGreenInv_diag_le_thirty, gram_dual_coord_bound_thirty, fun M hM => ?_⟩
  obtain ⟨y, hy⟩ := (primorial_inv_norm_tendsto_atTop.eventually (eventually_gt_atTop M)).exists
  by_contra hall
  push Not at hall
  have hle := natGreenInv_opNorm_lower_bound (primorial_pos y) (primorial_squarefree y)
    dvd_rfl hM (hall y)
  linarith

end CasuCasu.PrimeTensorGlobalCoercivity
