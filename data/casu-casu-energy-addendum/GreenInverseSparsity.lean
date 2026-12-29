import Mathlib
import NaturalCutoffGreenInverse
import LiouvilleGreenParity

/-!
# GreenInverseSparsity — Exact Support Count, Sign Excess, Euler Product & Asymptotic

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `NaturalCutoffGreenInverse`
+ `LiouvilleGreenParity`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 extra axioms).

Exact combinatorial and analytic sparsity laws for the natural-cutoff Green inverse `G_b⁻¹`:
- `natGreenInv_ne_zero_count_eq`: the number of nonzero entries of `G_b⁻¹` equals
  `∑_{k=1}^b 3^{ω(k)}` via the fiber bijection by `k = lcm(d, e)`.
- `natGreenInv_sign_diff_eq`: `(#pos - #neg : ℤ) = ∑_{k=1}^b (-1)^{ω(k)}`.
- `three_pow_omega_euler_factor`: `(1 + 3 z / (1 - z)) (1 - z)³ = 1 - 3 z² + 2 z³`.
- `three_pow_omega_eq_tau3_conv_corrG`: exact Dirichlet convolution `3^{ω(n)} = (τ₃ * g)(n)` where
  `g` is multiplicative with `g(p²) = -3`, `g(p³) = 2`, and `g(p^k) = 0` for `k = 1` or `k ≥ 4`.
- `lseries_three_pow_omega_eq`: for `1 < s.re`,
  `L(3^ω, s) = ζ(s)³ * ∏'_p (1 - 3 p^{-2s} + 2 p^{-3s})`.
- `kappa_pos` and `sparsity_asymptotic`: elementary proof (no RH, no Perron) that
  `∑_{k=1}^b 3^{ω(k)} = κ b (log b)² + O(b log b)` with
  `κ = (1/2) ∏'_p (1 - 3/p² + 2/p³) > 0`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius LSeries.notation
open Finset Filter Topology

set_option autoImplicit false

namespace CasuCasu.GreenInverseSparsity

open CasuCasu.SawtoothFareyGram
open CasuCasu.NaturalCutoffGreenInverse
open CasuCasu.LiouvilleGreenParity
open PTATGLiouvilleParityTensor

/-! ### 1. Exact nonzero count and sign excess via fiber bijection over `k = lcm(d, e)` -/

/-- Auxiliary: encode a pair `(d, e)` with `lcm d e = k` and `|v_p(d) - v_p(e)| ≤ 1` from a
choice `f : k.primeFactors → Fin 3`. -/
private def fiberPair (k : ℕ) (f : k.primeFactors → Fin 3) : ℕ × ℕ :=
  (k / ∏ p : k.primeFactors, if f p = 1 then p.1 else 1,
   k / ∏ p : k.primeFactors, if f p = 2 then p.1 else 1)

private lemma factorization_prod_ite_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (P : S → Prop) [DecidablePred P] (q : ℕ) :
    (∏ p : S, if P p then p.1 else 1).factorization q =
      if hq : q ∈ S then (if P ⟨q, hq⟩ then 1 else 0) else 0 := by
  have hne : ∀ p ∈ (Finset.univ : Finset S), (if P p then p.1 else 1) ≠ 0 := fun p _ => by
    split_ifs
    · exact (hS p.1 p.2).ne_zero
    · exact one_ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  by_cases hq : q ∈ S
  · rw [dite_eq_left hq, Finset.sum_eq_single ⟨q, hq⟩]
    · by_cases hp : P ⟨q, hq⟩
      · simp [hp, (hS q hq).factorization_self]
      · simp [hp]
    · intro p _ hpq
      by_cases hP : P p
      · rw [ite_eq_left hP, Nat.factorization_eq_zero_of_not_dvd]
        intro hdvd
        have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq (hS q hq) (hS p.1 p.2)).mp hdvd
        exact hpq (Subtype.ext heq.symm)
      · simp [hP]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hq]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hP : P p
    · rw [ite_eq_left hP]
      by_cases hqp : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd]
        intro hdvd
        have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq hqp (hS p.1 p.2)).mp hdvd
        exact hq (heq ▸ p.2)
      · exact Nat.factorization_eq_zero_of_not_prime p.1 hqp
    · simp [hP]

private lemma prod_ite_dvd_of_primeFactors {k : ℕ} (hk : 1 ≤ k)
    (P : k.primeFactors → Prop) [DecidablePred P] :
    (∏ p : k.primeFactors, if P p then p.1 else 1) ∣ k := by
  set m := ∏ p : k.primeFactors, if P p then p.1 else 1
  have hm_ne : m ≠ 0 := (Finset.prod_pos fun p _ => by
    split_ifs
    · exact (Nat.prime_of_mem_primeFactors p.2).pos
    · exact one_pos).ne'
  rw [← Nat.factorization_le_iff_dvd hm_ne (by omega)]
  intro q
  rw [factorization_prod_ite_prime (fun _ hp => Nat.prime_of_mem_primeFactors hp) P q]
  by_cases hq : q ∈ k.primeFactors
  · rw [dite_eq_left hq]
    have hpos : 1 ≤ k.factorization q :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) (by omega)
        (Nat.dvd_of_mem_primeFactors hq)
    split_ifs <;> omega
  · rw [dite_eq_right hq]; exact Nat.zero_le _

/-- Characterization of the fiber of `lcm(d, e) = k` with `|v_p(d) - v_p(e)| ≤ 1`. -/
private lemma fiber_card_and_sign_sum (b k : ℕ) (hk : k ∈ Finset.Icc 1 b) :
    let F := ((Finset.univ : Finset (Fin b × Fin b)).filter
      (fun x => natGreenInvMatrix b x.1 x.2 ≠ 0)).filter
        (fun x => Nat.lcm (x.1.1 + 1) (x.2.1 + 1) = k)
    F.card = 3 ^ k.primeFactors.card ∧
    (∑ x ∈ F, (liouville (x.1.1 + 1) : ℤ) * (liouville (x.2.1 + 1) : ℤ)) =
      (-1 : ℤ) ^ k.primeFactors.card := by
  intro F
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkb : k ≤ b := (Finset.mem_Icc.mp hk).2
  have hSprime : ∀ p ∈ k.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  let toF : (k.primeFactors → Fin 3) → Fin b × Fin b := fun f =>
    let pair := fiberPair k f
    have hd_pos : 1 ≤ pair.1 :=
      Nat.div_pos (Nat.le_of_dvd hk1 (prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 1)))
        (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
    have he_pos : 1 ≤ pair.2 :=
      Nat.div_pos (Nat.le_of_dvd hk1 (prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 2)))
        (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
    have hd_le : pair.1 ≤ k := Nat.div_le_self k _
    have he_le : pair.2 ≤ k := Nat.div_le_self k _
    (⟨pair.1 - 1, by omega⟩, ⟨pair.2 - 1, by omega⟩)
  have htoF_val : ∀ f : k.primeFactors → Fin 3,
      ((toF f).1.1 + 1, (toF f).2.1 + 1) = fiberPair k f := fun f => by
    have h1 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 1)
    have h2 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 2)
    have hp1 : 0 < (∏ p : k.primeFactors, if f p = 1 then p.1 else 1) :=
      Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos
    have hp2 : 0 < (∏ p : k.primeFactors, if f p = 2 then p.1 else 1) :=
      Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos
    have hd1 : 1 ≤ k / (∏ p : k.primeFactors, if f p = 1 then p.1 else 1) :=
      Nat.div_pos (Nat.le_of_dvd hk1 h1) hp1
    have he1 : 1 ≤ k / (∏ p : k.primeFactors, if f p = 2 then p.1 else 1) :=
      Nat.div_pos (Nat.le_of_dvd hk1 h2) hp2
    ext <;> dsimp only [toF, fiberPair] <;> omega
  have hmem_image : ∀ f : k.primeFactors → Fin 3, toF f ∈ F := fun f => by
    have hv := htoF_val f
    have hd_eq : (toF f).1.1 + 1 = (fiberPair k f).1 := congrArg Prod.fst hv
    have he_eq : (toF f).2.1 + 1 = (fiberPair k f).2 := congrArg Prod.snd hv
    have hdiv1 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 1)
    have hdiv2 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 2)
    have hd_pos : 1 ≤ (fiberPair k f).1 :=
      Nat.div_pos (Nat.le_of_dvd hk1 hdiv1)
        (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
    have he_pos : 1 ≤ (fiberPair k f).2 :=
      Nat.div_pos (Nat.le_of_dvd hk1 hdiv2)
        (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
    have hfac_d : ∀ q : ℕ, (fiberPair k f).1.factorization q =
        if hq : q ∈ k.primeFactors then
          k.factorization q - (if f ⟨q, hq⟩ = 1 then 1 else 0)
        else 0 := fun q => by
      dsimp only [fiberPair]
      rw [Nat.factorization_div hdiv1, Finsupp.tsub_apply,
          factorization_prod_ite_prime hSprime (fun p => f p = 1) q]
      by_cases hq : q ∈ k.primeFactors
      · simp [hq]
      · have h0 : k.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hq, h0]
    have hfac_e : ∀ q : ℕ, (fiberPair k f).2.factorization q =
        if hq : q ∈ k.primeFactors then
          k.factorization q - (if f ⟨q, hq⟩ = 2 then 1 else 0)
        else 0 := fun q => by
      dsimp only [fiberPair]
      rw [Nat.factorization_div hdiv2, Finsupp.tsub_apply,
          factorization_prod_ite_prime hSprime (fun p => f p = 2) q]
      by_cases hq : q ∈ k.primeFactors
      · simp [hq]
      · have h0 : k.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hq, h0]
    have hlcm : Nat.lcm (fiberPair k f).1 (fiberPair k f).2 = k := by
      apply Nat.eq_of_factorization_eq (Nat.lcm_pos hd_pos he_pos).ne' (by omega)
      intro q
      rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply, hfac_d q, hfac_e q]
      by_cases hq : q ∈ k.primeFactors
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hpos : 1 ≤ k.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (hSprime q hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
        change max (k.factorization q - if f ⟨q, hq⟩ = 1 then 1 else 0)
          (k.factorization q - if f ⟨q, hq⟩ = 2 then 1 else 0) = k.factorization q
        generalize f ⟨q, hq⟩ = v
        fin_cases v <;> simp
      · have h0 : k.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hq, h0]
    have hdiff : ∀ q : ℕ, q.Prime →
        Int.natAbs (((fiberPair k f).1.factorization q : ℤ) - ((fiberPair k f).2.factorization q : ℤ)) ≤ 1 := by
      intro q _
      rw [hfac_d q, hfac_e q]
      by_cases hq : q ∈ k.primeFactors
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hpos : 1 ≤ k.factorization q :=
          Nat.Prime.factorization_pos_of_dvd (hSprime q hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
        split_ifs <;> omega
      · simp [hq]
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hd_eq, he_eq, hlcm,
      natGreenInv_ne_zero_iff]
    exact ⟨⟨hkb, hdiff⟩, trivial⟩
  have hbij : Finset.image toF Finset.univ = F ∧ Function.Injective toF := by
    constructor
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, rfl⟩; exact hmem_image f
      · intro hx
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, natGreenInv_ne_zero_iff] at hx
        rcases hx with ⟨⟨_, hdiff⟩, hlcm⟩
        set d := x.1.1 + 1
        set e := x.2.1 + 1
        have hd_pos : 1 ≤ d := Nat.succ_pos x.1.1
        have he_pos : 1 ≤ e := Nat.succ_pos x.2.1
        let f : k.primeFactors → Fin 3 := fun p =>
          if d.factorization p.1 < k.factorization p.1 then 1
          else if e.factorization p.1 < k.factorization p.1 then 2
          else 0
        refine ⟨f, ?_⟩
        have hv := htoF_val f
        have hmax : ∀ q : ℕ, max (d.factorization q) (e.factorization q) = k.factorization q := by
          intro q
          have := congrArg (fun n : ℕ => n.factorization q) hlcm
          rwa [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply] at this
        have hfd_eq : (fiberPair k f).1 = d := by
          have hdiv1 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 1)
          have hp1_pos : 1 ≤ (fiberPair k f).1 :=
            Nat.div_pos (Nat.le_of_dvd hk1 hdiv1)
              (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
          apply Nat.eq_of_factorization_eq (by omega) (by omega)
          intro q
          dsimp only [fiberPair]
          rw [Nat.factorization_div hdiv1, Finsupp.tsub_apply,
              factorization_prod_ite_prime hSprime (fun p => f p = 1) q]
          by_cases hq : q ∈ k.primeFactors
          · rw [dite_eq_left hq]
            have hq_pr := hSprime q hq
            have hdk := hmax q
            have hde := hdiff q hq_pr
            dsimp only [f]
            by_cases hlt : d.factorization q < k.factorization q
            · have hf1 : f ⟨q, hq⟩ = 1 := by dsimp only [f]; rw [ite_eq_left hlt]
              have hif : (if f ⟨q, hq⟩ = 1 then 1 else 0) = 1 := by rw [hf1]; decide
              rw [hif]; omega
            · have hfne1 : f ⟨q, hq⟩ ≠ 1 := by
                dsimp only [f]; rw [ite_eq_right hlt]; split_ifs <;> decide
              have hif : (if f ⟨q, hq⟩ = 1 then 1 else 0) = 0 := ite_eq_right hfne1
              rw [hif, Nat.sub_zero]; omega
          · rw [dite_eq_right hq]
            have h0 : k.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            have hdk := hmax q
            omega
        have hfe_eq : (fiberPair k f).2 = e := by
          have hdiv2 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 2)
          have hp2_pos : 1 ≤ (fiberPair k f).2 :=
            Nat.div_pos (Nat.le_of_dvd hk1 hdiv2)
              (Finset.prod_pos fun p _ => by split_ifs; exact (hSprime p.1 p.2).pos; exact one_pos)
          apply Nat.eq_of_factorization_eq (by omega) (by omega)
          intro q
          dsimp only [fiberPair]
          rw [Nat.factorization_div hdiv2, Finsupp.tsub_apply,
              factorization_prod_ite_prime hSprime (fun p => f p = 2) q]
          by_cases hq : q ∈ k.primeFactors
          · rw [dite_eq_left hq]
            have hq_pr := hSprime q hq
            have hdk := hmax q
            have hde := hdiff q hq_pr
            dsimp only [f]
            by_cases hlt : d.factorization q < k.factorization q
            · have hf1 : f ⟨q, hq⟩ = 1 := by dsimp only [f]; rw [ite_eq_left hlt]
              have hif : (if f ⟨q, hq⟩ = 2 then 1 else 0) = 0 := by rw [hf1]; decide
              rw [hif, Nat.sub_zero]; omega
            · by_cases hlte : e.factorization q < k.factorization q
              · have hf2 : f ⟨q, hq⟩ = 2 := by dsimp only [f]; rw [ite_eq_right hlt, ite_eq_left hlte]
                have hif : (if f ⟨q, hq⟩ = 2 then 1 else 0) = 1 := by rw [hf2]; decide
                rw [hif]; omega
              · have hf0 : f ⟨q, hq⟩ = 0 := by dsimp only [f]; rw [ite_eq_right hlt, ite_eq_right hlte]
                have hif : (if f ⟨q, hq⟩ = 2 then 1 else 0) = 0 := by rw [hf0]; decide
                rw [hif, Nat.sub_zero]; omega
          · rw [dite_eq_right hq]
            have h0 : k.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            have hdk := hmax q
            omega
        have h1 : (toF f).1.1 + 1 = d := (congrArg Prod.fst hv).trans hfd_eq
        have h2 : (toF f).2.1 + 1 = e := (congrArg Prod.snd hv).trans hfe_eq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro f₁ f₂ heq
      have hpair : fiberPair k f₁ = fiberPair k f₂ := by
        have h1 := htoF_val f₁
        have h2 := htoF_val f₂
        rw [← h1, ← h2, heq]
      funext p
      have hdiv1a := prod_ite_dvd_of_primeFactors hk1 (fun q => f₁ q = 1)
      have hdiv1b := prod_ite_dvd_of_primeFactors hk1 (fun q => f₂ q = 1)
      have hdiv2a := prod_ite_dvd_of_primeFactors hk1 (fun q => f₁ q = 2)
      have hdiv2b := prod_ite_dvd_of_primeFactors hk1 (fun q => f₂ q = 2)
      have hd_eq : (fiberPair k f₁).1.factorization p.1 = (fiberPair k f₂).1.factorization p.1 :=
        congrArg (fun n => n.factorization p.1) (congrArg Prod.fst hpair)
      have he_eq : (fiberPair k f₁).2.factorization p.1 = (fiberPair k f₂).2.factorization p.1 :=
        congrArg (fun n => n.factorization p.1) (congrArg Prod.snd hpair)
      dsimp only [fiberPair] at hd_eq he_eq
      rw [Nat.factorization_div hdiv1a, Nat.factorization_div hdiv1b,
          Finsupp.tsub_apply, Finsupp.tsub_apply,
          factorization_prod_ite_prime hSprime (fun q => f₁ q = 1) p.1,
          factorization_prod_ite_prime hSprime (fun q => f₂ q = 1) p.1,
          dite_eq_left p.2, dite_eq_left p.2] at hd_eq
      rw [Nat.factorization_div hdiv2a, Nat.factorization_div hdiv2b,
          Finsupp.tsub_apply, Finsupp.tsub_apply,
          factorization_prod_ite_prime hSprime (fun q => f₁ q = 2) p.1,
          factorization_prod_ite_prime hSprime (fun q => f₂ q = 2) p.1,
          dite_eq_left p.2, dite_eq_left p.2] at he_eq
      have hpos : 1 ≤ k.factorization p.1 :=
        Nat.Prime.factorization_pos_of_dvd (hSprime p.1 p.2) (by omega) (Nat.dvd_of_mem_primeFactors p.2)
      have h1v := f₁ p
      have h2v := f₂ p
      revert hd_eq he_eq
      generalize f₁ p = a
      generalize f₂ p = c
      fin_cases a <;> fin_cases c <;> simp <;> omega
  constructor
  · rw [← hbij.1, Finset.card_image_of_injective _ hbij.2, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  · rw [← hbij.1, Finset.sum_image (fun a _ b _ hab => hbij.2 hab)]
    have hlam_sq : ∀ n : ℕ, (liouville n : ℤ) * (liouville n : ℤ) = 1 := fun n => by
      unfold liouville; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hlam_prod_ite : ∀ (P : k.primeFactors → Prop) [DecidablePred P],
        (liouville (∏ p : k.primeFactors, if P p then p.1 else 1) : ℤ) =
          ∏ p : k.primeFactors, if P p then (-1 : ℤ) else 1 := fun P _ => by
      have haux : ∀ T : Finset k.primeFactors,
          (liouville (∏ p ∈ T, if P p then p.1 else 1) : ℤ) =
            ∏ p ∈ T, if P p then (-1 : ℤ) else 1 := fun T => by
        induction T using Finset.induction_on with
        | empty => simp [liouville]
        | @insert p U hpU ih =>
          rw [Finset.prod_insert hpU, Finset.prod_insert hpU]
          have hne1 : (if P p then p.1 else 1) ≠ 0 := by
            split_ifs; exact (hSprime p.1 p.2).ne_zero; exact one_ne_zero
          have hne2 : (∏ q ∈ U, if P q then q.1 else 1) ≠ 0 :=
            (Finset.prod_pos fun q _ => by split_ifs; exact (hSprime q.1 q.2).pos; exact one_pos).ne'
          rw [liouville_mul hne1 hne2, ih]
          congr 1
          by_cases hP : P p
          · simp [hP, liouville, ArithmeticFunction.cardFactors_apply_prime (hSprime p.1 p.2)]
          · simp [hP, liouville]
      exact haux Finset.univ
    have hterm : ∀ f : k.primeFactors → Fin 3,
        (liouville ((toF f).1.1 + 1) : ℤ) * (liouville ((toF f).2.1 + 1) : ℤ) =
          ∏ p : k.primeFactors, (if f p = 0 then (1 : ℤ) else -1) := fun f => by
      have hv := htoF_val f
      have hf1' : (toF f).1.1 + 1 = (fiberPair k f).1 := congrArg Prod.fst hv
      have hf2' : (toF f).2.1 + 1 = (fiberPair k f).2 := congrArg Prod.snd hv
      rw [hf1', hf2']
      dsimp only [fiberPair]
      set m1 := ∏ p : k.primeFactors, if f p = 1 then p.1 else 1
      set m2 := ∏ p : k.primeFactors, if f p = 2 then p.1 else 1
      have hd1 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 1)
      have hd2 := prod_ite_dvd_of_primeFactors hk1 (fun p => f p = 2)
      have hm1_pos : 1 ≤ m1 := Finset.one_le_prod fun p _ => by
        split_ifs; exact (hSprime p.1 p.2).pos; exact le_rfl
      have hm2_pos : 1 ≤ m2 := Finset.one_le_prod fun p _ => by
        split_ifs; exact (hSprime p.1 p.2).pos; exact le_rfl
      have hkd1_pos : 1 ≤ k / m1 := Nat.div_pos (Nat.le_of_dvd hk1 hd1) hm1_pos
      have hkd2_pos : 1 ≤ k / m2 := Nat.div_pos (Nat.le_of_dvd hk1 hd2) hm2_pos
      have h1 : (liouville (k / m1) : ℤ) = (liouville k : ℤ) * (liouville m1 : ℤ) := by
        have hk_eq : k = m1 * (k / m1) := (Nat.mul_div_cancel' hd1).symm
        have hl : (liouville k : ℤ) = (liouville m1 : ℤ) * (liouville (k / m1) : ℤ) := by
          conv_lhs => rw [hk_eq]
          exact liouville_mul (by omega) (by omega)
        calc (liouville (k / m1) : ℤ)
            = ((liouville m1 : ℤ) * (liouville m1 : ℤ)) * (liouville (k / m1) : ℤ) := by
                rw [hlam_sq m1, one_mul]
          _ = (liouville m1 : ℤ) * ((liouville m1 : ℤ) * (liouville (k / m1) : ℤ)) := by ring
          _ = (liouville k : ℤ) * (liouville m1 : ℤ) := by rw [← hl]; ring
      have h2 : (liouville (k / m2) : ℤ) = (liouville k : ℤ) * (liouville m2 : ℤ) := by
        have hk_eq : k = m2 * (k / m2) := (Nat.mul_div_cancel' hd2).symm
        have hl : (liouville k : ℤ) = (liouville m2 : ℤ) * (liouville (k / m2) : ℤ) := by
          conv_lhs => rw [hk_eq]
          exact liouville_mul (by omega) (by omega)
        calc (liouville (k / m2) : ℤ)
            = ((liouville m2 : ℤ) * (liouville m2 : ℤ)) * (liouville (k / m2) : ℤ) := by
                rw [hlam_sq m2, one_mul]
          _ = (liouville m2 : ℤ) * ((liouville m2 : ℤ) * (liouville (k / m2) : ℤ)) := by ring
          _ = (liouville k : ℤ) * (liouville m2 : ℤ) := by rw [← hl]; ring
      rw [h1, h2]
      calc (liouville k : ℤ) * (liouville m1 : ℤ) * ((liouville k : ℤ) * (liouville m2 : ℤ))
          = ((liouville k : ℤ) * (liouville k : ℤ)) * ((liouville m1 : ℤ) * (liouville m2 : ℤ)) := by ring
        _ = (liouville m1 : ℤ) * (liouville m2 : ℤ) := by rw [hlam_sq k, one_mul]
        _ = (∏ p : k.primeFactors, if f p = 1 then (-1 : ℤ) else 1) *
              (∏ p : k.primeFactors, if f p = 2 then (-1 : ℤ) else 1) := by
              rw [hlam_prod_ite (fun p => f p = 1), hlam_prod_ite (fun p => f p = 2)]
        _ = ∏ p : k.primeFactors, (if f p = 0 then (1 : ℤ) else -1) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun p _ => ?_
              generalize f p = a; fin_cases a <;> simp
    rw [Finset.sum_congr rfl fun f _ => hterm f]
    rw [← Fintype.prod_sum (fun (_ : k.primeFactors) (c : Fin 3) => if c = 0 then (1 : ℤ) else -1)]
    have hval : (∑ c : Fin 3, if c = 0 then (1 : ℤ) else -1) = -1 := by decide
    simp_rw [hval]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Exact nonzero entry count of the natural-cutoff Green inverse:
`#{(d, e) ∈ {1..b}² : (G_b⁻¹)_{d,e} ≠ 0} = ∑_{k=1}^b 3^{ω(k)}`. -/
theorem natGreenInv_ne_zero_count_eq (b : ℕ) :
    ((Finset.univ : Finset (Fin b × Fin b)).filter
      (fun x => natGreenInvMatrix b x.1 x.2 ≠ 0)).card =
      ∑ k ∈ Finset.Icc 1 b, 3 ^ k.primeFactors.card := by
  let S := (Finset.univ : Finset (Fin b × Fin b)).filter
    (fun x => natGreenInvMatrix b x.1 x.2 ≠ 0)
  have hmaps : ∀ x ∈ S, Nat.lcm (x.1.1 + 1) (x.2.1 + 1) ∈ Finset.Icc 1 b := fun x hx => by
    have hne := (Finset.mem_filter.mp hx).2
    have hlb := ((natGreenInv_ne_zero_iff b x.1 x.2).mp hne).1
    exact Finset.mem_Icc.mpr ⟨Nat.lcm_pos (Nat.succ_pos x.1.1) (Nat.succ_pos x.2.1), hlb⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k hk => (fiber_card_and_sign_sum b k hk).1

/-- Exact sign excess of the natural-cutoff Green inverse:
`(#{pos} - #{neg} : ℤ) = ∑_{k=1}^b (-1)^{ω(k)}`. -/
theorem natGreenInv_sign_diff_eq (b : ℕ) :
    (((Finset.univ : Finset (Fin b × Fin b)).filter
      (fun x => 0 < natGreenInvMatrix b x.1 x.2)).card : ℤ) -
    (((Finset.univ : Finset (Fin b × Fin b)).filter
      (fun x => natGreenInvMatrix b x.1 x.2 < 0)).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 b, (-1 : ℤ) ^ k.primeFactors.card := by
  let S := (Finset.univ : Finset (Fin b × Fin b)).filter
    (fun x => natGreenInvMatrix b x.1 x.2 ≠ 0)
  have hsgn : ∀ x ∈ S,
      (if 0 < natGreenInvMatrix b x.1 x.2 then (1 : ℤ) else -1) =
        (liouville (x.1.1 + 1) : ℤ) * (liouville (x.2.1 + 1) : ℤ) := fun x hx => by
    have hne := (Finset.mem_filter.mp hx).2
    have hnn := liouville_green_inv_nonneg b x.1 x.2
    simp only [liouvilleDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hnn
    have hmul_nn : 0 ≤ ((liouville (x.1.1 + 1) : ℝ) * (liouville (x.2.1 + 1) : ℝ)) *
        natGreenInvMatrix b x.1 x.2 := by linarith
    have hl_pm : ∀ n : ℕ, (liouville n : ℤ) = 1 ∨ (liouville n : ℤ) = -1 := fun n => by
      unfold liouville
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h | h
      · left; exact Even.neg_one_pow h
      · right; exact Odd.neg_one_pow h
    rcases hl_pm (x.1.1 + 1) with h1 | h1 <;> rcases hl_pm (x.2.1 + 1) with h2 | h2
    · have hp : (0 : ℝ) < natGreenInvMatrix b x.1 x.2 := by
        have h1' : (liouville (x.1.1 + 1) : ℝ) = 1 := by exact_mod_cast h1
        have h2' : (liouville (x.2.1 + 1) : ℝ) = 1 := by exact_mod_cast h2
        rw [h1', h2'] at hmul_nn; exact lt_of_le_of_ne (by linarith) hne.symm
      rw [ite_eq_left hp, h1, h2]; norm_num
    · have hn : natGreenInvMatrix b x.1 x.2 < 0 := by
        have h1' : (liouville (x.1.1 + 1) : ℝ) = 1 := by exact_mod_cast h1
        have h2' : (liouville (x.2.1 + 1) : ℝ) = -1 := by exact_mod_cast h2
        rw [h1', h2'] at hmul_nn; exact lt_of_le_of_ne (by linarith) hne
      rw [ite_eq_right (not_lt_of_gt hn), h1, h2]; norm_num
    · have hn : natGreenInvMatrix b x.1 x.2 < 0 := by
        have h1' : (liouville (x.1.1 + 1) : ℝ) = -1 := by exact_mod_cast h1
        have h2' : (liouville (x.2.1 + 1) : ℝ) = 1 := by exact_mod_cast h2
        rw [h1', h2'] at hmul_nn; exact lt_of_le_of_ne (by linarith) hne
      rw [ite_eq_right (not_lt_of_gt hn), h1, h2]; norm_num
    · have hp : (0 : ℝ) < natGreenInvMatrix b x.1 x.2 := by
        have h1' : (liouville (x.1.1 + 1) : ℝ) = -1 := by exact_mod_cast h1
        have h2' : (liouville (x.2.1 + 1) : ℝ) = -1 := by exact_mod_cast h2
        rw [h1', h2'] at hmul_nn; exact lt_of_le_of_ne (by linarith) hne.symm
      rw [ite_eq_left hp, h1, h2]; norm_num
  have hlhs :
      (((Finset.univ : Finset (Fin b × Fin b)).filter
        (fun x => 0 < natGreenInvMatrix b x.1 x.2)).card : ℤ) -
      (((Finset.univ : Finset (Fin b × Fin b)).filter
        (fun x => natGreenInvMatrix b x.1 x.2 < 0)).card : ℤ) =
      ∑ x ∈ S, (liouville (x.1.1 + 1) : ℤ) * (liouville (x.2.1 + 1) : ℤ) := by
    rw [← Finset.sum_congr rfl hsgn]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 < natGreenInvMatrix b x.1 x.2)]
    have hpos_eq : S.filter (fun x => 0 < natGreenInvMatrix b x.1 x.2) =
        Finset.univ.filter (fun x => 0 < natGreenInvMatrix b x.1 x.2) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
    have hneg_eq : S.filter (fun x => ¬ 0 < natGreenInvMatrix b x.1 x.2) =
        Finset.univ.filter (fun x => natGreenInvMatrix b x.1 x.2 < 0) := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hnp⟩; exact lt_of_le_of_ne (not_lt.mp hnp) hne
      · intro hlt; exact ⟨hlt.ne, not_lt_of_gt hlt⟩
    rw [hpos_eq, hneg_eq]
    have hs1 : (∑ x ∈ Finset.univ.filter (fun x : Fin b × Fin b => 0 < natGreenInvMatrix b x.1 x.2),
        if 0 < natGreenInvMatrix b x.1 x.2 then (1 : ℤ) else -1) =
        (Finset.univ.filter (fun x : Fin b × Fin b => 0 < natGreenInvMatrix b x.1 x.2)).card := by
      rw [Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2]
      simp
    have hs2 : (∑ x ∈ Finset.univ.filter (fun x : Fin b × Fin b => natGreenInvMatrix b x.1 x.2 < 0),
        if 0 < natGreenInvMatrix b x.1 x.2 then (1 : ℤ) else -1) =
        -((Finset.univ.filter (fun x : Fin b × Fin b => natGreenInvMatrix b x.1 x.2 < 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx => ite_eq_right (not_lt_of_gt (Finset.mem_filter.mp hx).2)]
      simp
    rw [hs1, hs2]; ring
  rw [hlhs]
  have hmaps : ∀ x ∈ S, Nat.lcm (x.1.1 + 1) (x.2.1 + 1) ∈ Finset.Icc 1 b := fun x hx => by
    have hne := (Finset.mem_filter.mp hx).2
    have hlb := ((natGreenInv_ne_zero_iff b x.1 x.2).mp hne).1
    exact Finset.mem_Icc.mpr ⟨Nat.lcm_pos (Nat.succ_pos x.1.1) (Nat.succ_pos x.2.1), hlb⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun k hk => (fiber_card_and_sign_sum b k hk).2

/-! ### 2. Euler factor, Dirichlet convolution `3^ω = τ₃ * g`, and L-series factorization -/

/-- Exact local Euler-factor identity `(1 + 3 z / (1 - z)) (1 - z)³ = 1 - 3 z² + 2 z³`. -/
theorem three_pow_omega_euler_factor {z : ℂ} (hz : z ≠ 1) :
    (1 + 3 * z / (1 - z)) * (1 - z) ^ 3 = 1 - 3 * z ^ 2 + 2 * z ^ 3 := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hne]; ring

/-- Prime-specialized Euler factor identity for `1 < s.re`. -/
theorem three_pow_omega_euler_factor_prime {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (1 + 3 * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) * (1 - (p : ℂ) ^ (-s)) ^ 3 =
      1 - 3 * (p : ℂ) ^ (-2 * s) + 2 * (p : ℂ) ^ (-3 * s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by simp; linarith)
  have hz : (p : ℂ) ^ (-s) ≠ 1 := fun h => by rw [h, norm_one] at hnorm_lt; exact lt_irrefl _ hnorm_lt
  have h := three_pow_omega_euler_factor hz
  have hpC_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-2 * s) := by
    rw [sq, ← Complex.cpow_add _ _ hpC_ne]; congr 1; ring
  have h3 : ((p : ℂ) ^ (-s)) ^ 3 = (p : ℂ) ^ (-3 * s) := by
    rw [pow_succ, h2, ← Complex.cpow_add _ _ hpC_ne]; congr 1; ring
  rw [h2, h3] at h
  exact h

/-- Correction arithmetic function `g` with `g(p²) = -3`, `g(p³) = 2`, `g(p^k) = 0` otherwise. -/
def corrG (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    if n.factorization p = 2 then (-3 : ℤ)
    else if n.factorization p = 3 then (2 : ℤ)
    else 0

/-- Arithmetic-function wrapper for `corrG`. -/
def corrGAF : ArithmeticFunction ℤ where
  toFun := corrG
  map_zero' := by simp [corrG]

/-- Arithmetic-function wrapper for `3^{ω(n)}`. -/
def threePowOmegaAF : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else (3 : ℤ) ^ n.primeFactors.card
  map_zero' := rfl

/-- Divisor-pair function `τ₂ = ζ * ζ`. -/
def tau2AF : ArithmeticFunction ℤ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

/-- Triple divisor function `τ₃ = ζ * ζ * ζ`. -/
def tau3AF : ArithmeticFunction ℤ :=
  tau2AF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

theorem corrGAF_isMultiplicative : corrGAF.IsMultiplicative := by
  refine ⟨by simp [corrGAF, corrG], fun {m n} hcop => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [corrGAF, corrG]
  by_cases hn : n = 0
  · subst hn; simp [corrGAF, corrG]
  simp only [corrGAF, ArithmeticFunction.coe_mk, corrG, Nat.mul_eq_zero, hm, hn, or_self,
    ↓reduceIte, Nat.primeFactors_mul hm hn,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnd : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hpn =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpn)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hnd, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hmd : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hpm =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcop ▸ Nat.dvd_gcd hpm (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hmd, zero_add]

theorem threePowOmegaAF_isMultiplicative : threePowOmegaAF.IsMultiplicative := by
  refine ⟨by simp [threePowOmegaAF], fun {m n} hcop => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [threePowOmegaAF]
  by_cases hn : n = 0
  · subst hn; simp [threePowOmegaAF]
  simp only [threePowOmegaAF, ArithmeticFunction.coe_mk, Nat.mul_eq_zero, hm, hn, or_self,
    ↓reduceIte, Nat.primeFactors_mul hm hn,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), pow_add]

theorem tau3AF_isMultiplicative : tau3AF.IsMultiplicative := by
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℤ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  exact (hz.mul hz).mul hz

lemma corrG_prime_pow {p k : ℕ} (hp : p.Prime) :
    corrG (p ^ k) =
      if k = 0 then 1 else if k = 2 then -3 else if k = 3 then 2 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [corrG]
  · simp only [corrG, pow_ne_zero k hp.ne_zero, ↓reduceIte, hk,
      Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

lemma tau2AF_prime_pow {p k : ℕ} (hp : p.Prime) :
    tau2AF (p ^ k) = (k : ℤ) + 1 := by
  unfold tau2AF
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b =>
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hsum : (∑ j ∈ Finset.range (k + 1),
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (p ^ j) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (p ^ k / p ^ j)) =
      ∑ _j ∈ Finset.range (k + 1), (1 : ℤ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
      have : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjle]
      rw [this, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
    rw [hdiv]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      pow_ne_zero j hp.ne_zero, pow_ne_zero (k - j) hp.ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
  rw [hsum]; simp

lemma tau3AF_prime_pow {p k : ℕ} (hp : p.Prime) :
    2 * tau3AF (p ^ k) = ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
  unfold tau3AF
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => tau2AF a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.mul_sum]
  simp only [Function.Embedding.coeFn_mk]
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
        2 * (tau2AF (p ^ j) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (p ^ k / p ^ j))) =
      ∑ j ∈ Finset.range (k + 1), 2 * ((j : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
      have : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjle]
      rw [this, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
    rw [hdiv, tau2AF_prime_pow hp, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ite_eq_right (pow_ne_zero (k - j) hp.ne_zero)]
    norm_num
  rw [hsum]
  clear hsum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact Dirichlet convolution identity: `tau3AF * corrGAF = threePowOmegaAF`. -/
theorem tau3AF_mul_corrGAF_eq : tau3AF * corrGAF = threePowOmegaAF := by
  have hmL : (tau3AF * corrGAF).IsMultiplicative := tau3AF_isMultiplicative.mul corrGAF_isMultiplicative
  have hmR : threePowOmegaAF.IsMultiplicative := threePowOmegaAF_isMultiplicative
  refine ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmL _ hmR |>.mpr ?_
  intro p k hp
  by_cases hk : k = 0
  · subst hk; simp [hmL.map_one, hmR.map_one]
  · rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => tau3AF a * corrGAF b),
        Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, threePowOmegaAF, ArithmeticFunction.coe_mk,
      pow_ne_zero k hp.ne_zero, ↓reduceIte, Nat.primeFactors_prime_pow hk hp,
      Finset.card_singleton, pow_one]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        tau3AF (p ^ j) * corrGAF (p ^ k / p ^ j) =
        tau3AF (p ^ j) * corrG (p ^ (k - j)) := fun j hj => by
      have hjle : j ≤ k := by have := Finset.mem_range.mp hj; omega
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
        have : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjle]
        rw [this, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
      rw [hdiv]; rfl
    rw [Finset.sum_congr rfl hterm]
    have h2eq : 2 * (∑ j ∈ Finset.range (k + 1), tau3AF (p ^ j) * corrG (p ^ (k - j))) = 6 := by
      rw [Finset.mul_sum]
      have hrew : ∀ j ∈ Finset.range (k + 1),
          2 * (tau3AF (p ^ j) * corrG (p ^ (k - j))) =
          ((j : ℤ) + 1) * ((j : ℤ) + 2) *
            (if k - j = 0 then 1 else if k - j = 2 then -3 else if k - j = 3 then 2 else 0) :=
        fun j _ => by
          rw [corrG_prime_pow hp, ← mul_assoc, tau3AF_prime_pow hp]
      rw [Finset.sum_congr rfl hrew]
      match k with
      | 0 => contradiction
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | m + 4 =>
        have honly : ∀ j ∈ Finset.range (m + 5),
            j ∉ ({m + 4, m + 2, m + 1} : Finset ℕ) →
            ((j : ℤ) + 1) * ((j : ℤ) + 2) *
              (if m + 4 - j = 0 then 1 else if m + 4 - j = 2 then -3
               else if m + 4 - j = 3 then 2 else 0) = 0 := fun j hj hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hjlt : j < m + 5 := Finset.mem_range.mp hj
          have h0 : m + 4 - j ≠ 0 := by omega
          have h2 : m + 4 - j ≠ 2 := by omega
          have h3 : m + 4 - j ≠ 3 := by omega
          simp [h0, h2, h3]
        have hsub : ({m + 4, m + 2, m + 1} : Finset ℕ) ⊆ Finset.range (m + 5) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub honly]
        rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
        simp only [show m + 4 - (m + 4) = 0 by omega, show m + 4 - (m + 2) = 2 by omega,
          show m + 4 - (m + 1) = 3 by omega, ↓reduceIte]
        norm_num; ring
    linarith

/-- Explicit finite-cutoff Dirichlet convolution identity for `n ≥ 1`. -/
theorem three_pow_omega_eq_tau3_conv_corrG {n : ℕ} (hn : 1 ≤ n) :
    (3 ^ n.primeFactors.card : ℤ) = ∑ d ∈ n.divisors, tau3AF (n / d) * corrG d := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) tau3AF_mul_corrGAF_eq.symm
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun a b => tau3AF a * corrGAF b)] at h
  simpa [threePowOmegaAF, corrGAF, show n ≠ 0 by omega] using h

/-! ### 3. Absolute convergence of `corrG(m) / m^σ` for `σ > 1/2` (elementary proof) -/

private lemma three_pow_omega_le_const_mul_rpow_quarter (a : ℕ) (ha : 1 ≤ a) :
    (3 : ℝ) ^ a.primeFactors.card ≤ (3 : ℝ) ^ 81 * (a : ℝ) ^ (1 / 4 : ℝ) := by
  set S_small : Finset ℕ := a.primeFactors.filter (· < 81)
  set S_big : Finset ℕ := a.primeFactors.filter (81 ≤ ·)
  have hcard : a.primeFactors.card = S_small.card + S_big.card := by
    have hdisj : Disjoint S_small S_big := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : S_small ∪ S_big = a.primeFactors := by
      ext p; simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : p < 81; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_le : S_small.card ≤ 81 := by
    have hsub : S_small ⊆ Finset.range 81 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbig_le : (3 : ℝ) ^ S_big.card ≤ (a : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : ((3 : ℝ) ^ S_big.card) ^ 4 ≤ (a : ℝ) := by
      have hnat : (81 : ℕ) ^ S_big.card ≤ a := by
        have h1 : (81 : ℕ) ^ S_big.card ≤ ∏ p ∈ S_big, p := by
          rw [← Finset.prod_const]
          gcongr with p hp; exact (Finset.mem_filter.mp hp).2
        have hdvd : (∏ p ∈ S_big, p) ∣ a :=
          Finset.prod_primes_dvd a
            (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
            (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        exact h1.trans (Nat.le_of_dvd ha hdvd)
      calc ((3 : ℝ) ^ S_big.card) ^ 4 = (81 : ℝ) ^ S_big.card := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (a : ℝ) := by exact_mod_cast hnat
    calc (3 : ℝ) ^ S_big.card
        = (((3 : ℝ) ^ S_big.card) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (((3 : ℝ) ^ S_big.card) ^ 4) ^ (1 / 4 : ℝ) := by norm_cast
      _ ≤ (a : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
  rw [hcard, pow_add]
  have hC : (3 : ℝ) ^ S_small.card ≤ (3 : ℝ) ^ 81 := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hsmall_le
  exact mul_le_mul hC hbig_le (by positivity) (by positivity)

/-- Key elementary summability: `∑ |corrG m| / m^{3/4} < ∞`. -/
theorem summable_abs_corrG_div_rpow :
    Summable (fun m : ℕ => |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) := by
  set C : ℝ := (3 : ℝ) ^ 81 * (3 : ℝ) ^ 81
  let decomp : ℕ → ℕ × ℕ := fun m =>
    (∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 2), p,
     ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 3), p)
  let bound : ℕ × ℕ → ℝ := fun x =>
    C * ((1 : ℝ) / (x.1 : ℝ) ^ (5 / 4 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ) ^ (2 : ℝ))
  have hsum_a : Summable (fun a : ℕ => (1 : ℝ) / (a : ℝ) ^ (5 / 4 : ℝ)) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  have hsum_b : Summable (fun b : ℕ => (1 : ℝ) / (b : ℝ) ^ (2 : ℝ)) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hsum_prod : Summable bound := by
    have hmul : Summable (fun x : ℕ × ℕ =>
        ((1 : ℝ) / (x.1 : ℝ) ^ (5 / 4 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ) ^ (2 : ℝ))) :=
      hsum_a.mul_of_nonneg hsum_b (fun _ => by positivity) (fun _ => by positivity)
    exact (hmul.mul_left C).congr fun x => by dsimp only [bound]; ring
  have hterm_le : ∀ m : ℕ, corrG m ≠ 0 →
      m = (decomp m).1 ^ 2 * (decomp m).2 ^ 3 ∧
      |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) ≤ bound (decomp m) := fun m hm => by
    have hm0 : m ≠ 0 := fun h0 => hm (by simp [h0, corrG])
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hall23 : ∀ p ∈ m.primeFactors, m.factorization p = 2 ∨ m.factorization p = 3 := by
      intro p hp
      by_contra hnot; push Not at hnot
      apply hm; simp only [corrG, hm0, ↓reduceIte]
      exact Finset.prod_eq_zero hp (by simp [hnot.1, hnot.2])
    set S2 := m.primeFactors.filter (fun p => m.factorization p = 2)
    set S3 := m.primeFactors.filter (fun p => m.factorization p = 3)
    have hdisj : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro p h2 h3
      have := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp h3).2
      omega
    have hunion : S2 ∪ S3 = m.primeFactors := by
      ext p; simp only [S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hall23 p h with h2 | h3; exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨h, h3⟩
    have hm_eq : m = (decomp m).1 ^ 2 * (decomp m).2 ^ 3 := by
      have h1 := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization, ← hunion, Finset.prod_union hdisj] at h1
      dsimp only [decomp]
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      conv_lhs => rw [← h1]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        exact congrArg (p ^ ·) (Finset.mem_filter.mp hp).2
      · refine Finset.prod_congr rfl fun p hp => ?_
        exact congrArg (p ^ ·) (Finset.mem_filter.mp hp).2
    have ha_pos : 1 ≤ (decomp m).1 :=
      Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hb_pos : 1 ≤ (decomp m).2 :=
      Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have ha_pf : (decomp m).1.primeFactors = S2 := by
      dsimp only [decomp]
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
        intro T; refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hpr => ?_
        have hp := hpr p (Finset.mem_insert_self p U)
        have hne : ∏ q ∈ U, q ≠ 0 := (Finset.prod_pos fun q hq => (hpr q (Finset.mem_insert_of_mem hq)).pos).ne'
        rw [Finset.prod_insert hpU, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors,
            ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]; simp
      exact haux S2 fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hb_pf : (decomp m).2.primeFactors = S3 := by
      dsimp only [decomp]
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
        intro T; refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hpr => ?_
        have hp := hpr p (Finset.mem_insert_self p U)
        have hne : ∏ q ∈ U, q ≠ 0 := (Finset.prod_pos fun q hq => (hpr q (Finset.mem_insert_of_mem hq)).pos).ne'
        rw [Finset.prod_insert hpU, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors,
            ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]; simp
      exact haux S3 fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have habs : |(corrG m : ℝ)| ≤ (3 : ℝ) ^ (decomp m).1.primeFactors.card *
        (3 : ℝ) ^ (decomp m).2.primeFactors.card := by
      simp only [corrG, hm0, ↓reduceIte, Int.cast_prod, Finset.abs_prod, ha_pf, hb_pf]
      rw [← hunion, Finset.prod_union hdisj]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      · rw [← Finset.prod_const]
        gcongr with p hp
        rw [(Finset.mem_filter.mp hp).2]; norm_num
      · rw [← Finset.prod_const]
        gcongr with p hp
        rw [(Finset.mem_filter.mp hp).2]; norm_num
    refine ⟨hm_eq, ?_⟩
    set a := (decomp m).1
    set b := (decomp m).2
    have hnum : |(corrG m : ℝ)| ≤ C * (a : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) := by
      calc |(corrG m : ℝ)|
          ≤ (3 : ℝ) ^ a.primeFactors.card * (3 : ℝ) ^ b.primeFactors.card := habs
        _ ≤ ((3 : ℝ) ^ 81 * (a : ℝ) ^ (1 / 4 : ℝ)) * ((3 : ℝ) ^ 81 * (b : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (three_pow_omega_le_const_mul_rpow_quarter a ha_pos)
              (three_pow_omega_le_const_mul_rpow_quarter b hb_pos) (by positivity) (by positivity)
        _ = C * (a : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [C]; ring
    have hden : (m : ℝ) ^ (3 / 4 : ℝ) = (a : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (9 / 4 : ℝ) := by
      have ha_r : (0 : ℝ) ≤ (a : ℝ) := by positivity
      have hb_r : (0 : ℝ) ≤ (b : ℝ) := by positivity
      have hm_cast : (m : ℝ) = (a : ℝ) ^ (2 : ℝ) * (b : ℝ) ^ (3 : ℝ) := by
        have hc := congrArg (Nat.cast (R := ℝ)) hm_eq
        simpa only [Nat.cast_mul, Nat.cast_pow, Real.rpow_two,
          show (b : ℝ) ^ (3 : ℝ) = (b : ℝ) ^ 3 by norm_cast] using hc
      rw [hm_cast, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul ha_r, ← Real.rpow_mul hb_r]
      norm_num
    have ha_div : (a : ℝ) ^ (1 / 4 : ℝ) / (a : ℝ) ^ (3 / 2 : ℝ) = (1 : ℝ) / (a : ℝ) ^ (5 / 4 : ℝ) := by
      have ha_pos' : (0 : ℝ) < (a : ℝ) := by positivity
      rw [← Real.rpow_sub ha_pos', show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num,
          Real.rpow_neg ha_pos'.le, one_div]
    have hb_div : (b : ℝ) ^ (1 / 4 : ℝ) / (b : ℝ) ^ (9 / 4 : ℝ) = (1 : ℝ) / (b : ℝ) ^ (2 : ℝ) := by
      have hb_pos' : (0 : ℝ) < (b : ℝ) := by positivity
      rw [← Real.rpow_sub hb_pos', show (1 / 4 : ℝ) - 9 / 4 = -(2 : ℝ) by norm_num,
          Real.rpow_neg hb_pos'.le, one_div]
    calc |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)
        ≤ (C * (a : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ)) /
            ((a : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (9 / 4 : ℝ)) := by
            rw [hden]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = C * ((a : ℝ) ^ (1 / 4 : ℝ) / (a : ℝ) ^ (3 / 2 : ℝ)) *
            ((b : ℝ) ^ (1 / 4 : ℝ) / (b : ℝ) ^ (9 / 4 : ℝ)) := by ring
      _ = bound (decomp m) := by rw [ha_div, hb_div]
  refine summable_of_sum_le (fun _ => by positivity) (c := ∑' x : ℕ × ℕ, bound x) fun s => ?_
  have hinj : Set.InjOn decomp ((s.filter (fun m => corrG m ≠ 0) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hxm := (hterm_le x (Finset.mem_filter.mp hx).2).1
    have hym := (hterm_le y (Finset.mem_filter.mp hy).2).1
    rw [hxm, hym, hxy]
  calc ∑ m ∈ s, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)
      = ∑ m ∈ s.filter (fun m => corrG m ≠ 0), |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun m => corrG m ≠ 0)]
        have hz : ∑ m ∈ s.filter (fun m => ¬ corrG m ≠ 0), |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have h0 : corrG m = 0 := not_not.mp (Finset.mem_filter.mp hm).2
            simp [h0]
        rw [hz, add_zero]
    _ ≤ ∑ m ∈ s.filter (fun m => corrG m ≠ 0), bound (decomp m) :=
        Finset.sum_le_sum fun m hm => (hterm_le m (Finset.mem_filter.mp hm).2).2
    _ = ∑ x ∈ (s.filter (fun m => corrG m ≠ 0)).image decomp, bound x :=
        (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑' x : ℕ × ℕ, bound x := hsum_prod.sum_le_tsum _ fun _ _ => by positivity

theorem summable_abs_corrG_div_nat :
    Summable (fun m : ℕ => |(corrG m : ℝ)| / (m : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    summable_abs_corrG_div_rpow
  by_cases hm : m = 0
  · subst hm; simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hle : (m : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle

theorem summable_corrG_div_nat :
    Summable (fun m : ℕ => (corrG m : ℝ) / (m : ℝ)) :=
  Summable.of_norm (summable_abs_corrG_div_nat.congr fun m => by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])

/-- Exact Euler product for the real correction series `∑' m, g(m) / m`. -/
theorem tsum_corrG_div_eq_euler_prod :
    (∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)) =
      ∏' p : Nat.Primes, (1 - 3 / ((p : ℝ) ^ 2) + 2 / ((p : ℝ) ^ 3)) := by
  let f : ℕ → ℝ := fun m => (corrG m : ℝ) / (m : ℝ)
  have hf1 : f 1 = 1 := by simp [f, corrG]
  have hf0 : f 0 = 0 := by simp [f, corrG]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    dsimp only [f]
    have hcm := corrGAF_isMultiplicative.map_mul_of_coprime hcop
    change corrG (m * n) = corrG m * corrG n at hcm
    rw [hcm]; push_cast; ring
  have hsum : Summable (fun m : ℕ => ‖f m‖) :=
    summable_abs_corrG_div_nat.congr fun m => by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  have hep := EulerProduct.eulerProduct_tprod hf1 hmul hsum hf0
  rw [← hep]
  refine tprod_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.2
  rw [tsum_eq_sum (s := Finset.range 4) fun e he => ?_]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      f, corrG_prime_pow hp, pow_zero, pow_one, Nat.cast_pow]
    norm_num; ring
  · have he4 : 4 ≤ e := by simp only [Finset.mem_range, not_lt] at he; omega
    simp [f, corrG_prime_pow hp, show e ≠ 0 by omega, show e ≠ 2 by omega, show e ≠ 3 by omega]

/-- Positivity of the Euler product `∏'_p (1 - 3 / p² + 2 / p³) > 0`. -/
theorem euler_prod_pos :
    0 < ∏' p : Nat.Primes, (1 - 3 / ((p : ℝ) ^ 2) + 2 / ((p : ℝ) ^ 3)) := by
  let a : Nat.Primes → ℝ := fun p => 1 - 3 / ((p : ℝ) ^ 2) + 2 / ((p : ℝ) ^ 3)
  have hsum_abs : Summable (fun p : Nat.Primes => |a p - 1|) := by
    have h2 : Summable (fun p : Nat.Primes => (3 : ℝ) / ((p : ℝ) ^ 2)) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        Subtype.val_injective |>.mul_left 3).congr fun p => by
        simp only [Function.comp_apply, div_eq_mul_inv,
          show ((p : ℕ) : ℝ) ^ (2 : ℝ) = ((p : ℕ) : ℝ) ^ 2 by norm_cast]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) h2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    dsimp only [a]
    rw [show 1 - 3 / ((p : ℝ) ^ 2) + 2 / ((p : ℝ) ^ 3) - 1 =
        -(3 / ((p : ℝ) ^ 2) - 2 / ((p : ℝ) ^ 3)) by ring, abs_neg]
    have hle : 2 / ((p : ℝ) ^ 3) ≤ 3 / ((p : ℝ) ^ 2) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnn : 0 ≤ 3 / ((p : ℝ) ^ 2) - 2 / ((p : ℝ) ^ 3) := by linarith
    rw [abs_of_nonneg hnn]
    linarith [show (0 : ℝ) < 2 / ((p : ℝ) ^ 3) by positivity]
  have hmult : Multipliable a :=
    (Real.multipliable_one_add_of_summable
      (f := fun p : Nat.Primes => a p - 1) (Summable.of_norm hsum_abs)).congr fun p => by ring
  have hlow : ∀ s : Finset Nat.Primes,
      (1 / 2 : ℝ) * Real.exp (-6 * ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ ∏ p ∈ s, a p := by
    have hinv2 : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        Subtype.val_injective).congr fun p => by
        simp only [Function.comp_apply, one_div,
          show ((p : ℕ) : ℝ) ^ (2 : ℝ) = ((p : ℕ) : ℝ) ^ 2 by norm_cast]
    intro s
    have hsplit : ∏ p ∈ s, a p =
        (∏ p ∈ s.filter (fun p : Nat.Primes => p.1 = 2), a p) *
        (∏ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2), a p) :=
      (Finset.prod_filter_mul_prod_filter_not s (fun p : Nat.Primes => p.1 = 2) a).symm
    rw [hsplit]
    have h2 : (1 / 2 : ℝ) ≤ ∏ p ∈ s.filter (fun p : Nat.Primes => p.1 = 2), a p := by
      let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
      by_cases hmem : p2 ∈ s
      · have hmem2 : p2 ∈ s.filter (fun p : Nat.Primes => p.1 = 2) :=
          Finset.mem_filter.mpr ⟨hmem, rfl⟩
        have heq : ∏ p ∈ s.filter (fun p : Nat.Primes => p.1 = 2), a p = a p2 :=
          Finset.prod_eq_single_of_mem p2 hmem2 fun p hp hne =>
            absurd (Subtype.ext (Finset.mem_filter.mp hp).2) hne
        rw [heq]; dsimp only [a, p2]; norm_num
      · have hemp : s.filter (fun p : Nat.Primes => p.1 = 2) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hps hp2
          have heq : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp2
          rw [heq] at hps; exact hmem hps
        rw [hemp, Finset.prod_empty]; norm_num
    have hge3 : Real.exp (-6 * ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
        ∏ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2), a p := by
      have hexp_term : ∀ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2),
          Real.exp (-6 / ((p : ℝ) ^ 2)) ≤ a p := fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have hne := (Finset.mem_filter.mp hp).2
          have h2le := p.2.two_le
          exact_mod_cast (by omega : 3 ≤ (p : ℕ))
        set x : ℝ := 3 / ((p : ℝ) ^ 2)
        have hx0 : 0 ≤ x := by positivity
        have hx1 : x ≤ 1 / 2 := by
          dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h1mx : Real.exp (-2 * x) ≤ 1 - x := by
          -- e^{-2x} ≤ 1/(1 + 2x) ≤ 1 - x for 0 ≤ x ≤ 1/2
          have hpos : 0 < 1 + 2 * x := by linarith
          have he : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
          have hinv : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
            rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
            exact inv_anti₀ hpos he
          have hfrac : (1 + 2 * x)⁻¹ ≤ 1 - x := by
            rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
          exact hinv.trans hfrac
        have hle_a : 1 - x ≤ a p := by
          dsimp only [a, x]; linarith [show (0 : ℝ) < 2 / ((p : ℝ) ^ 3) by positivity]
        calc Real.exp (-6 / ((p : ℝ) ^ 2)) = Real.exp (-2 * x) := by dsimp only [x]; ring_nf
          _ ≤ 1 - x := h1mx
          _ ≤ a p := hle_a
      calc Real.exp (-6 * ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℝ) ^ 2))
          ≤ Real.exp (-6 * ∑ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2), (1 : ℝ) / ((p : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hle_sum := hinv2.sum_le_tsum (s.filter (fun p : Nat.Primes => p.1 ≠ 2)) fun _ _ => by positivity
            linarith
        _ = ∏ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2), Real.exp (-6 / ((p : ℝ) ^ 2)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∏ p ∈ s.filter (fun p : Nat.Primes => p.1 ≠ 2), a p := by
            gcongr with p hp; exact hexp_term p hp
    exact mul_le_mul h2 hge3 (Real.exp_pos _).le (by
      exact Finset.prod_nonneg fun p hp => by
        dsimp only [a]; rw [(Finset.mem_filter.mp hp).2]; norm_num)
  have hle_tprod := ge_of_tendsto hmult.hasProd (Eventually.of_forall hlow)
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hle_tprod

/-- Exact L-series factorization for `1 < s.re`:
`L(3^ω, s) = ζ(s)³ * ∏'_p (1 - 3 p^{-2s} + 2 p^{-3s})`. -/
theorem lseries_three_pow_omega_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (3 ^ n.primeFactors.card : ℂ)) s =
      riemannZeta s ^ 3 * ∏' p : Nat.Primes, (1 - 3 * (p : ℂ) ^ (-2 * s) + 2 * (p : ℂ) ^ (-3 * s)) := by
  let zAF : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let t2AF : ArithmeticFunction ℂ := zAF * zAF
  let t3AF : ArithmeticFunction ℂ := t2AF * zAF
  let gAF : ArithmeticFunction ℂ :=
    ⟨fun n => (corrG n : ℂ), by simp [corrG]⟩
  let wAF : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else (3 ^ n.primeFactors.card : ℂ), rfl⟩
  have hz_sum : LSeriesSummable (↗zAF) s := by
    have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [zAF, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn]
  have hz_eq : LSeries (↗zAF) s = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [zAF, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn]
  have ht2_sum : LSeriesSummable (↗t2AF) s := ArithmeticFunction.LSeriesSummable_mul hz_sum hz_sum
  have ht3_sum : LSeriesSummable (↗t3AF) s := ArithmeticFunction.LSeriesSummable_mul ht2_sum hz_sum
  have ht3_eq : LSeries (↗t3AF) s = riemannZeta s ^ 3 := by
    rw [show t3AF = t2AF * zAF from rfl, ArithmeticFunction.LSeries_mul' ht2_sum hz_sum,
        show t2AF = zAF * zAF from rfl, ArithmeticFunction.LSeries_mul' hz_sum hz_sum, hz_eq]
    ring
  have hg_sum : LSeriesSummable (↗gAF) s := by
    refine Summable.of_norm_bounded summable_abs_corrG_div_nat fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, gAF, ArithmeticFunction.coe_mk,
        Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hle : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hs.le
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle
  have hmul_eq : t3AF * gAF = wAF := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [wAF]
    · have hZ := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ)) tau3AF_mul_corrGAF_eq
      have hcast_t2 : ∀ k : ℕ, (tau2AF k : ℂ) = t2AF k := fun k => by
        simp only [tau2AF, t2AF, ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [zAF, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
      have hcast_t3 : ∀ k : ℕ, (tau3AF k : ℂ) = t3AF k := fun k => by
        simp only [tau3AF, t3AF, ArithmeticFunction.mul_apply, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcast_t2 x.1]
        simp [zAF, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
      rw [ArithmeticFunction.mul_apply, Int.cast_sum] at hZ
      simp only [Int.cast_mul] at hZ
      simp only [ArithmeticFunction.mul_apply]
      calc ∑ x ∈ n.divisorsAntidiagonal, t3AF x.1 * gAF x.2
          = ∑ x ∈ n.divisorsAntidiagonal, (tau3AF x.1 : ℂ) * (corrGAF x.2 : ℂ) :=
              Finset.sum_congr rfl fun x _ => by rw [hcast_t3 x.1]; rfl
        _ = (threePowOmegaAF n : ℂ) := hZ
        _ = wAF n := by simp [threePowOmegaAF, wAF, hn]
  have hL_eq : LSeries (fun n : ℕ => (3 ^ n.primeFactors.card : ℂ)) s =
      riemannZeta s ^ 3 * LSeries (↗gAF) s := by
    rw [show LSeries (fun n : ℕ => (3 ^ n.primeFactors.card : ℂ)) s = LSeries (↗wAF) s from
          LSeries_congr (fun {n} hn => by dsimp only [wAF, ArithmeticFunction.coe_mk]; simp [hn]) s,
        ← hmul_eq, ArithmeticFunction.LSeries_mul' ht3_sum hg_sum, ht3_eq]
  rw [hL_eq]; congr 1
  let f : ℕ → ℂ := LSeries.term (↗gAF) s
  have hf1 : f 1 = 1 := by simp [f, gAF, corrG]
  have hf0 : f 0 = 0 := by simp [f]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp [f]
    by_cases hn : n = 0
    · subst hn; simp [f]
    have hcm := corrGAF_isMultiplicative.map_mul_of_coprime hcop
    change corrG (m * n) = corrG m * corrG n at hcm
    simp only [f, LSeries.term_of_ne_zero (mul_ne_zero hm hn),
      LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hn,
      gAF, ArithmeticFunction.coe_mk, hcm, Int.cast_mul, Nat.cast_mul]
    have hm_cpow : ((m : ℂ) * (n : ℂ)) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
      have := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n) s
      simpa only [Complex.ofReal_natCast] using this
    rw [hm_cpow]
    ring
  have hfsum : Summable (fun n : ℕ => ‖f n‖) := hg_sum.norm
  have hep := EulerProduct.eulerProduct_tprod hf1 hfmul hfsum hf0
  change ∑' n, f n = _
  rw [← hep]
  refine tprod_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.2
  rw [tsum_eq_sum (s := Finset.range 4) fun e he => ?_]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      f, LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),
      gAF, ArithmeticFunction.coe_mk, corrG_prime_pow hp, pow_zero, pow_one,
      Nat.cast_pow]
    have hpC_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul_c : ∀ a b : ℕ, ((a : ℂ) * (b : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := fun a b => by
      have := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b) s
      simpa only [Complex.ofReal_natCast] using this
    have hneg2 : (1 : ℂ) / ((p : ℂ) ^ 2) ^ s = (p : ℂ) ^ (-2 * s) := by
      rw [sq, hmul_c p p, ← Complex.cpow_add _ _ hpC_ne, one_div, ← Complex.cpow_neg]; congr 1; ring
    have hneg3 : (1 : ℂ) / ((p : ℂ) ^ 3) ^ s = (p : ℂ) ^ (-3 * s) := by
      rw [pow_succ, show (p : ℂ) ^ 2 = ((p.1 ^ 2 : ℕ) : ℂ) by push_cast; rfl,
          hmul_c (p.1 ^ 2) p.1, show ((p.1 ^ 2 : ℕ) : ℂ) = (p : ℂ) * (p : ℂ) by push_cast; ring,
          hmul_c p p, ← Complex.cpow_add _ _ hpC_ne, ← Complex.cpow_add _ _ hpC_ne,
          one_div, ← Complex.cpow_neg]; congr 1; ring
    have h2' : ((-3 : ℤ) : ℂ) / ((p : ℂ) ^ 2) ^ s = -3 * (p : ℂ) ^ (-2 * s) := by
      rw [show ((-3 : ℤ) : ℂ) / ((p : ℂ) ^ 2) ^ s = (-3 : ℂ) * (1 / ((p : ℂ) ^ 2) ^ s) by ring, hneg2]
    have h3' : ((2 : ℤ) : ℂ) / ((p : ℂ) ^ 3) ^ s = 2 * (p : ℂ) ^ (-3 * s) := by
      rw [show ((2 : ℤ) : ℂ) / ((p : ℂ) ^ 3) ^ s = (2 : ℂ) * (1 / ((p : ℂ) ^ 3) ^ s) by ring, hneg3]
    simp only [Int.cast_one, Int.cast_zero, zero_div, add_zero, Complex.one_cpow, div_one,
      ↓reduceIte, Nat.reduceEqDiff, h2', h3']
    ring
  · have he4 : 4 ≤ e := by simp only [Finset.mem_range, not_lt] at he; omega
    simp [f, LSeries.term_of_ne_zero (pow_ne_zero e hp.ne_zero), gAF,
      corrG_prime_pow hp, show e ≠ 0 by omega, show e ≠ 2 by omega, show e ≠ 3 by omega]

/-! ### 4. Elementary asymptotic `∑_{k=1}^b 3^{ω(k)} = κ b (log b)² + O(b log b)` -/

/-- Leading sparsity constant `κ = (1/2) ∏'_p (1 - 3 / p² + 2 / p³)`. -/
noncomputable def kappa : ℝ :=
  (1 / 2 : ℝ) * ∏' p : Nat.Primes, (1 - 3 / ((p : ℝ) ^ 2) + 2 / ((p : ℝ) ^ 3))

theorem kappa_pos : 0 < kappa :=
  mul_pos (by norm_num) euler_prod_pos

/-- Sharp harmonic-sum bounds: `log(N+1) ≤ H_N ≤ log N + 1` for `N ≥ 1`. -/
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

/-- Telescoping bound `∑_{k=1}^N 1/k² ≤ 2`. -/
private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∀ K : ℕ, 1 ≤ K → ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · by_cases hn1 : n = 1
          · subst hn1; norm_num
          · rw [Finset.sum_Icc_succ_top (by omega)]
            have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
              have hcalc : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
                  1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp [h1.ne', h2.ne']; ring
              rw [hcalc]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
            linarith [ih (by omega)]
    have htail := htail N (by omega)
    simp only [Nat.cast_one, one_pow, div_one]
    linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Elementary bound `|∑_{k=1}^N (log k) / k - (1/2) (log N)²| ≤ 2` for all `N ≥ 1`. -/
private lemma sum_log_div_approx {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ)) -
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2| ≤ 2 := by
  have hup : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 -
      ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ) ≤ 2 := by
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 -
        ∑ k ∈ Finset.Icc 1 (n - 1), Real.log (k : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hsub : m + 1 - 1 = m := by omega
          rw [hsub,
              show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
            rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
            refine (Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)).trans_eq ?_
            push_cast; field_simp [hm_pos.ne']; ring
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
          have hdiff :
              (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 -
              (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
              Real.log (m : ℝ) / (m : ℝ) + 1 / (m : ℝ) ^ 2 := by
            calc (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 -
                  (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2
                = ((Real.log ((m + 1 : ℕ) : ℝ) + Real.log (m : ℝ)) / 2) *
                    (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by ring
              _ ≤ Real.log ((m + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) :=
                    mul_le_mul (by linarith) hlog_step (by linarith) (by linarith)
              _ ≤ (Real.log (m : ℝ) + 1 / (m : ℝ)) * (1 / (m : ℝ)) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = Real.log (m : ℝ) / (m : ℝ) + 1 / (m : ℝ) ^ 2 := by ring
          have hih := ih (by omega)
          linarith
    have hsub_le : ∑ k ∈ Finset.Icc 1 (N - 1), Real.log (k : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun k hk _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)) (by positivity)
    linarith [hstep N hN, sum_inv_sq_le_two (N - 1)]
  have hlo : (∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ)) -
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 2 := by
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) / (k : ℝ)) -
        (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hsub : m + 1 - 1 = m := by omega
          rw [hsub, Finset.sum_Icc_succ_top (by omega),
              show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hlog_lo : 1 / ((m + 1 : ℕ) : ℝ) ≤
              Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
            rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
            have hcalc : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hm1_pos.ne']; ring
            rw [hcalc, neg_div] at h; linarith
          have hlog_up : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
            rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
            refine (Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)).trans_eq ?_
            push_cast; field_simp [hm_pos.ne']; ring
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
          have hdiff : Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
              (1 : ℝ) / (m : ℝ) ^ 2 ≤
              (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 -
              (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
            have h1 : Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
                (1 : ℝ) / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              have hdiv : 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 1 / (m : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
              have hsub' : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤
                  1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
                calc (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / ((m + 1 : ℕ) : ℝ)
                    ≤ (1 / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) :=
                      div_le_div_of_nonneg_right hlog_up hm1_pos.le
                  _ = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by ring
              have : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / ((m + 1 : ℕ) : ℝ) =
                  Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
                  Real.log (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by ring
              linarith
            have h2 : Real.log (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
                (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 -
                (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
              calc Real.log (m : ℝ) / ((m + 1 : ℕ) : ℝ)
                  = Real.log (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by ring
                _ ≤ ((Real.log ((m + 1 : ℕ) : ℝ) + Real.log (m : ℝ)) / 2) *
                      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
                    mul_le_mul (by linarith) hlog_lo (by positivity) (by linarith)
                _ = _ := by ring
            linarith
          have hih := ih (by omega)
          have hIcc_ins : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_ins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hih
          rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          linarith
    exact (hstep N hN).trans (sum_inv_sq_le_two (N - 1))
  exact abs_le.mpr ⟨by linarith, hlo⟩

/-- Elementary sum-swapping identity for `∑_{n=1}^N (f * ζ)(n) = ∑_{d=1}^N ∑_{m=1}^{⌊N/d⌋} f(m)`. -/
private lemma sum_Icc_conv_zeta (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f (n / d)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), f m := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f (n / d)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f (n / d) else 0 :=
    Finset.sum_congr rfl fun n hn => by
      rw [← Finset.sum_filter]
      congr 1; ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnN := (Finset.mem_Icc.mp hn).2
      constructor
      · rintro ⟨hdn, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, le_trans (Nat.le_of_dvd hn1 hdn) hnN⟩, hdn⟩
      · rintro ⟨_, hdn⟩; exact ⟨hdn, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd1, Nat.div_le_div_right hn.1.2⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨Nat.mul_pos hd1 hm.1, le_trans (Nat.mul_le_mul_left d hm.2) (Nat.mul_div_le N d)⟩,
      dvd_mul_right d m⟩
  · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m _; exact Nat.mul_div_cancel_left m hd1
  · intro _ _; rfl

/-- Elementary asymptotic `|∑_{n=1}^N τ₂(n) - N log N| ≤ N` for `N ≥ 1`. -/
private lemma tau2_sum_approx {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (tau2AF n : ℝ)) - (N : ℝ) * Real.log (N : ℝ)| ≤ (N : ℝ) := by
  have heq : (∑ n ∈ Finset.Icc 1 N, (tau2AF n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N, (tau2AF n : ℝ) = ∑ d ∈ n.divisors, (1 : ℝ) := fun n hn => by
      have hn1 := (Finset.mem_Icc.mp hn).1
      unfold tau2AF
      rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun a b =>
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hq0 : n / d ≠ 0 := by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        intro h0; rw [h0, mul_zero] at this; omega
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hd0, hq0]
    rw [Finset.sum_congr rfl h1, sum_Icc_conv_zeta (fun _ => (1 : ℝ)) N]
    refine Finset.sum_congr rfl fun d _ => by simp
  rw [heq]
  have hfl_hi : ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    rw [mul_one_div, le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self N d
  have hfl_lo : (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) - (N : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    have hcard : (N : ℝ) = ∑ _d ∈ Finset.Icc 1 N, (1 : ℝ) := by simp
    rw [Finset.mul_sum, hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hlt : N < (N / d + 1) * d := by
      have := Nat.div_add_mod N d
      have := Nat.mod_lt N (Finset.mem_Icc.mp hd).1
      nlinarith
    have : (N : ℝ) ≤ ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
      have hc : (N : ℝ) ≤ (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt.le
      push_cast at hc; linarith
    linarith
  have hH := harmonic_bounds_sharp hN
  have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Elementary asymptotic `|∑_{n=1}^N τ₃(n) - (1/2) N (log N)²| ≤ 4 N (log N + 1)` for `N ≥ 1`. -/
private lemma tau3_sum_approx {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (tau3AF n : ℝ)) -
      (1 / 2 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2| ≤
      4 * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have heq : (∑ n ∈ Finset.Icc 1 N, (tau3AF n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (tau2AF m : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N, (tau3AF n : ℝ) = ∑ d ∈ n.divisors, (tau2AF (n / d) : ℝ) :=
      fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1
        unfold tau3AF
        rw [ArithmeticFunction.mul_apply,
            Nat.sum_divisorsAntidiagonal' (f := fun a b =>
              tau2AF a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
        push_cast
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hd0]
    rw [Finset.sum_congr rfl h1, sum_Icc_conv_zeta (fun m => (tau2AF m : ℝ)) N]
  rw [heq]
  have hdiff_d : ∀ d ∈ Finset.Icc 1 N,
      |(∑ m ∈ Finset.Icc 1 (N / d), (tau2AF m : ℝ)) -
        ((N : ℝ) / (d : ℝ)) * Real.log ((N : ℝ) / (d : ℝ))| ≤
        (N : ℝ) / (d : ℝ) + Real.log (N : ℝ) + 1 := fun d hd => by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    set k : ℕ := N / d
    have hk1 : 1 ≤ k := Nat.div_pos hdN hd1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    set y : ℝ := (N : ℝ) / (d : ℝ)
    have hky : (k : ℝ) ≤ y := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mpr
      (by exact_mod_cast Nat.div_mul_le_self N d)
    have hyk : y - (k : ℝ) ≤ 1 := by
      have hlt : N < (k + 1) * d := by
        have h1 : d * k + N % d = N := Nat.div_add_mod N d
        have h2 : N % d < d := Nat.mod_lt N hd1
        nlinarith
      have : y ≤ (k : ℝ) + 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mpr
        (by have hc : (N : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt.le
            push_cast at hc; linarith)
      linarith
    have hy_le_N : y ≤ (N : ℝ) := div_le_self (by positivity) (by exact_mod_cast hd1)
    have h1 := tau2_sum_approx hk1
    have h2_nn : 0 ≤ y * Real.log y - (k : ℝ) * Real.log (k : ℝ) := by
      have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have hll : Real.log (k : ℝ) ≤ Real.log y := Real.log_le_log hk_pos hky
      nlinarith
    have h2_le : y * Real.log y - (k : ℝ) * Real.log (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
      have hly_le : Real.log y ≤ Real.log (N : ℝ) := Real.log_le_log (lt_of_lt_of_le hk_pos hky) hy_le_N
      have hly_nn : 0 ≤ Real.log y := Real.log_nonneg (le_trans (by exact_mod_cast hk1) hky)
      have hratio : Real.log y - Real.log (k : ℝ) ≤ (y - (k : ℝ)) / (k : ℝ) := by
        rw [← Real.log_div (lt_of_lt_of_le hk_pos hky).ne' hk_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hk_pos hky) hk_pos)).trans_eq ?_
        field_simp [hk_pos.ne']
      calc y * Real.log y - (k : ℝ) * Real.log (k : ℝ)
          = (y - (k : ℝ)) * Real.log y + (k : ℝ) * (Real.log y - Real.log (k : ℝ)) := by ring
        _ ≤ 1 * Real.log (N : ℝ) + (k : ℝ) * ((y - (k : ℝ)) / (k : ℝ)) :=
            add_le_add (mul_le_mul hyk hly_le hly_nn zero_le_one)
              (mul_le_mul_of_nonneg_left hratio hk_pos.le)
        _ = Real.log (N : ℝ) + (y - (k : ℝ)) := by field_simp [hk_pos.ne']
        _ ≤ Real.log (N : ℝ) + 1 := by linarith
    have htri : |(∑ m ∈ Finset.Icc 1 k, (tau2AF m : ℝ)) - y * Real.log y| ≤
        |(∑ m ∈ Finset.Icc 1 k, (tau2AF m : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| +
        |y * Real.log y - (k : ℝ) * Real.log (k : ℝ)| := by
      have := abs_sub_le (∑ m ∈ Finset.Icc 1 k, (tau2AF m : ℝ)) ((k : ℝ) * Real.log (k : ℝ)) (y * Real.log y)
      rwa [abs_sub_comm ((k : ℝ) * Real.log (k : ℝ)) (y * Real.log y)] at this
    rw [abs_of_nonneg h2_nn] at htri
    linarith
  have hsum_err :
      |(∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (tau2AF m : ℝ)) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)| ≤
        2 * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    have hrew : (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) * Real.log ((N : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hdiff_d).trans ?_
    have hsplit : ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ) + Real.log (N : ℝ) + 1) =
        (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) + (N : ℝ) * (Real.log (N : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
        mul_one_div, mul_add, mul_one, add_assoc]
    rw [hsplit]
    have hH := (harmonic_bounds_sharp hN).2
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hmain :
      |(∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
        (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2| ≤ Real.log (N : ℝ) + 2 := by
    have hrew : ∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ) =
        Real.log (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 N, Real.log (d : ℝ) / (d : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      rw [Real.log_div (by positivity : (N : ℝ) ≠ 0) hd_pos.ne']; ring
    rw [hrew]
    have hH := harmonic_bounds_sharp hN
    have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hSlog := abs_le.mp (sum_log_div_approx hN)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hmain_N :
      |(N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
        (1 / 2 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2| ≤
        (N : ℝ) * (Real.log (N : ℝ) + 2) := by
    calc |(N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
          (1 / 2 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2|
        = (N : ℝ) * |(∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
            (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2| := by
            rw [show (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
              (1 / 2 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
              (N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ)) -
              (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2) by ring, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg N)]
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg N)
  have htri := abs_sub_le
    (∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (tau2AF m : ℝ))
    ((N : ℝ) * ∑ d ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (d : ℝ)) / (d : ℝ))
    ((1 / 2 : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]

private lemma log_le_rpow_quarter {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
  rw [Real.log_rpow hx_pos] at h
  linarith

private lemma log_sq_le_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ))
  rw [Real.log_rpow hx_pos] at h
  have h1 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 := by nlinarith
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
  norm_num

/-- Elementary sparsity asymptotic (no RH, no Perron):
`∑_{k=1}^b 3^{ω(k)} = κ b (log b)² + O(b log b)` for all `b ≥ 2`. -/
theorem sparsity_asymptotic :
    ∃ C : ℝ, ∀ b : ℕ, 2 ≤ b →
      |(∑ k ∈ Finset.Icc 1 b, (3 ^ k.primeFactors.card : ℝ)) -
        kappa * (b : ℝ) * (Real.log (b : ℝ)) ^ 2| ≤
        C * (b : ℝ) * Real.log (b : ℝ) := by
  set S : ℝ := ∑' m : ℕ, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨12 * S + 194 * S + 64 * S + 4 * S + 64 * S, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (b : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h
      linarith
    exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hb))
  have hlog_nn : 0 ≤ Real.log (b : ℝ) := by linarith
  -- Rewrite ∑_{k=1}^b 3^{ω(k)} = ∑_{m=1}^b corrG(m) * T₃(⌊b/m⌋).
  let T3 : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, (tau3AF n : ℝ)
  have hswap : (∑ k ∈ Finset.Icc 1 b, (3 ^ k.primeFactors.card : ℝ)) =
      ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * T3 (b / m) := by
    have hconv : ∀ k ∈ Finset.Icc 1 b,
        (3 ^ k.primeFactors.card : ℝ) = ∑ m ∈ k.divisors, (tau3AF (k / m) : ℝ) * (corrG m : ℝ) :=
      fun k hk => by
        have h := congrArg (Int.cast (R := ℝ)) (three_pow_omega_eq_tau3_conv_corrG (Finset.mem_Icc.mp hk).1)
        push_cast at h; exact h
    rw [Finset.sum_congr rfl hconv]
    have h1 : (∑ k ∈ Finset.Icc 1 b, ∑ m ∈ k.divisors, (tau3AF (k / m) : ℝ) * (corrG m : ℝ)) =
        ∑ k ∈ Finset.Icc 1 b, ∑ m ∈ Finset.Icc 1 b,
          if m ∣ k then (tau3AF (k / m) : ℝ) * (corrG m : ℝ) else 0 :=
      Finset.sum_congr rfl fun k hk => by
        rw [← Finset.sum_filter]
        congr 1; ext m
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hkb := (Finset.mem_Icc.mp hk).2
        constructor
        · rintro ⟨hmk, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hmk hk1, le_trans (Nat.le_of_dvd hk1 hmk) hkb⟩, hmk⟩
        · rintro ⟨_, hmk⟩; exact ⟨hmk, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter]
    dsimp only [T3]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k => k / m) (fun n => m * n) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hm1, Nat.div_le_div_right hk.1.2⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨Nat.mul_pos hm1 hn.1, le_trans (Nat.mul_le_mul_left m hn.2) (Nat.mul_div_le b m)⟩,
        dvd_mul_right m n⟩
    · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
    · intro n _; exact Nat.mul_div_cancel_left n hm1
    · intro _ _; ring
  rw [hswap]
  have hkappa_eq : kappa = (1 / 2 : ℝ) * ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ) := by
    rw [kappa, tsum_corrG_div_eq_euler_prod]
  rw [hkappa_eq]
  -- Helper bounds on partial sums of |corrG(m)| / m^{3/4}
  have hsum_part : ∀ (s : Finset ℕ),
      ∑ m ∈ s, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) ≤ S :=
    fun s => summable_abs_corrG_div_rpow.sum_le_tsum s fun _ _ => by positivity
  -- Bound E1: replace T3(⌊b/m⌋) with (1/2) ⌊b/m⌋ (log ⌊b/m⌋)²
  have hE1 : |(∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * T3 (b / m)) -
      ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
        ((1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2)| ≤
      12 * S * (b : ℝ) * Real.log (b : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 b,
          |(corrG m : ℝ) * T3 (b / m) -
            (corrG m : ℝ) * ((1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2)|
        ≤ ∑ m ∈ Finset.Icc 1 b,
            (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) * (12 * (b : ℝ) * Real.log (b : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmb := (Finset.mem_Icc.mp hm).2
          have hk1 : 1 ≤ b / m := Nat.div_pos hmb hm1
          have hT3 := tau3_sum_approx hk1
          have hk_le : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / (m : ℝ) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr
              (by exact_mod_cast Nat.div_mul_le_self b m)
          have hlk_le : Real.log ((b / m : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self b m)
          have hdiv_le : (b : ℝ) / (m : ℝ) ≤ (b : ℝ) / (m : ℝ) ^ (3 / 4 : ℝ) := by
            have hm_ge : (m : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) := by
              conv_rhs => rw [← Real.rpow_one (m : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge
          rw [← mul_sub, abs_mul]
          calc |(corrG m : ℝ)| * |T3 (b / m) -
                (1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2|
              ≤ |(corrG m : ℝ)| * (4 * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hT3 (abs_nonneg _)
            _ ≤ |(corrG m : ℝ)| * (4 * ((b : ℝ) / (m : ℝ) ^ (3 / 4 : ℝ)) * (3 * Real.log (b : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (by linarith [hk_le.trans hdiv_le]) (by linarith)
                    (by linarith [Real.log_nonneg (by exact_mod_cast hk1 : (1 : ℝ) ≤ ((b / m : ℕ) : ℝ))])
                    (by positivity))
                  (abs_nonneg _)
            _ = (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) * (12 * (b : ℝ) * Real.log (b : ℝ)) := by ring
      _ = (∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) *
            (12 * (b : ℝ) * Real.log (b : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (12 * (b : ℝ) * Real.log (b : ℝ)) :=
            mul_le_mul_of_nonneg_right (hsum_part _) (by positivity)
      _ = 12 * S * (b : ℝ) * Real.log (b : ℝ) := by ring
  -- Bound E2: replace (1/2) ⌊b/m⌋ (log ⌊b/m⌋)² with (1/2) (b/m) (log (b/m))²
  have hE2 : |(∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
        ((1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2)) -
      ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
        ((1 / 2 : ℝ) * ((b : ℝ) / (m : ℝ)) * (Real.log ((b : ℝ) / (m : ℝ))) ^ 2)| ≤
      194 * S * (b : ℝ) * Real.log (b : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hblog_le : (b : ℝ) ^ (3 / 4 : ℝ) * ((Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ)) ≤
        194 * (b : ℝ) * Real.log (b : ℝ) := by
      have hsq := log_sq_le_rpow_quarter (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ))
      have hl := log_le_rpow_quarter (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ))
      have hcombine : (b : ℝ) ^ (3 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) = (b : ℝ) := by
        rw [← Real.rpow_add hb_pos]; norm_num
      have h1 : (b : ℝ) ^ (3 / 4 : ℝ) * ((Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ)) ≤
          (b : ℝ) ^ (3 / 4 : ℝ) * (72 * (b : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (b : ℝ) ^ (3 / 4 : ℝ) * (72 * (b : ℝ) ^ (1 / 4 : ℝ)) = 72 * (b : ℝ) := by
        rw [mul_left_comm, hcombine]
      nlinarith
    calc ∑ m ∈ Finset.Icc 1 b,
          |(corrG m : ℝ) * ((1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2) -
            (corrG m : ℝ) * ((1 / 2 : ℝ) * ((b : ℝ) / (m : ℝ)) * (Real.log ((b : ℝ) / (m : ℝ))) ^ 2)|
        ≤ ∑ m ∈ Finset.Icc 1 b,
            (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) * (194 * (b : ℝ) * Real.log (b : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmb := (Finset.mem_Icc.mp hm).2
          set k : ℕ := b / m
          have hk1 : 1 ≤ k := Nat.div_pos hmb hm1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          set y : ℝ := (b : ℝ) / (m : ℝ)
          have hky : (k : ℝ) ≤ y := (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr
            (by exact_mod_cast Nat.div_mul_le_self b m)
          have hyk : y - (k : ℝ) ≤ 1 := by
            have hlt : b < (k + 1) * m := by
              have h1 : m * k + b % m = b := Nat.div_add_mod b m
              have h2 : b % m < m := Nat.mod_lt b hm1
              nlinarith
            have : y ≤ (k : ℝ) + 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr
              (by have hc : (b : ℝ) ≤ (((k + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt.le
                  push_cast at hc; linarith)
            linarith
          have hy_le_b : y ≤ (b : ℝ) := div_le_self (by positivity) (by exact_mod_cast hm1)
          have hlk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
          have hly_le : Real.log y ≤ Real.log (b : ℝ) :=
            Real.log_le_log (lt_of_lt_of_le hk_pos hky) hy_le_b
          have hlk_le : Real.log (k : ℝ) ≤ Real.log y := Real.log_le_log hk_pos hky
          have hdiff_nn : 0 ≤ y * (Real.log y) ^ 2 - (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
            have hsq : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log y) ^ 2 := by nlinarith
            nlinarith
          have hdiff_le : y * (Real.log y) ^ 2 - (k : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤
              (Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ) := by
            have hratio : Real.log y - Real.log (k : ℝ) ≤ (y - (k : ℝ)) / (k : ℝ) := by
              rw [← Real.log_div (lt_of_lt_of_le hk_pos hky).ne' hk_pos.ne']
              refine (Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hk_pos hky) hk_pos)).trans_eq ?_
              field_simp [hk_pos.ne']
            calc y * (Real.log y) ^ 2 - (k : ℝ) * (Real.log (k : ℝ)) ^ 2
                = (y - (k : ℝ)) * (Real.log y) ^ 2 +
                    (k : ℝ) * ((Real.log y - Real.log (k : ℝ)) * (Real.log y + Real.log (k : ℝ))) := by ring
              _ ≤ 1 * (Real.log (b : ℝ)) ^ 2 +
                    (k : ℝ) * (((y - (k : ℝ)) / (k : ℝ)) * (2 * Real.log (b : ℝ))) :=
                  add_le_add (mul_le_mul hyk (by nlinarith) (sq_nonneg _) zero_le_one)
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul hratio (by linarith) (by linarith) (by positivity)) hk_pos.le)
              _ = (Real.log (b : ℝ)) ^ 2 + (y - (k : ℝ)) * (2 * Real.log (b : ℝ)) := by
                  field_simp [hk_pos.ne']
              _ ≤ (Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ) := by nlinarith
          have hm_le_b : (1 : ℝ) ≤ (b : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ) ^ (3 / 4 : ℝ) :=
            (one_le_div (by positivity)).mpr (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmb) (by norm_num))
          rw [← mul_sub, abs_mul,
              show (1 / 2 : ℝ) * (k : ℝ) * (Real.log (k : ℝ)) ^ 2 -
                (1 / 2 : ℝ) * y * (Real.log y) ^ 2 =
                -((1 / 2 : ℝ) * (y * (Real.log y) ^ 2 - (k : ℝ) * (Real.log (k : ℝ)) ^ 2)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hdiff_nn)]
          calc |(corrG m : ℝ)| * ((1 / 2 : ℝ) * (y * (Real.log y) ^ 2 - (k : ℝ) * (Real.log (k : ℝ)) ^ 2))
              ≤ |(corrG m : ℝ)| * ((Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ ≤ |(corrG m : ℝ)| * (((b : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ) ^ (3 / 4 : ℝ)) *
                  ((Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ))) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hm_le_b) (abs_nonneg _)
            _ = (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) *
                  ((b : ℝ) ^ (3 / 4 : ℝ) * ((Real.log (b : ℝ)) ^ 2 + 2 * Real.log (b : ℝ))) := by ring
            _ ≤ (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) * (194 * (b : ℝ) * Real.log (b : ℝ)) :=
                mul_le_mul_of_nonneg_left hblog_le (by positivity)
      _ = (∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) *
            (194 * (b : ℝ) * Real.log (b : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (194 * (b : ℝ) * Real.log (b : ℝ)) :=
            mul_le_mul_of_nonneg_right (hsum_part _) (by positivity)
      _ = 194 * S * (b : ℝ) * Real.log (b : ℝ) := by ring
  -- Expand (1/2) (b/m) (log(b/m))² = (1/2) b (log b)² / m - b (log b) (log m) / m + (1/2) b (log m)² / m
  have hexpand :
      (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
        ((1 / 2 : ℝ) * ((b : ℝ) / (m : ℝ)) * (Real.log ((b : ℝ) / (m : ℝ))) ^ 2)) -
      ((1 / 2 : ℝ) * ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2 =
      ((1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2) *
        ((∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
          ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)) -
      ((b : ℝ) * Real.log (b : ℝ)) *
        (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ)) +
      ((1 / 2 : ℝ) * (b : ℝ)) *
        (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
    have h1 : ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
        ((1 / 2 : ℝ) * ((b : ℝ) / (m : ℝ)) * (Real.log ((b : ℝ) / (m : ℝ))) ^ 2) =
        ((1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2) *
          (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
        ((b : ℝ) * Real.log (b : ℝ)) *
          (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ)) +
        ((1 / 2 : ℝ) * (b : ℝ)) *
          (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [Real.log_div hb_pos.ne' hm_pos.ne']; ring
    rw [h1]; ring
  -- Bound E3: tail ∑_{m > b} |corrG(m)| / m ≤ S / b^{1/4}
  have hE3 : |((1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2) *
      ((∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
        ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ))| ≤
      64 * S * (b : ℝ) * Real.log (b : ℝ) := by
    have htail : |(∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
        ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)| ≤ S / (b : ℝ) ^ (1 / 4 : ℝ) := by
      have htsum_split : (∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)) =
          (∑ m ∈ Finset.range (b + 1), (corrG m : ℝ) / (m : ℝ)) +
          ∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ) :=
        (summable_corrG_div_nat.sum_add_tsum_nat_add (b + 1)).symm
      have hrange_eq : ∑ m ∈ Finset.range (b + 1), (corrG m : ℝ) / (m : ℝ) =
          ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ) := by
        rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos b),
            Finset.sum_insert (by simp)]
        simp [show Finset.Ico 1 (b + 1) = Finset.Icc 1 b by ext k; simp]
      rw [htsum_split, hrange_eq, show (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
          ((∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) +
            ∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)) =
          -(∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)) by ring, abs_neg]
      have hshift_abs : Summable (fun m : ℕ => |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ)) :=
        summable_abs_corrG_div_nat.comp_injective (add_left_injective (b + 1))
      have hshift_rpow : Summable (fun m : ℕ =>
          |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
        summable_abs_corrG_div_rpow.comp_injective (add_left_injective (b + 1))
      have h1 : |∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)| ≤
          ∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) := by
        have hnorm_eq : ∀ m : ℕ, ‖(corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)‖ =
            |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) := fun m => by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have hsn : Summable (fun m : ℕ => ‖(corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)‖) :=
          hshift_abs.congr fun m => (hnorm_eq m).symm
        calc |∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)|
            = ‖∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' m : ℕ, ‖(corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hsn
          _ = ∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) := tsum_congr hnorm_eq
      have h2 : ∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) ≤
          (1 / (b : ℝ) ^ (1 / 4 : ℝ)) *
            ∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← tsum_mul_left]
        refine hshift_abs.tsum_le_tsum (fun m => ?_) (hshift_rpow.mul_left _)
        set n := m + (b + 1)
        have hbn : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : b ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsplit_n : (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hge : (b : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hb_pos.le hbn (by norm_num)
        calc |(corrG n : ℝ)| / (n : ℝ)
            = (1 / (n : ℝ) ^ (1 / 4 : ℝ)) * (|(corrG n : ℝ)| / (n : ℝ) ^ (3 / 4 : ℝ)) := by
                conv_lhs => rw [hsplit_n]
                ring
          _ ≤ (1 / (b : ℝ) ^ (1 / 4 : ℝ)) * (|(corrG n : ℝ)| / (n : ℝ) ^ (3 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by positivity) hge)
                  (by positivity)
      have h3 : (∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ≤ S := by
        have := summable_abs_corrG_div_rpow.sum_add_tsum_nat_add (b + 1)
        have hnn : 0 ≤ ∑ m ∈ Finset.range (b + 1), |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      calc |∑' m : ℕ, (corrG (m + (b + 1)) : ℝ) / ((m + (b + 1) : ℕ) : ℝ)|
          ≤ (1 / (b : ℝ) ^ (1 / 4 : ℝ)) *
              ∑' m : ℕ, |(corrG (m + (b + 1)) : ℝ)| / ((m + (b + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
            h1.trans h2
        _ ≤ (1 / (b : ℝ) ^ (1 / 4 : ℝ)) * S :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = S / (b : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2)]
    have hsq := log_sq_le_rpow_quarter (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ))
    calc (1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2 *
          |(∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) -
            ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)|
        ≤ (1 / 2 : ℝ) * (b : ℝ) * (64 * (b : ℝ) ^ (1 / 4 : ℝ)) * (S / (b : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) htail (abs_nonneg _) (by positivity)
      _ = 32 * S * (b : ℝ) := by
          have hne : (b : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
      _ ≤ 64 * S * (b : ℝ) * Real.log (b : ℝ) := by nlinarith [mul_nonneg hS_nn hb_pos.le]
  -- Bound E4: b log b * ∑ |corrG(m)| log m / m ≤ 4 S b log b
  have hE4 : |((b : ℝ) * Real.log (b : ℝ)) *
      (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ))| ≤
      4 * S * (b : ℝ) * Real.log (b : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) * Real.log (b : ℝ))]
    have hsum_le : |∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ)| ≤ 4 * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ)|
          ≤ ∑ m ∈ Finset.Icc 1 b, 4 * (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have hl := log_le_rpow_quarter (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
            have hsplit_m : (m : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hm_pos]; norm_num
            rw [abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1)),
                abs_of_nonneg hm_pos.le]
            calc |(corrG m : ℝ)| * Real.log (m : ℝ) / (m : ℝ)
                ≤ |(corrG m : ℝ)| * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) /
                    ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by
                    conv_lhs => arg 2; rw [hsplit_m]
                    exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hl (abs_nonneg _)) (by positivity)
              _ = 4 * (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) := by
                    have hne : (m : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
                    field_simp [hne]
        _ = 4 * ∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * S := mul_le_mul_of_nonneg_left (hsum_part _) (by norm_num)
    calc (b : ℝ) * Real.log (b : ℝ) *
          |∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ)|
        ≤ (b : ℝ) * Real.log (b : ℝ) * (4 * S) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * S * (b : ℝ) * Real.log (b : ℝ) := by ring
  -- Bound E5: (1/2) b * ∑ |corrG(m)| (log m)² / m ≤ 32 S b ≤ 64 S b log b
  have hE5 : |((1 / 2 : ℝ) * (b : ℝ)) *
      (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ))| ≤
      64 * S * (b : ℝ) * Real.log (b : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (b : ℝ))]
    have hsum_le : |∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)| ≤ 64 * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)|
          ≤ ∑ m ∈ Finset.Icc 1 b, 64 * (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have hsq := log_sq_le_rpow_quarter (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
            have hsplit_m : (m : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hm_pos]; norm_num
            rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.log (m : ℝ))), abs_of_nonneg hm_pos.le]
            calc |(corrG m : ℝ)| * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)
                ≤ |(corrG m : ℝ)| * (64 * (m : ℝ) ^ (1 / 4 : ℝ)) /
                    ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by
                    conv_lhs => arg 2; rw [hsplit_m]
                    exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) (by positivity)
              _ = 64 * (|(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ)) := by
                    have hne : (m : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
                    field_simp [hne]
        _ = 64 * ∑ m ∈ Finset.Icc 1 b, |(corrG m : ℝ)| / (m : ℝ) ^ (3 / 4 : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 64 * S := mul_le_mul_of_nonneg_left (hsum_part _) (by norm_num)
    have h1 : (1 / 2 : ℝ) * (b : ℝ) *
        |∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)| ≤
        32 * S * (b : ℝ) := by nlinarith
    nlinarith [mul_nonneg hS_nn hb_pos.le]
  set A0 := ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * T3 (b / m)
  set A1 := ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
    ((1 / 2 : ℝ) * ((b / m : ℕ) : ℝ) * (Real.log ((b / m : ℕ) : ℝ)) ^ 2)
  set A2 := ∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) *
    ((1 / 2 : ℝ) * ((b : ℝ) / (m : ℝ)) * (Real.log ((b : ℝ) / (m : ℝ))) ^ 2)
  set A3 := ((1 / 2 : ℝ) * ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ)) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2
  have hE345 : |A2 - A3| ≤ (64 + 4 + 64) * S * (b : ℝ) * Real.log (b : ℝ) := by
    rw [hexpand]
    set X := ((1 / 2 : ℝ) * (b : ℝ) * (Real.log (b : ℝ)) ^ 2) *
      ((∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) / (m : ℝ)) - ∑' m : ℕ, (corrG m : ℝ) / (m : ℝ))
    set Y := ((b : ℝ) * Real.log (b : ℝ)) *
      (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * Real.log (m : ℝ) / (m : ℝ))
    set Z := ((1 / 2 : ℝ) * (b : ℝ)) *
      (∑ m ∈ Finset.Icc 1 b, (corrG m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ))
    have ht1 : |X - Y + Z| ≤ |X - Y| + |Z| := abs_add_le _ _
    have ht2 : |X - Y| ≤ |X| + |Y| := abs_sub _ _
    linarith
  have ht1 : |A0 - A3| ≤ |A0 - A1| + |A1 - A3| := abs_sub_le A0 A1 A3
  have ht2 : |A1 - A3| ≤ |A1 - A2| + |A2 - A3| := abs_sub_le A1 A2 A3
  nlinarith

end CasuCasu.GreenInverseSparsity
