import Mathlib
import NaturalCutoffGreenInverse
import BaselSpectralEnergy

/-!
# GreenDualEnergy — Diagonal Inverse Bound `≤ 30`, Limit `2 π² ∏_{p∣d}(1+p⁻²)` & Gram Duality

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `NaturalCutoffGreenInverse` + `BaselSpectralEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Proves the sharp uniform diagonal bound on the exact natural-cutoff Green inverse:
- Diagonal formula: `(G_b⁻¹)_{d,d} = 12 d² ∑_{r=1}^{⌊b/d⌋} μ(r)² / J₂(d r)`.
- Monotone upper bound & Euler-product limit (anti-circular at `ζ(2)` via `basel_hasSum_inv_sq`):
  `(G_b⁻¹)_{d,d} ≤ 2 π² ∏_{p ∣ d} (1 + p⁻²)` and `lim_{b → ∞} (G_b⁻¹)_{d,d} = 2 π² ∏_{p ∣ d} (1 + p⁻²)`.
- Uniform bound `(G_b⁻¹)_{d,d} ≤ 30` (via `∏_{p ∈ S} (1 + p⁻²) ≤ ζ(2)/ζ(4) = 15/π²`),
  and sharp `d = 1` bound `(G_b⁻¹)_{1,1} ≤ 2 π²`.
- Gram duality: `|A_d|² ≤ (G_b⁻¹)_{d,d} * (Aᵀ G_b A) ≤ 30 * (Aᵀ G_b A)` for every vector `A`,
  and `|M(2h) - M(h)|² ≤ 2 π² * ∫₀¹ D_{2h}(u)² du` for every `h ≥ 1`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius
open Finset Filter Topology Real

set_option autoImplicit false

namespace CasuCasu.GreenDualEnergy

open CasuCasu.BaselSpectralEnergy
open CasuCasu.SawtoothFareyGram
open CasuCasu.NaturalCutoffGreenInverse

/-- Explicit diagonal formula `(G_b⁻¹)_{d,d} = 12 d² ∑_{r=1}^{⌊b/d⌋} μ(r)² / J₂(d r)`. -/
theorem natGreenInv_diag_eq (b : ℕ) (i : Fin b) :
    let d := i.1 + 1
    natGreenInvMatrix b i i =
      12 * (d : ℝ) ^ 2 * ∑ r ∈ Finset.Icc 1 (b / d), (μ r : ℝ) ^ 2 / jordanTotient2 (d * r) := by
  intro d
  have hd_pos : 0 < d := Nat.succ_pos i.1
  unfold natGreenInvMatrix
  dsimp only
  have h1 : 12 * (d : ℝ) * (d : ℝ) = 12 * (d : ℝ) ^ 2 := by ring
  rw [h1]
  congr 1
  have hfilt : (Finset.Icc 1 b).filter (fun k => d ∣ k ∧ d ∣ k) =
      (Finset.Icc 1 b).filter (d ∣ ·) := by ext k; simp
  rw [hfilt]
  refine Finset.sum_nbij' (fun k => k / d) (fun r => d * r) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hd_pos, Nat.div_le_div_right hk.1.2⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    exact ⟨⟨Nat.mul_pos hd_pos hr.1, le_trans (Nat.mul_le_mul_left d hr.2) (Nat.mul_div_le b d)⟩,
      dvd_mul_right d r⟩
  · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro r _; exact Nat.mul_div_cancel_left r hd_pos
  · intro k hk
    obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hk).2
    rw [Nat.mul_div_cancel_left r hd_pos]; ring

/-- Helper: `12 d² / J₂(d) = 12 / ∏_{p ∣ d} (1 - p⁻²)`. -/
lemma twelve_sq_div_jordan {d : ℕ} (hd : 1 ≤ d) :
    12 * (d : ℝ) ^ 2 / jordanTotient2 d =
      12 / ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  rw [jordanTotient2_eq_prod hd]
  have hd2 : (d : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hd2]

/-- Helper: for squarefree `r ≥ 1` and `d ≥ 1`,
`J₂(d * r) = J₂(d) * (∏_{p ∈ d.primeFactors, p ∣ r} p²) * (∏_{p ∈ r.primeFactors, ¬ p ∣ d} (p² - 1))`. -/
lemma jordanTotient2_mul_squarefree {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hsq : Squarefree r) :
    jordanTotient2 (d * r) =
      jordanTotient2 d *
        (∏ p ∈ d.primeFactors.filter (· ∣ r), (p : ℝ) ^ 2) *
        (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), ((p : ℝ) ^ 2 - 1)) := by
  rw [jordanTotient2_eq_prod (Nat.mul_pos hd hr), jordanTotient2_eq_prod hd]
  have hpf : (d * r).primeFactors =
      d.primeFactors ∪ r.primeFactors.filter (fun p => ¬ p ∣ d) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Finset.mem_filter,
      ne_eq, Nat.mul_eq_zero, not_or]
    constructor
    · rintro ⟨hp, hdvd, h1, h2⟩
      rcases hp.dvd_mul.mp hdvd with hpd | hpr
      · exact Or.inl ⟨hp, hpd, h1⟩
      · by_cases hpd : p ∣ d
        · exact Or.inl ⟨hp, hpd, h1⟩
        · exact Or.inr ⟨⟨hp, hpr, h2⟩, hpd⟩
    · rintro (⟨hp, hpd, h1⟩ | ⟨⟨hp, hpr, h2⟩, _⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left hpd r, h1, by omega⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hpr d, by omega, h2⟩
  have hdisj : Disjoint d.primeFactors (r.primeFactors.filter (fun p => ¬ p ∣ d)) := by
    rw [Finset.disjoint_left]
    intro p hpd hpr
    exact (Finset.mem_filter.mp hpr).2 (Nat.dvd_of_mem_primeFactors hpd)
  have hr_eq : r = (∏ p ∈ d.primeFactors.filter (· ∣ r), p) *
      (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), p) := by
    have hrad : ∏ p ∈ r.primeFactors, p = r := by
      have h1 := Nat.prod_factorization_pow_eq_self (by omega : r ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h1
      conv_rhs => rw [← h1]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle1 : r.factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hpr.not_isUnit (hsq p (by
          rw [show p * p = p ^ 2 by ring]
          exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd r p)))
      have hpos : 1 ≤ r.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpr (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have heq1 : r.factorization p = 1 := le_antisymm hle1 hpos
      simp [heq1]
    have hpart : r.primeFactors =
        d.primeFactors.filter (· ∣ r) ∪ r.primeFactors.filter (fun p => ¬ p ∣ d) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpr, hne⟩
        by_cases hpd : p ∣ d
        · exact Or.inl ⟨⟨hp, hpd, by omega⟩, hpr⟩
        · exact Or.inr ⟨⟨hp, hpr, hne⟩, hpd⟩
      · rintro (⟨⟨hp, _, _⟩, hpr⟩ | ⟨h, _⟩)
        · exact ⟨hp, hpr, by omega⟩
        · exact h
    have hdisj2 : Disjoint (d.primeFactors.filter (· ∣ r))
        (r.primeFactors.filter (fun p => ¬ p ∣ d)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
    calc r = ∏ p ∈ r.primeFactors, p := hrad.symm
      _ = ∏ p ∈ d.primeFactors.filter (· ∣ r) ∪ r.primeFactors.filter (fun p => ¬ p ∣ d), p := by
          rw [← hpart]
      _ = (∏ p ∈ d.primeFactors.filter (· ∣ r), p) *
            (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), p) := Finset.prod_union hdisj2
  rw [hpf, Finset.prod_union hdisj]
  have hr2 : (r : ℝ) ^ 2 =
      (∏ p ∈ d.primeFactors.filter (· ∣ r), (p : ℝ) ^ 2) *
      (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (p : ℝ) ^ 2) := by
    have : (r : ℝ) = (∏ p ∈ d.primeFactors.filter (· ∣ r), (p : ℝ)) *
        (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (p : ℝ)) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hr_eq
      simpa only [Nat.cast_mul, Nat.cast_prod] using hc
    rw [this, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hprod2 :
      (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (p : ℝ) ^ 2) *
      (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (1 - 1 / (p : ℝ) ^ 2)) =
      ∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), ((p : ℝ) ^ 2 - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    field_simp [hp_ne]
  push_cast; rw [mul_pow, hr2]
  calc (d : ℝ) ^ 2 *
        ((∏ p ∈ d.primeFactors.filter (· ∣ r), (p : ℝ) ^ 2) *
         (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (p : ℝ) ^ 2)) *
        ((∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) *
         (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (1 - 1 / (p : ℝ) ^ 2)))
      = ((d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) *
        (∏ p ∈ d.primeFactors.filter (· ∣ r), (p : ℝ) ^ 2) *
        ((∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (p : ℝ) ^ 2) *
         (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ d), (1 - 1 / (p : ℝ) ^ 2))) := by ring
    _ = _ := by rw [hprod2]

/-- Upper bound for any finite sum over `S`-smooth numbers coprime to nothing:
`∑_{r ∈ Icc 1 N} μ(r)² / J₂(d * r) ≤ (1 / J₂(d)) * ∏_{p∣d}(1+p⁻²) * ∏_{p∣d}(1-p⁻²) * (π²/6)`. -/
theorem natGreenInv_diag_le_euler (b : ℕ) (i : Fin b) :
    let d := i.1 + 1
    natGreenInvMatrix b i i ≤
      2 * Real.pi ^ 2 * ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2) := by
  intro d
  have hd_pos : 1 ≤ d := Nat.succ_pos i.1
  rw [natGreenInv_diag_eq b i]
  set N := b / d
  -- Every finite sum of μ(r)² / J₂(d*r) over r ≤ N is bounded by the finite Euler product over primes ≤ max(d, N)
  set P := (Finset.range (max d N + 1)).filter Nat.Prime
  have hd_sub : d.primeFactors ⊆ P := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd : p ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  set P_out := P \ d.primeFactors
  have hdisj_P : Disjoint d.primeFactors P_out := Finset.disjoint_sdiff
  have hunion_P : d.primeFactors ∪ P_out = P := Finset.union_sdiff_of_subset hd_sub
  -- Map each squarefree r ≤ N to its pair of subsets (S₁, S₂) of (d.primeFactors, P_out)
  let term : ℕ → ℝ := fun r => (μ r : ℝ) ^ 2 / jordanTotient2 (d * r)
  have hsum_le_prod :
      (∑ r ∈ Finset.Icc 1 N, term r) ≤
      (jordanTotient2 d)⁻¹ *
        (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) *
        (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1))) := by
    have hsqf : (∑ r ∈ Finset.Icc 1 N, term r) =
        ∑ r ∈ (Finset.Icc 1 N).filter Squarefree, 1 / jordanTotient2 (d * r) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Squarefree]
      have hzero : (∑ r ∈ (Finset.Icc 1 N).filter (fun r => ¬ Squarefree r), term r) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          dsimp only [term]
          simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp hr).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      dsimp only [term]
      rw [ArithmeticFunction.moebius_apply_of_squarefree (Finset.mem_filter.mp hr).2]
      push_cast; simp [← pow_mul]
    rw [hsqf]
    -- Expand RHS product into sum over pairs (S₁, S₂) ∈ powerset d.primeFactors ×ˢ powerset P_out
    have hprod_exp :
        (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) *
        (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1))) =
        ∑ S ∈ d.primeFactors.powerset ×ˢ P_out.powerset,
          (∏ p ∈ S.1, (1 / (p : ℝ) ^ 2)) * (∏ p ∈ S.2, (1 / ((p : ℝ) ^ 2 - 1))) := by
      rw [Finset.prod_one_add, Finset.prod_one_add, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [mul_assoc, hprod_exp, Finset.mul_sum]
    let φ : ℕ → Finset ℕ × Finset ℕ := fun r =>
      (d.primeFactors.filter (· ∣ r), r.primeFactors.filter (fun p => ¬ p ∣ d))
    have hmaps : ∀ r ∈ (Finset.Icc 1 N).filter Squarefree,
        φ r ∈ d.primeFactors.powerset ×ˢ P_out.powerset := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrI, _⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrN⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_powerset.mpr fun p hp => ?_⟩
      rcases Finset.mem_filter.mp hp with ⟨hpr, hnd⟩
      have hprime := Nat.prime_of_mem_primeFactors hpr
      have hple : p ≤ N := le_trans (Nat.le_of_dvd hr1 (Nat.dvd_of_mem_primeFactors hpr)) hrN
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩,
          fun hpd => hnd (Nat.dvd_of_mem_primeFactors hpd)⟩
    have hinj : Set.InjOn φ (((Finset.Icc 1 N).filter Squarefree : Finset ℕ) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hsq1 := (Finset.mem_filter.mp hr₁).2
      have hsq2 := (Finset.mem_filter.mp hr₂).2
      have hr1_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
      have hr2_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
      have hrad : ∀ r : ℕ, 1 ≤ r → Squarefree r →
          r = (∏ p ∈ (φ r).1, p) * (∏ p ∈ (φ r).2, p) := by
        intro r hr1 hsq
        have h1 := Nat.prod_factorization_pow_eq_self (by omega : r ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization] at h1
        have hrad0 : ∏ p ∈ r.primeFactors, p = r := by
          conv_rhs => rw [← h1]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hpr.not_isUnit (hsq p (by
              rw [show p * p = p ^ 2 by ring]
              exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd r p)))
          have hpos := Nat.Prime.factorization_pos_of_dvd hpr (by omega) (Nat.dvd_of_mem_primeFactors hp)
          simp [le_antisymm hle1 hpos]
        have hpart : r.primeFactors = (φ r).1 ∪ (φ r).2 := by
          ext p; simp only [φ, Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
          constructor
          · rintro ⟨hp, hpr, hne⟩
            by_cases hpd : p ∣ d
            · exact Or.inl ⟨⟨hp, hpd, by omega⟩, hpr⟩
            · exact Or.inr ⟨⟨hp, hpr, hne⟩, hpd⟩
          · rintro (⟨⟨hp, _, _⟩, hpr⟩ | ⟨h, _⟩)
            · exact ⟨hp, hpr, by omega⟩
            · exact h
        have hdj : Disjoint (φ r).1 (φ r).2 := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1)
        calc r = ∏ p ∈ r.primeFactors, p := hrad0.symm
          _ = ∏ p ∈ (φ r).1 ∪ (φ r).2, p := by rw [← hpart]
          _ = (∏ p ∈ (φ r).1, p) * (∏ p ∈ (φ r).2, p) := Finset.prod_union hdj
      rw [hrad r₁ hr1_pos hsq1, hrad r₂ hr2_pos hsq2, heq]
    have hval : ∀ r ∈ (Finset.Icc 1 N).filter Squarefree,
        1 / jordanTotient2 (d * r) =
        (jordanTotient2 d)⁻¹ *
          ((∏ p ∈ (φ r).1, (1 / (p : ℝ) ^ 2)) * (∏ p ∈ (φ r).2, (1 / ((p : ℝ) ^ 2 - 1)))) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrI, hsq⟩
      rw [jordanTotient2_mul_squarefree hd_pos (Finset.mem_Icc.mp hrI).1 hsq]
      dsimp only [φ]
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    rw [Finset.sum_congr rfl hval,
        ← Finset.sum_image (f := fun S : Finset ℕ × Finset ℕ => (jordanTotient2 d)⁻¹ *
          ((∏ p ∈ S.1, (1 / (p : ℝ) ^ 2)) * (∏ p ∈ S.2, (1 / ((p : ℝ) ^ 2 - 1)))))
          (fun a ha b hb hab => hinj ha hb hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun S hS _ => ?_
    refine mul_nonneg (inv_nonneg.mpr (jordanTotient2_pos hd_pos).le)
      (mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
        (Finset.prod_nonneg fun p hp => ?_))
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_product.mp hS).2) hp)).1).2.two_le
    have : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  -- Bound ∏_{p ∈ P_out} (1 + 1/(p² - 1)) = ∏_{p ∈ P_out} (1 - p⁻²)⁻¹ ≤ (∏_{p ∈ d.primeFactors} (1 - p⁻²)) * (π² / 6)
  have hPout_le :
      (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤
      (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6) := by
    have hrew : (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1))) =
        ∏ p ∈ P_out, (1 - 1 / (p : ℝ) ^ 2)⁻¹ :=
      Finset.prod_congr rfl fun p hp => by
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hne1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        have hne2 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
    rw [hrew]
    have hd_prod_pos : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
    have hP_low := finite_euler_prod_lower P fun p hp => (Finset.mem_filter.mp hp).2
    rw [← hunion_P, Finset.prod_union hdisj_P] at hP_low
    have hPout_pos : 0 < ∏ p ∈ P_out, (1 - 1 / (p : ℝ) ^ 2) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
    rw [Finset.prod_inv_distrib]
    calc (∏ p ∈ P_out, (1 - 1 / (p : ℝ) ^ 2))⁻¹
        ≤ ((6 / Real.pi ^ 2) / ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
          refine inv_anti₀ (div_pos (by positivity) hd_prod_pos) ?_
          exact (div_le_iff₀ hd_prod_pos).mpr (by linarith)
      _ = (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6) := by
          field_simp [Real.pi_ne_zero, hd_prod_pos.ne']
  have hJd_eq : 12 * (d : ℝ) ^ 2 * (jordanTotient2 d)⁻¹ =
      12 / ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [← div_eq_mul_inv]; exact twelve_sq_div_jordan hd_pos
  have hdp_pos : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
  calc 12 * (d : ℝ) ^ 2 * ∑ r ∈ Finset.Icc 1 N, term r
      ≤ 12 * (d : ℝ) ^ 2 *
          ((jordanTotient2 d)⁻¹ *
            (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) *
            (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1)))) :=
        mul_le_mul_of_nonneg_left hsum_le_prod (by positivity)
    _ = (12 * (d : ℝ) ^ 2 * (jordanTotient2 d)⁻¹) *
          (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) *
          (∏ p ∈ P_out, (1 + 1 / ((p : ℝ) ^ 2 - 1))) := by ring
    _ ≤ (12 / ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) *
          (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) *
          ((∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6)) := by
        rw [hJd_eq]
        exact mul_le_mul_of_nonneg_left hPout_le
          (mul_nonneg (div_nonneg (by norm_num) hdp_pos.le) (Finset.prod_nonneg fun _ _ => by positivity))
    _ = 2 * Real.pi ^ 2 * ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2) := by
        field_simp [hdp_pos.ne']; ring

/-- Elementary bound `∏_{p ∈ S} (1 + 1/p²) ≤ 15 / π²` for every finite set of primes `S`,
proved via unique factorization `n = r * s²` (`r` squarefree) and `∑ s⁻⁴ = π⁴ / 90`. -/
theorem finite_euler_prod_one_add_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)) ≤ 15 / Real.pi ^ 2 := by
  have hz4 : HasSum (fun s : ℕ => 1 / (s : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    have h := riemannZeta_four
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : (1 : ℝ) < (4 : ℂ).re)] at h
    have hsumm : Summable (fun s : ℕ => 1 / (s : ℝ) ^ 4) := by
      have : Summable (fun s : ℕ => ((s : ℝ) ^ (4 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      refine this.congr fun s => ?_
      rw [one_div]; congr 1; exact_mod_cast (by norm_cast : (s : ℝ) ^ (4 : ℝ) = (s : ℝ) ^ 4)
    have hts : (∑' s : ℕ, 1 / (s : ℝ) ^ 4) = Real.pi ^ 4 / 90 := by
      have hre := congrArg Complex.re h
      have hsum_re : (∑' n : ℕ, 1 / (n : ℂ) ^ (4 : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 4 := by
        have hsc : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (4 : ℂ)) := by
          refine Summable.of_norm ?_
          refine hsumm.congr fun n => ?_
          rw [norm_div, norm_one]; congr 1
          by_cases hn : n = 0
          · subst hn; simp
          · rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
                norm_pow, Complex.norm_natCast]
        rw [Complex.re_tsum hsc]
        refine tsum_congr fun n => ?_
        rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
            show ((n : ℂ) ^ 4) = (((n : ℝ) ^ 4 : ℝ) : ℂ) by norm_cast,
            show (1 : ℂ) / (((n : ℝ) ^ 4 : ℝ) : ℂ) = ((1 / (n : ℝ) ^ 4 : ℝ) : ℂ) by norm_cast,
            Complex.ofReal_re]
      rw [hsum_re] at hre
      have hpi4 : ((Real.pi : ℂ) ^ 4 / 90).re = Real.pi ^ 4 / 90 := by norm_cast
      exact hre.trans hpi4
    rw [← hts]; exact hsumm.hasSum
  let R := S.powerset.image (fun T => ∏ p ∈ T, p)
  have hR_prod : (∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)) = ∑ r ∈ R, 1 / (r : ℝ) ^ 2 := by
    rw [Finset.prod_one_add]
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hpf_eq : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p).primeFactors = T := by
        intro T
        refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hsub => ?_
        have hprime := hS p (hsub (Finset.mem_insert_self p U))
        have hU_ne : ∏ q ∈ U, q ≠ 0 :=
          (Finset.prod_pos fun q hq => (hS q (hsub (Finset.mem_insert_of_mem hq))).pos).ne'
        rw [Finset.prod_insert hpU, Nat.primeFactors_mul hprime.ne_zero hU_ne,
            hprime.primeFactors, ih (Finset.Subset.trans (Finset.subset_insert p U) hsub)]
        simp
      have := congrArg Nat.primeFactors heq
      rw [hpf_eq T₁ (Finset.mem_powerset.mp hT₁), hpf_eq T₂ (Finset.mem_powerset.mp hT₂)] at this
      exact this
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]; push_cast; rfl
  have hR_sqf : ∀ r ∈ R, Squarefree r ∧ 1 ≤ r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨T, hT, rfl⟩
    have hTS := Finset.mem_powerset.mp hT
    refine ⟨?_, Finset.prod_pos fun p hp => (hS p (hTS hp)).pos⟩
    have hsq_aux : ∀ U : Finset ℕ, U ⊆ S → Squarefree (∏ p ∈ U, p) := by
      intro U
      refine Finset.induction_on U (by intro _; simp) fun p V hpV ih hsub => ?_
      have hpr := hS p (hsub (Finset.mem_insert_self p V))
      have hcop : Nat.Coprime p (∏ q ∈ V, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpr (hS q (hsub (Finset.mem_insert_of_mem hq)))).mpr
            fun h => hpV (h ▸ hq)
      rw [Finset.prod_insert hpV]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, ih (Finset.Subset.trans (Finset.subset_insert p V) hsub)⟩
    exact hsq_aux T hTS
  have hmul_le : ∀ N : ℕ,
      (∑ r ∈ R, 1 / (r : ℝ) ^ 2) * (∑ s ∈ Finset.Icc 1 N, 1 / (s : ℝ) ^ 4) ≤ Real.pi ^ 2 / 6 := by
    intro N
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let psi : ℕ × ℕ → ℕ := fun x => x.1 * x.2 ^ 2
    have hinj : Set.InjOn psi ((R ×ˢ Finset.Icc 1 N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx y hy heq
      rcases Finset.mem_product.mp hx with ⟨hxR, hxI⟩
      rcases Finset.mem_product.mp hy with ⟨hyR, hyI⟩
      have hxsq := (hR_sqf x.1 hxR).1
      have hysq := (hR_sqf y.1 hyR).1
      have hx1 := (hR_sqf x.1 hxR).2
      have hy1 := (hR_sqf y.1 hyR).2
      have hx2 := (Finset.mem_Icc.mp hxI).1
      have hy2 := (Finset.mem_Icc.mp hyI).1
      have hfac_eq : ∀ p : ℕ, p.Prime →
          x.1.factorization p + 2 * x.2.factorization p =
          y.1.factorization p + 2 * y.2.factorization p := fun p _ => by
        have h := congrArg (fun n : ℕ => n.factorization p) heq
        dsimp only [psi] at h
        rw [Nat.factorization_mul (by omega) (pow_ne_zero 2 (by omega)),
            Nat.factorization_mul (by omega) (pow_ne_zero 2 (by omega)),
            Nat.factorization_pow, Nat.factorization_pow] at h
        simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
      have hle1 : ∀ r : ℕ, 1 ≤ r → Squarefree r → ∀ p : ℕ, p.Prime → r.factorization p ≤ 1 := by
        intro r hr1 hsq p hp
        by_contra hgt; push Not at hgt
        exact hp.not_isUnit (hsq p (by
          rw [show p * p = p ^ 2 by ring]
          exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd r p)))
      have hr_eq : x.1 = y.1 := by
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro p
        by_cases hp : p.Prime
        · have := hfac_eq p hp
          have := hle1 x.1 hx1 hxsq p hp
          have := hle1 y.1 hy1 hysq p hp
          omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have hs_eq : x.2 = y.2 := by
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro p
        by_cases hp : p.Prime
        · have := hfac_eq p hp
          rw [hr_eq] at this; omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Prod.ext hr_eq hs_eq
    have hrew : (∑ x ∈ R ×ˢ Finset.Icc 1 N, (1 / (x.1 : ℝ) ^ 2) * (1 / (x.2 : ℝ) ^ 4)) =
        ∑ n ∈ (R ×ˢ Finset.Icc 1 N).image psi, 1 / (n : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [psi]; push_cast; ring
    rw [hrew, ← basel_hasSum_inv_sq.tsum_eq]
    exact basel_hasSum_inv_sq.summable.sum_le_tsum _ fun _ _ => by positivity
  have htend : Tendsto (fun N : ℕ => ∑ s ∈ Finset.Icc 1 N, 1 / (s : ℝ) ^ 4)
      atTop (𝓝 (Real.pi ^ 4 / 90)) := by
    have heq : ∀ N : ℕ, (∑ s ∈ Finset.Icc 1 N, 1 / (s : ℝ) ^ 4) =
        ∑ s ∈ Finset.range (N + 1), 1 / (s : ℝ) ^ 4 := fun N => by
      symm
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N),
          Finset.sum_insert (by simp)]
      simp [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
    simp_rw [heq]
    exact hz4.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hprod_bound : (∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 4 / 90) ≤ Real.pi ^ 2 / 6 := by
    rw [hR_prod]
    exact le_of_tendsto (tendsto_const_nhds.mul htend) (Eventually.of_forall hmul_le)
  have hpi4_pos : 0 < Real.pi ^ 4 / 90 := by positivity
  have := (le_div_iff₀ hpi4_pos).mpr hprod_bound
  convert this using 1
  field_simp [Real.pi_ne_zero]; ring

/-- Uniform diagonal bound `(G_b⁻¹)_{d,d} ≤ 30` for every `b` and `d`. -/
theorem natGreenInv_diag_le_thirty (b : ℕ) (i : Fin b) :
    natGreenInvMatrix b i i ≤ 30 := by
  have h1 := natGreenInv_diag_le_euler b i
  have h2 := finite_euler_prod_one_add_le (i.1 + 1).primeFactors
    fun p hp => Nat.prime_of_mem_primeFactors hp
  calc natGreenInvMatrix b i i
      ≤ 2 * Real.pi ^ 2 * ∏ p ∈ (i.1 + 1).primeFactors, (1 + 1 / (p : ℝ) ^ 2) := h1
    _ ≤ 2 * Real.pi ^ 2 * (15 / Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 30 := by field_simp [Real.pi_ne_zero]; ring

/-- Sharp `d = 1` diagonal bound: `(G_b⁻¹)_{1,1} ≤ 2 π²`. -/
theorem natGreenInv_diag_one_le (b : ℕ) (hb : 1 ≤ b) :
    natGreenInvMatrix b ⟨0, hb⟩ ⟨0, hb⟩ ≤ 2 * Real.pi ^ 2 := by
  simpa using natGreenInv_diag_le_euler b ⟨0, hb⟩

/-- Exact limit `lim_{b → ∞} (G_b⁻¹)_{d,d} = 2 π² ∏_{p ∣ d} (1 + p⁻²)` for every fixed `d ≥ 1`. -/
theorem natGreenInv_diag_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun b : ℕ =>
        12 * (d : ℝ) ^ 2 * ∑ r ∈ Finset.Icc 1 (b / d), (μ r : ℝ) ^ 2 / jordanTotient2 (d * r))
      atTop
      (𝓝 (2 * Real.pi ^ 2 * ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2))) := by
  set L := 2 * Real.pi ^ 2 * ∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)
  set F : ℕ → ℝ := fun b =>
    12 * (d : ℝ) ^ 2 * ∑ r ∈ Finset.Icc 1 (b / d), (μ r : ℝ) ^ 2 / jordanTotient2 (d * r)
  have hle : ∀ b : ℕ, F b ≤ L := fun b => by
    by_cases hdb : d ≤ b
    · have := natGreenInv_diag_le_euler b ⟨d - 1, by omega⟩
      rw [natGreenInv_diag_eq] at this
      simpa only [show d - 1 + 1 = d by omega] using this
    · have h0 : b / d = 0 := Nat.div_eq_of_lt (by omega)
      simp only [F, h0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmono : Monotone F := fun b₁ b₂ h =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_div_right h))
        fun r hr _ => div_nonneg (sq_nonneg _)
          (jordanTotient2_pos (Nat.mul_pos hd (Finset.mem_Icc.mp hr).1)).le)
      (by positivity)
  -- Lower bound: for every finite prime cutoff M ≥ d, lim_b F(b) ≥ 12/∏_{p∣d}(1-p⁻²) * ∏_{p∣d}(1+p⁻²) * ∏_{p∈P_out}(1-p⁻²)⁻¹
  have hge_any : ∀ ε > 0, ∃ b₀ : ℕ, L - ε ≤ F b₀ := by
    intro ε hε
    set C0 := 12 / (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) *
      (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2))
    have hdp_pos : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
    have hC0_pos : 0 < C0 := by positivity
    set T0 := (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6)
    have hC0T0 : C0 * T0 = L := by
      dsimp only [C0, T0, L]; field_simp [hdp_pos.ne']; ring
    -- Pick K large enough that ∑_{n ∈ Icc 1 K, (n,d)=1} 1/n² ≥ T0 - ε / (2 * C0)
    have hcop_hasSum : HasSum
        (fun n : ℕ => if Nat.Coprime n d then 1 / (n : ℝ) ^ 2 else 0) T0 := by
      have hinc : ∀ n : ℕ,
          (if Nat.Coprime n d then 1 / (n : ℝ) ^ 2 else 0) =
          ∑ m ∈ d.primeFactors.powerset,
            if (∏ p ∈ m, p) ∣ n then (-1 : ℝ) ^ m.card / (n : ℝ) ^ 2 else 0 := fun n => by
        by_cases hn : n = 0
        · subst hn; simp [Finset.sum_eq_zero]
        · have hfac : (∑ m ∈ d.primeFactors.powerset,
              if (∏ p ∈ m, p) ∣ n then (-1 : ℝ) ^ m.card else (0 : ℝ)) =
              ∏ p ∈ d.primeFactors, (1 + if p ∣ n then (-1 : ℝ) else 0) := by
            rw [Finset.prod_one_add]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hpr_m : ∀ p ∈ m, p.Prime := fun p hp =>
              Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hm hp)
            have hdvd_iff : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → ((∏ p ∈ U, p) ∣ n ↔ ∀ p ∈ U, p ∣ n) := by
              intro U
              refine Finset.induction_on U (by intro _; simp) fun p V hpV ih hsub => ?_
              rw [Finset.prod_insert hpV]
              have hp0 := hsub p (Finset.mem_insert_self p V)
              have hcop : Nat.Coprime p (∏ q ∈ V, q) :=
                Nat.Coprime.prod_right fun q hq =>
                  (Nat.coprime_primes hp0 (hsub q (Finset.mem_insert_of_mem hq))).mpr
                    fun h => hpV (h ▸ hq)
              have hiff : p * ∏ q ∈ V, q ∣ n ↔ p ∣ n ∧ (∏ q ∈ V, q) ∣ n :=
                ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
                  fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
              rw [hiff, ih (fun q hq => hsub q (Finset.mem_insert_of_mem hq))]
              simp
            by_cases hall : ∀ p ∈ m, p ∣ n
            · rw [ite_eq_left ((hdvd_iff m hpr_m).mpr hall)]
              rw [Finset.prod_congr rfl fun p hp => ite_eq_left (hall p hp), Finset.prod_const]
            · rw [ite_eq_right (fun h => hall ((hdvd_iff m hpr_m).mp h))]
              push Not at hall; rcases hall with ⟨p, hpm, hpn⟩
              exact (Finset.prod_eq_zero hpm (by simp [hpn])).symm
          have hprod_eq : (∏ p ∈ d.primeFactors, (1 + if p ∣ n then (-1 : ℝ) else 0)) =
              if Nat.Coprime n d then 1 else 0 := by
            by_cases hcop : Nat.Coprime n d
            · rw [ite_eq_left hcop]
              refine Finset.prod_eq_one fun p hp => ?_
              have hnd : ¬ p ∣ n := fun hpn =>
                (Nat.prime_of_mem_primeFactors hp).not_dvd_one
                  (hcop ▸ Nat.dvd_gcd hpn (Nat.dvd_of_mem_primeFactors hp))
              simp [hnd]
            · rw [ite_eq_right hcop]
              obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
              have hpm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
              exact Finset.prod_eq_zero hpm (by simp [hpn])
          have hrew : (∑ m ∈ d.primeFactors.powerset,
              if (∏ p ∈ m, p) ∣ n then (-1 : ℝ) ^ m.card / (n : ℝ) ^ 2 else 0) =
              (∑ m ∈ d.primeFactors.powerset,
                if (∏ p ∈ m, p) ∣ n then (-1 : ℝ) ^ m.card else (0 : ℝ)) / (n : ℝ) ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> simp
          rw [hrew, hfac, hprod_eq]; split_ifs <;> simp
      have hterm_hasSum : ∀ m ∈ d.primeFactors.powerset,
          HasSum (fun n : ℕ => if (∏ p ∈ m, p) ∣ n then (-1 : ℝ) ^ m.card / (n : ℝ) ^ 2 else 0)
            ((-1 : ℝ) ^ m.card / (∏ p ∈ m, (p : ℝ)) ^ 2 * (Real.pi ^ 2 / 6)) := by
        intro m hm
        set q := ∏ p ∈ m, p
        have hq_pos : 0 < q :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hm hp)).pos
        have hsc : HasSum (fun k : ℕ => ((-1 : ℝ) ^ m.card / (q : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))
            ((-1 : ℝ) ^ m.card / (q : ℝ) ^ 2 * (Real.pi ^ 2 / 6)) :=
          basel_hasSum_inv_sq.mul_left _
        have hcomp : HasSum
            ((fun n : ℕ => if q ∣ n then (-1 : ℝ) ^ m.card / (n : ℝ) ^ 2 else 0) ∘ fun k : ℕ => q * k)
            ((-1 : ℝ) ^ m.card / (q : ℝ) ^ 2 * (Real.pi ^ 2 / 6)) :=
          hsc.congr_fun fun k => by
            dsimp only [Function.comp_apply]
            rw [ite_eq_left (dvd_mul_right q k)]; push_cast; ring
        have hinj : Function.Injective (fun k : ℕ => q * k) := mul_right_injective₀ hq_pos.ne'
        have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => q * k) →
            (if q ∣ n then (-1 : ℝ) ^ m.card / (n : ℝ) ^ 2 else 0) = 0 := fun n hn => by
          rw [ite_eq_right]; rintro ⟨k, rfl⟩; exact hn ⟨k, rfl⟩
        have hret := (hinj.hasSum_iff hzero).mp hcomp
        have hq_cast : (q : ℝ) = ∏ p ∈ m, (p : ℝ) := by dsimp only [q]; rw [Nat.cast_prod]
        rwa [hq_cast] at hret
      have htot := hasSum_sum hterm_hasSum
      have hval : (∑ m ∈ d.primeFactors.powerset,
          (-1 : ℝ) ^ m.card / (∏ p ∈ m, (p : ℝ)) ^ 2 * (Real.pi ^ 2 / 6)) = T0 := by
        rw [← Finset.sum_mul]
        have hp1 : (∑ m ∈ d.primeFactors.powerset, (-1 : ℝ) ^ m.card / (∏ p ∈ m, (p : ℝ)) ^ 2) =
            ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
          rw [show (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
              ∏ p ∈ d.primeFactors, (1 + (-(1 / (p : ℝ) ^ 2))) by
            refine Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_one_add]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]; ring
        rw [hp1]
      rw [hval] at htot
      exact htot.congr_fun fun n => hinc n
    obtain ⟨K, hK⟩ := (hcop_hasSum.tendsto_sum_nat.eventually
      (Ici_mem_nhds (by linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * C0)] :
        T0 - ε / (2 * C0) < T0))).exists
    -- Every n ∈ [1, K] with gcd(n,d)=1 has primeFactors ⊆ P_K := primes ≤ K \ d.primeFactors
    set P_K := ((Finset.range (K + 1)).filter Nat.Prime) \ d.primeFactors
    have hcop_le_prod :
        (∑ n ∈ Finset.range K, if Nat.Coprime n d then 1 / (n : ℝ) ^ 2 else 0) ≤
        ∏ p ∈ P_K, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
      let E := P_K.pi (fun _ => Finset.range (K + 1))
      let mapN : (∀ p ∈ P_K, ℕ) → ℕ := fun e => ∏ p ∈ P_K.attach, p.1 ^ e p.1 p.2
      have hsub : (Finset.range K).filter (fun n => 1 ≤ n ∧ Nat.Coprime n d) ⊆ E.image mapN := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnR, hn1, hncop⟩
        have hnK : n ≤ K := by have := Finset.mem_range.mp hnR; omega
        refine Finset.mem_image.mpr ⟨fun p _ => n.factorization p, ?_, ?_⟩
        · refine Finset.mem_pi.mpr fun p hp => Finset.mem_range.mpr ?_
          have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          have hlt : n.factorization p < n := by
            have h1 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
              Nat.pow_le_pow_left hpr.two_le _
            have h2 : p ^ n.factorization p ≤ n :=
              Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)
            have h3 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
            omega
          omega
        · dsimp only [mapN]
          have hpf_sub : n.primeFactors ⊆ P_K := fun p hp => by
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hple : p ≤ K := le_trans (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)) hnK
            refine Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩, fun hpd => ?_⟩
            exact hpr.not_dvd_one (hncop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hpd))
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization] at h1
          have h2 : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
              ∏ p ∈ P_K, p ^ n.factorization p :=
            Finset.prod_subset hpf_sub fun p _ hp => by
              rw [Nat.mem_primeFactors] at hp; push Not at hp
              have : n.factorization p = 0 := by
                by_cases hpr : p.Prime
                · exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd => (by omega : n ≠ 0) (hp hpr hdvd))
                · exact Nat.factorization_eq_zero_of_not_prime n hpr
              simp [this]
          rw [Finset.prod_attach (s := P_K) (f := fun p => p ^ n.factorization p), ← h2, h1]
      have hterm_eq :
          (∑ n ∈ Finset.range K, if Nat.Coprime n d then 1 / (n : ℝ) ^ 2 else 0) =
          ∑ n ∈ (Finset.range K).filter (fun n => 1 ≤ n ∧ Nat.Coprime n d), 1 / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_subset (fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨hK, _, hcop⟩
          exact Finset.mem_filter.mpr ⟨hK, hcop⟩) fun n hn hnot => ?_
        rcases Finset.mem_filter.mp hn with ⟨hK, hcop⟩
        have h0 : n = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hK, by omega, hcop⟩)
        subst h0; simp
      rw [hterm_eq]
      have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)
        hsub fun _ _ _ => by positivity
      have hfac_eval : ∀ (e : ∀ p ∈ P_K, ℕ) (p : ℕ) (hp : p ∈ P_K),
          (mapN e).factorization p = e p hp := fun e p hp => by
        dsimp only [mapN]
        have hpr_all : ∀ q ∈ P_K, q.Prime := fun q hq => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hpr_all q.1 q.2).ne_zero),
            Finsupp.finsetSum_apply]
        have hpick : ∀ q ∈ P_K.attach,
            (q.1 ^ e q.1 q.2).factorization p = if q = ⟨p, hp⟩ then e p hp else 0 := fun q _ => by
          rw [Nat.Prime.factorization_pow (hpr_all q.1 q.2), Finsupp.single_apply]
          by_cases hqp : q = ⟨p, hp⟩
          · subst hqp; simp
          · simp [show q.1 ≠ p from fun h => hqp (Subtype.ext h), hqp]
        rw [Finset.sum_congr rfl hpick]; simp
      have hinj : Set.InjOn mapN (E : Set _) := fun e₁ _ e₂ _ heq => by
        funext p hp; rw [← hfac_eval e₁ p hp, ← hfac_eval e₂ p hp, heq]
      have hstep2 : (∑ n ∈ E.image mapN, 1 / (n : ℝ) ^ 2) =
          ∏ p ∈ P_K, ∑ j ∈ Finset.range (K + 1), (1 / (p : ℝ) ^ 2) ^ j := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab), Finset.prod_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [mapN]
        have hterm : ∀ p ∈ P_K.attach, (1 / (p.1 : ℝ) ^ 2) ^ e p.1 p.2 =
            1 / ((p.1 ^ e p.1 p.2 : ℕ) : ℝ) ^ 2 := fun p _ => by
          push_cast; rw [one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
        rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
        push_cast; rfl
      have hstep3 :
          (∏ p ∈ P_K, ∑ j ∈ Finset.range (K + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤
          ∏ p ∈ P_K, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
        have hterm_le : ∀ p ∈ P_K,
            (∑ j ∈ Finset.range (K + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤
            1 + 1 / ((p : ℝ) ^ 2 - 1) := fun p hp => by
          have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          have hlt : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
          have hgeo := hasSum_geometric_of_lt_one (by positivity) hlt
          have hle_tsum := hgeo.summable.sum_le_tsum (Finset.range (K + 1)) fun _ _ => by positivity
          rw [hgeo.tsum_eq] at hle_tsum
          refine hle_tsum.trans_eq ?_
          have hne1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
          have hne2 : (p : ℝ) ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
        have hprod_aux : ∀ U : Finset ℕ, U ⊆ P_K →
            (∏ p ∈ U, ∑ j ∈ Finset.range (K + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤
            ∏ p ∈ U, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
          intro U
          refine Finset.induction_on U (by intro _; simp) fun p V hpV ih hsub => ?_
          rw [Finset.prod_insert hpV, Finset.prod_insert hpV]
          exact mul_le_mul (hterm_le p (hsub (Finset.mem_insert_self p V)))
            (ih (Finset.Subset.trans (Finset.subset_insert p V) hsub))
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by
              have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self p V))).1).2
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
              have : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
              positivity)
        exact hprod_aux P_K Subset.rfl
      exact hstep1.trans (hstep2.le.trans hstep3)
    -- Every pair (S₁, S₂) of subsets of (d.primeFactors, P_K) gives a squarefree r ≤ R_max
    let R_max := (∏ p ∈ d.primeFactors, p) * (∏ p ∈ P_K, p)
    refine ⟨d * R_max, ?_⟩
    have hF_ge :
        C0 * (∏ p ∈ P_K, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤ F (d * R_max) := by
      dsimp only [F]
      rw [Nat.mul_div_cancel_left R_max hd]
      have hC0_rew : C0 = 12 * (d : ℝ) ^ 2 * (jordanTotient2 d)⁻¹ *
          (∏ p ∈ d.primeFactors, (1 + 1 / (p : ℝ) ^ 2)) := by
        dsimp only [C0]; rw [← div_eq_mul_inv, twelve_sq_div_jordan hd]
      rw [hC0_rew]
      simp only [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 12)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (d : ℝ))
      rw [Finset.prod_one_add, Finset.prod_one_add, Finset.sum_mul_sum, ← Finset.sum_product',
          Finset.mul_sum]
      let mkR : Finset ℕ × Finset ℕ → ℕ := fun S => (∏ p ∈ S.1, p) * (∏ p ∈ S.2, p)
      have hmem : ∀ S ∈ d.primeFactors.powerset ×ˢ P_K.powerset, mkR S ∈ Finset.Icc 1 R_max := by
        intro S hS
        rcases Finset.mem_product.mp hS with ⟨h1, h2⟩
        have h1s := Finset.mem_powerset.mp h1
        have h2s := Finset.mem_powerset.mp h2
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.mul_pos (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (h1s hp)).pos)
            (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2.pos)
        · exact Nat.mul_le_mul
            (Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
              (Finset.prod_dvd_prod_of_subset _ _ id h1s))
            (Nat.le_of_dvd (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos)
              (Finset.prod_dvd_prod_of_subset _ _ id h2s))
      have hsq_mk : ∀ S ∈ d.primeFactors.powerset ×ˢ P_K.powerset, Squarefree (mkR S) := by
        intro S hS
        rcases Finset.mem_product.mp hS with ⟨h1, h2⟩
        have h1s := Finset.mem_powerset.mp h1
        have h2s := Finset.mem_powerset.mp h2
        have hpr_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
          intro T; refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hpr => ?_
          rw [Finset.prod_insert hpU]
          have hp := hpr p (Finset.mem_insert_self p U)
          have hcop : Nat.Coprime p (∏ q ∈ U, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h => hpU (h ▸ hq)
          exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)⟩
        have hcop12 : Nat.Coprime (∏ p ∈ S.1, p) (∏ p ∈ S.2, p) :=
          Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (h1s hp))
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hq)).1).2).mpr
              fun h => (Finset.mem_sdiff.mp (h2s hq)).2 (h ▸ h1s hp)
        exact (Nat.squarefree_mul hcop12).mpr
          ⟨hpr_prod S.1 fun p hp => Nat.prime_of_mem_primeFactors (h1s hp),
            hpr_prod S.2 fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2⟩
      have hinj : Set.InjOn mkR ((d.primeFactors.powerset ×ˢ P_K.powerset : Finset _) : Set _) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have hpf_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
          intro T; refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hpr => ?_
          have hp := hpr p (Finset.mem_insert_self p U)
          have hne : ∏ q ∈ U, q ≠ 0 := (Finset.prod_pos fun q hq => (hpr q (Finset.mem_insert_of_mem hq)).pos).ne'
          rw [Finset.prod_insert hpU, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors,
              ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]; simp
        have hpf_mk : ∀ S ∈ d.primeFactors.powerset ×ˢ P_K.powerset, (mkR S).primeFactors = S.1 ∪ S.2 := by
          intro S hS
          rcases Finset.mem_product.mp hS with ⟨h1, h2⟩
          have h1s := Finset.mem_powerset.mp h1
          have h2s := Finset.mem_powerset.mp h2
          have hn1 : ∏ p ∈ S.1, p ≠ 0 := (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (h1s hp)).pos).ne'
          have hn2 : ∏ p ∈ S.2, p ≠ 0 := (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2.pos).ne'
          dsimp only [mkR]
          rw [Nat.primeFactors_mul hn1 hn2,
              hpf_prod S.1 fun p hp => Nat.prime_of_mem_primeFactors (h1s hp),
              hpf_prod S.2 fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2]
        have hu : S₁.1 ∪ S₁.2 = S₂.1 ∪ S₂.2 := by rw [← hpf_mk S₁ hS₁, ← hpf_mk S₂ hS₂, heq]
        ext p
        · constructor <;> intro hp
          · have hmemd : p ∈ d.primeFactors := Finset.mem_powerset.mp (Finset.mem_product.mp hS₁).1 hp
            rcases Finset.mem_union.mp (hu ▸ Finset.mem_union_left S₁.2 hp) with h | h
            · exact h
            · exact absurd hmemd (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hS₂).2 h)).2
          · have hmemd : p ∈ d.primeFactors := Finset.mem_powerset.mp (Finset.mem_product.mp hS₂).1 hp
            rcases Finset.mem_union.mp (hu.symm ▸ Finset.mem_union_left S₂.2 hp) with h | h
            · exact h
            · exact absurd hmemd (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hS₁).2 h)).2
        · constructor <;> intro hp
          · have hnd : p ∉ d.primeFactors := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hS₁).2 hp)).2
            rcases Finset.mem_union.mp (hu ▸ Finset.mem_union_right S₁.1 hp) with h | h
            · exact absurd (Finset.mem_powerset.mp (Finset.mem_product.mp hS₂).1 h) hnd
            · exact h
          · have hnd : p ∉ d.primeFactors := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hS₂).2 hp)).2
            rcases Finset.mem_union.mp (hu.symm ▸ Finset.mem_union_right S₂.1 hp) with h | h
            · exact absurd (Finset.mem_powerset.mp (Finset.mem_product.mp hS₁).1 h) hnd
            · exact h
      have hterm_val : ∀ S ∈ d.primeFactors.powerset ×ˢ P_K.powerset,
          (jordanTotient2 d)⁻¹ *
            ((∏ p ∈ S.1, (1 / (p : ℝ) ^ 2)) * (∏ p ∈ S.2, (1 / ((p : ℝ) ^ 2 - 1)))) =
          (μ (mkR S) : ℝ) ^ 2 / jordanTotient2 (d * mkR S) := by
        intro S hS
        rcases Finset.mem_product.mp hS with ⟨h1, h2⟩
        have h1s := Finset.mem_powerset.mp h1
        have h2s := Finset.mem_powerset.mp h2
        have hr1 : 1 ≤ mkR S := (Finset.mem_Icc.mp (hmem S hS)).1
        have hsq := hsq_mk S hS
        have hmu1 : (μ (mkR S) : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp [← pow_mul]
        rw [hmu1, jordanTotient2_mul_squarefree hd hr1 hsq]
        have hf1 : d.primeFactors.filter (· ∣ mkR S) = S.1 := by
          ext p; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpd, hdvd⟩
            have hp := Nat.prime_of_mem_primeFactors hpd
            rcases hp.dvd_mul.mp hdvd with h | h
            · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
              rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (h1s hq))).mp hpq]
            · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
              have heq := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hq)).1).2).mp hpq
              exact absurd (heq ▸ hpd) (Finset.mem_sdiff.mp (h2s hq)).2
          · intro hpS
            exact ⟨h1s hpS, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hpS) _⟩
        have hf2 : (mkR S).primeFactors.filter (fun p => ¬ p ∣ d) = S.2 := by
          have hpf_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
            intro T; refine Finset.induction_on T (by intro _; simp) fun p U hpU ih hpr => ?_
            have hp := hpr p (Finset.mem_insert_self p U)
            have hne : ∏ q ∈ U, q ≠ 0 := (Finset.prod_pos fun q hq => (hpr q (Finset.mem_insert_of_mem hq)).pos).ne'
            rw [Finset.prod_insert hpU, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors,
                ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]; simp
          have hn1 : ∏ p ∈ S.1, p ≠ 0 := (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (h1s hp)).pos).ne'
          have hn2 : ∏ p ∈ S.2, p ≠ 0 := (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2.pos).ne'
          dsimp only [mkR]
          rw [Nat.primeFactors_mul hn1 hn2,
              hpf_prod S.1 fun p hp => Nat.prime_of_mem_primeFactors (h1s hp),
              hpf_prod S.2 fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hp)).1).2]
          ext p; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hnd⟩
            · exact absurd (Nat.dvd_of_mem_primeFactors (h1s h)) hnd
            · exact h
          · intro hpS
            refine ⟨Or.inr hpS, fun hpd => ?_⟩
            have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (h2s hpS)).1).2
            exact (Finset.mem_sdiff.mp (h2s hpS)).2 (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by omega⟩)
        rw [hf1, hf2, Finset.prod_div_distrib, Finset.prod_const_one,
            Finset.prod_div_distrib, Finset.prod_const_one]
        ring
      rw [Finset.sum_congr rfl hterm_val,
          ← Finset.sum_image (f := fun r => (μ r : ℝ) ^ 2 / jordanTotient2 (d * r))
            (fun a ha b hb hab => hinj ha hb hab)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
        fun r hr _ => div_nonneg (sq_nonneg _)
          (jordanTotient2_pos (Nat.mul_pos hd (Finset.mem_Icc.mp hr).1)).le
    have hprod_ge : T0 - ε / (2 * C0) ≤ ∏ p ∈ P_K, (1 + 1 / ((p : ℝ) ^ 2 - 1)) :=
      hK.trans hcop_le_prod
    have hmul : C0 * (T0 - ε / (2 * C0)) ≤ F (d * R_max) :=
      (mul_le_mul_of_nonneg_left hprod_ge hC0_pos.le).trans hF_ge
    have hlin : L - ε / 2 = C0 * (T0 - ε / (2 * C0)) := by
      rw [mul_sub, hC0T0]; field_simp [hC0_pos.ne']
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b₀, hb₀⟩ := hge_any (ε / 2) (half_pos hε)
  refine ⟨b₀, fun b hb => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmono hb], by linarith [hle b]⟩

/-- General Gram duality inequality: `A_d² ≤ (G_b⁻¹)_{d,d} * (Aᵀ G_b A)`. -/
theorem gram_dual_coord_bound_sharp (b : ℕ) (A : Fin b → ℝ) (i : Fin b) :
    (A i) ^ 2 ≤ natGreenInvMatrix b i i * dotProduct A (natGreenMatrix b *ᵥ A) := by
  have hpd := natGreenMatrix_posDef b
  have hpsd_inv : (natGreenInvMatrix b).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (natGreenInvMatrix_isSymm b) fun x => ?_
    change 0 ≤ dotProduct x (natGreenInvMatrix b *ᵥ x)
    let y : Fin b → ℝ := natGreenInvMatrix b *ᵥ x
    have hxy : x = natGreenMatrix b *ᵥ y := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, natGreenMatrix_mul_inv, Matrix.one_mulVec]
    calc (0 : ℝ) ≤ dotProduct y (natGreenMatrix b *ᵥ y) := hpd.posSemidef.dotProduct_mulVec_nonneg y
      _ = dotProduct (natGreenMatrix b *ᵥ y) y := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              (natGreenMatrix_isSymm b).eq]
      _ = dotProduct x (natGreenInvMatrix b *ᵥ x) := by rw [← hxy]
  -- Schur / Cauchy-Schwarz on G⁻¹-inner product between e_i and G A:
  set c : ℝ := natGreenInvMatrix b i i
  set Q : ℝ := dotProduct A (natGreenMatrix b *ᵥ A)
  have hQ_nn : 0 ≤ Q := hpd.posSemidef.dotProduct_mulVec_nonneg A
  have hc_nn : 0 ≤ c := by
    have := hpsd_inv.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [c, Matrix.mulVec_single] using this
  -- For any t : ℝ, 0 ≤ (G A - t e_i)ᵀ G⁻¹ (G A - t e_i) = Q - 2 t A_i + t² c
  have hquad : ∀ t : ℝ, 0 ≤ Q - 2 * t * A i + t ^ 2 * c := fun t => by
    let v : Fin b → ℝ := natGreenMatrix b *ᵥ A - t • Pi.single i (1 : ℝ)
    have h0 : 0 ≤ dotProduct v (natGreenInvMatrix b *ᵥ v) := hpsd_inv.dotProduct_mulVec_nonneg v
    have hv_eq : dotProduct v (natGreenInvMatrix b *ᵥ v) = Q - 2 * t * A i + t ^ 2 * c := by
      dsimp only [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct]
      have h1 : natGreenInvMatrix b *ᵥ (natGreenMatrix b *ᵥ A) = A := by
        rw [Matrix.mulVec_mulVec, natGreenInv_mul_matrix, Matrix.one_mulVec]
      have h2 : dotProduct (natGreenMatrix b *ᵥ A) A = Q := by
        dsimp only [Q]; exact dotProduct_comm _ _
      have h3 : dotProduct (Pi.single i 1) A = A i := by simp
      have h4 : dotProduct (natGreenMatrix b *ᵥ A) (natGreenInvMatrix b *ᵥ Pi.single i 1) = A i := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (natGreenInvMatrix_isSymm b).eq, h1, dotProduct_comm]; simp
      have h5 : dotProduct (Pi.single i 1) (natGreenInvMatrix b *ᵥ Pi.single i 1) = c := by
        simp [c, Matrix.mulVec_single]
      rw [h1, h2, h3, h4, h5]; simp [smul_eq_mul]; ring
    linarith
  by_cases hc0 : c = 0
  · have hlin : ∀ t : ℝ, 0 ≤ Q - 2 * t * A i := fun t => by simpa [hc0] using hquad t
    have hAi0 : A i = 0 := by
      by_contra hne
      have h1 := hlin ((Q + 1) / (2 * A i))
      have hmul : 2 * ((Q + 1) / (2 * A i)) * A i = Q + 1 := by field_simp [hne]
      linarith
    simp [hAi0, hc0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have h := hquad (A i / c)
    have hcalc : Q - 2 * (A i / c) * A i + (A i / c) ^ 2 * c = (c * Q - (A i) ^ 2) / c := by
      field_simp [hc_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Uniform Gram duality bound: `(A_d)² ≤ 30 * (Aᵀ G_b A)`. -/
theorem gram_dual_coord_bound_thirty (b : ℕ) (A : Fin b → ℝ) (i : Fin b) :
    (A i) ^ 2 ≤ 30 * dotProduct A (natGreenMatrix b *ᵥ A) :=
  (gram_dual_coord_bound_sharp b A i).trans
    (mul_le_mul_of_nonneg_right (natGreenInv_diag_le_thirty b i)
      ((natGreenMatrix_posDef b).posSemidef.dotProduct_mulVec_nonneg A))

/-- Sharp Farey–Mertens bound (improving the naive `4 π²` factor by `2×`):
`|M(2h) - M(h)|² ≤ 2 π² ∫₀¹ D_{2h}(u)² du`. -/
theorem farey_mertens_sq_le_two_pi_sq_energy {h : ℕ} (hh : 1 ≤ h) :
    ((∑ q ∈ Finset.Ioc h (2 * h), (μ q : ℝ)) ^ 2) ≤
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, CasuCasu.FareyRamanujan.shellFareyDiscrepancy h (2 * h) u ^ 2 := by
  have hb : 1 ≤ 2 * h := by omega
  let A : Fin (2 * h) → ℝ := fun i => CasuCasu.SawtoothFareyGram.shellA h (2 * h) (i.1 + 1)
  have hA1 : A ⟨0, hb⟩ = ∑ q ∈ Finset.Ioc h (2 * h), (μ q : ℝ) := by
    simp only [A, CasuCasu.SawtoothFareyGram.shellA, show 2 * h / (0 + 1) = 2 * h by omega,
      show h / (0 + 1) = h by omega]
    have hsub : Finset.Ioc h (2 * h) = Finset.Icc 1 (2 * h) \ Finset.Icc 1 h := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (by omega))]
    unfold CasuCasu.FareyRamanujan.mertens
    have h1 : ∀ N : ℕ, (∑ q ∈ Finset.Icc 1 N, (μ q : ℝ)) =
        ∑ q ∈ Finset.range (N + 1), (μ q : ℝ) := fun N => by
      symm
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N),
          Finset.sum_insert (by simp)]
      simp [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
    rw [h1 (2 * h), h1 h]
  have hquad : dotProduct A (natGreenMatrix (2 * h) *ᵥ A) =
      ∫ u in (0 : ℝ)..1, CasuCasu.FareyRamanujan.shellFareyDiscrepancy h (2 * h) u ^ 2 := by
    rw [CasuCasu.SawtoothFareyGram.farey_energy_eq_sawtooth_gram hh (by omega)]
    have hsum :
        dotProduct A (natGreenMatrix (2 * h) *ᵥ A) =
        ∑ i : Fin (2 * h), ∑ j : Fin (2 * h),
          A i * A j * ((Nat.gcd (i.1 + 1) (j.1 + 1) : ℝ) ^ 2 / (12 * ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ))) := by
      simp only [dotProduct, Matrix.mulVec, natGreenMatrix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have htoIcc : ∀ g : ℕ → ℝ, (∑ i : Fin (2 * h), g (i.1 + 1)) = ∑ d ∈ Finset.Icc 1 (2 * h), g d :=
      fun g => Finset.sum_bij (fun i _ => i.1 + 1)
        (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ _ i₂ _ heq => Fin.ext (by omega))
        (fun d hd => by
          have := Finset.mem_Icc.mp hd
          exact ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun _ _ => rfl)
    have h1 := htoIcc fun d => ∑ e ∈ Finset.Icc 1 (2 * h),
      (CasuCasu.SawtoothFareyGram.shellA h (2 * h) d * CasuCasu.SawtoothFareyGram.shellA h (2 * h) e) *
      ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ)))
    have hinner : ∀ i : Fin (2 * h),
        (∑ j : Fin (2 * h), A i * A j *
          ((Nat.gcd (i.1 + 1) (j.1 + 1) : ℝ) ^ 2 / (12 * ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ)))) =
        (1 / 12 : ℝ) * ∑ e ∈ Finset.Icc 1 (2 * h),
          (CasuCasu.SawtoothFareyGram.shellA h (2 * h) (i.1 + 1) * CasuCasu.SawtoothFareyGram.shellA h (2 * h) e) *
          ((Nat.gcd (i.1 + 1) e : ℝ) ^ 2 / (((i.1 + 1 : ℕ) : ℝ) * (e : ℝ))) := fun i => by
      rw [← htoIcc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [A]; ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum, h1]
  have h1 := gram_dual_coord_bound_sharp (2 * h) A ⟨0, hb⟩
  rw [hA1, hquad] at h1
  have hE_nn : 0 ≤ ∫ u in (0 : ℝ)..1, CasuCasu.FareyRamanujan.shellFareyDiscrepancy h (2 * h) u ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right (natGreenInv_diag_one_le (2 * h) hb) hE_nn)

end CasuCasu.GreenDualEnergy
