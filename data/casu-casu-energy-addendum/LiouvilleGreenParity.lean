import Mathlib
import NaturalCutoffGreenInverse
import PTATGLiouvilleParityTensor

/-!
# LiouvilleGreenParity — Simplified Inverse, Nonzero Support Criterion & Liouville Positivity

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `NaturalCutoffGreenInverse` + `PTATGLiouvilleParityTensor`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Connects the exact natural-cutoff Green inverse directly to the existing Liouville parity
module `PTATGLiouvilleParityTensor`:
- Simplified representation with `g = gcd(d, e)`, `a = d / g`, `c = e / g`, `L = lcm(d, e)`:
  `(G⁻¹)_{d,e} = 12 d e μ(a) μ(c) ∑_{r ≤ b / L, (r, a c) = 1} μ(r)² / J₂(L r)`.
- Exact nonzero criterion:
  `(G⁻¹)_{d,e} ≠ 0 ↔ lcm(d, e) ≤ b ∧ ∀ p, p.Prime → |v_p(d) - v_p(e)| ≤ 1`.
- Entrywise Liouville sign positivity: `L_diag * G⁻¹ * L_diag ≥ 0` where
  `L_diag = diag(λ(1), ..., λ(b))` and `λ = PTATGLiouvilleParityTensor.liouville`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius
open Finset

set_option autoImplicit false

namespace CasuCasu.LiouvilleGreenParity

open CasuCasu.SawtoothFareyGram
open CasuCasu.NaturalCutoffGreenInverse
open PTATGLiouvilleParityTensor

/-- Diagonal Liouville sign matrix `L = diag(λ(1), ..., λ(b))`. -/
def liouvilleDiag (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.diagonal fun i => (liouville (i.1 + 1) : ℝ)

/-- Simplified formula for `(G⁻¹)_{d,e}` factored by `g = gcd(d,e)`, `a = d/g`, `c = e/g`, `L = lcm(d,e)`. -/
theorem natGreenInv_simplified (b : ℕ) (i j : Fin b) :
    let d := i.1 + 1
    let e := j.1 + 1
    let g := Nat.gcd d e
    let a := d / g
    let c := e / g
    let L := Nat.lcm d e
    natGreenInvMatrix b i j =
      12 * (d : ℝ) * (e : ℝ) * (μ a : ℝ) * (μ c : ℝ) *
        ∑ r ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (a * c)),
          (μ r : ℝ) ^ 2 / jordanTotient2 (L * r) := by
  intro d e g a c L
  have hd_pos : 0 < d := Nat.succ_pos i.1
  have he_pos : 0 < e := Nat.succ_pos j.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd_pos
  have hL_pos : 0 < L := Nat.lcm_pos hd_pos he_pos
  have hcop_ac : Nat.Coprime a c := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have he_eq : g * c = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hL_eq : L = g * a * c := by
    have h1 : g * L = d * e := Nat.gcd_mul_lcm d e
    have h2 : g * (g * a * c) = d * e := by
      calc g * (g * a * c) = (g * a) * (g * c) := by ring
        _ = d * e := by rw [hd_eq, he_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
  have hLa : L / d = c := by
    rw [hL_eq, show g * a * c = (g * a) * c by ring, hd_eq, Nat.mul_div_cancel_left _ hd_pos]
  have hLc : L / e = a := by
    rw [hL_eq, show g * a * c = (g * c) * a by ring, he_eq, Nat.mul_div_cancel_left _ he_pos]
  unfold natGreenInvMatrix
  dsimp only
  rw [mul_assoc (12 * (d : ℝ) * (e : ℝ)), mul_assoc (12 * (d : ℝ) * (e : ℝ))]
  congr 1
  have hreindex :
      (∑ k ∈ (Finset.Icc 1 b).filter (fun k => d ∣ k ∧ e ∣ k),
        (μ (k / d) : ℝ) * (μ (k / e) : ℝ) / jordanTotient2 k) =
      ∑ r ∈ Finset.Icc 1 (b / L),
        (μ (c * r) : ℝ) * (μ (a * r) : ℝ) / jordanTotient2 (L * r) := by
    refine Finset.sum_nbij' (fun k => k / L) (fun r => L * r) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hLk : L ∣ k := Nat.lcm_dvd hk.2.1 hk.2.2
      exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hLk) hL_pos, Nat.div_le_div_right hk.1.2⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      refine ⟨⟨Nat.mul_pos hL_pos hr.1, ?_⟩,
        dvd_mul_of_dvd_left (Nat.dvd_lcm_left d e) r,
        dvd_mul_of_dvd_left (Nat.dvd_lcm_right d e) r⟩
      calc L * r ≤ L * (b / L) := Nat.mul_le_mul_left L hr.2
        _ ≤ b := Nat.mul_div_le b L
    · intro k hk
      exact Nat.mul_div_cancel' (Nat.lcm_dvd (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
    · intro r _; exact Nat.mul_div_cancel_left r hL_pos
    · intro k hk
      have hLk : L ∣ k := Nat.lcm_dvd (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
      obtain ⟨r, rfl⟩ := hLk
      have hkd : L * r / d = c * r := by
        rw [hL_eq, show g * a * c * r = (g * a) * (c * r) by ring, hd_eq,
            Nat.mul_div_cancel_left _ hd_pos]
      have hke : L * r / e = a * r := by
        rw [hL_eq, show g * a * c * r = (g * c) * (a * r) by ring, he_eq,
            Nat.mul_div_cancel_left _ he_pos]
      rw [Nat.mul_div_cancel_left r hL_pos, hkd, hke]
  rw [hreindex]
  rw [mul_assoc (μ a : ℝ), Finset.mul_sum]
  have hpick : ∀ r ∈ Finset.Icc 1 (b / L),
      (μ (c * r) : ℝ) * (μ (a * r) : ℝ) / jordanTotient2 (L * r) =
      if Nat.Coprime r (a * c) then
        (μ a : ℝ) * ((μ c : ℝ) * ((μ r : ℝ) ^ 2 / jordanTotient2 (L * r)))
      else 0 := by
    intro r hr
    by_cases hrc : Nat.Coprime r (a * c)
    · have hra : Nat.Coprime r a := hrc.coprime_dvd_right (dvd_mul_right a c)
      have hrc' : Nat.Coprime r c := hrc.coprime_dvd_right (dvd_mul_left c a)
      rw [ite_eq_left hrc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hrc'.symm,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hra.symm]
      push_cast; ring
    · rw [ite_eq_right hrc]
      have hnot : ¬ Nat.Coprime r a ∨ ¬ Nat.Coprime r c := by
        by_contra h; push Not at h
        exact hrc (Nat.Coprime.mul_right h.1 h.2)
      rcases hnot with hna | hnc
      · obtain ⟨p, hp, hpr, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hna
        have hnsq : ¬ Squarefree (a * r) := fun hsf =>
          hp.not_isUnit (hsf p (mul_dvd_mul hpa hpr))
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      · obtain ⟨p, hp, hpr, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hnsq : ¬ Squarefree (c * r) := fun hsf =>
          hp.not_isUnit (hsf p (mul_dvd_mul hpc hpr))
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  rw [Finset.sum_congr rfl hpick, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Exact nonzero coupling criterion for the natural-cutoff Green inverse. -/
theorem natGreenInv_ne_zero_iff (b : ℕ) (i j : Fin b) :
    let d := i.1 + 1
    let e := j.1 + 1
    natGreenInvMatrix b i j ≠ 0 ↔
      Nat.lcm d e ≤ b ∧
        ∀ p : ℕ, p.Prime → Int.natAbs ((d.factorization p : ℤ) - (e.factorization p : ℤ)) ≤ 1 := by
  intro d e
  set g := Nat.gcd d e
  set a := d / g
  set c := e / g
  set L := Nat.lcm d e
  have hd_pos : 0 < d := Nat.succ_pos i.1
  have he_pos : 0 < e := Nat.succ_pos j.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd_pos
  have hL_pos : 0 < L := Nat.lcm_pos hd_pos he_pos
  have ha_pos : 0 < a := Nat.div_pos (Nat.gcd_le_left e hd_pos) hg_pos
  have hc_pos : 0 < c := Nat.div_pos (Nat.gcd_le_right d he_pos) hg_pos
  rw [natGreenInv_simplified b i j]
  have hsq_iff : Squarefree a ∧ Squarefree c ↔
      ∀ p : ℕ, p.Prime → Int.natAbs ((d.factorization p : ℤ) - (e.factorization p : ℤ)) ≤ 1 := by
    constructor
    · rintro ⟨hsa, hsc⟩ p hp
      have hfg : g.factorization p = min (d.factorization p) (e.factorization p) := by
        rw [Nat.factorization_gcd hd_pos.ne' he_pos.ne']; rfl
      have hfa : a.factorization p = d.factorization p - g.factorization p := by
        rw [Nat.factorization_div (Nat.gcd_dvd_left d e)]; rfl
      have hfc : c.factorization p = e.factorization p - g.factorization p := by
        rw [Nat.factorization_div (Nat.gcd_dvd_right d e)]; rfl
      have ha1 : a.factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hp.not_isUnit (hsa p (by
          rw [show p * p = p ^ 2 by ring]
          exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd a p)))
      have hc1 : c.factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hp.not_isUnit (hsc p (by
          rw [show p * p = p ^ 2 by ring]
          exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd c p)))
      omega
    · intro h
      have hsq_of_fac : ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → n.factorization p ≤ 1) → Squarefree n := by
        intro n hn hle
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hdvd
        have h2 : 2 ≤ n.factorization p := by
          have := (hp.pow_dvd_iff_le_factorization hn.ne').mp (show p ^ 2 ∣ n by rwa [sq])
          exact this
        linarith [hle p hp]
      refine ⟨hsq_of_fac a ha_pos fun p hp => ?_, hsq_of_fac c hc_pos fun p hp => ?_⟩
      · have hfg : g.factorization p = min (d.factorization p) (e.factorization p) := by
          rw [Nat.factorization_gcd hd_pos.ne' he_pos.ne']; rfl
        have hfa : a.factorization p = d.factorization p - g.factorization p := by
          rw [Nat.factorization_div (Nat.gcd_dvd_left d e)]; rfl
        have := h p hp; omega
      · have hfg : g.factorization p = min (d.factorization p) (e.factorization p) := by
          rw [Nat.factorization_gcd hd_pos.ne' he_pos.ne']; rfl
        have hfc : c.factorization p = e.factorization p - g.factorization p := by
          rw [Nat.factorization_div (Nat.gcd_dvd_right d e)]; rfl
        have := h p hp; omega
  have hμ_ne_iff : ∀ n : ℕ, (μ n : ℝ) ≠ 0 ↔ Squarefree n := fun n => by
    constructor
    · intro hne; by_contra hnsq
      exact hne (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
    · intro hsq
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; exact pow_ne_zero _ (by norm_num)
  have hsum_pos_iff :
      (∑ r ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (a * c)),
        (μ r : ℝ) ^ 2 / jordanTotient2 (L * r)) ≠ 0 ↔ L ≤ b := by
    constructor
    · intro hne
      by_contra hgt; push Not at hgt
      have h0 : b / L = 0 := Nat.div_eq_of_lt hgt
      simp [h0] at hne
    · intro hLb
      have h1mem : 1 ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (a * c)) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, Nat.div_pos hLb hL_pos⟩, Nat.coprime_one_left _⟩
      have hterm1 : 0 < (μ 1 : ℝ) ^ 2 / jordanTotient2 (L * 1) := by
        simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, mul_one]
        exact div_pos one_pos (jordanTotient2_pos hL_pos)
      have hnn : ∀ r ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (a * c)),
          0 ≤ (μ r : ℝ) ^ 2 / jordanTotient2 (L * r) := fun r hr =>
        div_nonneg (sq_nonneg _) (jordanTotient2_pos (Nat.mul_pos hL_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)).le
      exact (lt_of_lt_of_le hterm1 (Finset.single_le_sum hnn h1mem)).ne'
  rw [← hsq_iff, ← hμ_ne_iff a, ← hμ_ne_iff c, ← hsum_pos_iff]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have he_ne : (e : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    simp only [mul_ne_zero_iff] at h
    exact ⟨h.2, h.1.1.2, h.1.2⟩
  · rintro ⟨hs0, ha0, hc0⟩
    simp only [mul_ne_zero_iff]
    exact ⟨⟨⟨⟨⟨by norm_num, hd_ne⟩, he_ne⟩, ha0⟩, hc0⟩, hs0⟩

/-- Helper: for squarefree `n`, `Ω(n) = ω(n)`. -/
private lemma cardFactors_eq_cardDistinctFactors_of_sqf : ∀ n : ℕ, Squarefree n →
    ArithmeticFunction.cardFactors n = ArithmeticFunction.cardDistinctFactors n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hsq
    have hn0 : n ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsq)
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hnm : p * m = n := Nat.mul_div_cancel' hpd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hnpm : ¬ p ∣ m := fun hpm =>
        hp.not_isUnit (hsq p (by rw [← hnm]; exact mul_dvd_mul_left p hpm))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
      have hsqm : Squarefree m := hsq.squarefree_of_dvd (by rw [← hnm]; exact dvd_mul_left m p)
      rw [← hnm, ArithmeticFunction.cardFactors_mul hp.ne_zero hm_pos.ne',
          ArithmeticFunction.cardFactors_apply_prime hp,
          ArithmeticFunction.cardDistinctFactors_mul hcop,
          ArithmeticFunction.cardDistinctFactors_apply_prime hp,
          ih m hm_lt hsqm]

/-- Exact sign identity linking Liouville parity to Möbius:
`λ(d) * λ(e) * μ(d/g) * μ(e/g) = μ(d/g)² * μ(e/g)² ≥ 0`. -/
theorem liouville_mul_moebius_eq_sq {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    let g := Nat.gcd d e
    (liouville d : ℝ) * (liouville e : ℝ) * (μ (d / g) : ℝ) * (μ (e / g) : ℝ) =
      (μ (d / g) : ℝ) ^ 2 * (μ (e / g) : ℝ) ^ 2 := by
  intro g
  set a := d / g
  set c := e / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have ha_pos : 0 < a := Nat.div_pos (Nat.gcd_le_left e hd) hg_pos
  have hc_pos : 0 < c := Nat.div_pos (Nat.gcd_le_right d he) hg_pos
  have hd_eq : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have he_eq : g * c = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hlam_sq : ∀ n : ℕ, (liouville n : ℝ) ^ 2 = 1 := fun n => by
    unfold liouville; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlam_eq_mu : ∀ n : ℕ, (liouville n : ℝ) * (μ n : ℝ) = (μ n : ℝ) ^ 2 := fun n => by
    by_cases hsq : Squarefree n
    · have hmu := ArithmeticFunction.moebius_apply_of_squarefree hsq
      have hlam_mu : (liouville n : ℝ) = (μ n : ℝ) := by
        unfold liouville; rw [hmu, cardFactors_eq_cardDistinctFactors_of_sqf n hsq]
      rw [hlam_mu]; ring
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  rw [← hd_eq, ← he_eq,
      liouville_mul hg_pos.ne' ha_pos.ne', liouville_mul hg_pos.ne' hc_pos.ne']
  push_cast
  calc ((liouville g : ℝ) * (liouville a : ℝ)) * ((liouville g : ℝ) * (liouville c : ℝ)) *
        (μ a : ℝ) * (μ c : ℝ)
      = (liouville g : ℝ) ^ 2 * ((liouville a : ℝ) * (μ a : ℝ)) *
          ((liouville c : ℝ) * (μ c : ℝ)) := by ring
    _ = 1 * (μ a : ℝ) ^ 2 * (μ c : ℝ) ^ 2 := by rw [hlam_sq g, hlam_eq_mu a, hlam_eq_mu c]
    _ = (μ a : ℝ) ^ 2 * (μ c : ℝ) ^ 2 := by ring

/-- Entrywise positivity of the Liouville-conjugated Green inverse: `L * G⁻¹ * L ≥ 0`. -/
theorem liouville_green_inv_nonneg (b : ℕ) (i j : Fin b) :
    0 ≤ (liouvilleDiag b * natGreenInvMatrix b * liouvilleDiag b) i j := by
  simp only [liouvilleDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [natGreenInv_simplified b i j]
  set d := i.1 + 1
  set e := j.1 + 1
  set g := Nat.gcd d e
  set L := Nat.lcm d e
  have hsign := liouville_mul_moebius_eq_sq (Nat.succ_pos i.1) (Nat.succ_pos j.1)
  dsimp only at hsign ⊢
  have hrew :
      (liouville d : ℝ) *
        (12 * (d : ℝ) * (e : ℝ) * (μ (d / g) : ℝ) * (μ (e / g) : ℝ) *
          ∑ r ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (d / g * (e / g))),
            (μ r : ℝ) ^ 2 / jordanTotient2 (L * r)) *
        (liouville e : ℝ) =
      12 * (d : ℝ) * (e : ℝ) *
        ((liouville d : ℝ) * (liouville e : ℝ) * (μ (d / g) : ℝ) * (μ (e / g) : ℝ)) *
        ∑ r ∈ (Finset.Icc 1 (b / L)).filter (fun r => Nat.Coprime r (d / g * (e / g))),
          (μ r : ℝ) ^ 2 / jordanTotient2 (L * r) := by ring
  rw [hrew, hsign]
  refine mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
  refine Finset.sum_nonneg fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  exact div_nonneg (sq_nonneg _) (jordanTotient2_pos (Nat.mul_pos (Nat.lcm_pos (Nat.succ_pos i.1) (Nat.succ_pos j.1)) hr1)).le

end CasuCasu.LiouvilleGreenParity
