import Mathlib
import SawtoothFareyGram

/-!
# PrimeTensorGreenOperator — Prime-Exponent KMS Factorization & Tridiagonal Local Green Inverse

Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585` + `SawtoothFareyGram`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Formalizes the local prime-exponent structure of the verified sawtooth Gram kernel `G(d, e) = gcd(d, e)² / (12 d e)`:
- Exact prime-exponent factorization: `12 * G(d, e) = ∏_{p ∈ S} p^{-|v_p(d) - v_p(e)|}`.
- Kac–Murdock–Szegő / Ornstein–Uhlenbeck local matrix `R_n(r)_{i,j} = r^{|i-j|}` on `Fin (n + 1)`.
- Exact tridiagonal inverse `T_n(r)` for general finite `n ≥ 1` and `r² ≠ 1`, proving both
  `R_n(r) * T_n(r) = 1` and `T_n(r) * R_n(r) = 1`, zero entries for `|i - j| > 1`, and the
  explicit `4 × 4` specialization (`n = 3`).
- Exact Kronecker tensor product on arbitrary finite prime sets `S : Finset ℕ` with exponent
  caps `m : ℕ → ℕ`, proving both the kernel identification with `12 * G` and exact two-sided
  inversion by the Kronecker product of local tridiagonal inverses.

**Honesty note:** Exact inversion holds on full finite prime-exponent product grids
`∏_{p ∈ S} {0, ..., m_p}`. It must NOT be naively truncated to invert the coupled natural
cutoff `d, e ≤ b`.
-/

open scoped BigOperators Matrix
open Finset

set_option autoImplicit false

namespace CasuCasu.PrimeTensorGreenOperator

/-- Prime-exponent distance identity: `gcd(d, e)² / (d * e) = ∏_{p ∈ S} p^{-|v_p(d) - v_p(e)|}`. -/
theorem twelve_mul_sawtooth_gram_eq_prod_prime {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : Finset ℕ) (hSd : d.primeFactors ⊆ S) (hSe : e.primeFactors ⊆ S)
    (hSprime : ∀ p ∈ S, p.Prime) :
    (Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ)) =
      ∏ p ∈ S, ((p : ℝ)⁻¹) ^ (Int.natAbs ((d.factorization p : ℤ) - (e.factorization p : ℤ))) := by
  have hd_prod : d = ∏ p ∈ S, p ^ (d.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
    have hsub : d.factorization.support ⊆ S := by
      intro p hp; apply hSd; rwa [Nat.support_factorization] at hp
    rw [Finsupp.prod] at h1
    have heq : (∏ p ∈ d.factorization.support, p ^ d.factorization p) =
        ∏ p ∈ S, p ^ d.factorization p :=
      Finset.prod_subset hsub fun p _ hp => by
        have : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [this]
    exact h1.symm.trans heq
  have he_prod : e = ∏ p ∈ S, p ^ (e.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : e ≠ 0)
    have hsub : e.factorization.support ⊆ S := by
      intro p hp; apply hSe; rwa [Nat.support_factorization] at hp
    rw [Finsupp.prod] at h1
    have heq : (∏ p ∈ e.factorization.support, p ^ e.factorization p) =
        ∏ p ∈ S, p ^ e.factorization p :=
      Finset.prod_subset hsub fun p _ hp => by
        have : e.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [this]
    exact h1.symm.trans heq
  have hg_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hg_sub : (Nat.gcd d e).primeFactors ⊆ S := by
    intro p hp
    apply hSd
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 (Nat.gcd_dvd_left d e), by omega⟩
  have hg_prod : Nat.gcd d e = ∏ p ∈ S, p ^ (min (d.factorization p) (e.factorization p)) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : Nat.gcd d e ≠ 0)
    have hsub : (Nat.gcd d e).factorization.support ⊆ S := by
      intro p hp; apply hg_sub; rwa [Nat.support_factorization] at hp
    rw [Finsupp.prod] at h1
    have hfac : ∀ p ∈ S, (Nat.gcd d e).factorization p = min (d.factorization p) (e.factorization p) := by
      intro p _
      rw [Nat.factorization_gcd (by omega : d ≠ 0) (by omega : e ≠ 0)]
      rfl
    have heq : (∏ p ∈ (Nat.gcd d e).factorization.support, p ^ (Nat.gcd d e).factorization p) =
        ∏ p ∈ S, p ^ (Nat.gcd d e).factorization p :=
      Finset.prod_subset hsub fun p _ hp => by
        have : (Nat.gcd d e).factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [this]
    rw [← h1, heq]
    exact Finset.prod_congr rfl fun p hp => by rw [hfac p hp]
  have hd_cast : (d : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (d.factorization p) := by
    conv_lhs => rw [hd_prod]
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun p _ => Nat.cast_pow p _
  have he_cast : (e : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (e.factorization p) := by
    conv_lhs => rw [he_prod]
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun p _ => Nat.cast_pow p _
  have hg_cast : (Nat.gcd d e : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (min (d.factorization p) (e.factorization p)) := by
    conv_lhs => rw [hg_prod]
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun p _ => Nat.cast_pow p _
  rw [hd_cast, he_cast, hg_cast, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hSprime p hp).pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  set i := d.factorization p
  set j := e.factorization p
  rw [← pow_mul, mul_comm (min i j) 2, ← pow_add, inv_pow]
  rw [show i + j = 2 * min i j + Int.natAbs ((i : ℤ) - (j : ℤ)) by omega, pow_add]
  field_simp [pow_ne_zero _ hp_ne]

/-- Local Kac–Murdock–Szegő / Ornstein–Uhlenbeck matrix `R_n(r)_{i,j} = r^{|i-j|}` on `Fin (n + 1)`. -/
def kmsMatrix (n : ℕ) (r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => r ^ (Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Exact tridiagonal inverse `T_n(r)` of `kmsMatrix n r` for `n ≥ 1` and `r² ≠ 1`. -/
noncomputable def kmsInvMatrix (n : ℕ) (r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    (1 - r ^ 2)⁻¹ *
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) = n then 1 else 1 + r ^ 2
      else if Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 then -r
      else 0

/-- The inverse matrix `kmsInvMatrix` is strictly tridiagonal. -/
theorem kmsInvMatrix_tridiagonal (n : ℕ) (r : ℝ) (i j : Fin (n + 1))
    (h : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    kmsInvMatrix n r i j = 0 := by
  unfold kmsInvMatrix
  have hne : i ≠ j := by intro heq; subst heq; simp at h
  have hne1 : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 1 := by omega
  simp [hne, hne1]

/-- Exact symmetry of `kmsMatrix`. -/
theorem kmsMatrix_isSymm (n : ℕ) (r : ℝ) : (kmsMatrix n r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, kmsMatrix]
  congr 1
  omega

/-- Exact symmetry of `kmsInvMatrix`. -/
theorem kmsInvMatrix_isSymm (n : ℕ) (r : ℝ) : (kmsInvMatrix n r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, kmsInvMatrix]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hdist : Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
    simp [hij, hji, hdist]

/-- Helper: right-multiplication identity `(R_n(r) * T_n(r))_{i,j} = δ_{i,j}` for `n ≥ 1`, `r² ≠ 1`. -/
theorem kmsMatrix_mul_kmsInvMatrix {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ^ 2 ≠ 1) :
    kmsMatrix n r * kmsInvMatrix n r = 1 := by
  have hden : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpull : (∑ k : Fin (n + 1), kmsMatrix n r i k * kmsInvMatrix n r k j) =
      (1 - r ^ 2)⁻¹ * ∑ k : Fin (n + 1), kmsMatrix n r i k *
        (if k = j then (if (k : ℕ) = 0 ∨ (k : ℕ) = n then 1 else 1 + r ^ 2)
         else if Int.natAbs ((k : ℤ) - (j : ℤ)) = 1 then -r else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by unfold kmsInvMatrix; ring
  rw [hpull]
  have hsum_eval : (∑ k : Fin (n + 1), kmsMatrix n r i k *
        (if k = j then (if (k : ℕ) = 0 ∨ (k : ℕ) = n then 1 else 1 + r ^ 2)
         else if Int.natAbs ((k : ℤ) - (j : ℤ)) = 1 then -r else 0)) =
      if i = j then 1 - r ^ 2 else 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · let j1 : Fin (n + 1) := ⟨1, by omega⟩
      have hne01 : j ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
      have honly : ∀ k : Fin (n + 1), k ≠ j → k ≠ j1 →
          kmsMatrix n r i k *
            (if k = j then (if (k : ℕ) = 0 ∨ (k : ℕ) = n then 1 else 1 + r ^ 2)
             else if Int.natAbs ((k : ℤ) - (j : ℤ)) = 1 then -r else 0) = 0 := by
        intro k hkj hkj1
        have hdist : Int.natAbs ((k : ℤ) - (j : ℤ)) ≠ 1 := by
          have hk1 : (k : ℕ) ≠ 1 := fun h => hkj1 (Fin.ext h)
          omega
        simp [hkj, hdist]
      rw [← Finset.sum_subset (s₁ := {j, j1}) (Finset.subset_univ _)
        (fun k _ hk => honly k (by simp_all) (by simp_all))]
      rw [Finset.sum_pair hne01]
      have hd1' : Int.natAbs ((j1 : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by dsimp [j1]
      simp only [↓reduceIte, hj0, true_or, mul_one, hne01.symm, kmsMatrix, hd1']
      by_cases hij : i = j
      · subst hij; dsimp [j1]; rw [hj0]; simp; ring
      · rw [ite_eq_right hij]
        have hi_pos : 1 ≤ (i : ℕ) := by have : (i : ℕ) ≠ 0 := fun h => hij (Fin.ext (h.trans hj0.symm)); omega
        have he1 : Int.natAbs ((i : ℤ) - ((0 : ℕ) : ℤ)) = Int.natAbs ((i : ℤ) - (j1 : ℤ)) + 1 := by
          dsimp [j1]; omega
        rw [he1, pow_succ]; ring
    · by_cases hjn : (j : ℕ) = n
      · let jm : Fin (n + 1) := ⟨n - 1, by omega⟩
        have hne_nm : j ≠ jm := fun h => by have := congrArg Fin.val h; dsimp [jm] at this; omega
        have honly : ∀ k : Fin (n + 1), k ≠ j → k ≠ jm →
            kmsMatrix n r i k *
              (if k = j then (if (k : ℕ) = 0 ∨ (k : ℕ) = n then 1 else 1 + r ^ 2)
               else if Int.natAbs ((k : ℤ) - (j : ℤ)) = 1 then -r else 0) = 0 := by
          intro k hkj hkjm
          have hdist : Int.natAbs ((k : ℤ) - (j : ℤ)) ≠ 1 := by
            have hk_lt : (k : ℕ) < n + 1 := k.isLt
            have hk_ne : (k : ℕ) ≠ n - 1 := fun h => hkjm (Fin.ext h)
            have hk_nej : (k : ℕ) ≠ n := fun h => hkj (Fin.ext (h.trans hjn.symm))
            omega
          simp [hkj, hdist]
        rw [← Finset.sum_subset (s₁ := {j, jm}) (Finset.subset_univ _)
          (fun k _ hk => honly k (by simp_all) (by simp_all))]
        rw [Finset.sum_pair hne_nm]
        have hdm' : Int.natAbs ((jm : ℤ) - (n : ℤ)) = 1 := by dsimp [jm]; omega
        simp only [↓reduceIte, hjn, or_true, mul_one, hne_nm.symm, kmsMatrix, hdm']
        by_cases hij : i = j
        · subst hij; dsimp [jm]; rw [hjn]
          have hrev : Int.natAbs ((n : ℤ) - ((n - 1 : ℕ) : ℤ)) = 1 := by omega
          simp [hrev]; ring
        · rw [ite_eq_right hij]
          have hi_lt : (i : ℕ) < n := by
            have h1 := i.isLt
            have h2 : (i : ℕ) ≠ n := fun h => hij (Fin.ext (h.trans hjn.symm))
            omega
          have he1 : Int.natAbs ((i : ℤ) - (n : ℤ)) = Int.natAbs ((i : ℤ) - (jm : ℤ)) + 1 := by
            dsimp [jm]; omega
          rw [he1, pow_succ]; ring
      · have hj_gt : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have hj_lt : (j : ℕ) < n := by have := j.isLt; omega
        let jm : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
        let jp : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
        have hne_jm : jm ≠ j := fun h => by have := congrArg Fin.val h; dsimp [jm] at this; omega
        have hne_jp : jp ≠ j := fun h => by have := congrArg Fin.val h; dsimp [jp] at this; omega
        have hne_mp : jm ≠ jp := fun h => by have := congrArg Fin.val h; dsimp [jm, jp] at this; omega
        have honly : ∀ k : Fin (n + 1), k ≠ jm → k ≠ j → k ≠ jp →
            kmsMatrix n r i k *
              (if k = j then (if (k : ℕ) = 0 ∨ (k : ℕ) = n then 1 else 1 + r ^ 2)
               else if Int.natAbs ((k : ℤ) - (j : ℤ)) = 1 then -r else 0) = 0 := by
          intro k hkm hkj hkp
          have hdist : Int.natAbs ((k : ℤ) - (j : ℤ)) ≠ 1 := by
            have hk_ne_m : (k : ℕ) ≠ (j : ℕ) - 1 := fun h => hkm (Fin.ext h)
            have hk_ne_p : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hkp (Fin.ext h)
            omega
          simp [hkj, hdist]
        rw [← Finset.sum_subset (s₁ := {jm, j, jp}) (Finset.subset_univ _)
          (fun k _ hk => honly k (by simp_all) (by simp_all) (by simp_all))]
        rw [Finset.sum_insert (by simp [hne_jm, hne_mp]), Finset.sum_pair hne_jp.symm]
        have hdm : Int.natAbs ((jm : ℤ) - (j : ℤ)) = 1 := by dsimp [jm]; omega
        have hdp : Int.natAbs ((jp : ℤ) - (j : ℤ)) = 1 := by dsimp [jp]; omega
        simp only [hne_jm, ↓reduceIte, hdm, hjn, hj0, or_self, hne_jp, hdp, kmsMatrix]
        by_cases hij : i = j
        · subst hij
          have h1 : Int.natAbs ((i : ℤ) - (jm : ℤ)) = 1 := by dsimp [jm]; omega
          have h2 : Int.natAbs ((i : ℤ) - (jp : ℤ)) = 1 := by dsimp [jp]; omega
          simp [h1, h2]; ring
        · rw [ite_eq_right hij]
          by_cases hile : (i : ℕ) < (j : ℕ)
          · have he_j : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((i : ℤ) - (jm : ℤ)) + 1 := by
              dsimp [jm]; omega
            have he_p : Int.natAbs ((i : ℤ) - (jp : ℤ)) = Int.natAbs ((i : ℤ) - (jm : ℤ)) + 2 := by
              dsimp [jm, jp]; omega
            rw [he_j, he_p, pow_succ, pow_add]; ring
          · have higt : (j : ℕ) < (i : ℕ) := by
              have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
              omega
            have he_j : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((i : ℤ) - (jp : ℤ)) + 1 := by
              dsimp [jp]; omega
            have he_m : Int.natAbs ((i : ℤ) - (jm : ℤ)) = Int.natAbs ((i : ℤ) - (jp : ℤ)) + 2 := by
              dsimp [jm, jp]; omega
            rw [he_j, he_m, pow_succ, pow_add]; ring
  rw [hsum_eval]
  split_ifs <;> simp [inv_mul_cancel₀ hden]

/-- Left-multiplication identity `T_n(r) * R_n(r) = 1` by symmetry. -/
theorem kmsInvMatrix_mul_kmsMatrix {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ^ 2 ≠ 1) :
    kmsInvMatrix n r * kmsMatrix n r = 1 := by
  have h := congrArg Matrix.transpose (kmsMatrix_mul_kmsInvMatrix hn hr)
  rw [Matrix.transpose_mul, Matrix.transpose_one, (kmsInvMatrix_isSymm n r).eq,
    (kmsMatrix_isSymm n r).eq] at h
  exact h

/-- Explicit `4 × 4` tridiagonal inverse matching `n = 3`. -/
theorem kmsInvMatrix_four_eq (r : ℝ) :
    kmsInvMatrix 3 r = (1 - r ^ 2)⁻¹ • !![
      1, -r, 0, 0;
      -r, 1 + r ^ 2, -r, 0;
      0, -r, 1 + r ^ 2, -r;
      0, 0, -r, 1
    ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kmsInvMatrix, Matrix.smul_apply]

/-- Finite prime-exponent grid indexed by `∀ p : S, Fin (m p + 1)`. -/
abbrev PrimeGrid (S : Finset ℕ) (m : ℕ → ℕ) := (p : S) → Fin (m p.1 + 1)

/-- Kronecker product kernel `∏_{p ∈ S} (1/p)^{|i_p - j_p|}` on a finite prime-exponent grid. -/
noncomputable def primeGridKernel (S : Finset ℕ) (m : ℕ → ℕ) :
    Matrix (PrimeGrid S m) (PrimeGrid S m) ℝ :=
  fun i j => ∏ p : S, kmsMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) (j p)

/-- Kronecker product of local tridiagonal inverses on the same finite prime-exponent grid. -/
noncomputable def primeGridInv (S : Finset ℕ) (m : ℕ → ℕ) :
    Matrix (PrimeGrid S m) (PrimeGrid S m) ℝ :=
  fun i j => ∏ p : S, kmsInvMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) (j p)

/-- Decode a prime-exponent grid point into its positive integer `∏_{p ∈ S} p^{i_p}`. -/
def decodeGrid {S : Finset ℕ} {m : ℕ → ℕ} (i : PrimeGrid S m) : ℕ :=
  ∏ p : S, p.1 ^ (i p : ℕ)

/-- Factorization of `decodeGrid i` recovers the exact exponent `i p` at every `p ∈ S`. -/
theorem decodeGrid_factorization {S : Finset ℕ} {m : ℕ → ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (i : PrimeGrid S m) (q : S) :
    (decodeGrid i).factorization q.1 = (i q : ℕ) := by
  unfold decodeGrid
  have hne : ∀ p ∈ (Finset.univ : Finset S), p.1 ^ (i p : ℕ) ≠ 0 :=
    fun p _ => pow_ne_zero _ (hSprime p.1 p.2).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ p : S, (p.1 ^ (i p : ℕ)).factorization q.1 = if p = q then (i q : ℕ) else 0 := by
    intro p
    rw [Nat.Prime.factorization_pow (hSprime p.1 p.2), Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hval : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      simp [hpq, hval]
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  simp

/-- Exact identification: `primeGridKernel` equals `12 * G(d, e)` on decoded grid points. -/
theorem primeGridKernel_eq_sawtooth_gram {S : Finset ℕ} {m : ℕ → ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (i j : PrimeGrid S m) :
    primeGridKernel S m i j =
      12 * ((Nat.gcd (decodeGrid i) (decodeGrid j) : ℝ) ^ 2 /
        (12 * (decodeGrid i : ℝ) * (decodeGrid j : ℝ))) := by
  have hd_pos : 1 ≤ decodeGrid i :=
    Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (hSprime p.1 p.2).pos
  have he_pos : 1 ≤ decodeGrid j :=
    Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (hSprime p.1 p.2).pos
  have hsub : ∀ k : PrimeGrid S m, (decodeGrid k).primeFactors ⊆ S := by
    intro k p hp
    rw [Nat.mem_primeFactors] at hp
    have hdvd : p ∣ ∏ q : S, q.1 ^ (k q : ℕ) := hp.2.1
    obtain ⟨q, _, hqp⟩ := (Prime.dvd_finsetProd_iff hp.1.prime _).mp hdvd
    have heq : p = q.1 := (Nat.prime_dvd_prime_iff_eq hp.1 (hSprime q.1 q.2)).mp (hp.1.dvd_of_dvd_pow hqp)
    exact heq ▸ q.2
  have hsimp : 12 * ((Nat.gcd (decodeGrid i) (decodeGrid j) : ℝ) ^ 2 /
      (12 * (decodeGrid i : ℝ) * (decodeGrid j : ℝ))) =
      (Nat.gcd (decodeGrid i) (decodeGrid j) : ℝ) ^ 2 / ((decodeGrid i : ℝ) * (decodeGrid j : ℝ)) := by
    ring
  rw [hsimp, twelve_mul_sawtooth_gram_eq_prod_prime hd_pos he_pos S (hsub i) (hsub j) hSprime]
  unfold primeGridKernel kmsMatrix
  rw [← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [decodeGrid_factorization hSprime i p, decodeGrid_factorization hSprime j p]

/-- Exact Kronecker right inverse: `primeGridKernel * primeGridInv = 1`. -/
theorem primeGridKernel_mul_primeGridInv {S : Finset ℕ} {m : ℕ → ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hm : ∀ p ∈ S, 1 ≤ m p) :
    primeGridKernel S m * primeGridInv S m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdist :
      (∑ k : PrimeGrid S m, primeGridKernel S m i k * primeGridInv S m k j) =
      ∏ p : S, ∑ kp : Fin (m p.1 + 1),
        kmsMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) kp *
        kmsInvMatrix (m p.1) ((p.1 : ℝ)⁻¹) kp (j p) := by
    have hprod_mul : ∀ k : PrimeGrid S m,
        primeGridKernel S m i k * primeGridInv S m k j =
        ∏ p : S, (kmsMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) (k p) *
          kmsInvMatrix (m p.1) ((p.1 : ℝ)⁻¹) (k p) (j p)) := fun k => by
      unfold primeGridKernel primeGridInv; rw [← Finset.prod_mul_distrib]
    simp_rw [hprod_mul]
    exact (Fintype.prod_sum fun (p : S) (kp : Fin (m p.1 + 1)) =>
      kmsMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) kp *
      kmsInvMatrix (m p.1) ((p.1 : ℝ)⁻¹) kp (j p)).symm
  rw [hdist]
  have hlocal : ∀ p : S,
      (∑ kp : Fin (m p.1 + 1),
        kmsMatrix (m p.1) ((p.1 : ℝ)⁻¹) (i p) kp *
        kmsInvMatrix (m p.1) ((p.1 : ℝ)⁻¹) kp (j p)) = if i p = j p then 1 else 0 := by
    intro p
    have hr : ((p.1 : ℝ)⁻¹) ^ 2 ≠ 1 := by
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hSprime p.1 p.2).two_le
      have hpos : (0 : ℝ) < (p.1 : ℝ) := by linarith
      have hinv : (p.1 : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp2
      have hsq : ((p.1 : ℝ)⁻¹) ^ 2 < 1 := by nlinarith [inv_pos.mpr hpos]
      exact hsq.ne
    have hmat := congrFun (congrFun (kmsMatrix_mul_kmsInvMatrix (hm p.1 p.2) hr) (i p)) (j p)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmat
  simp_rw [hlocal]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    have hex : ∃ p : S, i p ≠ j p := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    rcases hex with ⟨p₀, hp₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

/-- Exact Kronecker left inverse: `primeGridInv * primeGridKernel = 1`. -/
theorem primeGridInv_mul_primeGridKernel {S : Finset ℕ} {m : ℕ → ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hm : ∀ p ∈ S, 1 ≤ m p) :
    primeGridInv S m * primeGridKernel S m = 1 := by
  have h := congrArg Matrix.transpose (primeGridKernel_mul_primeGridInv hSprime hm)
  have hsymK : (primeGridKernel S m).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, primeGridKernel]
    exact Finset.prod_congr rfl fun p _ => by
      have := congrFun (congrFun (kmsMatrix_isSymm (m p.1) ((p.1 : ℝ)⁻¹)).eq (i p)) (j p)
      simpa [Matrix.transpose_apply] using this
  have hsymI : (primeGridInv S m).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, primeGridInv]
    exact Finset.prod_congr rfl fun p _ => by
      have := congrFun (congrFun (kmsInvMatrix_isSymm (m p.1) ((p.1 : ℝ)⁻¹)).eq (i p)) (j p)
      simpa [Matrix.transpose_apply] using this
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymI.eq, hsymK.eq] at h
  exact h

end CasuCasu.PrimeTensorGreenOperator
