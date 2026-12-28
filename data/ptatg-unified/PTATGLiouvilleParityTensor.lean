import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# PTATG Liouville Product Grouping & Prime-Tensor Parity Triads

Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation).
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: formalization in Lean 4.35.0-rc4 + Mathlib.

Proves unconditionally over Mathlib's `ArithmeticFunction.moebius` and
`ArithmeticFunction.cardFactors`:
1. `liouville_mul`, `liouville_prime_pow`, `liouville_prod_prime_pow`
2. `moebius_mul_eq_sq_mul_liouville`:
     `μ(d) * μ(e) = μ(d)^2 * μ(e)^2 * λ(d * e)` for ALL `d, e : ℕ` (incl. `gcd(d,e) > 1`)
3. `pairMult_nonneg`, `core_pair_sum_eq_liouville_product_sum`
4. `pairMult_eq_zero_of_three_le_factorization`, `pairMult_mul_prime_cube_eq_zero`
5. `liouville_prime_triad_grouping` (local factor `(1, -1/p, 1/p^2)`) &
   `liouville_parity_triad_p2` (exact `p = 2` triad `(1, -1/2, 1/4)`)
6. `liouville_finset_primes_tensor_grouping` (finite prime set `P`, `⊗_{p∈P} (1, -p⁻¹, p⁻²)`)
7. `prime_triad_majorant_le_L0` & `finset_primes_majorant_le_L0`

Note: `pairMult S n` couples prime directions via factor cutoffs and rational-direction
constraints and is NOT replaced by an uncoupled Euler product. These identities preserve
`S_X` identically; they do not prove the open standalone hypothesis `hprod`
(Casu-Casu PTATG RH remains strictly open, separate from the compiled hybrid proof 55e7c15).
-/

namespace PTATGLiouvilleParityTensor

open scoped BigOperators
open ArithmeticFunction

/-- Liouville function `λ(n) = (-1)^Ω(n)` via Mathlib's `ArithmeticFunction.cardFactors`. -/
def liouville (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ cardFactors n

/-- Product multiplicity `D_S(n) = ∑_{de = n, (d,e) ∈ S} μ(d)^2 μ(e)^2`. -/
def pairMult (S : Finset (ℕ × ℕ)) (n : ℕ) : ℝ :=
  ∑ x ∈ S.filter (fun x => x.1 * x.2 = n),
    ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2)

/-- Complete multiplicativity of Liouville on nonzero naturals. -/
theorem liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  unfold liouville
  rw [cardFactors_mul ha hb, pow_add]

/-- Value of Liouville on prime powers: `λ(p^j) = (-1)^j`. -/
theorem liouville_prime_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    liouville (p ^ j) = (-1 : ℤ) ^ j := by
  unfold liouville
  rw [cardFactors_pow, cardFactors_apply_prime hp, mul_one]

/-- Value of Liouville on a finite product of prime powers. -/
theorem liouville_prod_prime_pow {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (fp : ι → ℕ) (hP : ∀ i ∈ P, Nat.Prime (fp i)) (j : ι → ℕ) :
    liouville (∏ i ∈ P, fp i ^ j i) = (-1 : ℤ) ^ (∑ i ∈ P, j i) := by
  induction P using Finset.induction with
  | empty =>
    simp [liouville, cardFactors_one]
  | @insert a s ha ih =>
    have hpa : Nat.Prime (fp a) := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ i ∈ s, Nat.Prime (fp i) := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hne_a : fp a ^ j a ≠ 0 := pow_ne_zero _ hpa.ne_zero
    have hne_s : ∏ i ∈ s, fp i ^ j i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hsP i hi).ne_zero
    rw [Finset.prod_insert ha, Finset.sum_insert ha, liouville_mul hne_a hne_s,
      liouville_prime_pow hpa, ih hsP, pow_add]

/-- Exact pointwise Möbius–Liouville identity for ALL `d, e : ℕ` (including `gcd(d, e) > 1`
and zero/non-squarefree inputs). -/
theorem moebius_mul_eq_sq_mul_liouville (d e : ℕ) :
    moebius d * moebius e = moebius d ^ 2 * moebius e ^ 2 * liouville (d * e) := by
  by_cases hd : Squarefree d
  · by_cases he : Squarefree e
    · have hne_d : d ≠ 0 := hd.ne_zero
      have hne_e : e ≠ 0 := he.ne_zero
      have hmd : moebius d = (-1 : ℤ) ^ cardFactors d := moebius_apply_of_squarefree hd
      have hme : moebius e = (-1 : ℤ) ^ cardFactors e := moebius_apply_of_squarefree he
      have hsq_d : moebius d ^ 2 = 1 := by
        rw [hmd, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hsq_e : moebius e ^ 2 = 1 := by
        rw [hme, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq_d, hsq_e, one_mul, one_mul, hmd, hme, liouville, cardFactors_mul hne_d hne_e, pow_add]
    · simp [moebius_eq_zero_of_not_squarefree he]
  · simp [moebius_eq_zero_of_not_squarefree hd]

/-- Nonnegativity of product multiplicity `D_S(n)`. -/
theorem pairMult_nonneg (S : Finset (ℕ × ℕ)) (n : ℕ) :
    0 ≤ pairMult S n := by
  unfold pairMult
  exact Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact vanishing of `pairMult S n` when `n` lies outside all products `d * e` in `S`. -/
theorem pairMult_eq_zero_of_forall_ne (S : Finset (ℕ × ℕ)) (n : ℕ)
    (h : ∀ x ∈ S, x.1 * x.2 ≠ n) :
    pairMult S n = 0 := by
  unfold pairMult
  have hemp : S.filter (fun x => x.1 * x.2 = n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact h
  rw [hemp, Finset.sum_empty]

/-- Exact fiberwise Liouville product grouping of the core pair sum. -/
theorem core_pair_sum_eq_liouville_product_sum (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    ∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2) =
    ∑ n ∈ Finset.Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n := by
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Finset.Icc 1 N := fun x hx =>
    Finset.mem_Icc.mpr ⟨Nat.mul_pos (hpos x hx).1 (hpos x hx).2, hN x hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n _hn
  unfold pairMult
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hprod : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
  have hmu : (moebius x.1 : ℝ) * (moebius x.2 : ℝ) =
      (moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2 * (liouville (x.1 * x.2) : ℝ) := by
    exact_mod_cast moebius_mul_eq_sq_mul_liouville x.1 x.2
  rw [hmu, hprod]
  ring

/-- Any prime dividing `n` to exponent at least `3` kills `pairMult S n`, because
squarefree factors `d, e` satisfy `v_p(d) ≤ 1` and `v_p(e) ≤ 1`. -/
theorem pairMult_eq_zero_of_three_le_factorization (S : Finset (ℕ × ℕ)) {p n : ℕ}
    (_hp : Nat.Prime p) (h3 : 3 ≤ n.factorization p) :
    pairMult S n = 0 := by
  unfold pairMult
  apply Finset.sum_eq_zero
  intro x hx
  have hprod : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
  by_cases hd : Squarefree x.1
  · by_cases he : Squarefree x.2
    · have h1 : x.1.factorization p ≤ 1 := hd.natFactorization_le_one p
      have h2 : x.2.factorization p ≤ 1 := he.natFactorization_le_one p
      have hmul : (x.1 * x.2).factorization p = x.1.factorization p + x.2.factorization p := by
        rw [Nat.factorization_mul hd.ne_zero he.ne_zero, Finsupp.add_apply]
      rw [hprod] at hmul
      omega
    · simp [moebius_eq_zero_of_not_squarefree he]
  · simp [moebius_eq_zero_of_not_squarefree hd]

/-- Corollary: `D_S(p^3 * m) = 0` for every prime `p` and every `m : ℕ`. -/
theorem pairMult_mul_prime_cube_eq_zero (S : Finset (ℕ × ℕ)) {p : ℕ}
    (hp : Nat.Prime p) (m : ℕ) :
    pairMult S (p ^ 3 * m) = 0 := by
  by_cases hm : m = 0
  · subst hm
    unfold pairMult
    apply Finset.sum_eq_zero
    intro x hx
    have hprod : x.1 * x.2 = 0 := by simpa using (Finset.mem_filter.mp hx).2
    rcases mul_eq_zero.mp hprod with h1 | h2
    · simp [h1, moebius_eq_zero_of_not_squarefree (by simp : ¬Squarefree 0)]
    · simp [h2, moebius_eq_zero_of_not_squarefree (by simp : ¬Squarefree 0)]
  · apply pairMult_eq_zero_of_three_le_factorization S hp
    rw [Nat.factorization_mul (pow_ne_zero 3 hp.ne_zero) hm, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same]
    omega

/-- Exact single-prime `(1, -1/p, 1/p^2)` triad grouping on the core pair sum. -/
theorem liouville_prime_triad_grouping (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) {p : ℕ}
    (hp : Nat.Prime p) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    ∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2) =
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
      ((liouville m : ℝ) / (m : ℝ)) *
        ∑ j ∈ Finset.range 3,
          (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m) := by
  rw [core_pair_sum_eq_liouville_product_sum S K N hpos hN]
  let f : ℕ → ℝ := fun n => ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n
  have hRHS_eq :
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        ((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m) =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        ∑ j ∈ Finset.range 3, f (p ^ j * m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only [f]
    have hli : (liouville (p ^ j * m) : ℝ) = (-1 : ℝ) ^ j * (liouville m : ℝ) := by
      have hz := liouville_mul (pow_ne_zero j hp.ne_zero) hm_pos.ne'
      rw [liouville_prime_pow hp j] at hz
      exact_mod_cast hz
    rw [hli, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hRHS_eq]
  let T : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N).filter (fun m => ¬ p ∣ m)) ×ˢ (Finset.range 3)
  rw [← Finset.sum_product']
  symm
  have hzero_ext : ∀ n ∈ Finset.Icc 1 N, n.factorization p ≥ 3 → f n = 0 := by
    intro n _hn h3
    dsimp only [f]
    rw [pairMult_eq_zero_of_three_le_factorization S hp h3]
    ring
  let g : ℕ × ℕ → ℕ := fun mj => p ^ mj.2 * mj.1
  let T' : Finset (ℕ × ℕ) := T.filter (fun mj => p ^ mj.2 * mj.1 ≤ N)
  have hsum_T : ∑ mj ∈ T, f (g mj) = ∑ mj ∈ T', f (g mj) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro mj hmj hnot
    have hgt : N < p ^ mj.2 * mj.1 := by
      simp only [Finset.mem_filter, hmj, true_and, not_le] at hnot
      exact hnot
    dsimp only [f, g]
    rw [pairMult_eq_zero_of_forall_ne S (p ^ mj.2 * mj.1)
      (fun x hx heq => by have := hN x hx; omega)]
    ring
  rw [hsum_T]
  let I_lt3 : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n.factorization p < 3)
  have hsum_N : ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ I_lt3, f n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hge : 3 ≤ n.factorization p := by
      simp only [Finset.mem_filter, hn, true_and, not_lt] at hnot
      exact hnot
    exact hzero_ext n hn hge
  rw [hsum_N]
  apply Finset.sum_bij (fun mj _ => p ^ mj.2 * mj.1)
  · intro mj hmj
    have hle : p ^ mj.2 * mj.1 ≤ N := (Finset.mem_filter.mp hmj).2
    have hmemT := (Finset.mem_filter.mp hmj).1
    have hmemM := (Finset.mem_product.mp hmemT).1
    have hmemJ := (Finset.mem_product.mp hmemT).2
    have hm_pos : 0 < mj.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemM).1).1
    have hndvd : ¬ p ∣ mj.1 := (Finset.mem_filter.mp hmemM).2
    have hj_lt : mj.2 < 3 := Finset.mem_range.mp hmemJ
    have hpos_prod : 1 ≤ p ^ mj.2 * mj.1 :=
      Nat.mul_pos (Nat.pow_pos hp.pos) hm_pos
    have hfac : (p ^ mj.2 * mj.1).factorization p = mj.2 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm_pos.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_prod, hle⟩, by omega⟩
  · intro a ha b hb hab
    have haT := (Finset.mem_filter.mp ha).1
    have hbT := (Finset.mem_filter.mp hb).1
    have haM := (Finset.mem_product.mp haT).1
    have hbM := (Finset.mem_product.mp hbT).1
    have ha_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1).1
    have hb_pos : 0 < b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbM).1).1
    have ha_ndvd : ¬ p ∣ a.1 := (Finset.mem_filter.mp haM).2
    have hb_ndvd : ¬ p ∣ b.1 := (Finset.mem_filter.mp hbM).2
    have hfa : (p ^ a.2 * a.1).factorization p = a.2 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha_pos.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd ha_ndvd, add_zero]
    have hfb : (p ^ b.2 * b.1).factorization p = b.2 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb_pos.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hb_ndvd, add_zero]
    have h2 : a.2 = b.2 := by rw [← hfa, hab, hfb]
    have h1 : a.1 = b.1 := by
      rw [h2] at hab
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hab
    exact Prod.ext h1 h2
  · intro n hn
    have hn_Icc := (Finset.mem_filter.mp hn).1
    have hn_lt := (Finset.mem_filter.mp hn).2
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_Icc).2
    let j := n.factorization p
    let m := n / p ^ j
    have hmul : p ^ j * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm_pos : 0 < m := by
      by_contra h0
      push Not at h0
      have : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hmul
      omega
    have hm_le : m ≤ N := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ p ^ j * m := Nat.mul_le_mul_right m (Nat.one_le_pow _ _ hp.pos)
        _ = n := hmul
        _ ≤ N := hn_le
    have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_pos.ne'
    refine ⟨(m, j), ?_, hmul⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hndvd⟩
    · exact Finset.mem_range.mpr hn_lt
    · rw [hmul]; exact hn_le
  · intro _mj _hmj; rfl

/-- Exact `p = 2` parity-triad grouping `(1, -1/2, 1/4)` on the core pair sum. -/
theorem liouville_parity_triad_p2 (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    ∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2) =
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ 2 ∣ m),
      ((liouville m : ℝ) / (m : ℝ)) *
        (pairMult S m * K m
          - (pairMult S (2 * m) / 2) * K (2 * m)
          + (pairMult S (4 * m) / 4) * K (4 * m)) := by
  rw [liouville_prime_triad_grouping S K Nat.prime_two N hpos hN]
  apply Finset.sum_congr rfl
  intro m _hm
  congr 1
  simp [Finset.sum_range_succ]
  ring

/-- Exact finite-prime-set tensor-factor grouping `⊗_{p∈P} (1, -p⁻¹, p⁻²)` on `S`. -/
theorem liouville_finset_primes_tensor_grouping (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    ∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2) =
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m),
      ((liouville m : ℝ) / (m : ℝ)) *
        ∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
          (((-1 : ℝ) ^ (∑ p : P, j p)) / ((∏ p : P, (p : ℕ) ^ j p : ℕ) : ℝ)) *
            pairMult S (m * ∏ p : P, (p : ℕ) ^ j p) * K (m * ∏ p : P, (p : ℕ) ^ j p) := by
  rw [core_pair_sum_eq_liouville_product_sum S K N hpos hN]
  let f : ℕ → ℝ := fun n => ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n
  let Mset : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)
  let Jset : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range 3)
  let qf : (P → ℕ) → ℕ := fun j => ∏ p : P, (p : ℕ) ^ j p
  have hqf_pos : ∀ j : P → ℕ, 0 < qf j := fun j =>
    Finset.prod_pos fun p _ => Nat.pow_pos (hP p.1 p.2).pos
  have hRHS_eq :
      ∑ m ∈ Mset, ((liouville m : ℝ) / (m : ℝ)) *
        ∑ j ∈ Jset,
          (((-1 : ℝ) ^ (∑ p : P, j p)) / ((qf j : ℕ) : ℝ)) *
            pairMult S (m * qf j) * K (m * qf j) =
      ∑ mj ∈ Mset ×ˢ Jset, f (mj.1 * qf mj.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only [f]
    have hli_q : liouville (qf j) = (-1 : ℤ) ^ (∑ p : P, j p) :=
      liouville_prod_prime_pow Finset.univ (fun p : P => (p : ℕ)) (fun p _ => hP p.1 p.2) j
    have hli : (liouville (m * qf j) : ℝ) =
        (liouville m : ℝ) * (-1 : ℝ) ^ (∑ p : P, j p) := by
      have hz := liouville_mul hm_pos.ne' (hqf_pos j).ne'
      rw [hli_q] at hz
      exact_mod_cast hz
    rw [hli, Nat.cast_mul]
    ring
  rw [hRHS_eq]
  symm
  let T' : Finset (ℕ × (P → ℕ)) := (Mset ×ˢ Jset).filter (fun mj => mj.1 * qf mj.2 ≤ N)
  have hsum_T : ∑ mj ∈ Mset ×ˢ Jset, f (mj.1 * qf mj.2) = ∑ mj ∈ T', f (mj.1 * qf mj.2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro mj hmj hnot
    have hgt : N < mj.1 * qf mj.2 := by
      simp only [Finset.mem_filter, hmj, true_and, not_le] at hnot
      exact hnot
    dsimp only [f]
    rw [pairMult_eq_zero_of_forall_ne S (mj.1 * qf mj.2)
      (fun x hx heq => by have := hN x hx; omega)]
    ring
  rw [hsum_T]
  let I_lt3 : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, n.factorization p < 3)
  have hsum_N : ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ I_lt3, f n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    simp only [Finset.mem_filter, hn, true_and, not_forall, not_lt] at hnot
    rcases hnot with ⟨p, hpP, h3⟩
    dsimp only [f]
    rw [pairMult_eq_zero_of_three_le_factorization S (hP p hpP) h3]
    ring
  rw [hsum_N]
  have hfac_qf : ∀ (j : P → ℕ) (r : P), (qf j).factorization (r : ℕ) = j r := by
    intro j r
    dsimp only [qf]
    rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero)]
    rw [Finset.sum_eq_single r]
    · rw [(hP r.1 r.2).factorization_pow, Finsupp.single_eq_same]
    · intro p _ hpr
      rw [(hP p.1 p.2).factorization_pow]
      have hne : (p : ℕ) ≠ (r : ℕ) := fun h => hpr (Subtype.ext h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hfac_mul : ∀ (m : ℕ) (hm_pos : 0 < m) (hm_ndvd : ∀ p ∈ P, ¬ p ∣ m)
      (j : P → ℕ) (r : P), (m * qf j).factorization (r : ℕ) = j r := by
    intro m hm_pos hm_ndvd j r
    rw [Nat.factorization_mul hm_pos.ne' (hqf_pos j).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hm_ndvd r.1 r.2), zero_add, hfac_qf j r]
  apply Finset.sum_bij (fun mj _ => mj.1 * qf mj.2)
  · intro mj hmj
    have hle : mj.1 * qf mj.2 ≤ N := (Finset.mem_filter.mp hmj).2
    have hmemMJ := (Finset.mem_filter.mp hmj).1
    have hmemM := (Finset.mem_product.mp hmemMJ).1
    have hmemJ := (Finset.mem_product.mp hmemMJ).2
    have hm_pos : 0 < mj.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemM).1).1
    have hm_ndvd : ∀ p ∈ P, ¬ p ∣ mj.1 := (Finset.mem_filter.mp hmemM).2
    have hpos_prod : 1 ≤ mj.1 * qf mj.2 := Nat.mul_pos hm_pos (hqf_pos mj.2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_prod, hle⟩, ?_⟩
    intro p hpP
    rw [hfac_mul mj.1 hm_pos hm_ndvd mj.2 ⟨p, hpP⟩]
    have := (Fintype.mem_piFinset.mp hmemJ) ⟨p, hpP⟩
    exact Finset.mem_range.mp this
  · intro a ha b hb hab
    have haMJ := (Finset.mem_filter.mp ha).1
    have hbMJ := (Finset.mem_filter.mp hb).1
    have haM := (Finset.mem_product.mp haMJ).1
    have hbM := (Finset.mem_product.mp hbMJ).1
    have ha_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1).1
    have hb_pos : 0 < b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbM).1).1
    have ha_ndvd : ∀ p ∈ P, ¬ p ∣ a.1 := (Finset.mem_filter.mp haM).2
    have hb_ndvd : ∀ p ∈ P, ¬ p ∣ b.1 := (Finset.mem_filter.mp hbM).2
    have h2 : a.2 = b.2 := by
      funext r
      rw [← hfac_mul a.1 ha_pos ha_ndvd a.2 r, hab, hfac_mul b.1 hb_pos hb_ndvd b.2 r]
    have h1 : a.1 = b.1 := by
      rw [h2] at hab
      exact Nat.eq_of_mul_eq_mul_right (hqf_pos b.2) hab
    exact Prod.ext h1 h2
  · intro n hn
    have hn_Icc := (Finset.mem_filter.mp hn).1
    have hn_lt := (Finset.mem_filter.mp hn).2
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_Icc).2
    let j : P → ℕ := fun p => n.factorization (p : ℕ)
    have hq_dvd : qf j ∣ n := by
      rw [← Nat.factorization_le_iff_dvd (hqf_pos j).ne' hn_pos.ne']
      intro r
      by_cases hr : r ∈ P
      · rw [hfac_qf j ⟨r, hr⟩]
      · dsimp only [qf]
        rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero)]
        have hzero : ∑ p : P, ((p : ℕ) ^ j p).factorization r = 0 := by
          apply Finset.sum_eq_zero
          intro p _
          rw [(hP p.1 p.2).factorization_pow]
          have hne : (p : ℕ) ≠ r := fun h => hr (h ▸ p.2)
          exact Finsupp.single_eq_of_ne hne.symm
        rw [hzero]
        exact Nat.zero_le _
    let m : ℕ := n / qf j
    have hmul : m * qf j = n := Nat.div_mul_cancel hq_dvd
    have hm_pos : 0 < m := by
      by_contra h0
      push Not at h0
      have : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, zero_mul] at hmul
      omega
    have hm_le : m ≤ N := by
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * qf j := Nat.mul_le_mul_left m (hqf_pos j)
        _ = n := hmul
        _ ≤ N := hn_le
    have hm_ndvd : ∀ p ∈ P, ¬ p ∣ m := by
      intro p hpP hdvd
      have hfm : 1 ≤ m.factorization p := by
        exact (hP p hpP).factorization_pos_of_dvd hm_pos.ne' hdvd
      have hfn : n.factorization p = m.factorization p + j ⟨p, hpP⟩ := by
        rw [← hmul, Nat.factorization_mul hm_pos.ne' (hqf_pos j).ne', Finsupp.add_apply,
          hfac_qf j ⟨p, hpP⟩]
      dsimp only [j] at hfn
      omega
    refine ⟨(m, j), ?_, hmul⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_ndvd⟩
    · exact Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr (hn_lt p.1 p.2)
    · rw [hmul]; exact hn_le
  · intro _mj _hmj; rfl

/-- Majorant monotonicity: the prime-triad grouped majorant `L_p` sandwiches the signed
core sum below the ungrouped product majorant `L_0`. -/
theorem abs_core_sum_le_prime_triad_majorant_le_L0 (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) {p : ℕ}
    (hp : Nat.Prime p) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m)| ∧
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m)| ≤
      ∑ n ∈ Finset.Icc 1 N, |((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n| := by
  let f : ℕ → ℝ := fun n => ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n
  have h1 :
      |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m)| := by
    rw [liouville_prime_triad_grouping S K hp N hpos hN]
    exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨h1, ?_⟩
  have hterm :
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m)| ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m),
        ∑ j ∈ Finset.range 3, |f (p ^ j * m)| := by
    apply Finset.sum_le_sum
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hinner :
        ((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Finset.range 3,
            (((-1 : ℝ) ^ j) / ((p : ℝ) ^ j)) * pairMult S (p ^ j * m) * K (p ^ j * m) =
        ∑ j ∈ Finset.range 3, f (p ^ j * m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      dsimp only [f]
      have hli : (liouville (p ^ j * m) : ℝ) = (-1 : ℝ) ^ j * (liouville m : ℝ) := by
        have hz := liouville_mul (pow_ne_zero j hp.ne_zero) hm_pos.ne'
        rw [liouville_prime_pow hp j] at hz
        exact_mod_cast hz
      rw [hli, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hinner]
    exact Finset.abs_sum_le_sum_abs _ _
  refine hterm.trans ?_
  let T : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N).filter (fun m => ¬ p ∣ m)) ×ˢ (Finset.range 3)
  rw [← Finset.sum_product']
  let T' : Finset (ℕ × ℕ) := T.filter (fun mj => p ^ mj.2 * mj.1 ≤ N)
  have hsum_T : ∑ mj ∈ T, |f (p ^ mj.2 * mj.1)| = ∑ mj ∈ T', |f (p ^ mj.2 * mj.1)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro mj hmj hnot
    have hgt : N < p ^ mj.2 * mj.1 := by
      simp only [Finset.mem_filter, hmj, true_and, not_le] at hnot
      exact hnot
    dsimp only [f]
    rw [pairMult_eq_zero_of_forall_ne S (p ^ mj.2 * mj.1)
      (fun x hx heq => by have := hN x hx; omega)]
    simp
  rw [hsum_T]
  let I_lt3 : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n.factorization p < 3)
  have hle_I : ∑ mj ∈ T', |f (p ^ mj.2 * mj.1)| = ∑ n ∈ I_lt3, |f n| := by
    apply Finset.sum_bij (fun mj _ => p ^ mj.2 * mj.1)
    · intro mj hmj
      have hle : p ^ mj.2 * mj.1 ≤ N := (Finset.mem_filter.mp hmj).2
      have hmemT := (Finset.mem_filter.mp hmj).1
      have hmemM := (Finset.mem_product.mp hmemT).1
      have hmemJ := (Finset.mem_product.mp hmemT).2
      have hm_pos : 0 < mj.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemM).1).1
      have hndvd : ¬ p ∣ mj.1 := (Finset.mem_filter.mp hmemM).2
      have hj_lt : mj.2 < 3 := Finset.mem_range.mp hmemJ
      have hfac : (p ^ mj.2 * mj.1).factorization p = mj.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hm_pos, hle⟩, by omega⟩
    · intro a ha b hb hab
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have haM := (Finset.mem_product.mp haT).1
      have hbM := (Finset.mem_product.mp hbT).1
      have ha_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1).1
      have hb_pos : 0 < b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbM).1).1
      have ha_ndvd : ¬ p ∣ a.1 := (Finset.mem_filter.mp haM).2
      have hb_ndvd : ¬ p ∣ b.1 := (Finset.mem_filter.mp hbM).2
      have hfa : (p ^ a.2 * a.1).factorization p = a.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd ha_ndvd, add_zero]
      have hfb : (p ^ b.2 * b.1).factorization p = b.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hb_ndvd, add_zero]
      have h2 : a.2 = b.2 := by rw [← hfa, hab, hfb]
      have h1 : a.1 = b.1 := by
        rw [h2] at hab
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hab
      exact Prod.ext h1 h2
    · intro n hn
      have hn_Icc := (Finset.mem_filter.mp hn).1
      have hn_lt := (Finset.mem_filter.mp hn).2
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_Icc).2
      let j := n.factorization p
      let m := n / p ^ j
      have hmul : p ^ j * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm_pos : 0 < m := by
        by_contra h0
        push Not at h0
        have : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hmul
        omega
      have hm_le : m ≤ N := by
        calc m = 1 * m := (one_mul m).symm
          _ ≤ p ^ j * m := Nat.mul_le_mul_right m (Nat.one_le_pow _ _ hp.pos)
          _ = n := hmul
          _ ≤ N := hn_le
      refine ⟨(m, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
            Nat.not_dvd_ordCompl hp hn_pos.ne'⟩,
          Finset.mem_range.mpr hn_lt⟩,
        by rw [hmul]; exact hn_le⟩, hmul⟩
    · intro _mj _hmj; rfl
  rw [hle_I]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Majorant monotonicity for any finite prime set `P`: the tensor-factor grouped majorant
`L_P` sandwiches `|S_X|` below the ungrouped product majorant `L_0`. -/
theorem abs_core_sum_le_finset_primes_majorant_le_L0 (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
            (((-1 : ℝ) ^ (∑ p : P, j p)) / ((∏ p : P, (p : ℕ) ^ j p : ℕ) : ℝ)) *
              pairMult S (m * ∏ p : P, (p : ℕ) ^ j p) * K (m * ∏ p : P, (p : ℕ) ^ j p)| ∧
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m),
        |((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
            (((-1 : ℝ) ^ (∑ p : P, j p)) / ((∏ p : P, (p : ℕ) ^ j p : ℕ) : ℝ)) *
              pairMult S (m * ∏ p : P, (p : ℕ) ^ j p) * K (m * ∏ p : P, (p : ℕ) ^ j p)| ≤
      ∑ n ∈ Finset.Icc 1 N, |((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n| := by
  let f : ℕ → ℝ := fun n => ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n
  let Mset : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)
  let Jset : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range 3)
  let qf : (P → ℕ) → ℕ := fun j => ∏ p : P, (p : ℕ) ^ j p
  have hqf_pos : ∀ j : P → ℕ, 0 < qf j := fun j =>
    Finset.prod_pos fun p _ => Nat.pow_pos (hP p.1 p.2).pos
  have h1 :
      |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| ≤
      ∑ m ∈ Mset, |((liouville m : ℝ) / (m : ℝ)) *
        ∑ j ∈ Jset, (((-1 : ℝ) ^ (∑ p : P, j p)) / ((qf j : ℕ) : ℝ)) *
          pairMult S (m * qf j) * K (m * qf j)| := by
    rw [liouville_finset_primes_tensor_grouping S K P hP N hpos hN]
    exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨h1, ?_⟩
  have hterm :
      ∑ m ∈ Mset, |((liouville m : ℝ) / (m : ℝ)) *
        ∑ j ∈ Jset, (((-1 : ℝ) ^ (∑ p : P, j p)) / ((qf j : ℕ) : ℝ)) *
          pairMult S (m * qf j) * K (m * qf j)| ≤
      ∑ m ∈ Mset, ∑ j ∈ Jset, |f (m * qf j)| := by
    apply Finset.sum_le_sum
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hinner :
        ((liouville m : ℝ) / (m : ℝ)) *
          ∑ j ∈ Jset, (((-1 : ℝ) ^ (∑ p : P, j p)) / ((qf j : ℕ) : ℝ)) *
            pairMult S (m * qf j) * K (m * qf j) =
        ∑ j ∈ Jset, f (m * qf j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      dsimp only [f]
      have hli_q : liouville (qf j) = (-1 : ℤ) ^ (∑ p : P, j p) :=
        liouville_prod_prime_pow Finset.univ (fun p : P => (p : ℕ)) (fun p _ => hP p.1 p.2) j
      have hli : (liouville (m * qf j) : ℝ) =
          (liouville m : ℝ) * (-1 : ℝ) ^ (∑ p : P, j p) := by
        have hz := liouville_mul hm_pos.ne' (hqf_pos j).ne'
        rw [hli_q] at hz
        exact_mod_cast hz
      rw [hli, Nat.cast_mul]
      ring
    rw [hinner]
    exact Finset.abs_sum_le_sum_abs _ _
  refine hterm.trans ?_
  rw [← Finset.sum_product']
  let T' : Finset (ℕ × (P → ℕ)) := (Mset ×ˢ Jset).filter (fun mj => mj.1 * qf mj.2 ≤ N)
  have hsum_T : ∑ mj ∈ Mset ×ˢ Jset, |f (mj.1 * qf mj.2)| = ∑ mj ∈ T', |f (mj.1 * qf mj.2)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro mj hmj hnot
    have hgt : N < mj.1 * qf mj.2 := by
      simp only [Finset.mem_filter, hmj, true_and, not_le] at hnot
      exact hnot
    dsimp only [f]
    rw [pairMult_eq_zero_of_forall_ne S (mj.1 * qf mj.2)
      (fun x hx heq => by have := hN x hx; omega)]
    simp
  rw [hsum_T]
  let I_lt3 : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, n.factorization p < 3)
  have hfac_qf : ∀ (j : P → ℕ) (r : P), (qf j).factorization (r : ℕ) = j r := by
    intro j r
    dsimp only [qf]
    rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero)]
    rw [Finset.sum_eq_single r]
    · rw [(hP r.1 r.2).factorization_pow, Finsupp.single_eq_same]
    · intro p _ hpr
      rw [(hP p.1 p.2).factorization_pow]
      have hne : (p : ℕ) ≠ (r : ℕ) := fun h => hpr (Subtype.ext h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hfac_mul : ∀ (m : ℕ) (hm_pos : 0 < m) (hm_ndvd : ∀ p ∈ P, ¬ p ∣ m)
      (j : P → ℕ) (r : P), (m * qf j).factorization (r : ℕ) = j r := by
    intro m hm_pos hm_ndvd j r
    rw [Nat.factorization_mul hm_pos.ne' (hqf_pos j).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hm_ndvd r.1 r.2), zero_add, hfac_qf j r]
  have hbij : ∑ mj ∈ T', |f (mj.1 * qf mj.2)| = ∑ n ∈ I_lt3, |f n| := by
    apply Finset.sum_bij (fun mj _ => mj.1 * qf mj.2)
    · intro mj hmj
      have hle : mj.1 * qf mj.2 ≤ N := (Finset.mem_filter.mp hmj).2
      have hmemMJ := (Finset.mem_filter.mp hmj).1
      have hmemM := (Finset.mem_product.mp hmemMJ).1
      have hmemJ := (Finset.mem_product.mp hmemMJ).2
      have hm_pos : 0 < mj.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemM).1).1
      have hm_ndvd : ∀ p ∈ P, ¬ p ∣ mj.1 := (Finset.mem_filter.mp hmemM).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm_pos (hqf_pos mj.2), hle⟩, ?_⟩
      intro p hpP
      rw [hfac_mul mj.1 hm_pos hm_ndvd mj.2 ⟨p, hpP⟩]
      exact Finset.mem_range.mp ((Fintype.mem_piFinset.mp hmemJ) ⟨p, hpP⟩)
    · intro a ha b hb hab
      have haMJ := (Finset.mem_filter.mp ha).1
      have hbMJ := (Finset.mem_filter.mp hb).1
      have haM := (Finset.mem_product.mp haMJ).1
      have hbM := (Finset.mem_product.mp hbMJ).1
      have ha_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1).1
      have hb_pos : 0 < b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbM).1).1
      have ha_ndvd : ∀ p ∈ P, ¬ p ∣ a.1 := (Finset.mem_filter.mp haM).2
      have hb_ndvd : ∀ p ∈ P, ¬ p ∣ b.1 := (Finset.mem_filter.mp hbM).2
      have h2 : a.2 = b.2 := by
        funext r
        rw [← hfac_mul a.1 ha_pos ha_ndvd a.2 r, hab, hfac_mul b.1 hb_pos hb_ndvd b.2 r]
      have h1 : a.1 = b.1 := by
        rw [h2] at hab
        exact Nat.eq_of_mul_eq_mul_right (hqf_pos b.2) hab
      exact Prod.ext h1 h2
    · intro n hn
      have hn_Icc := (Finset.mem_filter.mp hn).1
      have hn_lt := (Finset.mem_filter.mp hn).2
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_Icc).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_Icc).2
      let j : P → ℕ := fun p => n.factorization (p : ℕ)
      have hq_dvd : qf j ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (hqf_pos j).ne' hn_pos.ne']
        intro r
        by_cases hr : r ∈ P
        · rw [hfac_qf j ⟨r, hr⟩]
        · dsimp only [qf]
          rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hP p.1 p.2).ne_zero)]
          have hzero : ∑ p : P, ((p : ℕ) ^ j p).factorization r = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            rw [(hP p.1 p.2).factorization_pow]
            have hne : (p : ℕ) ≠ r := fun h => hr (h ▸ p.2)
            exact Finsupp.single_eq_of_ne hne.symm
          rw [hzero]
          exact Nat.zero_le _
      let m : ℕ := n / qf j
      have hmul : m * qf j = n := Nat.div_mul_cancel hq_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        push Not at h0
        have : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, zero_mul] at hmul
        omega
      have hm_le : m ≤ N := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * qf j := Nat.mul_le_mul_left m (hqf_pos j)
          _ = n := hmul
          _ ≤ N := hn_le
      have hm_ndvd : ∀ p ∈ P, ¬ p ∣ m := by
        intro p hpP hdvd
        have hfm : 1 ≤ m.factorization p :=
          (hP p hpP).factorization_pos_of_dvd hm_pos.ne' hdvd
        have hfn : n.factorization p = m.factorization p + j ⟨p, hpP⟩ := by
          rw [← hmul, Nat.factorization_mul hm_pos.ne' (hqf_pos j).ne', Finsupp.add_apply,
            hfac_qf j ⟨p, hpP⟩]
        dsimp only [j] at hfn
        omega
      refine ⟨(m, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_ndvd⟩,
          Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr (hn_lt p.1 p.2)⟩,
        by rw [hmul]; exact hn_le⟩, hmul⟩
    · intro _mj _hmj; rfl
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Grouped majorant `L_P(S, K)` associated with a finite prime set `P`. -/
noncomputable def primeSetMajorant (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) (P : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m),
    |((liouville m : ℝ) / (m : ℝ)) *
      ∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
        (((-1 : ℝ) ^ (∑ p : P, j p)) / ((∏ p : P, (p : ℕ) ^ j p : ℕ) : ℝ)) *
          pairMult S (m * ∏ p : P, (p : ℕ) ^ j p) * K (m * ∏ p : P, (p : ℕ) ^ j p)|

/-- Helper: ungrouped product majorant `L_0(S, K)`. -/
noncomputable def ungroupedMajorant (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, |((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n|

/-- Exact rewrite of `primeSetMajorant` via the fiber sum over exponents in `{0, 1, 2}^P`. -/
theorem primeSetMajorant_eq_fiber_abs (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    primeSetMajorant S K P N =
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m),
      |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
        ((liouville (m * ∏ p : P, (p : ℕ) ^ j p) : ℝ) / ((m * ∏ p : P, (p : ℕ) ^ j p : ℕ) : ℝ)) *
          pairMult S (m * ∏ p : P, (p : ℕ) ^ j p) * K (m * ∏ p : P, (p : ℕ) ^ j p)| := by
  unfold primeSetMajorant
  apply Finset.sum_congr rfl
  intro m hm
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  have hqf_pos : 0 < ∏ p : P, (p : ℕ) ^ j p :=
    Finset.prod_pos fun p _ => Nat.pow_pos (hP p.1 p.2).pos
  have hli_q : liouville (∏ p : P, (p : ℕ) ^ j p) = (-1 : ℤ) ^ (∑ p : P, j p) :=
    liouville_prod_prime_pow Finset.univ (fun p : P => (p : ℕ)) (fun p _ => hP p.1 p.2) j
  have hli : (liouville (m * ∏ p : P, (p : ℕ) ^ j p) : ℝ) =
      (liouville m : ℝ) * (-1 : ℝ) ^ (∑ p : P, j p) := by
    have hz := liouville_mul hm_pos.ne' hqf_pos.ne'
    rw [hli_q] at hz
    exact_mod_cast hz
  rw [hli, Nat.cast_mul]
  ring

/-- Bottom endpoint of the lattice: `L_∅ = L_0`. -/
theorem primeSetMajorant_empty_eq_L0 (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ) (N : ℕ) :
    primeSetMajorant S K ∅ N = ungroupedMajorant S K N := by
  rw [primeSetMajorant_eq_fiber_abs S K ∅ (fun _ h => (Finset.notMem_empty _ h).elim) N]
  unfold ungroupedMajorant
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true]
  apply Finset.sum_congr rfl
  intro m _hm
  have hcard : (Fintype.piFinset (fun _ : (∅ : Finset ℕ) => Finset.range 3)).card = 1 := by
    rw [Fintype.card_piFinset]
    simp
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨j0, hj0⟩
  rw [hj0, Finset.sum_singleton]
  simp

/-- One-step monotonicity: inserting a prime `q ∉ P` can only shrink the grouped majorant. -/
theorem primeSetMajorant_insert_le (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {q : ℕ} (hq : Nat.Prime q) (hqP : q ∉ P)
    (N : ℕ) (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    primeSetMajorant S K (insert q P) N ≤ primeSetMajorant S K P N := by
  let f : ℕ → ℝ := fun n => ((liouville n : ℝ) / (n : ℝ)) * pairMult S n * K n
  have hPQ : ∀ p ∈ insert q P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · exact hq
    · exact hP p hmem
  rw [primeSetMajorant_eq_fiber_abs S K (insert q P) hPQ N,
      primeSetMajorant_eq_fiber_abs S K P hP N]
  let MQ : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ insert q P, ¬ p ∣ m)
  let MP : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)
  let JP : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range 3)
  let Q : Finset ℕ := insert q P
  let JQ : Finset (Q → ℕ) := Fintype.piFinset (fun _ : Q => Finset.range 3)
  let qfP : (P → ℕ) → ℕ := fun j => ∏ p : P, (p : ℕ) ^ j p
  let qfQ : (Q → ℕ) → ℕ := fun j => ∏ p : Q, (p : ℕ) ^ j p
  let blockP : ℕ → ℝ := fun m => ∑ j ∈ JP, f (m * qfP j)
  have hsplit_inner : ∀ m ∈ MQ,
      ∑ j ∈ JQ, f (m * qfQ j) = ∑ k ∈ Finset.range 3, blockP (q ^ k * m) := by
    intro m _hm
    dsimp only [blockP]
    rw [← Finset.sum_product']
    apply Finset.sum_bij (fun (j : Q → ℕ) _ =>
      (j ⟨q, Finset.mem_insert_self q P⟩, fun p : P => j ⟨p.1, Finset.mem_insert_of_mem p.2⟩))
    · intro j hj
      have hj' := Fintype.mem_piFinset.mp hj
      exact Finset.mem_product.mpr ⟨hj' ⟨q, Finset.mem_insert_self q P⟩,
        Fintype.mem_piFinset.mpr fun p => hj' ⟨p.1, Finset.mem_insert_of_mem p.2⟩⟩
    · intro a _ b _ hab
      have hqeq : a ⟨q, Finset.mem_insert_self q P⟩ = b ⟨q, Finset.mem_insert_self q P⟩ :=
        congrArg Prod.fst hab
      have hpeq : ∀ p : P, a ⟨p.1, Finset.mem_insert_of_mem p.2⟩ =
          b ⟨p.1, Finset.mem_insert_of_mem p.2⟩ := fun p =>
        congrFun (congrArg Prod.snd hab) p
      funext r
      rcases Finset.mem_insert.mp r.2 with hr | hr
      · have : r = ⟨q, Finset.mem_insert_self q P⟩ := Subtype.ext hr
        rw [this]; exact hqeq
      · have : r = ⟨r.1, Finset.mem_insert_of_mem hr⟩ := rfl
        exact hpeq ⟨r.1, hr⟩
    · intro kj hkj
      have hk := (Finset.mem_product.mp hkj).1
      have hj := Fintype.mem_piFinset.mp (Finset.mem_product.mp hkj).2
      let jQ : Q → ℕ := fun r =>
        if hr : r.1 = q then kj.1 else kj.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩
      refine ⟨jQ, Fintype.mem_piFinset.mpr ?_, ?_⟩
      · intro r
        dsimp only [jQ]
        by_cases hr : r.1 = q
        · simp [hr, hk]
        · simp [hr, hj ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩]
      · refine Prod.ext (by simp [jQ]) ?_
        funext p
        have hne : p.1 ≠ q := fun h => hqP (h ▸ p.2)
        simp [jQ, hne]
    · intro j _hj
      have hprod_eq : qfQ j =
          q ^ j ⟨q, Finset.mem_insert_self q P⟩ *
            qfP (fun p : P => j ⟨p.1, Finset.mem_insert_of_mem p.2⟩) := by
        dsimp only [qfQ, qfP]
        let qSub : Q := ⟨q, Finset.mem_insert_self q P⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ qSub)]
        congr 1
        apply Finset.prod_bij (fun r hr =>
          ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left
            (fun h => (Finset.mem_erase.mp hr).1 (Subtype.ext h))⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Subtype.ext (congrArg (fun x : P => x.1) hab)
        · intro p _
          refine ⟨⟨p.1, Finset.mem_insert_of_mem p.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hqP (by have hv : p.1 = q := congrArg Subtype.val h; exact hv ▸ p.2), Finset.mem_univ _⟩,
            rfl⟩
        · intro _ _; rfl
      congr 1
      rw [hprod_eq]
      ring
  have htri :
      ∑ m ∈ MQ, |∑ j ∈ JQ, f (m * qfQ j)| ≤
      ∑ m ∈ MQ, ∑ k ∈ Finset.range 3, |blockP (q ^ k * m)| := by
    apply Finset.sum_le_sum
    intro m hm
    rw [hsplit_inner m hm]
    exact Finset.abs_sum_le_sum_abs _ _
  refine htri.trans ?_
  rw [← Finset.sum_product']
  let T' : Finset (ℕ × ℕ) := (MQ ×ˢ Finset.range 3).filter (fun mk => q ^ mk.2 * mk.1 ≤ N)
  have hdrop : ∑ mk ∈ MQ ×ˢ Finset.range 3, |blockP (q ^ mk.2 * mk.1)| =
      ∑ mk ∈ T', |blockP (q ^ mk.2 * mk.1)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro mk hmk hnot
    have hgt : N < q ^ mk.2 * mk.1 := by
      simp only [Finset.mem_filter, hmk, true_and, not_le] at hnot
      exact hnot
    have hbz : blockP (q ^ mk.2 * mk.1) = 0 := by
      dsimp only [blockP, f]
      apply Finset.sum_eq_zero
      intro j _hj
      have hqj_pos : 1 ≤ qfP j := Finset.prod_pos fun p _ => Nat.pow_pos (hP p.1 p.2).pos
      have hgt' : N < (q ^ mk.2 * mk.1) * qfP j :=
        lt_of_lt_of_le hgt (Nat.le_mul_of_pos_right _ hqj_pos)
      rw [pairMult_eq_zero_of_forall_ne S _ (fun x hx heq => by have := hN x hx; omega)]
      ring
    simp [hbz]
  rw [hdrop]
  let MP_lt3 : Finset ℕ := MP.filter (fun m => m.factorization q < 3)
  have hbij : ∑ mk ∈ T', |blockP (q ^ mk.2 * mk.1)| = ∑ m ∈ MP_lt3, |blockP m| := by
    apply Finset.sum_bij (fun mk _ => q ^ mk.2 * mk.1)
    · intro mk hmk
      have hle : q ^ mk.2 * mk.1 ≤ N := (Finset.mem_filter.mp hmk).2
      have hmemMK := (Finset.mem_filter.mp hmk).1
      have hmemM := (Finset.mem_product.mp hmemMK).1
      have hmemK := (Finset.mem_product.mp hmemMK).2
      have hm_pos : 0 < mk.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemM).1).1
      have hm_ndvd : ∀ p ∈ insert q P, ¬ p ∣ mk.1 := (Finset.mem_filter.mp hmemM).2
      have hq_ndvd : ¬ q ∣ mk.1 := hm_ndvd q (Finset.mem_insert_self q P)
      have hk_lt : mk.2 < 3 := Finset.mem_range.mp hmemK
      have hfac : (q ^ mk.2 * mk.1).factorization q = mk.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm_pos.ne', Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hq_ndvd, add_zero]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos hq.pos) hm_pos, hle⟩, ?_⟩,
        by omega⟩
      intro p hpP hdvd
      rcases hP p hpP |>.dvd_mul.mp hdvd with hdp | hdm
      · have hpeq : p = q := by
          have := (hP p hpP).dvd_of_dvd_pow hdp
          exact (hq.eq_one_or_self_of_dvd p this).resolve_left (hP p hpP).ne_one
        exact hqP (hpeq ▸ hpP)
      · exact hm_ndvd p (Finset.mem_insert_of_mem hpP) hdm
    · intro a ha b hb hab
      have haMK := (Finset.mem_filter.mp ha).1
      have hbMK := (Finset.mem_filter.mp hb).1
      have haM := (Finset.mem_product.mp haMK).1
      have hbM := (Finset.mem_product.mp hbMK).1
      have ha_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1).1
      have hb_pos : 0 < b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbM).1).1
      have ha_nq : ¬ q ∣ a.1 := (Finset.mem_filter.mp haM).2 q (Finset.mem_insert_self q P)
      have hb_nq : ¬ q ∣ b.1 := (Finset.mem_filter.mp hbM).2 q (Finset.mem_insert_self q P)
      have hfa : (q ^ a.2 * a.1).factorization q = a.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) ha_pos.ne', Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd ha_nq, add_zero]
      have hfb : (q ^ b.2 * b.1).factorization q = b.2 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb_pos.ne', Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hb_nq, add_zero]
      have h2 : a.2 = b.2 := by rw [← hfa, hab, hfb]
      have h1 : a.1 = b.1 := by
        rw [h2] at hab
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos) hab
      exact Prod.ext h1 h2
    · intro m hm
      have hmMP := (Finset.mem_filter.mp hm).1
      have hm_lt := (Finset.mem_filter.mp hm).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmMP).1).1
      have hm_le : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmMP).1).2
      have hm_ndvdP : ∀ p ∈ P, ¬ p ∣ m := (Finset.mem_filter.mp hmMP).2
      let k := m.factorization q
      let m0 := m / q ^ k
      have hmul : q ^ k * m0 = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hm0_pos : 0 < m0 := by
        by_contra h0
        push Not at h0
        have : m0 = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hmul
        omega
      have hm0_le : m0 ≤ N := by
        calc m0 = 1 * m0 := (one_mul m0).symm
          _ ≤ q ^ k * m0 := Nat.mul_le_mul_right m0 (Nat.one_le_pow _ _ hq.pos)
          _ = m := hmul
          _ ≤ N := hm_le
      have hm0_ndvdQ : ∀ p ∈ insert q P, ¬ p ∣ m0 := by
        intro p hp hdvd
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact Nat.not_dvd_ordCompl hq hm_pos.ne' hdvd
        · exact hm_ndvdP p hpP (dvd_trans hdvd ⟨q ^ k, by rw [mul_comm]; exact hmul.symm⟩)
      refine ⟨(m0, k), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0_pos, hm0_le⟩, hm0_ndvdQ⟩,
          Finset.mem_range.mpr hm_lt⟩,
        by rw [hmul]; exact hm_le⟩, hmul⟩
    · intro _mk _hmk; rfl
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Lattice monotonicity: for any two finite prime sets `P ⊆ Q`, `L_Q ≤ L_P ≤ L_0`,
and `|S_X| ≤ L_Q ≤ L_P ≤ L_0`. -/
theorem primeSetMajorant_tower_of_subset (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P Q : Finset ℕ) (hPQ : P ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p) (N : ℕ)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| ≤
      primeSetMajorant S K Q N ∧
    primeSetMajorant S K Q N ≤ primeSetMajorant S K P N ∧
    primeSetMajorant S K P N ≤ ungroupedMajorant S K N := by
  have hmono : ∀ (A B : Finset ℕ), A ⊆ B → (∀ p ∈ B, Nat.Prime p) →
      primeSetMajorant S K B N ≤ primeSetMajorant S K A N := by
    intro A B hAB hB
    have hdiff : B = (B \ A) ∪ A := (Finset.sdiff_union_of_subset hAB).symm
    have hdisj : Disjoint (B \ A) A := Finset.sdiff_disjoint
    generalize hD : B \ A = D at hdiff hdisj
    clear hD hAB
    induction D using Finset.induction generalizing B with
    | empty =>
      simp only [Finset.empty_union] at hdiff
      subst hdiff
      exact le_rfl
    | @insert q s hqs ih =>
      have hsub_disj : Disjoint s A :=
        hdisj.mono_left (Finset.subset_insert q s)
      have hB_eq : B = insert q (s ∪ A) := by
        rw [hdiff, Finset.insert_union]
      have hq_not_sA : q ∉ s ∪ A := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hs | hA
        · exact hqs hs
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self q s) hA
      have hq_prime : Nat.Prime q := hB q (hB_eq ▸ Finset.mem_insert_self q (s ∪ A))
      have hsA_prime : ∀ p ∈ s ∪ A, Nat.Prime p := fun p hp =>
        hB p (hB_eq ▸ Finset.mem_insert_of_mem hp)
      rw [hB_eq]
      exact (primeSetMajorant_insert_le S K (s ∪ A) hsA_prime hq_prime hq_not_sA N hN).trans
        (ih (s ∪ A) hsA_prime rfl hsub_disj)
  refine ⟨?_, hmono P Q hPQ hQ, ?_⟩
  · exact (abs_core_sum_le_finset_primes_majorant_le_L0 S K Q hQ N hpos hN).1
  · rw [← primeSetMajorant_empty_eq_L0 S K N]
    exact hmono ∅ P (Finset.empty_subset P) (fun p hp => hQ p (hPQ hp))

/-- Top endpoint of the lattice: if `P` contains every prime `≤ N`, then `L_P = |S_X|`. -/
theorem primeSetMajorant_eq_abs_sum_of_all_primes (S : Finset (ℕ × ℕ)) (K : ℕ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ)
    (hAll : ∀ p : ℕ, Nat.Prime p → p ≤ N → p ∈ P)
    (hpos : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2)
    (hN : ∀ x ∈ S, x.1 * x.2 ≤ N) :
    primeSetMajorant S K P N =
    |∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)| := by
  have hM : (Finset.Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m) =
      if 1 ≤ N then {1} else ∅ := by
    by_cases h1 : 1 ≤ N
    · simp only [h1, ↓reduceIte]
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hm1, hmN⟩, hndvd⟩
        by_contra hne1
        have hmin := Nat.minFac_prime hne1
        have hmin_dvd := Nat.minFac_dvd m
        have hmin_le : m.minFac ≤ N := le_trans (Nat.le_of_dvd (by omega) hmin_dvd) hmN
        exact hndvd m.minFac (hAll m.minFac hmin hmin_le) hmin_dvd
      · intro hm
        subst hm
        refine ⟨⟨le_rfl, h1⟩, fun p hp hdvd => (hP p hp).not_dvd_one hdvd⟩
    · simp only [h1, ↓reduceIte]
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hm1, hmN⟩ _
      omega
  rw [liouville_finset_primes_tensor_grouping S K P hP N hpos hN]
  unfold primeSetMajorant
  rw [hM]
  by_cases h1 : 1 ≤ N
  · simp [h1]
  · simp [h1]

end PTATGLiouvilleParityTensor
