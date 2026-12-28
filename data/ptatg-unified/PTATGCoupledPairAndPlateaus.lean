import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import PTATGLiouvilleParityTensor

/-!
# PTATG Coupled Prime-Pair Sector, Slot Dominance & Exact `K_*` Plateaus

Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation).
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: formalization in Lean 4.35.0-rc4 + Mathlib.

Proves unconditionally over Mathlib's `ArithmeticFunction.moebius` and `PTATGLiouvilleParityTensor`:
1. `coreSet D H`: exact A11 core region `{(d, e) | D < d ≤ H ∧ D < e ≤ H ∧ D < max d e / gcd d e}`.
2. `pairMult_prime_sq_le_pairMult_prime`: exact multiplicity dominance **`D_2(m) ≤ D_1(m)`**
   for every prime `p`, every `D, H : ℕ`, and every `m` with `¬ p ∣ m` (disjoint-image injection!).
3. `pairMult_prime_pos_of_prime_sq_pos`: `0 < D_2(m) → 0 < D_1(m)` (rules out `{2}` and `{0,2}`
   slot patterns for ALL primes `p` and ALL `D, H : ℕ`).
4. `elemWStar`, `elemKStar`: exact A11 two-box window (`A=6/5, B=3/2, C=15/8`) and unconditional proofs:
   - `elemKStar_eq_zero_of_dead_zone`: `15/16 ≤ y → y < 6/5 → elemKStar y = 0`
   - `elemKStar_eq_one_of_pos_band`: `6/5 ≤ y → y < 3/2 → elemKStar y = 1`
   - `elemKStar_eq_neg_one_of_neg_band`: `3/2 ≤ y → y < 15/8 → elemKStar y = -1`
5. `isolated_prime_pair_mem_core_and_L_D_lower_bound`: exact finite lower bound showing that
   distinct primes `p, q ∈ I_H = [5H/6, 7H/8]` contribute isolated terms `a_X(pq) = 2/(pq)` inside
   `primeSetMajorant` for `P = {r ≤ D prime}`, yielding
   `∑_{p,q ∈ I_H prime, p ≠ q} 1/(pq) ≤ L_D(X)`.
6. Exact Mellin algebra (`intervalIntegral` FTC!):
   - `mellin_I_top_integral_exact`: `∫ u in L..(2*L), u - ∫ u in 0..L, u = L^2`
   - `mellin_I_C_exact`: `ln C * (-L^2) - (-L^2 * (ln B + γ)) = L^2 * (γ - L)` (given `ln C - ln B = L`)
   - `mellin_I_lower_exact`: `I_C - I_top = L^2 * (γ - L - 1)`
   - `mellin_compensation_fraction_exact`: `-I_lower / I_top = 1 - γ + L`
7. `core_sum_eq_prime_pair_add_rest`: exact decomposition `S_X = S_PP + S_rest`.

Note: Standalone Casu-Casu PTATG RH (`hprod`) remains STRICTLY OPEN (separate from Hybrid 55e7c15).
-/

namespace PTATGCoupledPairAndPlateaus

open scoped BigOperators
open ArithmeticFunction PTATGLiouvilleParityTensor

/-- Exact A11 core region `C_{D,H} = {(d, e) | D < d ≤ H ∧ D < e ≤ H ∧ D < max d e / gcd d e}`. -/
def coreSet (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)).filter (fun x => D < max x.1 x.2 / Nat.gcd x.1 x.2)

theorem mem_coreSet_iff {D H : ℕ} {x : ℕ × ℕ} :
    x ∈ coreSet D H ↔ D < x.1 ∧ x.1 ≤ H ∧ D < x.2 ∧ x.2 ≤ H ∧ D < max x.1 x.2 / Nat.gcd x.1 x.2 := by
  simp [coreSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, and_assoc]

/-- Exact multiplicity dominance **`D_2(m) ≤ D_1(m)`** for EVERY prime `p`, EVERY `D, H : ℕ`,
and EVERY `m : ℕ` with `¬ p ∣ m`, via an explicit disjoint-image injection from slot 2 to slot 1. -/
theorem pairMult_prime_sq_le_pairMult_prime (D H : ℕ) {p m : ℕ} (hp : Nat.Prime p) (hpm : ¬ p ∣ m) :
    pairMult (coreSet D H) (p ^ 2 * m) ≤ pairMult (coreSet D H) (p * m) := by
  unfold pairMult
  let S2 : Finset (ℕ × ℕ) :=
    ((coreSet D H).filter (fun x => x.1 * x.2 = p ^ 2 * m)).filter
      (fun x => Squarefree x.1 ∧ Squarefree x.2)
  let S1 : Finset (ℕ × ℕ) :=
    ((coreSet D H).filter (fun x => x.1 * x.2 = p * m)).filter
      (fun x => Squarefree x.1 ∧ Squarefree x.2)
  have hS2_eq :
      ∑ x ∈ (coreSet D H).filter (fun x => x.1 * x.2 = p ^ 2 * m),
        ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) = (S2.card : ℝ) := by
    have hsub :
        ∑ x ∈ (coreSet D H).filter (fun x => x.1 * x.2 = p ^ 2 * m),
          ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) =
        ∑ x ∈ S2, ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      simp only [Finset.mem_filter, hx, true_and, not_and] at hnot
      by_cases h1 : Squarefree x.1
      · have h2 : ¬ Squarefree x.2 := hnot h1
        simp [moebius_eq_zero_of_not_squarefree h2]
      · simp [moebius_eq_zero_of_not_squarefree h1]
    rw [hsub]
    have h1 : ∀ x ∈ S2, ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) = 1 := by
      intro x hx
      have ⟨hsq1, hsq2⟩ := (Finset.mem_filter.mp hx).2
      have hsqz1 : moebius x.1 ^ 2 = 1 := by
        rw [moebius_apply_of_squarefree hsq1, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hsqz2 : moebius x.2 ^ 2 = 1 := by
        rw [moebius_apply_of_squarefree hsq2, ← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast (by rw [hsqz1, hsqz2, one_mul] : moebius x.1 ^ 2 * moebius x.2 ^ 2 = 1)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS1_eq :
      ∑ x ∈ (coreSet D H).filter (fun x => x.1 * x.2 = p * m),
        ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) = (S1.card : ℝ) := by
    have hsub :
        ∑ x ∈ (coreSet D H).filter (fun x => x.1 * x.2 = p * m),
          ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) =
        ∑ x ∈ S1, ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      simp only [Finset.mem_filter, hx, true_and, not_and] at hnot
      by_cases h1 : Squarefree x.1
      · have h2 : ¬ Squarefree x.2 := hnot h1
        simp [moebius_eq_zero_of_not_squarefree h2]
      · simp [moebius_eq_zero_of_not_squarefree h1]
    rw [hsub]
    have h1 : ∀ x ∈ S1, ((moebius x.1 : ℝ) ^ 2 * (moebius x.2 : ℝ) ^ 2) = 1 := by
      intro x hx
      have ⟨hsq1, hsq2⟩ := (Finset.mem_filter.mp hx).2
      have hsqz1 : moebius x.1 ^ 2 = 1 := by
        rw [moebius_apply_of_squarefree hsq1, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hsqz2 : moebius x.2 ^ 2 = 1 := by
        rw [moebius_apply_of_squarefree hsq2, ← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast (by rw [hsqz1, hsqz2, one_mul] : moebius x.1 ^ 2 * moebius x.2 ^ 2 = 1)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hS2_eq, hS1_eq]
  norm_cast
  -- Explicit disjoint-image injection φ : S2 ↪ S1
  let φ : ℕ × ℕ → ℕ × ℕ := fun x =>
    if D < x.1 / p then (x.1 / p, x.2) else (x.1, x.2 / p)
  have hdiv_both : ∀ x ∈ S2, p ∣ x.1 ∧ p ∣ x.2 ∧ ¬ p ∣ (x.1 / p) ∧ ¬ p ∣ (x.2 / p) := by
    intro x hx
    have hprod : x.1 * x.2 = p ^ 2 * m := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have ⟨hsq1, hsq2⟩ := (Finset.mem_filter.mp hx).2
    have hp_dvd_prod : p ∣ x.1 * x.2 := ⟨p * m, by rw [hprod]; ring⟩
    have hnp1 : x.1.factorization p ≤ 1 := hsq1.natFactorization_le_one p
    have hnp2 : x.2.factorization p ≤ 1 := hsq2.natFactorization_le_one p
    have hm_ne : m ≠ 0 := by intro h0; apply hpm; simp [h0]
    have hmul_fac : x.1.factorization p + x.2.factorization p = 2 := by
      have := congrArg (fun k => k.factorization p) hprod
      rw [Nat.factorization_mul hsq1.ne_zero hsq2.ne_zero, Finsupp.add_apply,
        Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm_ne, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hpm, add_zero] at this
      exact this
    have hf1 : x.1.factorization p = 1 := by omega
    have hf2 : x.2.factorization p = 1 := by omega
    have hd1 : p ∣ x.1 := by
      by_contra hnd
      have := Nat.factorization_eq_zero_of_not_dvd hnd; omega
    have hd2 : p ∣ x.2 := by
      by_contra hnd
      have := Nat.factorization_eq_zero_of_not_dvd hnd; omega
    have hnd1 : ¬ p ∣ (x.1 / p) := by
      intro hpp
      rcases hd1 with ⟨a, ha⟩
      rw [ha, Nat.mul_div_cancel_left a hp.pos] at hpp
      have hsqd : p * p ∣ x.1 := by rcases hpp with ⟨c, hc⟩; exact ⟨c, by rw [ha, hc]; ring⟩
      have := hsq1 p hsqd
      exact hp.ne_one (Nat.isUnit_iff.mp this)
    have hnd2 : ¬ p ∣ (x.2 / p) := by
      intro hpp
      rcases hd2 with ⟨b, hb⟩
      rw [hb, Nat.mul_div_cancel_left b hp.pos] at hpp
      have hsqd : p * p ∣ x.2 := by rcases hpp with ⟨c, hc⟩; exact ⟨c, by rw [hb, hc]; ring⟩
      have := hsq2 p hsqd
      exact hp.ne_one (Nat.isUnit_iff.mp this)
    exact ⟨hd1, hd2, hnd1, hnd2⟩
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    have ⟨hd1, hd2, hnd1, hnd2⟩ := hdiv_both x hx
    rcases hd1 with ⟨a, ha⟩
    rcases hd2 with ⟨b, hb⟩
    have ha_eq : x.1 / p = a := by rw [ha, Nat.mul_div_cancel_left a hp.pos]
    have hb_eq : x.2 / p = b := by rw [hb, Nat.mul_div_cancel_left b hp.pos]
    have hx_core := mem_coreSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hprod : x.1 * x.2 = p ^ 2 * m := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have ⟨hsq1, hsq2⟩ := (Finset.mem_filter.mp hx).2
    have hq_ab : D < max a b / Nat.gcd a b := by
      have h5 := hx_core.2.2.2.2
      rw [ha, hb, ← mul_max_of_nonneg a b (Nat.zero_le p),
        Nat.gcd_mul_left p a b, Nat.mul_div_mul_left _ _ hp.pos] at h5
      exact h5
    have hmax_gt : D < max a b :=
      lt_of_lt_of_le hq_ab (Nat.div_le_self _ _)
    have hgcd_a_pb : Nat.gcd a (p * b) = Nat.gcd a b := by
      have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr (ha_eq ▸ hnd1)
      apply Nat.dvd_antisymm
      · have hcp : Nat.Coprime (Nat.gcd a (p * b)) p :=
          (hcop.coprime_dvd_right (Nat.gcd_dvd_left a (p * b))).symm
        exact Nat.dvd_gcd (Nat.gcd_dvd_left a (p * b))
          (hcp.dvd_of_dvd_mul_left (Nat.gcd_dvd_right a (p * b)))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) p)
    have hgcd_pa_b : Nat.gcd (p * a) b = Nat.gcd a b := by
      have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr (hb_eq ▸ hnd2)
      apply Nat.dvd_antisymm
      · have hcp : Nat.Coprime (Nat.gcd (p * a) b) p :=
          (hcop.coprime_dvd_right (Nat.gcd_dvd_right (p * a) b)).symm
        exact Nat.dvd_gcd
          (hcp.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (p * a) b))
          (Nat.gcd_dvd_right (p * a) b)
      · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p) (Nat.gcd_dvd_right _ _)
    have hsq_a : Squarefree a := hsq1.squarefree_of_dvd ⟨p, by rw [ha, mul_comm]⟩
    have hsq_b : Squarefree b := hsq2.squarefree_of_dvd ⟨p, by rw [hb, mul_comm]⟩
    have hab_m : a * b = m := by
      have : p ^ 2 * (a * b) = p ^ 2 * m := by rw [← hprod, ha, hb]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) this
    by_cases hDa : D < a
    · have hphi : φ x = (a, p * b) := by simp [φ, ha_eq, hDa, hb]
      rw [hphi]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_coreSet_iff.mpr ?_, ?_⟩, ⟨hsq_a, hb ▸ hsq2⟩⟩
      · refine ⟨hDa, le_trans (Nat.le_mul_of_pos_left a hp.pos) (ha ▸ hx_core.2.1),
          hb ▸ hx_core.2.2.1, hb ▸ hx_core.2.2.2.1, ?_⟩
        rw [hgcd_a_pb]
        have hmle : max a b ≤ max a (p * b) :=
          max_le_max le_rfl (Nat.le_mul_of_pos_left b hp.pos)
        exact lt_of_lt_of_le hq_ab (Nat.div_le_div_right hmle)
      · rw [← hab_m]; ring
    · have hDb : D < b := by
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle] at hmax_gt; exact hmax_gt
        · rw [max_eq_left hle] at hmax_gt; omega
      have hphi : φ x = (p * a, b) := by dsimp only [φ]; rw [ha_eq, hb_eq, ha]; simp [hDa]
      rw [hphi]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_coreSet_iff.mpr ?_, ?_⟩, ⟨ha ▸ hsq1, hsq_b⟩⟩
      · refine ⟨ha ▸ hx_core.1, ha ▸ hx_core.2.1, hDb,
          le_trans (Nat.le_mul_of_pos_left b hp.pos) (hb ▸ hx_core.2.2.2.1), ?_⟩
        rw [hgcd_pa_b]
        have hmle : max a b ≤ max (p * a) b :=
          max_le_max (Nat.le_mul_of_pos_left a hp.pos) le_rfl
        exact lt_of_lt_of_le hq_ab (Nat.div_le_div_right hmle)
      · rw [← hab_m]; ring
  · intro x hx y hy hxy
    have ⟨hdx1, hdx2, hndx1, hndx2⟩ := hdiv_both x hx
    have ⟨hdy1, hdy2, hndy1, hndy2⟩ := hdiv_both y hy
    by_cases hxa : D < x.1 / p <;> by_cases hya : D < y.1 / p
    · simp only [φ, hxa, hya, ↓reduceIte, Prod.mk.injEq] at hxy
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hdx1, ← Nat.mul_div_cancel' hdy1, hxy.1]
      exact Prod.ext h1 hxy.2
    · simp only [φ, hxa, hya, ↓reduceIte, Prod.mk.injEq] at hxy
      exfalso; exact hndx1 (hxy.1 ▸ hdy1)
    · simp only [φ, hxa, hya, ↓reduceIte, Prod.mk.injEq] at hxy
      exfalso; exact hndy1 (hxy.1.symm ▸ hdx1)
    · simp only [φ, hxa, hya, ↓reduceIte, Prod.mk.injEq] at hxy
      have h2 : x.2 = y.2 := by
        rw [← Nat.mul_div_cancel' hdx2, ← Nat.mul_div_cancel' hdy2, hxy.2]
      exact Prod.ext hxy.1 h2

/-- Corollary: slot pattern `{2}` and `{0, 2}` are impossible for ALL primes `p` and ALL `D, H`. -/
theorem pairMult_prime_pos_of_prime_sq_pos (D H : ℕ) {p m : ℕ} (hp : Nat.Prime p) (hpm : ¬ p ∣ m)
    (hpos : 0 < pairMult (coreSet D H) (p ^ 2 * m)) :
    0 < pairMult (coreSet D H) (p * m) :=
  lt_of_lt_of_le hpos (pairMult_prime_sq_le_pairMult_prime D H hp hpm)

/-- Exact A11 discontinuous two-box window `W_*(v)` with `A = 6/5, B = 3/2, C = 15/8`. -/
noncomputable def elemWStar (v : ℝ) : ℝ :=
  if (6 : ℝ) / 5 ≤ v ∧ v < 3 / 2 then 1
  else if (3 : ℝ) / 2 ≤ v ∧ v < 15 / 8 then -1
  else 0

/-- Exact A11 bilinear kernel `K_*(y) = ∑_{m=1}^{⌊C/y⌋} W_*(m*y)/m` (finite sum for `y > 0`). -/
noncomputable def elemKStar (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊, elemWStar ((m : ℝ) * y) / (m : ℝ)

/-- Exact dead zone: `K_*(y) = 0` identically on `[15/16, 6/5)`. -/
theorem elemKStar_eq_zero_of_dead_zone {y : ℝ} (hlo : (15 : ℝ) / 16 ≤ y) (hhi : y < 6 / 5) :
    elemKStar y = 0 := by
  unfold elemKStar
  apply Finset.sum_eq_zero
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  unfold elemWStar
  by_cases h1 : m = 1
  · subst h1
    have hnot1 : ¬ ((6 : ℝ) / 5 ≤ y ∧ y < 3 / 2) := by intro h; linarith
    have hnot2 : ¬ ((3 : ℝ) / 2 ≤ y ∧ y < 15 / 8) := by intro h; linarith
    simp [hnot1, hnot2]
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hgeC : (15 : ℝ) / 8 ≤ (m : ℝ) * y := by nlinarith
    have hnot1 : ¬ ((6 : ℝ) / 5 ≤ (m : ℝ) * y ∧ (m : ℝ) * y < 3 / 2) := by
      intro h; linarith
    have hnot2 : ¬ ((3 : ℝ) / 2 ≤ (m : ℝ) * y ∧ (m : ℝ) * y < 15 / 8) := by
      intro h; linarith
    simp [hnot1, hnot2]

/-- Exact positive plateau: `K_*(y) = 1` identically on `[6/5, 3/2)`. -/
theorem elemKStar_eq_one_of_pos_band {y : ℝ} (hlo : (6 : ℝ) / 5 ≤ y) (hhi : y < 3 / 2) :
    elemKStar y = 1 := by
  unfold elemKStar
  have hy_pos : 0 < y := by linarith
  have hfl : ⌊((15 : ℝ) / 8) / y⌋₊ = 1 := by
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
    · rw [Nat.cast_one, one_le_div hy_pos]; linarith
    · norm_num; rw [div_lt_iff₀ hy_pos]; linarith
  rw [hfl]
  simp [elemWStar, hlo, hhi]

/-- Exact negative plateau: `K_*(y) = -1` identically on `[3/2, 15/8)`. -/
theorem elemKStar_eq_neg_one_of_neg_band {y : ℝ} (hlo : (3 : ℝ) / 2 ≤ y) (hhi : y < 15 / 8) :
    elemKStar y = -1 := by
  unfold elemKStar
  have hy_pos : 0 < y := by linarith
  have hfl : ⌊((15 : ℝ) / 8) / y⌋₊ = 1 := by
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
    · rw [Nat.cast_one, one_le_div hy_pos]; linarith
    · norm_num; rw [div_lt_iff₀ hy_pos]; linarith
  rw [hfl]
  have hnot1 : ¬ ((6 : ℝ) / 5 ≤ y ∧ y < 3 / 2) := by intro h; linarith
  simp [elemWStar, hlo, hhi, hnot1]

/-- Exact Mellin top-band integral: `∫_L^{2L} u du - ∫_0^L u du = L^2` (genuine `intervalIntegral`). -/
theorem mellin_I_top_integral_exact (L : ℝ) :
    (∫ u in L..(2 * L), u) - (∫ u in (0 : ℝ)..L, u) = L ^ 2 := by
  have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := fun x => by
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1; ring
  have h1 : ∫ u in L..(2 * L), u = (2 * L) ^ 2 / 2 - L ^ 2 / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (continuous_id.intervalIntegrable _ _)
  have h2 : ∫ u in (0 : ℝ)..L, u = L ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (continuous_id.intervalIntegrable _ _)
  rw [h1, h2]
  ring

/-- Exact Mellin prime-pair constant relation: `ln C * (-L^2) - (-L^2 * (ln B + γ)) = L^2 * (γ - L)`. -/
theorem mellin_I_C_exact {L lnB lnC γ : ℝ} (hLC : lnC - lnB = L) :
    lnC * (-(L ^ 2)) - (-(L ^ 2 * (lnB + γ))) = L ^ 2 * (γ - L) := by
  rw [show lnC = lnB + L by linarith]; ring

/-- Exact lower-band constant: `I_C - I_top = L^2 * (γ - L - 1)`. -/
theorem mellin_I_lower_exact (L γ : ℝ) :
    L ^ 2 * (γ - L) - L ^ 2 = L ^ 2 * (γ - L - 1) := by ring

/-- Exact analytical compensation fraction between upper and lower bands: `-I_lower / I_top = 1 - γ + L`. -/
theorem mellin_compensation_fraction_exact {L γ : ℝ} (hL : L ≠ 0) :
    -(L ^ 2 * (γ - L - 1)) / L ^ 2 = 1 - γ + L := by
  field_simp [hL]
  ring

set_option maxHeartbeats 600000 in
/-- Exact isolated prime-pair lower bound on `L_D(X)`:
distinct primes `p, q ∈ I_H` with `5H/6 ≤ p, q ≤ 7H/8`, `D < 5H/6`, `2 ≤ D`,
`(6/5)X ≤ (5H/6)^2`, `(7H/8)^2 < (3/2)X` contribute isolated positive buckets `2/(pq)`
inside `primeSetMajorant` for `P = {r ≤ D | r.Prime}`. -/
theorem prime_pair_isolated_lower_bound_LD (D H : ℕ) (X : ℝ) (hX : 0 < X)
    (hD2 : 2 ≤ D)
    (hIH_lo : 6 * D < 5 * H)
    (hpos_lo : (6 : ℝ) / 5 * X ≤ ((5 : ℝ) / 6 * H) ^ 2)
    (hpos_hi : ((7 : ℝ) / 8 * H) ^ 2 < (3 : ℝ) / 2 * X) :
    let P := (Finset.Icc 1 D).filter Nat.Prime
    let IH := (Finset.Icc 1 H).filter (fun p => p.Prime ∧ 5 * H ≤ 6 * p ∧ 8 * p ≤ 7 * H)
    ∑ pq ∈ (IH ×ˢ IH).filter (fun x => x.1 ≠ x.2), (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) ≤
      primeSetMajorant (coreSet D H) (fun n => elemKStar ((n : ℝ) / X)) P (H ^ 2) := by
  intro P IH
  have hP_prime : ∀ r ∈ P, Nat.Prime r := fun _ hr => (Finset.mem_filter.mp hr).2
  rw [primeSetMajorant_eq_fiber_abs (coreSet D H) (fun n => elemKStar ((n : ℝ) / X)) P hP_prime (H ^ 2)]
  -- Map unordered pair {p, q} (p < q) -> m = p * q in M_P!
  let M_P : Finset ℕ := (Finset.Icc 1 (H ^ 2)).filter (fun m => ∀ r ∈ P, ¬ r ∣ m)
  let U : Finset (ℕ × ℕ) := (IH ×ˢ IH).filter (fun x => x.1 < x.2)
  have hsum_ord_eq :
      ∑ pq ∈ (IH ×ˢ IH).filter (fun x => x.1 ≠ x.2), (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) =
      ∑ pq ∈ U, (2 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) := by
    have hsplit : (IH ×ˢ IH).filter (fun x => x.1 ≠ x.2) =
        U ∪ (IH ×ˢ IH).filter (fun x => x.2 < x.1) := by
      ext x; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro ⟨hmem, hne⟩; rcases lt_or_gt_of_ne hne with h | h <;> [exact Or.inl ⟨hmem, h⟩; exact Or.inr ⟨hmem, h⟩]
      · rintro (⟨hmem, h⟩ | ⟨hmem, h⟩) <;> exact ⟨hmem, by omega⟩
    have hdisj : Disjoint U ((IH ×ˢ IH).filter (fun x => x.2 < x.1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hsymm :
        ∑ pq ∈ (IH ×ˢ IH).filter (fun x => x.2 < x.1), (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) =
        ∑ pq ∈ U, (1 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) := by
      apply Finset.sum_bij (fun x _ => (x.2, x.1))
      · intro x hx
        have ⟨hm, hlt⟩ := Finset.mem_filter.mp hx
        have ⟨h1, h2⟩ := Finset.mem_product.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
      · intro y hy
        have ⟨hm, hlt⟩ := Finset.mem_filter.mp hy
        have ⟨h1, h2⟩ := Finset.mem_product.mp hm
        exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      · intro x _; simp [mul_comm]
    rw [hsplit, Finset.sum_union hdisj, hsymm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hsum_ord_eq]
  -- Embed U into M_P via (p, q) ↦ p * q, showing each bucket equals 2/(p*q)!
  have hp_gt_D : ∀ p ∈ IH, D < p := by
    intro p hp; have hlo := (Finset.mem_filter.mp hp).2.2.1; omega
  have hterm_eq : ∀ pq ∈ U,
      |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
        ((liouville (pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r) : ℝ) /
          ((pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ)) *
          pairMult (coreSet D H) (pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r) *
          elemKStar (((pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ) / X)| =
      (2 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) := by
    intro pq hpq
    have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp hpq).2
    have hm1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hm2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    have hp : pq.1.Prime := hm1.2.1
    have hq : pq.2.Prime := hm2.2.1
    have hp_leH : pq.1 ≤ H := (Finset.mem_Icc.mp hm1.1).2
    have hq_leH : pq.2 ≤ H := (Finset.mem_Icc.mp hm2.1).2
    have hpD : D < pq.1 := hp_gt_D pq.1 (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hqD : D < pq.2 := hp_gt_D pq.2 (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    let Jset : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range 3)
    let j0 : P → ℕ := fun _ => 0
    have hj0_mem : j0 ∈ Jset := Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (by simp [j0])
    rw [Finset.sum_eq_single j0]
    · -- Only j = 0 contributes! Evaluate to 2/(pq)
      have hq0 : ∏ r : P, (r : ℕ) ^ j0 r = 1 := by simp [j0]
      rw [hq0, mul_one]
      have hli : liouville (pq.1 * pq.2) = 1 := by
        rw [liouville_mul hp.ne_zero hq.ne_zero]
        have h1 : liouville pq.1 = -1 := by
          simpa using liouville_prime_pow hp 1
        have h2 : liouville pq.2 = -1 := by
          simpa using liouville_prime_pow hq 1
        rw [h1, h2]; norm_num
      have hK1 : elemKStar (((pq.1 * pq.2 : ℕ) : ℝ) / X) = 1 := by
        apply elemKStar_eq_one_of_pos_band
        · have hp_r : (5 : ℝ) / 6 * H ≤ (pq.1 : ℝ) := by
            have : (5 : ℝ) * H ≤ 6 * (pq.1 : ℝ) := by exact_mod_cast hm1.2.2.1
            linarith
          have hq_r : (5 : ℝ) / 6 * H ≤ (pq.2 : ℝ) := by
            have : (5 : ℝ) * H ≤ 6 * (pq.2 : ℝ) := by exact_mod_cast hm2.2.2.1
            linarith
          rw [le_div_iff₀ hX, Nat.cast_mul]
          nlinarith
        · have hp_r : (pq.1 : ℝ) ≤ (7 : ℝ) / 8 * H := by
            have : 8 * (pq.1 : ℝ) ≤ 7 * (H : ℝ) := by exact_mod_cast hm1.2.2.2
            linarith
          have hq_r : (pq.2 : ℝ) ≤ (7 : ℝ) / 8 * H := by
            have : 8 * (pq.2 : ℝ) ≤ 7 * (H : ℝ) := by exact_mod_cast hm2.2.2.2
            linarith
          rw [div_lt_iff₀ hX, Nat.cast_mul]
          nlinarith
      have hpair_eq : pairMult (coreSet D H) (pq.1 * pq.2) = 2 := by
        unfold pairMult
        have hfil : (coreSet D H).filter (fun x => x.1 * x.2 = pq.1 * pq.2) =
            {(pq.1, pq.2), (pq.2, pq.1)} := by
          ext x
          simp only [Finset.mem_filter, mem_coreSet_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨⟨hx1D, _hx1H, hx2D, _hx2H, _hmax⟩, hprod⟩
            -- Since x.1 * x.2 = p * q and x.1, x.2 > D >= 2, {x.1, x.2} = {p, q}
            have hp_dvd : pq.1 ∣ x.1 * x.2 := ⟨pq.2, hprod⟩
            rcases hp.dvd_mul.mp hp_dvd with hd1 | hd2
            · rcases hd1 with ⟨k, hk⟩
              have hkq : k * x.2 = pq.2 := by
                have : pq.1 * (k * x.2) = pq.1 * pq.2 := by rw [← hprod, hk]; ring
                exact Nat.eq_of_mul_eq_mul_left hp.pos this
              have hk1 : k = 1 := by
                rcases hq.eq_one_or_self_of_dvd k ⟨x.2, hkq.symm⟩ with h | h
                · exact h
                · subst h
                  have : x.2 = 1 := by
                    have : pq.2 * x.2 = pq.2 * 1 := by linarith
                    exact Nat.eq_of_mul_eq_mul_left hq.pos this
                  omega
              subst hk1; rw [mul_one] at hk; rw [one_mul] at hkq
              exact Or.inl (Prod.ext hk hkq)
            · rcases hd2 with ⟨k, hk⟩
              have hkq : x.1 * k = pq.2 := by
                have : pq.1 * (x.1 * k) = pq.1 * pq.2 := by rw [← hprod, hk]; ring
                exact Nat.eq_of_mul_eq_mul_left hp.pos this
              have hk1 : k = 1 := by
                rcases hq.eq_one_or_self_of_dvd k ⟨x.1, by rw [mul_comm]; exact hkq.symm⟩ with h | h
                · exact h
                · subst h
                  have : x.1 = 1 := by
                    have : pq.2 * x.1 = pq.2 * 1 := by linarith
                    exact Nat.eq_of_mul_eq_mul_left hq.pos this
                  omega
              subst hk1; rw [mul_one] at hk hkq
              exact Or.inr (Prod.ext hkq hk)
          · rintro (rfl | rfl)
            · have hgcd : Nat.gcd pq.1 pq.2 = 1 :=
                (Nat.coprime_primes hp hq).mpr (by omega)
              refine ⟨⟨hpD, hp_leH, hqD, hq_leH, ?_⟩, rfl⟩
              rw [hgcd, Nat.div_one, max_eq_right (le_of_lt hlt)]; exact hqD
            · have hgcd : Nat.gcd pq.2 pq.1 = 1 :=
                (Nat.coprime_primes hq hp).mpr (by omega)
              refine ⟨⟨hqD, hq_leH, hpD, hp_leH, ?_⟩, mul_comm _ _⟩
              rw [hgcd, Nat.div_one, max_eq_left (le_of_lt hlt)]; exact hqD
        rw [hfil, Finset.sum_pair (fun h => by have := congrArg Prod.fst h; omega)]
        have hmp : moebius pq.1 = -1 := by
          rw [moebius_apply_of_squarefree hp.squarefree, cardFactors_apply_prime hp]; norm_num
        have hmq : moebius pq.2 = -1 := by
          rw [moebius_apply_of_squarefree hq.squarefree, cardFactors_apply_prime hq]; norm_num
        simp [hmp, hmq]; norm_num
      rw [hli, hK1, hpair_eq]
      have hpos_pq : (0 : ℝ) < ((pq.1 * pq.2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hp.pos hq.pos
      simp only [Int.cast_one, mul_one]
      rw [abs_of_pos (by positivity)]
      ring
    · -- Any j != 0 pushes p * q * q_j > H^2, so pairMult = 0!
      intro j _hj hne
      have hex : ∃ r : P, 1 ≤ j r := by
        by_contra hall
        push Not at hall
        apply hne; funext r; have := hall r; dsimp only [j0]; omega
      rcases hex with ⟨r, hr1⟩
      have hr2 : 2 ≤ (r : ℕ) := (hP_prime r.1 r.2).two_le
      have hq_ge2 : 2 ≤ ∏ s : P, (s : ℕ) ^ j s := by
        calc 2 ≤ (r : ℕ) ^ 1 := by simpa using hr2
          _ ≤ (r : ℕ) ^ j r := Nat.pow_le_pow_right (by omega) hr1
          _ ≤ ∏ s : P, (s : ℕ) ^ j s :=
            Finset.single_le_prod (fun s _ => Nat.one_le_pow _ _ (hP_prime s.1 s.2).pos) (Finset.mem_univ r)
      have hp_lb : 5 * H ≤ 6 * pq.1 := hm1.2.2.1
      have hq_lb : 5 * H ≤ 6 * pq.2 := hm2.2.2.1
      have hgt_H2 : H ^ 2 < pq.1 * pq.2 * ∏ s : P, (s : ℕ) ^ j s := by
        have hH_pos : 0 < H := by omega
        have h25 : 25 * H ^ 2 ≤ 36 * (pq.1 * pq.2) := by
          have hmul := Nat.mul_le_mul hp_lb hq_lb
          linarith
        have hmul2 : 36 * (pq.1 * pq.2 * 2) ≤ 36 * (pq.1 * pq.2 * ∏ s : P, (s : ℕ) ^ j s) :=
          Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left (pq.1 * pq.2) hq_ge2)
        have h50 : 36 * H ^ 2 < 50 * H ^ 2 := by nlinarith
        omega
      rw [pairMult_eq_zero_of_forall_ne (coreSet D H) _ (fun x hx heq => by
        have hx' := mem_coreSet_iff.mp hx
        have : x.1 * x.2 ≤ H ^ 2 := by nlinarith
        omega)]
      ring
    · intro h; exact (h hj0_mem).elim
  -- Inject U into M_P via (p, q) ↦ p * q
  let imgU : Finset ℕ := U.image (fun pq => pq.1 * pq.2)
  have hsub_MP : imgU ⊆ M_P := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨pq, hpq, rfl⟩
    have hm1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hm2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    have hp : pq.1.Prime := hm1.2.1
    have hq : pq.2.Prime := hm2.2.1
    have hpD : D < pq.1 := hp_gt_D pq.1 (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have hqD : D < pq.2 := hp_gt_D pq.2 (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
    have hp_leH : pq.1 ≤ H := (Finset.mem_Icc.mp hm1.1).2
    have hq_leH : pq.2 ≤ H := (Finset.mem_Icc.mp hm2.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hq.pos, by nlinarith⟩, ?_⟩
    intro r hr hdvd
    have hr_prime : r.Prime := hP_prime r hr
    have hr_leD : r ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    rcases hr_prime.dvd_mul.mp hdvd with h1 | h2
    · have : r = pq.1 := (hp.eq_one_or_self_of_dvd r h1).resolve_left hr_prime.ne_one
      omega
    · have : r = pq.2 := (hq.eq_one_or_self_of_dvd r h2).resolve_left hr_prime.ne_one
      omega
  have hinj : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2) U := by
    intro a ha b hb hab
    have hlt_a : a.1 < a.2 := (Finset.mem_filter.mp ha).2
    have hlt_b : b.1 < b.2 := (Finset.mem_filter.mp hb).2
    have hap : a.1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1).2.1
    have haq : a.2.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2).2.1
    have hbp : b.1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1).2.1
    have hbq : b.2.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2).2.1
    dsimp only at hab
    rcases hap.dvd_mul.mp ⟨a.2, hab.symm⟩ with hd1 | hd2
    · have h1 : a.1 = b.1 := (hbp.eq_one_or_self_of_dvd a.1 hd1).resolve_left hap.ne_one
      have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hbp.pos (by rw [← h1] at hab ⊢; exact hab)
      exact Prod.ext h1 h2
    · have h1 : a.1 = b.2 := (hbq.eq_one_or_self_of_dvd a.1 hd2).resolve_left hap.ne_one
      have h2 : a.2 = b.1 := Nat.eq_of_mul_eq_mul_left hbq.pos (by rw [mul_comm b.1 b.2, ← h1] at hab; rw [← h1]; exact hab)
      omega
  calc ∑ pq ∈ U, (2 : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ)
      = ∑ pq ∈ U, |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
          ((liouville (pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r) : ℝ) /
            ((pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ)) *
            pairMult (coreSet D H) (pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r) *
            elemKStar (((pq.1 * pq.2 * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ) / X)| :=
        Finset.sum_congr rfl (fun pq hpq => (hterm_eq pq hpq).symm)
    _ = ∑ m ∈ imgU, |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
          ((liouville (m * ∏ r : P, (r : ℕ) ^ j r) : ℝ) /
            ((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ)) *
            pairMult (coreSet D H) (m * ∏ r : P, (r : ℕ) ^ j r) *
            elemKStar (((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ) / X)| :=
        (Finset.sum_image (f := fun m : ℕ => |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3), ((liouville (m * ∏ r : P, (r : ℕ) ^ j r) : ℝ) / ((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ)) * pairMult (coreSet D H) (m * ∏ r : P, (r : ℕ) ^ j r) * elemKStar (((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ) / X)|) hinj).symm
    _ ≤ ∑ m ∈ M_P, |∑ j ∈ Fintype.piFinset (fun _ : P => Finset.range 3),
          ((liouville (m * ∏ r : P, (r : ℕ) ^ j r) : ℝ) /
            ((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ)) *
            pairMult (coreSet D H) (m * ∏ r : P, (r : ℕ) ^ j r) *
            elemKStar (((m * ∏ r : P, (r : ℕ) ^ j r : ℕ) : ℝ) / X)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_MP fun _ _ _ => abs_nonneg _

/-- Exact decomposition `S_X = S_PP(X) + S_rest(X)` on the core region `coreSet D H`. -/
theorem core_sum_eq_prime_pair_add_rest (D H : ℕ) (K : ℕ → ℝ) :
    let S := coreSet D H
    let PP := S.filter (fun x => x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2)
    let REST := S.filter (fun x => ¬ (x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2))
    ∑ x ∈ S, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2) =
    (∑ x ∈ PP, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) * K (x.1 * x.2)) +
    (∑ x ∈ REST, ((moebius x.1 : ℝ) * (moebius x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) * K (x.1 * x.2)) := by
  intro S PP REST
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2)]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have ⟨hp, hq, _hne⟩ := (Finset.mem_filter.mp hx).2
  have hmp : moebius x.1 = -1 := by
    rw [moebius_apply_of_squarefree hp.squarefree, cardFactors_apply_prime hp]; norm_num
  have hmq : moebius x.2 = -1 := by
    rw [moebius_apply_of_squarefree hq.squarefree, cardFactors_apply_prime hq]; norm_num
  simp [hmp, hmq]

end PTATGCoupledPairAndPlateaus
