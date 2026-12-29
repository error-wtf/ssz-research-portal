import Mathlib
import SquarefreeDensityBounds
import ClassicalMertensDVP
import ElementaryMellinKernel

/-!
# GrowingPrimeLowerBound — Unconditional `L_{P_X} ≫ (log X)^{-2}` Lower Bound (`PAPER_ONLY` #4)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `SquarefreeDensityBounds` +
`ClassicalMertensDVP` + `ElementaryMellinKernel`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms).

Closes `README.md` `PAPER_ONLY` item #4 unconditionally using
`ClassicalMertensDVP.chebyshev_prime_interval_lower`:
For `H = ⌊√((15/8) * X)⌋₊` and any `0 < ε < 1/2`, let `P_X` be the primes `≤ X^ε` and
`S_X = {p prime : 5H/6 < p ≤ 7H/8}`:
1. `growing_prime_band_inclusion`: for `H ≥ 200`, every pair `(p, p') ∈ S_X × S_X` satisfies
   `6/5 ≤ p * p' / X < 3/2` and hence `RH.A11.Elem.elemW (p * p' / X) = 1`.
2. `growing_prime_recip_sum_lower`: `∑_{p ∈ S_X} 1/p ≥ c₀ / log H` eventually.
3. `growing_prime_coprime_band_lower`: eventually every `p ∈ S_X` is coprime to `∏_{q ∈ P_X} q`,
   and `c' / (log X)^2 ≤ coprimeSfLogSum P_X (4/5) (9/10) H ^ 2` as well as
   `c' / (log X)^2 ≤ ∑_{p, p' ∈ S_X} elemW (p * p' / X) / (p * p')`.
4. `growing_prime_distinct_pairs_lower`: even restricting to distinct primes `p ≠ p'` in `S_X`,
   eventually `(c' / 2) / (log X)^2 ≤ ∑_{p ∈ S_X} ∑_{p' ∈ S_X.erase p} elemW (p * p' / X) / (p * p')`.

Honesty note: This is a lower bound on the positive absolute majorant, NOT a bound on signed `S_X`.
Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real Filter

set_option autoImplicit false

namespace CasuCasu.GrowingPrimeLowerBound

open CasuCasu.SquarefreeDensityBounds
open CasuCasu.ClassicalMertensDVP
open RH.A11.Elem

/-- For `H = ⌊√(eC * X)⌋₊ ≥ 200`, every pair of integers `(p, p')` in `(5H/6, 7H/8]`
satisfies `eA ≤ (p * p') / X < eB`, so the original A11 window takes the value `1`. -/
theorem growing_prime_band_inclusion {X : ℝ} (hX : 0 < X)
    (hH200 : 200 ≤ ⌊Real.sqrt (eC * X)⌋₊) {p p' : ℕ}
    (hp : p ∈ Finset.Ioc (5 * ⌊Real.sqrt (eC * X)⌋₊ / 6) (7 * ⌊Real.sqrt (eC * X)⌋₊ / 8))
    (hp' : p' ∈ Finset.Ioc (5 * ⌊Real.sqrt (eC * X)⌋₊ / 6) (7 * ⌊Real.sqrt (eC * X)⌋₊ / 8)) :
    eA ≤ ((p * p' : ℕ) : ℝ) / X ∧ ((p * p' : ℕ) : ℝ) / X < eB ∧
      elemW (((p * p' : ℕ) : ℝ) / X) = 1 := by
  set H : ℕ := ⌊Real.sqrt (eC * X)⌋₊
  have heC : eC = 15 / 8 := rfl
  have heA : eA = 6 / 5 := rfl
  have heB : eB = 3 / 2 := rfl
  have hsq_pos : 0 < Real.sqrt (eC * X) := Real.sqrt_pos.mpr (by rw [heC]; positivity)
  have hH_le_sq : (H : ℝ) ≤ Real.sqrt (eC * X) := Nat.floor_le hsq_pos.le
  have hsq_lt_H1 : Real.sqrt (eC * X) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH_ge : (200 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH200
  have hH_sq_le : (H : ℝ) ^ 2 ≤ eC * X := by
    calc (H : ℝ) ^ 2 ≤ Real.sqrt (eC * X) ^ 2 := by nlinarith
      _ = eC * X := Real.sq_sqrt (by rw [heC]; positivity)
  have hH_sq_ge : ((199 / 200 : ℝ) * Real.sqrt (eC * X)) ^ 2 ≤ (H : ℝ) ^ 2 := by
    have h1 : (199 / 200 : ℝ) * Real.sqrt (eC * X) ≤ (H : ℝ) := by linarith
    nlinarith
  have hH_lower_X : (199 / 200 : ℝ) ^ 2 * (eC * X) ≤ (H : ℝ) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by rw [heC]; positivity)] at hH_sq_ge
  have hbnd : ∀ q ∈ Finset.Ioc (5 * H / 6) (7 * H / 8),
      (41 / 50 : ℝ) * (H : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (7 / 8 : ℝ) * (H : ℝ) := by
    intro q hq
    rcases Finset.mem_Ioc.mp hq with ⟨hq1, hq2⟩
    constructor
    · have hlt : 5 * H < (5 * H / 6) * 6 + 6 := Nat.lt_div_mul_add (by norm_num)
      have hcast : (5 * (H : ℝ)) < ((5 * H / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast hlt
      have hq1r : ((5 * H / 6 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      linarith
    · have hle : (7 * H / 8) * 8 ≤ 7 * H := Nat.div_mul_le_self (7 * H) 8
      have hcast : ((7 * H / 8 : ℕ) : ℝ) * 8 ≤ 7 * (H : ℝ) := by exact_mod_cast hle
      have hq2r : (q : ℝ) ≤ ((7 * H / 8 : ℕ) : ℝ) := by exact_mod_cast hq2
      linarith
  obtain ⟨hp_lo, hp_hi⟩ := hbnd p hp
  obtain ⟨hp'_lo, hp'_hi⟩ := hbnd p' hp'
  have hlo : eA ≤ ((p * p' : ℕ) : ℝ) / X := by
    rw [heA, le_div_iff₀ hX]; push_cast
    rw [heC] at hH_lower_X
    nlinarith
  have hhi : ((p * p' : ℕ) : ℝ) / X < eB := by
    rw [heB, div_lt_iff₀ hX]; push_cast
    rw [heC] at hH_sq_le
    nlinarith
  refine ⟨hlo, hhi, ?_⟩
  unfold elemW
  rw [Set.indicator_of_mem (show (((p * p' : ℕ) : ℝ) / X) ∈ Set.Ico eA eB from ⟨hlo, hhi⟩),
      Set.indicator_of_notMem (show (((p * p' : ℕ) : ℝ) / X) ∉ Set.Ico eB eC from fun h => not_le.mpr hhi h.1),
      sub_zero]

/-- Unconditional lower bound on the reciprocal prime sum over `(5H/6, 7H/8]`,
derived from `ClassicalMertensDVP.chebyshev_prime_interval_lower`. -/
theorem growing_prime_recip_sum_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ H0 : ℕ, 2 ≤ H0 ∧ ∀ H : ℕ, H0 ≤ H →
      c₀ / Real.log (H : ℝ) ≤
        ∑ p ∈ (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨c, hc, H0, hH0, hcard⟩ := chebyshev_prime_interval_lower
  refine ⟨8 * c / 7, by positivity, H0, hH0, fun H hH => ?_⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hlog_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hsum_ge : (((Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime).card : ℝ) *
      (8 / (7 * (H : ℝ))) ≤
      ∑ p ∈ (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc _ = ∑ _p ∈ (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime, (8 / (7 * (H : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ 7 * (H : ℝ) / 8 := by
            have hle := Nat.div_mul_le_self (7 * H) 8
            have hcast : ((7 * H / 8 : ℕ) : ℝ) * 8 ≤ 7 * (H : ℝ) := by exact_mod_cast hle
            have hpr : (p : ℝ) ≤ ((7 * H / 8 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            linarith
          have : 8 / (7 * (H : ℝ)) = 1 / (7 * (H : ℝ) / 8) := by field_simp [hH_pos.ne']
          rw [this]
          exact one_div_le_one_div_of_le hp_pos hp_le
  calc (8 * c / 7) / Real.log (H : ℝ)
      = (c * (H : ℝ) / Real.log (H : ℝ)) * (8 / (7 * (H : ℝ))) := by
        field_simp [hH_pos.ne', hlog_pos.ne']
    _ ≤ (((Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime).card : ℝ) *
          (8 / (7 * (H : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcard H hH) (by positivity)
    _ ≤ _ := hsum_ge

/-- **Unconditional growing prime-set majorant lower bound (`README.md` `PAPER_ONLY` #4):**
For any `0 < ε < 1/2`, let `P_X` be the primes `≤ X^ε` and `H_X = ⌊√((15/8) * X)⌋₊`.
There exists `c₁ > 0` such that eventually for large `X`:
1. Every prime `p ∈ (5 H_X / 6, 7 H_X / 8]` is coprime to `∏ q ∈ P_X, q`.
2. `c₁ / (log X)^2 ≤ coprimeSfLogSum P_X (4 / 5) (9 / 10) H_X ^ 2`.
3. `c₁ / (log X)^2 ≤ ∑ p ∈ S_X, ∑ p' ∈ S_X, elemW ((p * p' : ℕ) / X) / (p * p')`. -/
theorem growing_prime_set_majorant_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ X : ℝ in atTop,
      let H := ⌊Real.sqrt (eC * X)⌋₊
      let P_X := (Finset.range (⌊X ^ ε⌋₊ + 1)).filter Nat.Prime
      let S_X := (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime
      (∀ p ∈ S_X, Nat.Coprime p (∏ q ∈ P_X, q)) ∧
      c₁ / Real.log X ^ 2 ≤ coprimeSfLogSum P_X (4 / 5) (9 / 10) (H : ℝ) ^ 2 ∧
      c₁ / Real.log X ^ 2 ≤
        ∑ p ∈ S_X, ∑ p' ∈ S_X, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀, H0, hH0, hrecip⟩ := growing_prime_recip_sum_lower
  have _ := hε0
  -- Eventually X^ε < (41/50) * (199/200) * sqrt(eC * X) = α * X^(1/2)
  have hdom : Tendsto (fun X : ℝ => X ^ (ε - 1 / 2)) atTop (𝓝 0) := by
    have hneg : 0 < 1 / 2 - ε := by linarith
    have heq : (fun X : ℝ => X ^ (ε - 1 / 2)) = fun X : ℝ => X ^ (-(1 / 2 - ε)) := by
      ext X; congr 1; ring
    rw [heq]; exact tendsto_rpow_neg_atTop hneg
  have hsqrt_atTop : Tendsto (fun X : ℝ => Real.sqrt (eC * X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by rw [show eC = 15 / 8 from rfl]; norm_num))
  have hH_ev : ∀ᶠ X : ℝ in atTop, max 200 H0 ≤ ⌊Real.sqrt (eC * X)⌋₊ :=
    (hsqrt_atTop.eventually_ge_atTop ((max 200 H0 : ℕ) : ℝ)).mono fun X hX =>
      Nat.le_floor hX
  have hpow_ev : ∀ᶠ X : ℝ in atTop, X ^ (ε - 1 / 2) < (41 / 50 : ℝ) * (199 / 200 : ℝ) :=
    hdom.eventually (gt_mem_nhds (by norm_num))
  refine ⟨c₀ ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hH_ev, hpow_ev] with X hX2 hH_big hpow
  have hX_pos : 0 < X := by linarith
  set H : ℕ := ⌊Real.sqrt (eC * X)⌋₊
  set P_X : Finset ℕ := (Finset.range (⌊X ^ ε⌋₊ + 1)).filter Nat.Prime
  set S_X : Finset ℕ := (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime
  have hH200 : 200 ≤ H := (le_max_left 200 H0).trans hH_big
  have hH_ge_H0 : H0 ≤ H := (le_max_right 200 H0).trans hH_big
  have hH_ge_200r : (200 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH200
  have hsq_pos : 0 < Real.sqrt (eC * X) :=
    Real.sqrt_pos.mpr (by rw [show eC = 15 / 8 from rfl]; positivity)
  have hH_le_sq : (H : ℝ) ≤ Real.sqrt (eC * X) := Nat.floor_le hsq_pos.le
  have hsq_lt_H1 : Real.sqrt (eC * X) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH_ge_frac : (199 / 200 : ℝ) * Real.sqrt (eC * X) ≤ (H : ℝ) := by linarith
  have hp_range : ∀ p ∈ S_X, (4 / 5 : ℝ) * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (9 / 10 : ℝ) * (H : ℝ) := by
    intro p hp
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    constructor
    · have hlt : 5 * H < (5 * H / 6) * 6 + 6 := Nat.lt_div_mul_add (by norm_num)
      have hcast : (5 * (H : ℝ)) < ((5 * H / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast hlt
      have hp1r : ((5 * H / 6 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      linarith
    · have hle : (7 * H / 8) * 8 ≤ 7 * H := Nat.div_mul_le_self (7 * H) 8
      have hcast : ((7 * H / 8 : ℕ) : ℝ) * 8 ≤ 7 * (H : ℝ) := by exact_mod_cast hle
      have hp2r : (p : ℝ) ≤ ((7 * H / 8 : ℕ) : ℝ) := by exact_mod_cast hp2
      linarith
  have hp_gt_eps : ∀ p ∈ S_X, X ^ ε < (p : ℝ) := by
    intro p hp
    have hp_lo : (41 / 50 : ℝ) * (H : ℝ) ≤ (p : ℝ) := by
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, _⟩
      have hlt : 5 * H < (5 * H / 6) * 6 + 6 := Nat.lt_div_mul_add (by norm_num)
      have hcast : (5 * (H : ℝ)) < ((5 * H / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast hlt
      have hp1r : ((5 * H / 6 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      linarith
    have hsqrt_X : Real.sqrt X ≤ Real.sqrt (eC * X) :=
      Real.sqrt_le_sqrt (by rw [show eC = 15 / 8 from rfl]; linarith)
    have hX_eps_lt : X ^ ε < (41 / 50 : ℝ) * (199 / 200 : ℝ) * Real.sqrt X := by
      have h1 : X ^ ε = X ^ (ε - 1 / 2) * Real.sqrt X := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; congr 1; ring
      rw [h1]
      exact mul_lt_mul_of_pos_right hpow (Real.sqrt_pos.mpr hX_pos)
    calc X ^ ε < (41 / 50 : ℝ) * (199 / 200 : ℝ) * Real.sqrt X := hX_eps_lt
      _ ≤ (41 / 50 : ℝ) * (199 / 200 : ℝ) * Real.sqrt (eC * X) :=
          mul_le_mul_of_nonneg_left hsqrt_X (by norm_num)
      _ ≤ (41 / 50 : ℝ) * (H : ℝ) := by linarith
      _ ≤ (p : ℝ) := hp_lo
  have hcop : ∀ p ∈ S_X, Nat.Coprime p (∏ q ∈ P_X, q) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_le : (q : ℝ) ≤ X ^ ε := by
      have h1 : q ≤ ⌊X ^ ε⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hne : p ≠ q := fun heq => by
      have := hp_gt_eps p hp; rw [heq] at this; linarith
    exact (Nat.coprime_primes hpp hqp).mpr hne
  have hH_le_X : (H : ℝ) ≤ X := by
    calc (H : ℝ) ≤ Real.sqrt (eC * X) := hH_le_sq
      _ ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by rw [show eC = 15 / 8 from rfl]; nlinarith)
      _ = X := Real.sqrt_sq hX_pos.le
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog_le : Real.log (H : ℝ) ≤ Real.log X := Real.log_le_log (by linarith) hH_le_X
  have hsum_X : c₀ / Real.log X ≤ ∑ p ∈ S_X, (1 : ℝ) / (p : ℝ) :=
    (div_le_div_of_nonneg_left hc₀.le hlogH_pos hlog_le).trans (hrecip H hH_ge_H0)
  have hsum_sq : c₀ ^ 2 / Real.log X ^ 2 ≤ (∑ p ∈ S_X, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ c₀ / Real.log X) hsum_X
    rw [show (c₀ / Real.log X) * (c₀ / Real.log X) = c₀ ^ 2 / Real.log X ^ 2 by ring, ← sq] at this
    exact this
  have hsub_band : ∑ p ∈ S_X, (1 : ℝ) / (p : ℝ) ≤ coprimeSfLogSum P_X (4 / 5) (9 / 10) (H : ℝ) := by
    unfold coprimeSfLogSum
    have heq_s : ∑ p ∈ S_X, (1 : ℝ) / (p : ℝ) = ∑ p ∈ S_X, (μ p : ℝ) ^ 2 / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by
        have hmu : μ p = -1 := ArithmeticFunction.moebius_apply_prime (Finset.mem_filter.mp hp).2
        simp [hmu]
    rw [heq_s]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    have hpp := (Finset.mem_filter.mp hp).2
    obtain ⟨hp_lo, hp_hi⟩ := hp_range p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor hp_hi.le⟩, hcop p hp, hp_lo, hp_hi⟩
  have hband_sq : c₀ ^ 2 / Real.log X ^ 2 ≤ coprimeSfLogSum P_X (4 / 5) (9 / 10) (H : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ p ∈ S_X, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact hsum_sq.trans (by nlinarith)
  have hdouble_eq : (∑ p ∈ S_X, (1 : ℝ) / (p : ℝ)) ^ 2 =
      ∑ p ∈ S_X, ∑ p' ∈ S_X, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    have hw := (growing_prime_band_inclusion hX_pos hH200
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp').1).2.2
    rw [hw]; push_cast; ring
  exact ⟨hcop, hband_sq, hdouble_eq ▸ hsum_sq⟩

/-- Even restricting to pairs of **distinct** primes `p ≠ p'` in `(5H/6, 7H/8]` (so every
product `p * p'` is strictly squarefree), the positive A11-band majorant satisfies
`∑_{p ≠ p' ∈ S_X} W_*(p*p'/X) / (p*p') ≥ c₁ / (log X)^2`. -/
theorem growing_prime_distinct_pairs_lower {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ X : ℝ in atTop,
      let H := ⌊Real.sqrt (eC * X)⌋₊
      let S_X := (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime
      c₂ / Real.log X ^ 2 ≤
        ∑ p ∈ S_X, ∑ p' ∈ S_X.erase p, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ) := by
  obtain ⟨c₁, hc₁, hev⟩ := growing_prime_set_majorant_lower_bound hε0 hε
  have hdiag_vanish : Tendsto (fun X : ℝ => Real.log X ^ 2 / Real.sqrt X) atTop (𝓝 0) := by
    have hsq : ∀ X : ℝ, 1 ≤ X → Real.log X ^ 2 / Real.sqrt X ≤ 256 * X ^ (-(1 / 4 : ℝ)) := by
      intro X hX
      have hpos : 0 < X := by linarith
      have hlog : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 8 : ℝ))
        rw [Real.log_rpow hpos] at this; linarith
      rw [Real.sqrt_eq_rpow]
      calc Real.log X ^ 2 / X ^ (1 / 2 : ℝ)
          ≤ (8 * X ^ (1 / 8 : ℝ)) ^ 2 / X ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.log_nonneg hX]) (Real.rpow_pos_of_pos hpos _).le
        _ = 64 * X ^ (-(1 / 4 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hpos.le,
                mul_div_assoc, ← Real.rpow_sub hpos]; norm_num
        _ ≤ 256 * X ^ (-(1 / 4 : ℝ)) := by
            nlinarith [Real.rpow_pos_of_pos hpos (-(1 / 4 : ℝ))]
    exact squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (eventually_atTop.mpr ⟨1, hsq⟩)
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 256)
  have hsqrt_atTop : Tendsto (fun X : ℝ => Real.sqrt (eC * X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by rw [show eC = 15 / 8 from rfl]; norm_num))
  refine ⟨c₁ / 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (2 : ℝ),
    hsqrt_atTop.eventually_ge_atTop (200 : ℝ),
    hdiag_vanish.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₁ / 4))]
    with X hX_main hX2 hsq200 hdv
  have hX_pos : 0 < X := by linarith
  set H : ℕ := ⌊Real.sqrt (eC * X)⌋₊
  set S_X : Finset ℕ := (Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime
  have hH200 : 200 ≤ H := Nat.le_floor hsq200
  have hH_ge_200r : (200 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH200
  have hsplit :
      (∑ p ∈ S_X, ∑ p' ∈ S_X, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ)) =
      (∑ p ∈ S_X, ∑ p' ∈ S_X.erase p, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ)) +
      (∑ p ∈ S_X, elemW (((p * p : ℕ) : ℝ) / X) / ((p * p : ℕ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => (Finset.sum_erase_add S_X _ hp).symm
  have hdiag_le : (∑ p ∈ S_X, elemW (((p * p : ℕ) : ℝ) / X) / ((p * p : ℕ) : ℝ)) ≤
      2 / Real.sqrt X := by
    have hcard_le : (S_X.card : ℝ) ≤ (H : ℝ) := by
      have h1 : S_X.card ≤ (Finset.Ioc (5 * H / 6) (7 * H / 8)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ioc (5 * H / 6) (7 * H / 8)).card ≤ H := by
        rw [Nat.card_Ioc]; omega
      exact_mod_cast h1.trans h2
    have hterm : ∀ p ∈ S_X, elemW (((p * p : ℕ) : ℝ) / X) / ((p * p : ℕ) : ℝ) ≤ 2 / (H : ℝ) ^ 2 := by
      intro p hp
      have hpI := (Finset.mem_filter.mp hp).1
      have hw := (growing_prime_band_inclusion hX_pos hH200 hpI hpI).2.2
      rw [hw]
      have hp_lo : (41 / 50 : ℝ) * (H : ℝ) ≤ (p : ℝ) := by
        have hlt : 5 * H < (5 * H / 6) * 6 + 6 := Nat.lt_div_mul_add (by norm_num)
        have hcast : (5 * (H : ℝ)) < ((5 * H / 6 : ℕ) : ℝ) * 6 + 6 := by exact_mod_cast hlt
        have hp1r : ((5 * H / 6 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpI).1
        linarith
      have hpp_ge : (1 / 2 : ℝ) * (H : ℝ) ^ 2 ≤ ((p * p : ℕ) : ℝ) := by push_cast; nlinarith
      rw [show (2 : ℝ) / (H : ℝ) ^ 2 = 1 / ((1 / 2 : ℝ) * (H : ℝ) ^ 2) by field_simp [(by linarith : (H : ℝ) ≠ 0)]]
      exact one_div_le_one_div_of_le (by positivity) hpp_ge
    have hH_ge_sqX : Real.sqrt X ≤ (H : ℝ) := by
      have h1 : Real.sqrt (eC * X) - 1 < (H : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt (eC * X))]
      have h2 : (199 / 200 : ℝ) * Real.sqrt (eC * X) ≤ (H : ℝ) := by linarith
      have h3 : (199 / 200 : ℝ) * Real.sqrt (15 / 8 : ℝ) ≥ 1 := by
        have : (1 : ℝ) ≤ ((199 / 200 : ℝ) * Real.sqrt (15 / 8 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (15 / 8 : ℝ)]
      calc Real.sqrt X = 1 * Real.sqrt X := (one_mul _).symm
        _ ≤ ((199 / 200 : ℝ) * Real.sqrt (15 / 8 : ℝ)) * Real.sqrt X :=
            mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ = (199 / 200 : ℝ) * Real.sqrt (eC * X) := by
            rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]; rfl
        _ ≤ (H : ℝ) := h2
    calc ∑ p ∈ S_X, elemW (((p * p : ℕ) : ℝ) / X) / ((p * p : ℕ) : ℝ)
        ≤ ∑ _p ∈ S_X, (2 / (H : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (S_X.card : ℝ) * (2 / (H : ℝ) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (2 / (H : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 / (H : ℝ) := by field_simp [(by linarith : (H : ℝ) ≠ 0)]
      _ ≤ 2 / Real.sqrt X := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hX_pos) hH_ge_sqX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hdiag_cmp : 2 / Real.sqrt X ≤ (c₁ / 2) / Real.log X ^ 2 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hX_pos) (sq_pos_of_pos hlogX_pos)]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mp hdv
    linarith
  have hdouble : c₁ / Real.log X ^ 2 ≤
      ∑ p ∈ S_X, ∑ p' ∈ S_X, elemW (((p * p' : ℕ) : ℝ) / X) / ((p * p' : ℕ) : ℝ) := hX_main.2.2
  have hhalf : c₁ / Real.log X ^ 2 = c₁ / 2 / Real.log X ^ 2 + c₁ / 2 / Real.log X ^ 2 := by ring
  linarith [hdouble, hsplit, hdiag_le, hdiag_cmp, hhalf]

end CasuCasu.GrowingPrimeLowerBound
