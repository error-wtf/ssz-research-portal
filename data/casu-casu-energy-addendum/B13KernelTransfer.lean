import Mathlib
import KernelLocalization

/-!
# B13KernelTransfer — Unconditional Piecewise-`C¹` Bernoulli-`B₃` Transfer for `b13W4`

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `KernelLocalization`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Closes the `PAPER_ONLY` B13 piecewise-`C¹` integration-by-parts transfer documented in
`KernelLocalization.lean` (§2.2):
- Exact compact support of `b13phi1`, `b13phi2`, `b13phi3` on `[0, 4 * b13a]` and of `b13W4`, `b13g`
  on `[1, 5/4]`.
- Exact elementary bounds `|b13phi3| ≤ 3`, `|b13phi2| ≤ 4`, `|b13phi1| ≤ 1/2`, and `|b13g'''| ≤ 65`
  on `[1, 5/4]` away from knots `x_j = exp(j * b13a)`.
- Exact cell-by-cell Bernoulli `B₁ → B₂ → B₃` integration by parts for the quadrature residual
  `b13QuadErr h := h * ∑_{m ∈ Icc 1 ⌈(5/4)/h⌉₊} b13g (m * h) - ∫ v in (1 : ℝ)..(5 / 4), b13g v`.
- Unconditional cubic kernel bound `|b13QuadErr h| ≤ (129 / 192) * h ^ 3` for all `h > 0`.
- Unconditional specialization `b13_low_pairs_bound_X_five_sixths_uncond` (eliminating `hK`!).

**Honesty note:** This closes the B13 low-pair kernel transfer (`X^{-1/2} log X` on `d e ≤ X^{5/6}`);
it does NOT bound the remaining high-product sum `S_X` or standalone Casu–Casu RH.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory Set

set_option autoImplicit false

namespace CasuCasu.B13KernelTransfer

open CasuCasu.KernelLocalization

/-- Periodic Bernoulli polynomials `B₁(u) = u - 1/2`, `B₂(u) = u² - u + 1/6`. -/
noncomputable def bernoulliB1 (u : ℝ) : ℝ := u - 1 / 2
noncomputable def bernoulliB2 (u : ℝ) : ℝ := u ^ 2 - u + 1 / 6

/-- Piecewise-defined derivatives of `b13g` (agreeing with actual derivatives away from knots). -/
noncomputable def b13g1 (v : ℝ) : ℝ :=
  if 0 < v then (b13phi2 (Real.log v) - b13phi1 (Real.log v)) / v ^ 2 else 0

noncomputable def b13g2 (v : ℝ) : ℝ :=
  if 0 < v then (b13phi3 (Real.log v) - 3 * b13phi2 (Real.log v) + 2 * b13phi1 (Real.log v)) / v ^ 3 else 0

noncomputable def b13g3 (v : ℝ) : ℝ :=
  if 0 < v then (-6 * b13phi3 (Real.log v) + 11 * b13phi2 (Real.log v) - 6 * b13phi1 (Real.log v)) / v ^ 4 else 0

/-- Smooth polynomial pieces on the open interval `(exp(k * a), exp((k+1) * a))`. -/
noncomputable def b13p1 (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (t - (j : ℝ) * b13a) ^ 2 / 2

noncomputable def b13p2 (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (t - (j : ℝ) * b13a)

noncomputable def b13p3 (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)

/-- Knot positions `x_j = exp(j * b13a)` for `j = 0, 1, 2, 3, 4` (`x_0 = 1`, `x_4 = 5/4`). -/
noncomputable def b13knot (j : ℕ) : ℝ := Real.exp ((j : ℝ) * b13a)

/-- Smooth piece `b13g2Piece k v` matching `b13g2` on `(b13knot k, b13knot (k + 1))`. -/
noncomputable def b13g2Piece (k : ℕ) (v : ℝ) : ℝ :=
  if k = 4 then 0
  else (b13p3 k - 3 * b13p2 k (Real.log v) + 2 * b13p1 k (Real.log v)) / v ^ 3

noncomputable def b13g3Piece (k : ℕ) (v : ℝ) : ℝ :=
  if k = 4 then 0
  else (-6 * b13p3 k + 11 * b13p2 k (Real.log v) - 6 * b13p1 k (Real.log v)) / v ^ 4

/-- B13 quadrature error `K₄(h) = h ∑_{m=1}^{⌈(5/4)/h⌉₊} b13g(m h) - ∫₁^{5/4} b13g(v) dv`. -/
noncomputable def b13QuadErr (h : ℝ) : ℝ :=
  h * (∑ m ∈ Finset.Icc 1 ⌈(5 / 4 : ℝ) / h⌉₊, b13g ((m : ℝ) * h)) -
    ∫ v in (1 : ℝ)..(5 / 4 : ℝ), b13g v

/-! ## Support & elementary bounds -/

lemma b13a_pos : 0 < b13a := b13a_bounds.1

lemma four_mul_b13a : 4 * b13a = Real.log (5 / 4 : ℝ) := by
  unfold b13a; ring

lemma b13knot_zero : b13knot 0 = 1 := by simp [b13knot]

lemma b13knot_four : b13knot 4 = 5 / 4 := by
  unfold b13knot
  rw [show ((4 : ℕ) : ℝ) * b13a = Real.log (5 / 4 : ℝ) by push_cast; exact four_mul_b13a]
  exact Real.exp_log (by norm_num)

lemma b13knot_strictMono : StrictMono b13knot := fun i j hij =>
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hij) b13a_pos)

lemma b13phi1_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) : b13phi1 t = 0 := by
  unfold b13phi1 KernelLocalization.posPart
  refine Finset.sum_eq_zero fun j _ => ?_
  have : t - (j : ℝ) * b13a ≤ 0 := by nlinarith [b13a_pos, Nat.cast_nonneg (α := ℝ) j]
  simp [max_eq_right this]

lemma b13phi1_eq_zero_of_ge {t : ℝ} (ht : 4 * b13a ≤ t) : b13phi1 t = 0 := by
  unfold b13phi1 KernelLocalization.posPart
  have h0 : ∀ j ∈ Finset.range 5,
      ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0 ^ 2 / 2 =
      (t ^ 2 / 2) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) -
      (t * b13a) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ)) +
      (b13a ^ 2 / 2) * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ) ^ 2) := fun j hj => by
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
    have hnn : 0 ≤ t - (j : ℝ) * b13a := by nlinarith [b13a_pos]
    rw [max_eq_left hnn]; ring
  rw [Finset.sum_congr rfl h0, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases b13_binomial_sums with ⟨s0, s1, s2, _⟩
  rw [s0, s1, s2]; ring

lemma b13phi2_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) : b13phi2 t = 0 := by
  unfold b13phi2 KernelLocalization.posPart
  refine Finset.sum_eq_zero fun j _ => ?_
  have : t - (j : ℝ) * b13a ≤ 0 := by nlinarith [b13a_pos, Nat.cast_nonneg (α := ℝ) j]
  simp [max_eq_right this]

lemma b13phi2_eq_zero_of_ge {t : ℝ} (ht : 4 * b13a ≤ t) : b13phi2 t = 0 := by
  unfold b13phi2 KernelLocalization.posPart
  have h0 : ∀ j ∈ Finset.range 5,
      ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0 =
      t * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) -
      b13a * (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ)) := fun j hj => by
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
    have hnn : 0 ≤ t - (j : ℝ) * b13a := by nlinarith [b13a_pos]
    rw [max_eq_left hnn]; ring
  rw [Finset.sum_congr rfl h0, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases b13_binomial_sums with ⟨s0, s1, _, _⟩
  rw [s0, s1]; ring

lemma b13phi3_eq_zero_of_lt {t : ℝ} (ht : t < 0) : b13phi3 t = 0 := by
  unfold b13phi3
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ¬ (j : ℝ) * b13a ≤ t := by nlinarith [b13a_pos, Nat.cast_nonneg (α := ℝ) j]
  simp [this]

lemma b13phi3_eq_zero_of_ge {t : ℝ} (ht : 4 * b13a ≤ t) : b13phi3 t = 0 := by
  unfold b13phi3
  have h0 : ∀ j ∈ Finset.range 5,
      ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (if (j : ℝ) * b13a ≤ t then 1 else 0) =
      ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) := fun j hj => by
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ 4)
    rw [ite_eq_left (by nlinarith [b13a_pos]), mul_one]
  rw [Finset.sum_congr rfl h0, b13_binomial_sums.1]

lemma b13phi3_eq_p3 {k : ℕ} (hk : k ≤ 3) {t : ℝ} (hlo : (k : ℝ) * b13a ≤ t)
    (hhi : t < ((k + 1 : ℕ) : ℝ) * b13a) : b13phi3 t = b13p3 k := by
  unfold b13phi3 b13p3
  have hsub : Finset.range (k + 1) ⊆ Finset.range 5 := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ k)
    rw [ite_eq_left (by nlinarith [b13a_pos]), mul_one]
  · intro j _ hjn
    have hjk : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      simp only [Finset.mem_range, not_lt] at hjn; exact_mod_cast hjn
    rw [ite_eq_right (by nlinarith [b13a_pos]), mul_zero]

lemma b13phi2_eq_p2 {k : ℕ} (hk : k ≤ 3) {t : ℝ} (hlo : (k : ℝ) * b13a ≤ t)
    (hhi : t ≤ ((k + 1 : ℕ) : ℝ) * b13a) : b13phi2 t = b13p2 k t := by
  unfold b13phi2 b13p2 KernelLocalization.posPart
  have hsub : Finset.range (k + 1) ⊆ Finset.range 5 := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ k)
    rw [max_eq_left (by nlinarith [b13a_pos])]
  · intro j _ hjn
    have hjk : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      simp only [Finset.mem_range, not_lt] at hjn; exact_mod_cast hjn
    rw [max_eq_right (by nlinarith [b13a_pos]), mul_zero]

lemma b13phi1_eq_p1 {k : ℕ} (hk : k ≤ 3) {t : ℝ} (hlo : (k : ℝ) * b13a ≤ t)
    (hhi : t ≤ ((k + 1 : ℕ) : ℝ) * b13a) : b13phi1 t = b13p1 k t := by
  unfold b13phi1 b13p1 KernelLocalization.posPart
  have hsub : Finset.range (k + 1) ⊆ Finset.range 5 := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ k)
    rw [max_eq_left (by nlinarith [b13a_pos])]
  · intro j _ hjn
    have hjk : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      simp only [Finset.mem_range, not_lt] at hjn; exact_mod_cast hjn
    rw [max_eq_right (by nlinarith [b13a_pos])]; ring

lemma abs_b13phi3_le_three (t : ℝ) : |b13phi3 t| ≤ 3 := by
  by_cases hlt : t < 0
  · rw [b13phi3_eq_zero_of_lt hlt]; norm_num
  by_cases hge : 4 * b13a ≤ t
  · rw [b13phi3_eq_zero_of_ge hge]; norm_num
  push Not at hlt hge
  have hp : ∀ k : ℕ, k ≤ 3 → |b13p3 k| ≤ 3 := fun k hk => by
    interval_cases k <;> norm_num [b13p3, Finset.sum_range_succ, Nat.choose]
  by_cases h1 : t < 1 * b13a
  · rw [b13phi3_eq_p3 (k := 0) (by omega) (by simpa using hlt) (by simpa using h1)]; exact hp 0 (by omega)
  by_cases h2 : t < 2 * b13a
  · rw [b13phi3_eq_p3 (k := 1) (by omega) (by push_cast; linarith) (by push_cast; linarith)]; exact hp 1 (by omega)
  by_cases h3 : t < 3 * b13a
  · rw [b13phi3_eq_p3 (k := 2) (by omega) (by push_cast; linarith) (by push_cast; linarith)]; exact hp 2 (by omega)
  · rw [b13phi3_eq_p3 (k := 3) (by omega) (by push_cast; linarith) (by push_cast; linarith)]; exact hp 3 (by omega)

lemma abs_b13phi2_le_four (t : ℝ) : |b13phi2 t| ≤ 4 := by
  by_cases hlt : t ≤ 0
  · rw [b13phi2_eq_zero_of_le hlt]; norm_num
  by_cases hge : 4 * b13a ≤ t
  · rw [b13phi2_eq_zero_of_ge hge]; norm_num
  push Not at hlt hge
  have h4a : 4 * b13a < 1 / 4 := b13a_bounds.2
  unfold b13phi2 KernelLocalization.posPart
  calc |∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0|
      ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| * (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (le_max_right (t - (j : ℝ) * b13a) 0)]
          exact mul_le_mul_of_nonneg_left
            (max_le (by nlinarith [b13a_pos, Nat.cast_nonneg (α := ℝ) j]) (by norm_num)) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) * (1 / 4) := (Finset.sum_mul _ _ _).symm
    _ = 4 := by rw [b13_binomial_sums.2.2.2]; norm_num

lemma abs_b13phi1_le_half (t : ℝ) : |b13phi1 t| ≤ 1 / 2 := by
  by_cases hlt : t ≤ 0
  · rw [b13phi1_eq_zero_of_le hlt]; norm_num
  by_cases hge : 4 * b13a ≤ t
  · rw [b13phi1_eq_zero_of_ge hge]; norm_num
  push Not at hlt hge
  have h4a : 4 * b13a < 1 / 4 := b13a_bounds.2
  unfold b13phi1 KernelLocalization.posPart
  calc |∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0 ^ 2 / 2|
      ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * max (t - (j : ℝ) * b13a) 0 ^ 2 / 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| * ((1 / 4 : ℝ) ^ 2 / 2) :=
        Finset.sum_le_sum fun j _ => by
          have hm : max (t - (j : ℝ) * b13a) 0 ≤ 1 / 4 :=
            max_le (by nlinarith [b13a_pos, Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
          have hsq : max (t - (j : ℝ) * b13a) 0 ^ 2 / 2 ≤ (1 / 4 : ℝ) ^ 2 / 2 := by
            have := le_max_right (t - (j : ℝ) * b13a) 0; nlinarith
          rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg (max (t - (j : ℝ) * b13a) 0)) (by norm_num))]
          exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) * ((1 / 4) ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
    _ = 1 / 2 := by rw [b13_binomial_sums.2.2.2]; norm_num

lemma abs_b13g2_le_16 (v : ℝ) : |b13g2 v| ≤ 16 := by
  by_cases h1 : v < 1
  · unfold b13g2
    by_cases hpos : 0 < v
    · have hl : Real.log v < 0 := Real.log_neg hpos h1
      rw [ite_eq_left hpos, b13phi1_eq_zero_of_le hl.le, b13phi2_eq_zero_of_le hl.le,
          b13phi3_eq_zero_of_lt hl]; simp
    · simp [hpos]
  push Not at h1
  have hpos : 0 < v := by linarith
  unfold b13g2; rw [ite_eq_left hpos, abs_div, abs_of_pos (pow_pos hpos 3)]
  have h1p := abs_b13phi1_le_half (Real.log v)
  have h2p := abs_b13phi2_le_four (Real.log v)
  have h3p := abs_b13phi3_le_three (Real.log v)
  have hnum : |b13phi3 (Real.log v) - 3 * b13phi2 (Real.log v) + 2 * b13phi1 (Real.log v)| ≤ 16 := by
    have ha := abs_add_le (b13phi3 (Real.log v) - 3 * b13phi2 (Real.log v)) (2 * b13phi1 (Real.log v))
    have hb := abs_sub (b13phi3 (Real.log v)) (3 * b13phi2 (Real.log v))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hb
    linarith
  exact (div_le_div_of_nonneg_right hnum (pow_pos hpos 3).le).trans
    (div_le_self (by norm_num) (one_le_pow₀ h1))

lemma abs_b13g3_le_65 (v : ℝ) : |b13g3 v| ≤ 65 := by
  by_cases h1 : v < 1
  · unfold b13g3
    by_cases hpos : 0 < v
    · have hl : Real.log v < 0 := Real.log_neg hpos h1
      rw [ite_eq_left hpos, b13phi1_eq_zero_of_le hl.le, b13phi2_eq_zero_of_le hl.le,
          b13phi3_eq_zero_of_lt hl]; simp
    · simp [hpos]
  push Not at h1
  have hpos : 0 < v := by linarith
  unfold b13g3; rw [ite_eq_left hpos, abs_div, abs_of_pos (pow_pos hpos 4)]
  have h1p := abs_b13phi1_le_half (Real.log v)
  have h2p := abs_b13phi2_le_four (Real.log v)
  have h3p := abs_b13phi3_le_three (Real.log v)
  have hnum : |-6 * b13phi3 (Real.log v) + 11 * b13phi2 (Real.log v) - 6 * b13phi1 (Real.log v)| ≤ 65 := by
    have ha := abs_sub (-6 * b13phi3 (Real.log v) + 11 * b13phi2 (Real.log v)) (6 * b13phi1 (Real.log v))
    have hb := abs_add_le (-6 * b13phi3 (Real.log v)) (11 * b13phi2 (Real.log v))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at ha
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11)] at hb
    linarith
  exact (div_le_div_of_nonneg_right hnum (pow_pos hpos 4).le).trans
    (div_le_self (by norm_num) (one_le_pow₀ h1))

lemma b13g_eq_zero_of_le {v : ℝ} (hv : v ≤ 1) : b13g v = 0 := by
  unfold b13g b13W4
  by_cases hpos : 0 < v
  · rw [ite_eq_left hpos, ite_eq_left hpos, b13phi1_eq_zero_of_le (Real.log_nonpos hpos.le hv), zero_div]
  · simp [hpos]

lemma b13g_eq_zero_of_ge {v : ℝ} (hv : 5 / 4 ≤ v) : b13g v = 0 := by
  have hpos : 0 < v := by linarith
  unfold b13g b13W4
  rw [ite_eq_left hpos, ite_eq_left hpos,
      b13phi1_eq_zero_of_ge (by rw [four_mul_b13a]; exact Real.log_le_log (by norm_num) hv), zero_div]

lemma b13g1_eq_zero_of_le {v : ℝ} (hv : v ≤ 1) : b13g1 v = 0 := by
  unfold b13g1
  by_cases hpos : 0 < v
  · rw [ite_eq_left hpos, b13phi1_eq_zero_of_le (Real.log_nonpos hpos.le hv),
        b13phi2_eq_zero_of_le (Real.log_nonpos hpos.le hv)]; simp
  · simp [hpos]

lemma b13g1_eq_zero_of_ge {v : ℝ} (hv : 5 / 4 ≤ v) : b13g1 v = 0 := by
  have hpos : 0 < v := by linarith
  unfold b13g1
  rw [ite_eq_left hpos,
      b13phi1_eq_zero_of_ge (by rw [four_mul_b13a]; exact Real.log_le_log (by norm_num) hv),
      b13phi2_eq_zero_of_ge (by rw [four_mul_b13a]; exact Real.log_le_log (by norm_num) hv)]; simp

lemma b13g2_eq_zero_of_lt {v : ℝ} (hv : v < 1) : b13g2 v = 0 := by
  unfold b13g2
  by_cases hpos : 0 < v
  · have hl : Real.log v < 0 := Real.log_neg hpos hv
    rw [ite_eq_left hpos, b13phi1_eq_zero_of_le hl.le, b13phi2_eq_zero_of_le hl.le,
        b13phi3_eq_zero_of_lt hl]; simp
  · simp [hpos]

lemma b13g2_eq_zero_of_ge {v : ℝ} (hv : 5 / 4 ≤ v) : b13g2 v = 0 := by
  have hpos : 0 < v := by linarith
  have hl : 4 * b13a ≤ Real.log v := by rw [four_mul_b13a]; exact Real.log_le_log (by norm_num) hv
  unfold b13g2
  rw [ite_eq_left hpos, b13phi1_eq_zero_of_ge hl, b13phi2_eq_zero_of_ge hl, b13phi3_eq_zero_of_ge hl]; simp

lemma b13g3_eq_zero_of_lt {v : ℝ} (hv : v < 1) : b13g3 v = 0 := by
  unfold b13g3
  by_cases hpos : 0 < v
  · have hl : Real.log v < 0 := Real.log_neg hpos hv
    rw [ite_eq_left hpos, b13phi1_eq_zero_of_le hl.le, b13phi2_eq_zero_of_le hl.le,
        b13phi3_eq_zero_of_lt hl]; simp
  · simp [hpos]

lemma b13g3_eq_zero_of_ge {v : ℝ} (hv : 5 / 4 ≤ v) : b13g3 v = 0 := by
  have hpos : 0 < v := by linarith
  have hl : 4 * b13a ≤ Real.log v := by rw [four_mul_b13a]; exact Real.log_le_log (by norm_num) hv
  unfold b13g3
  rw [ite_eq_left hpos, b13phi1_eq_zero_of_ge hl, b13phi2_eq_zero_of_ge hl, b13phi3_eq_zero_of_ge hl]; simp

/-! ## Measurability, continuity & derivatives -/

lemma measurable_b13phi1 : Measurable b13phi1 := by
  unfold b13phi1 KernelLocalization.posPart
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (((measurable_id.sub measurable_const).max measurable_const).pow_const 2) |>.div_const 2

lemma measurable_b13phi2 : Measurable b13phi2 := by
  unfold b13phi2 KernelLocalization.posPart
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    ((measurable_id.sub measurable_const).max measurable_const)

lemma measurable_b13phi3 : Measurable b13phi3 := by
  unfold b13phi3
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const)

lemma measurable_b13g2 : Measurable b13g2 := by
  unfold b13g2
  exact Measurable.ite measurableSet_Ioi
    ((((measurable_b13phi3.comp Real.measurable_log).sub
      (measurable_const.mul (measurable_b13phi2.comp Real.measurable_log))).add
      (measurable_const.mul (measurable_b13phi1.comp Real.measurable_log))).div (measurable_id.pow_const 3))
    measurable_const

lemma measurable_b13g3 : Measurable b13g3 := by
  unfold b13g3
  exact Measurable.ite measurableSet_Ioi
    ((((measurable_const.mul (measurable_b13phi3.comp Real.measurable_log)).add
      (measurable_const.mul (measurable_b13phi2.comp Real.measurable_log))).sub
      (measurable_const.mul (measurable_b13phi1.comp Real.measurable_log))).div (measurable_id.pow_const 4))
    measurable_const

lemma hasDerivAt_posPart_sq_half (t : ℝ) :
    HasDerivAt (fun x : ℝ => KernelLocalization.posPart x ^ 2 / 2) (KernelLocalization.posPart t) t := by
  by_cases ht : 0 < t
  · have hev : (fun x : ℝ => KernelLocalization.posPart x ^ 2 / 2) =ᶠ[nhds t] (fun x : ℝ => x ^ 2 / 2) := by
      filter_upwards [lt_mem_nhds ht] with x hx; unfold KernelLocalization.posPart; rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    simpa [KernelLocalization.posPart, max_eq_left ht.le] using hd.congr_of_eventuallyEq hev
  · by_cases hlt : t < 0
    · have hev : (fun x : ℝ => KernelLocalization.posPart x ^ 2 / 2) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds hlt] with x hx; unfold KernelLocalization.posPart; rw [max_eq_right hx.le]; norm_num
      simpa [KernelLocalization.posPart, max_eq_right hlt.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have ht0 : t = 0 := by linarith
      subst ht0
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ x : ℝ, ‖x⁻¹ • (KernelLocalization.posPart (0 + x) ^ 2 / 2 - KernelLocalization.posPart 0 ^ 2 / 2)‖ ≤ |x| / 2 := fun x => by
        simp only [zero_add, KernelLocalization.posPart, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        by_cases hx : 0 ≤ x
        · rw [max_eq_left hx]
          by_cases hx0 : x = 0
          · subst hx0; simp
          · rw [abs_mul, abs_inv, abs_of_nonneg hx, abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos two_pos]
            field_simp [hx0]; linarith
        · rw [max_eq_right (le_of_not_ge hx)]; simp; positivity
      have hlim : Filter.Tendsto (fun x : ℝ => |x| / 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).div_const 2
      simpa [KernelLocalization.posPart] using tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hbd hlim)

lemma hasDerivAt_b13phi1 (t : ℝ) : HasDerivAt b13phi1 (b13phi2 t) t := by
  unfold b13phi1 b13phi2
  exact HasDerivAt.fun_sum fun j _ => by
    have h1 : HasDerivAt (fun x : ℝ => KernelLocalization.posPart (x - (j : ℝ) * b13a) ^ 2 / 2) (KernelLocalization.posPart (t - (j : ℝ) * b13a)) t := by
      simpa only [Function.comp_def, mul_one] using (hasDerivAt_posPart_sq_half (t - (j : ℝ) * b13a)).comp t ((hasDerivAt_id' t).sub_const _)
    simpa [mul_div_assoc] using h1.const_mul (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ))

lemma continuous_b13phi1 : Continuous b13phi1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_b13phi1 t).continuousAt

lemma continuous_b13phi2 : Continuous b13phi2 := by
  unfold b13phi2 KernelLocalization.posPart
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

lemma hasDerivAt_b13g_all (v : ℝ) : HasDerivAt b13g (b13g1 v) v := by
  by_cases hv : 0 < v
  · have hev : b13g =ᶠ[nhds v] (fun x : ℝ => b13phi1 (Real.log x) / x) := by
      filter_upwards [lt_mem_nhds hv] with x hx; unfold b13g b13W4; rw [ite_eq_left hx, ite_eq_left hx]
    have hd := ((hasDerivAt_b13phi1 (Real.log v)).comp v (Real.hasDerivAt_log hv.ne')).div (hasDerivAt_id' v) hv.ne'
    have hval : (b13phi2 (Real.log v) * v⁻¹ * v - b13phi1 (Real.log v) * 1) / v ^ 2 = b13g1 v := by
      unfold b13g1; rw [ite_eq_left hv]; field_simp [hv.ne']
    exact (hval ▸ hd).congr_of_eventuallyEq hev
  · push Not at hv
    have hlt : v < 1 := by linarith
    have hev : b13g =ᶠ[nhds v] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hlt] with x hx; exact b13g_eq_zero_of_le hx.le
    simpa [b13g1_eq_zero_of_le hlt.le] using (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_b13g : Continuous b13g :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_b13g_all v).continuousAt

lemma continuous_b13g1 : Continuous b13g1 := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : 0 < v
  · have hev : b13g1 =ᶠ[nhds v] (fun x : ℝ => (b13phi2 (Real.log x) - b13phi1 (Real.log x)) / x ^ 2) := by
      filter_upwards [lt_mem_nhds hv] with x hx; unfold b13g1; rw [ite_eq_left hx]
    exact (((continuous_b13phi2.continuousAt.comp (Real.continuousAt_log hv.ne')).sub
      (continuous_b13phi1.continuousAt.comp (Real.continuousAt_log hv.ne'))).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hv.ne')).congr hev.symm
  · push Not at hv
    have hev : b13g1 =ᶠ[nhds v] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (by linarith : v < 1)] with x hx; exact b13g1_eq_zero_of_le hx.le
    exact continuousAt_const.congr hev.symm

lemma b13g2_jump_eq {j : ℕ} (hj : j ≤ 4) :
    b13g2Piece j (b13knot j) - (if j = 0 then 0 else b13g2Piece (j - 1) (b13knot j)) =
      (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3 := by
  have hlog : Real.log (b13knot j) = (j : ℝ) * b13a := Real.log_exp _
  by_cases hj0 : j = 0
  · subst hj0; simp [b13g2Piece, b13p3, b13p2, b13p1, b13knot]
  by_cases hj4 : j = 4
  · subst hj4
    have hp1 : b13p1 3 (4 * b13a) = 0 := by
      rw [← b13phi1_eq_p1 (k := 3) (by omega) (by push_cast; linarith [b13a_pos]) (by push_cast; linarith)]
      exact b13phi1_eq_zero_of_ge le_rfl
    have hp2 : b13p2 3 (4 * b13a) = 0 := by
      rw [← b13phi2_eq_p2 (k := 3) (by omega) (by push_cast; linarith [b13a_pos]) (by push_cast; linarith)]
      exact b13phi2_eq_zero_of_ge le_rfl
    have hp3 : b13p3 3 = -1 := by norm_num [b13p3, Finset.sum_range_succ, Nat.choose]
    simp only [b13g2Piece, ↓reduceIte, Nat.reduceEqDiff, hlog,
      show ((4 : ℕ) : ℝ) * b13a = 4 * b13a by norm_num, hp1, hp2, hp3]
    norm_num [Nat.choose]; ring
  · have h1 : b13p1 j ((j : ℝ) * b13a) = b13p1 (j - 1) ((j : ℝ) * b13a) := by
      unfold b13p1; rw [show j + 1 = (j - 1 + 1) + 1 by omega, Finset.sum_range_succ, show j - 1 + 1 = j by omega]; simp
    have h2 : b13p2 j ((j : ℝ) * b13a) = b13p2 (j - 1) ((j : ℝ) * b13a) := by
      unfold b13p2; rw [show j + 1 = (j - 1 + 1) + 1 by omega, Finset.sum_range_succ, show j - 1 + 1 = j by omega]; simp
    have h3 : b13p3 j - b13p3 (j - 1) = ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) := by
      unfold b13p3; rw [show j + 1 = (j - 1 + 1) + 1 by omega, Finset.sum_range_succ, show j - 1 + 1 = j by omega]; ring
    simp only [b13g2Piece, show j ≠ 4 by omega, show j - 1 ≠ 4 by omega, hj0, ↓reduceIte, hlog, h1, h2]
    rw [← sub_div]; congr 1; linarith

lemma hasDerivAt_b13g1_eq_g2Piece {k : ℕ} (hk : k ≤ 3) {v : ℝ}
    (hlo : b13knot k < v) (hhi : v < b13knot (k + 1)) :
    HasDerivAt b13g1 (b13g2 v) v ∧ HasDerivAt (b13g2Piece k) (b13g3Piece k v) v := by
  have hv_pos : 0 < v := lt_trans (Real.exp_pos _) hlo
  have ht_lo : (k : ℝ) * b13a < Real.log v := by
    have := Real.log_lt_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this
  have ht_hi : Real.log v < ((k + 1 : ℕ) : ℝ) * b13a := by
    have := Real.log_lt_log hv_pos hhi; rwa [b13knot, Real.log_exp] at this
  have hp2_d : ∀ t : ℝ, HasDerivAt (b13p2 k) (b13p3 k) t := fun t => by
    unfold b13p2 b13p3; exact HasDerivAt.fun_sum fun j _ => by
      simpa using ((hasDerivAt_id' t).sub_const _).const_mul (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ))
  have hp1_d : ∀ t : ℝ, HasDerivAt (b13p1 k) (b13p2 k t) t := fun t => by
    unfold b13p1 b13p2; exact HasDerivAt.fun_sum fun j _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x - (j : ℝ) * b13a) ^ 2 / 2) (t - (j : ℝ) * b13a) t := by
        convert (((hasDerivAt_id' t).sub_const _).pow 2).div_const 2 using 1; ring
      simpa [mul_div_assoc] using h1.const_mul (((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ))
  have hg1_ev : b13g1 =ᶠ[nhds v] (fun x : ℝ => (b13p2 k (Real.log x) - b13p1 k (Real.log x)) / x ^ 2) := by
    filter_upwards [Filter.inter_mem (lt_mem_nhds hlo) (gt_mem_nhds hhi)] with x ⟨hx1, hx2⟩
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx1
    have hxl1 : (k : ℝ) * b13a ≤ Real.log x := by
      have := Real.log_lt_log (Real.exp_pos _) hx1; rw [Real.log_exp] at this; exact this.le
    have hxl2 : Real.log x ≤ ((k + 1 : ℕ) : ℝ) * b13a := by
      have := Real.log_lt_log hx_pos hx2; rw [b13knot, Real.log_exp] at this; exact this.le
    unfold b13g1; rw [ite_eq_left hx_pos, b13phi2_eq_p2 hk hxl1 hxl2, b13phi1_eq_p1 hk hxl1 hxl2]
  constructor
  · have hd := (((hp2_d (Real.log v)).comp v (Real.hasDerivAt_log hv_pos.ne')).sub
        ((hp1_d (Real.log v)).comp v (Real.hasDerivAt_log hv_pos.ne'))).div
        ((hasDerivAt_id' v).pow 2) (pow_ne_zero 2 hv_pos.ne')
    have hval : ((b13p3 k * v⁻¹ - b13p2 k (Real.log v) * v⁻¹) * v ^ 2 -
        (b13p2 k (Real.log v) - b13p1 k (Real.log v)) * (2 * v ^ 1 * 1)) / (v ^ 2) ^ 2 = b13g2 v := by
      unfold b13g2
      rw [ite_eq_left hv_pos, b13phi3_eq_p3 hk ht_lo.le ht_hi, b13phi2_eq_p2 hk ht_lo.le ht_hi.le,
          b13phi1_eq_p1 hk ht_lo.le ht_hi.le]
      field_simp [hv_pos.ne']; ring
    exact (hval ▸ hd).congr_of_eventuallyEq hg1_ev
  · have hne4 : k ≠ 4 := by omega
    have hg2e : b13g2Piece k = fun x => (b13p3 k - 3 * b13p2 k (Real.log x) + 2 * b13p1 k (Real.log x)) / x ^ 3 := by
      ext x; simp [b13g2Piece, hne4]
    have hg3e : b13g3Piece k v = (-6 * b13p3 k + 11 * b13p2 k (Real.log v) - 6 * b13p1 k (Real.log v)) / v ^ 4 := by
      simp [b13g3Piece, hne4]
    rw [hg2e, hg3e]
    have hnum : HasDerivAt (fun x : ℝ => b13p3 k - 3 * b13p2 k (Real.log x) + 2 * b13p1 k (Real.log x))
        (0 - 3 * (b13p3 k * v⁻¹) + 2 * (b13p2 k (Real.log v) * v⁻¹)) v := by
      have d2 : HasDerivAt (fun x : ℝ => 3 * b13p2 k (Real.log x)) (3 * (b13p3 k * v⁻¹)) v :=
        ((hp2_d (Real.log v)).comp v (Real.hasDerivAt_log hv_pos.ne')).const_mul 3
      have d1 : HasDerivAt (fun x : ℝ => 2 * b13p1 k (Real.log x)) (2 * (b13p2 k (Real.log v) * v⁻¹)) v :=
        ((hp1_d (Real.log v)).comp v (Real.hasDerivAt_log hv_pos.ne')).const_mul 2
      exact ((hasDerivAt_const v (b13p3 k)).sub d2).add d1
    have hd := hnum.div ((hasDerivAt_id' v).pow 3) (pow_ne_zero 3 hv_pos.ne')
    exact hd.congr_deriv (by dsimp only [id_eq, Pi.pow_apply]; field_simp [hv_pos.ne']; ring)

lemma bernoulliB2_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |bernoulliB2 u| ≤ 1 / 6 := by
  unfold bernoulliB2
  have hq1 : -1 / 4 ≤ u ^ 2 - u := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq2 : u ^ 2 - u ≤ 0 := by nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma integrable_b13g2_interval (a b : ℝ) : IntervalIntegrable b13g2 volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (16 : ℝ)) (hs := (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))).mono'
    measurable_b13g2.aestronglyMeasurable ?_
  filter_upwards with v; simpa [Real.norm_eq_abs] using abs_b13g2_le_16 v

lemma integrable_b13g3_interval (a b : ℝ) : IntervalIntegrable b13g3 volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (65 : ℝ)) (hs := (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))).mono'
    measurable_b13g3.aestronglyMeasurable ?_
  filter_upwards with v; simpa [Real.norm_eq_abs] using abs_b13g3_le_65 v

/-! ## Step-by-step Bernoulli `B₁ → B₂ → B₃` integration by parts -/

/-- Exact `B₁ → B₂` identity on one cell `[m h, (m+1) h]`. -/
lemma b13_cell_B1_to_B2 {h : ℝ} (hh : 0 < h) (m : ℕ) :
    h * (b13g ((m : ℝ) * h) + b13g (((m + 1 : ℕ) : ℝ) * h)) / 2 -
      (∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), b13g v) =
    (h ^ 2 / 12) * (b13g1 (((m + 1 : ℕ) : ℝ) * h) - b13g1 ((m : ℝ) * h)) -
      (h ^ 2 / 2) * ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
        bernoulliB2 (v / h - (m : ℝ)) * b13g2 v := by
  set a := (m : ℝ) * h
  set b := ((m + 1 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hba : b - a = h := by dsimp only [a, b]; push_cast; ring
  have hB1 : h * (b13g a + b13g b) / 2 - (∫ v in a..b, b13g v) =
      h * ∫ v in a..b, bernoulliB1 (v / h - (m : ℝ)) * b13g1 v := by
    have hder : ∀ v ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => h * bernoulliB1 (x / h - (m : ℝ)) * b13g x)
          (b13g v + h * bernoulliB1 (v / h - (m : ℝ)) * b13g1 v) v := fun v _ => by
      have hd1 : HasDerivAt (fun x : ℝ => h * bernoulliB1 (x / h - (m : ℝ))) 1 v := by
        unfold bernoulliB1
        convert (((hasDerivAt_id' v).div_const h).sub_const _ |>.sub_const (1 / 2)).const_mul h using 1
        field_simp [hh.ne']
      exact ((hd1.mul (hasDerivAt_b13g_all v)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hc1 : IntervalIntegrable b13g volume a b := continuous_b13g.intervalIntegrable a b
    have hc2 : IntervalIntegrable (fun v : ℝ => h * bernoulliB1 (v / h - (m : ℝ)) * b13g1 v) volume a b :=
      ((continuous_const.mul (by unfold bernoulliB1; fun_prop)).mul continuous_b13g1).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc1.add hc2)
    rw [intervalIntegral.integral_add hc1 hc2] at hftc
    have h0 : bernoulliB1 (a / h - (m : ℝ)) = -1 / 2 := by
      dsimp only [a]; rw [mul_div_cancel_right₀ _ hh.ne']; unfold bernoulliB1; ring
    have h1 : bernoulliB1 (b / h - (m : ℝ)) = 1 / 2 := by
      dsimp only [b]; rw [mul_div_cancel_right₀ _ hh.ne']; push_cast; unfold bernoulliB1; ring
    rw [h0, h1] at hftc
    have hmul : (∫ v in a..b, h * (bernoulliB1 (v / h - (m : ℝ)) * b13g1 v)) =
        h * ∫ v in a..b, bernoulliB1 (v / h - (m : ℝ)) * b13g1 v := intervalIntegral.integral_const_mul _ _
    have hrew : (∫ v in a..b, h * bernoulliB1 (v / h - (m : ℝ)) * b13g1 v) =
        h * ∫ v in a..b, bernoulliB1 (v / h - (m : ℝ)) * b13g1 v := by
      rw [← hmul]; congr 1; ext v; ring
    rw [hrew] at hftc; linarith
  have hB2 : h * (∫ v in a..b, bernoulliB1 (v / h - (m : ℝ)) * b13g1 v) =
      (h ^ 2 / 12) * (b13g1 b - b13g1 a) -
      (h ^ 2 / 2) * ∫ v in a..b, bernoulliB2 (v / h - (m : ℝ)) * b13g2 v := by
    let F : ℝ → ℝ := fun x => (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g1 x
    have hF_cont : Continuous F :=
      ((continuous_const.mul (by unfold bernoulliB2; fun_prop)).mul continuous_b13g1)
    have hder_F : ∀ x : ℝ, (∀ j ∈ Finset.range 5, x ≠ b13knot j) →
        HasDerivAt F (h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x +
          (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) x := fun x hne => by
      have hB2d : HasDerivAt (fun y : ℝ => (h ^ 2 / 2) * bernoulliB2 (y / h - (m : ℝ)))
          (h * bernoulliB1 (x / h - (m : ℝ))) x := by
        unfold bernoulliB2 bernoulliB1
        have hlin : HasDerivAt (fun y : ℝ => y / h - (m : ℝ)) (1 / h) x := by
          simpa using ((hasDerivAt_id' x).div_const h).sub_const (m : ℝ)
        have hd' : HasDerivAt (fun y : ℝ => (h ^ 2 / 2) * ((y / h - (m : ℝ)) ^ 2 - (y / h - (m : ℝ)) + 1 / 6)) (h * (x / h - (m : ℝ) - 1 / 2)) x := by
          have hq := ((hlin.pow 2).sub hlin).add_const (1 / 6)
          exact (hq.const_mul (h ^ 2 / 2)).congr_deriv (by push_cast; field_simp [hh.ne'])
        exact hd'
      have hg1d : HasDerivAt b13g1 (b13g2 x) x := by
        by_cases hlt : x < 1
        · have hev : b13g1 =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
            filter_upwards [gt_mem_nhds hlt] with y hy; exact b13g1_eq_zero_of_le hy.le
          simpa [b13g2_eq_zero_of_lt hlt] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
        by_cases hge : 5 / 4 < x
        · have hev : b13g1 =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
            filter_upwards [lt_mem_nhds hge] with y hy; exact b13g1_eq_zero_of_ge hy.le
          simpa [b13g2_eq_zero_of_ge hge.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
        push Not at hlt hge
        have h0 := hne 0 (by decide); rw [b13knot_zero] at h0
        have h4 := hne 4 (by decide); rw [b13knot_four] at h4
        have hlt4 : x < b13knot 4 := by rw [b13knot_four]; exact lt_of_le_of_ne hge h4
        have hgt0 : b13knot 0 < x := by rw [b13knot_zero]; exact lt_of_le_of_ne hlt h0.symm
        by_cases hk1 : x < b13knot 1
        · exact (hasDerivAt_b13g1_eq_g2Piece (k := 0) (by omega) hgt0 hk1).1
        have h1 := hne 1 (by decide)
        by_cases hk2 : x < b13knot 2
        · exact (hasDerivAt_b13g1_eq_g2Piece (k := 1) (by omega) (lt_of_le_of_ne (not_lt.mp hk1) h1.symm) hk2).1
        have h2 := hne 2 (by decide)
        by_cases hk3 : x < b13knot 3
        · exact (hasDerivAt_b13g1_eq_g2Piece (k := 2) (by omega) (lt_of_le_of_ne (not_lt.mp hk2) h2.symm) hk3).1
        have h3 := hne 3 (by decide)
        exact (hasDerivAt_b13g1_eq_g2Piece (k := 3) (by omega) (lt_of_le_of_ne (not_lt.mp hk3) h3.symm) hlt4).1
      exact (hB2d.mul hg1d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hftc_gen : ∀ u v : ℝ, u ≤ v →
        (∫ x in u..v, h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x +
          (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) = F v - F u := by
      -- Split [u, v] by the 5 knots (using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le on each piece!)
      have hsub : ∀ p q : ℝ, p ≤ q → (∀ j ∈ Finset.range 5, ¬ (p < b13knot j ∧ b13knot j < q)) →
          (∫ x in p..q, h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x +
            (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) = F q - F p := fun p q hpq hno => by
        have hint : IntervalIntegrable (fun x : ℝ => h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x +
            (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) volume p q :=
          (((continuous_const.mul (by unfold bernoulliB1; fun_prop)).mul continuous_b13g1).intervalIntegrable p q).add
            ((integrable_b13g2_interval p q).continuousOn_mul (by unfold bernoulliB2; fun_prop : Continuous fun x => (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ))).continuousOn)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hF_cont.continuousOn
          (fun x hx => hder_F x fun j hj heq => hno j hj ⟨heq ▸ hx.1, heq ▸ hx.2⟩) hint
      have hsplit_one : ∀ (G : ℝ → ℝ) (p q r : ℝ),
          IntervalIntegrable G volume p q → IntervalIntegrable G volume p r → IntervalIntegrable G volume r q →
          ((∫ x in p..r, G x) = F r - F p) → ((∫ x in r..q, G x) = F q - F r) →
          (∫ x in p..q, G x) = F q - F p := fun G p q r _ h1 h2 e1 e2 => by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, e1, e2]; ring
      let G : ℝ → ℝ := fun x => h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x +
        (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x
      have hG_int : ∀ x y : ℝ, IntervalIntegrable G volume x y := fun x y =>
        (((continuous_const.mul (by unfold bernoulliB1; fun_prop)).mul continuous_b13g1).intervalIntegrable x y).add
          ((integrable_b13g2_interval x y).continuousOn_mul
            (by unfold bernoulliB2; fun_prop : Continuous fun z => (h ^ 2 / 2) * bernoulliB2 (z / h - (m : ℝ))).continuousOn)
      intro u v huv
      let c : ℕ → ℝ := fun j => max u (min v (b13knot j))
      have hge : ∀ j, u ≤ c j := fun j => le_max_left _ _
      have hle : ∀ j, c j ≤ v := fun j => max_le huv (min_le_left _ _)
      have hmono : ∀ i j, i ≤ j → c i ≤ c j := fun i j hij =>
        max_le_max_left _ (min_le_min_left _ (b13knot_strictMono.monotone hij))
      have hL : (∫ x in u..c 0, G x) = F (c 0) - F u :=
        hsub u (c 0) (hge 0) fun j _ ⟨h1, h2⟩ => by
          have hj0 : b13knot 0 ≤ b13knot j := b13knot_strictMono.monotone (Nat.zero_le j)
          have hc0 : c 0 ≤ b13knot 0 ∨ c 0 = u := by
            dsimp only [c]; by_cases hu0 : u ≤ min v (b13knot 0)
            · left; rw [max_eq_right hu0]; exact min_le_right _ _
            · right; exact max_eq_left (le_of_not_ge hu0)
          rcases hc0 with hl | hr <;> linarith
      have hmid : ∀ k : ℕ, k ≤ 3 → (∫ x in c k..c (k + 1), G x) = F (c (k + 1)) - F (c k) := fun k _ => by
        by_cases heq : c k = c (k + 1)
        · rw [heq]; simp
        have hlt : c k < c (k + 1) := lt_of_le_of_ne (hmono k (k + 1) (by omega)) heq
        have hlo : b13knot k ≤ c k := by
          by_contra h1; push Not at h1
          have hkb : b13knot k < v := by
            by_contra hbk; push Not at hbk
            have hck : c k = v := by dsimp only [c]; rw [min_eq_left hbk, max_eq_right huv]
            linarith [hle (k + 1)]
          have hck : c k = max u (b13knot k) := by dsimp only [c]; rw [min_eq_right hkb.le]
          linarith [hck ▸ le_max_right u (b13knot k)]
        have hhi : c (k + 1) ≤ b13knot (k + 1) := by
          by_contra h1; push Not at h1
          have huk : u < b13knot (k + 1) := by
            by_contra hku; push Not at hku
            have hck1 : c (k + 1) = u := by dsimp only [c]; rw [max_eq_left (le_trans (min_le_right v _) hku)]
            linarith [hge k]
          have hck1 : c (k + 1) = min v (b13knot (k + 1)) := by
            dsimp only [c]; rw [max_eq_right (le_min huv huk.le)]
          linarith [hck1 ▸ min_le_right v (b13knot (k + 1))]
        exact hsub (c k) (c (k + 1)) hlt.le fun j _ ⟨h1, h2⟩ => by
          have hj1 : k < j := b13knot_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hlo h1)
          have hj2 : j < k + 1 := b13knot_strictMono.lt_iff_lt.mp (lt_of_lt_of_le h2 hhi)
          omega
      have hR : (∫ x in c 4..v, G x) = F v - F (c 4) :=
        hsub (c 4) v (hle 4) fun j hj ⟨h1, h2⟩ => by
          have hj4 : b13knot j ≤ b13knot 4 := b13knot_strictMono.monotone (by have := Finset.mem_range.mp hj; omega)
          have : c 4 = v ∨ b13knot 4 ≤ c 4 := by
            dsimp only [c]; by_cases h1 : u ≤ min v (b13knot 4)
            · rw [max_eq_right h1]; by_cases h2 : v ≤ b13knot 4
              · left; exact min_eq_left h2
              · right; exact le_of_eq (min_eq_right (le_of_not_ge h2)).symm
            · right; have hlt : min v (b13knot 4) < u := not_le.mp h1
              rcases le_total v (b13knot 4) with hv4 | h4v
              · rw [min_eq_left hv4] at hlt; linarith
              · rw [min_eq_right h4v] at hlt; rw [max_eq_left (by rw [min_eq_right h4v]; exact hlt.le)]; exact hlt.le
          rcases this with hv | h4 <;> linarith
      have s01 := hsplit_one G u (c 1) (c 0) (hG_int _ _) (hG_int _ _) (hG_int _ _) hL (hmid 0 (by omega))
      have s02 := hsplit_one G u (c 2) (c 1) (hG_int _ _) (hG_int _ _) (hG_int _ _) s01 (hmid 1 (by omega))
      have s03 := hsplit_one G u (c 3) (c 2) (hG_int _ _) (hG_int _ _) (hG_int _ _) s02 (hmid 2 (by omega))
      have s04 := hsplit_one G u (c 4) (c 3) (hG_int _ _) (hG_int _ _) (hG_int _ _) s03 (hmid 3 (by omega))
      exact hsplit_one G u v (c 4) (hG_int _ _) (hG_int _ _) (hG_int _ _) s04 hR
    have hftc := hftc_gen a b hab
    have hc1 : IntervalIntegrable (fun x : ℝ => h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x) volume a b :=
      ((continuous_const.mul (by unfold bernoulliB1; fun_prop)).mul continuous_b13g1).intervalIntegrable a b
    have hc2 : IntervalIntegrable (fun x : ℝ => (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) volume a b :=
      (integrable_b13g2_interval a b).continuousOn_mul (by unfold bernoulliB2; fun_prop : Continuous fun x => (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ))).continuousOn
    rw [intervalIntegral.integral_add hc1 hc2] at hftc
    have hF0 : F a = (h ^ 2 / 12) * b13g1 a := by
      dsimp only [F, a]; rw [mul_div_cancel_right₀ _ hh.ne']; unfold bernoulliB2; ring
    have hF1 : F b = (h ^ 2 / 12) * b13g1 b := by
      dsimp only [F, b]; rw [mul_div_cancel_right₀ _ hh.ne']; push_cast; unfold bernoulliB2; ring
    rw [hF0, hF1] at hftc
    have hrew1 : (∫ x in a..b, h * bernoulliB1 (x / h - (m : ℝ)) * b13g1 x) =
        h * ∫ x in a..b, bernoulliB1 (x / h - (m : ℝ)) * b13g1 x := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    have hrew2 : (∫ x in a..b, (h ^ 2 / 2) * bernoulliB2 (x / h - (m : ℝ)) * b13g2 x) =
        (h ^ 2 / 2) * ∫ x in a..b, bernoulliB2 (x / h - (m : ℝ)) * b13g2 x := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    rw [hrew1, hrew2] at hftc; linarith
  exact hB1.trans hB2

/-- Exact `B₂ → B₃` identity on one cell `[m h, (m+1) h]`, splitting at all 5 knots! -/
lemma b13_cell_B2_to_B3 {h : ℝ} (hh : 0 < h) (m : ℕ) :
    -((h ^ 2 / 2) * ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
        bernoulliB2 (v / h - (m : ℝ)) * b13g2 v) =
    (h ^ 3 / 6) * (∑ j ∈ Finset.range 5,
      if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
        bernoulliB3 (b13knot j / h - (m : ℝ)) *
          ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
      else 0) +
    (h ^ 3 / 6) * ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
      bernoulliB3 (v / h - (m : ℝ)) * b13g3 v := by
  set a := (m : ℝ) * h
  set b := ((m + 1 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  let Φ2 : ℝ → ℝ := fun v => (-(h ^ 2 / 2)) * bernoulliB2 (v / h - (m : ℝ)) * b13g2 v
  let Φ3 : ℝ → ℝ := fun v => (h ^ 3 / 6) * (bernoulliB3 (v / h - (m : ℝ)) * b13g3 v)
  let c : ℕ → ℝ := fun j => max a (min b (b13knot j))
  have hc_ge : ∀ j, a ≤ c j := fun j => le_max_left _ _
  have hc_le : ∀ j, c j ≤ b := fun j => max_le hab (min_le_left _ _)
  have hc_mono : ∀ i j, i ≤ j → c i ≤ c j := fun i j hij =>
    max_le_max_left _ (min_le_min_left _ (b13knot_strictMono.monotone hij))
  have hΦ2_int : ∀ x y, IntervalIntegrable Φ2 volume x y := fun x y =>
    (integrable_b13g2_interval x y).continuousOn_mul
      (by unfold bernoulliB2; fun_prop : Continuous fun z => (-(h ^ 2 / 2)) * bernoulliB2 (z / h - (m : ℝ))).continuousOn
  have hΦ3_int : ∀ x y, IntervalIntegrable Φ3 volume x y := fun x y =>
    ((integrable_b13g3_interval x y).continuousOn_mul
      (by unfold bernoulliB3; fun_prop : Continuous fun z => bernoulliB3 (z / h - (m : ℝ))).continuousOn).const_mul _
  have hB3_a : bernoulliB3 (a / h - (m : ℝ)) = 0 := by
    dsimp only [a]; rw [mul_div_cancel_right₀ _ hh.ne']; simp [bernoulliB3]
  have hB3_b : bernoulliB3 (b / h - (m : ℝ)) = 0 := by
    dsimp only [b]; rw [mul_div_cancel_right₀ _ hh.ne']; push_cast; simp [bernoulliB3]
  -- Smooth piece IBP for k ∈ {0,1,2,3}
  have hpiece : ∀ k : ℕ, k ≤ 3 →
      (∫ v in c k..c (k + 1), Φ2 v) =
      (h ^ 3 / 6) * (bernoulliB3 (c k / h - (m : ℝ)) * b13g2Piece k (c k) -
        bernoulliB3 (c (k + 1) / h - (m : ℝ)) * b13g2Piece k (c (k + 1))) +
      (∫ v in c k..c (k + 1), Φ3 v) := fun k hk => by
    by_cases heq : c k = c (k + 1)
    · rw [heq]; simp
    have hlt : c k < c (k + 1) := lt_of_le_of_ne (hc_mono k (k + 1) (by omega)) heq
    -- Strict inequality forces b13knot k ≤ c k and c (k+1) ≤ b13knot (k+1)!
    have hlo : b13knot k ≤ c k := by
      by_contra h1; push Not at h1
      have hkb : b13knot k < b := by
        by_contra hbk; push Not at hbk
        have hck : c k = b := by dsimp only [c]; rw [min_eq_left hbk, max_eq_right hab]
        linarith [hc_le (k + 1)]
      have hck : c k = max a (b13knot k) := by dsimp only [c]; rw [min_eq_right hkb.le]
      linarith [hck ▸ le_max_right a (b13knot k)]
    have hhi : c (k + 1) ≤ b13knot (k + 1) := by
      by_contra h1; push Not at h1
      have hak : a < b13knot (k + 1) := by
        by_contra hka; push Not at hka
        have hck1 : c (k + 1) = a := by dsimp only [c]; rw [max_eq_left (le_trans (min_le_right b _) hka)]
        linarith [hc_ge k]
      have hck1 : c (k + 1) = min b (b13knot (k + 1)) := by
        dsimp only [c]; rw [max_eq_right (le_min hab hak.le)]
      linarith [hck1 ▸ min_le_right b (b13knot (k + 1))]
    have ha_pos : 0 < c k := lt_of_lt_of_le (Real.exp_pos _) hlo
    have hcont_g2p : ContinuousOn (b13g2Piece k) (Set.Icc (c k) (c (k + 1))) := by
      have hg2e : b13g2Piece k = fun x => (b13p3 k - 3 * b13p2 k (Real.log x) + 2 * b13p1 k (Real.log x)) / x ^ 3 := by ext x; simp [b13g2Piece, show k ≠ 4 by omega]
      rw [hg2e]
      have hp1c : Continuous (b13p1 k) := by unfold b13p1; fun_prop
      have hp2c : Continuous (b13p2 k) := by unfold b13p2; fun_prop
      have hlogc : ContinuousOn Real.log (Set.Icc (c k) (c (k + 1))) :=
        Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne'
      exact ((continuousOn_const.sub (continuousOn_const.mul (hp2c.comp_continuousOn hlogc))).add
        (continuousOn_const.mul (hp1c.comp_continuousOn hlogc))).div (continuousOn_id.pow 3)
        fun x hx => pow_ne_zero 3 (lt_of_lt_of_le ha_pos hx.1).ne'
    have hcont_g3p : ContinuousOn (b13g3Piece k) (Set.Icc (c k) (c (k + 1))) := by
      have hg3e : b13g3Piece k = fun x => (-6 * b13p3 k + 11 * b13p2 k (Real.log x) - 6 * b13p1 k (Real.log x)) / x ^ 4 := by ext x; simp [b13g3Piece, show k ≠ 4 by omega]
      rw [hg3e]
      have hp1c : Continuous (b13p1 k) := by unfold b13p1; fun_prop
      have hp2c : Continuous (b13p2 k) := by unfold b13p2; fun_prop
      have hlogc : ContinuousOn Real.log (Set.Icc (c k) (c (k + 1))) :=
        Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne'
      exact ((continuousOn_const.add (continuousOn_const.mul (hp2c.comp_continuousOn hlogc))).sub
        (continuousOn_const.mul (hp1c.comp_continuousOn hlogc))).div (continuousOn_id.pow 4)
        fun x hx => pow_ne_zero 4 (lt_of_lt_of_le ha_pos hx.1).ne'
    have hder : ∀ v ∈ Set.Ioo (c k) (c (k + 1)),
        HasDerivAt (fun x : ℝ => -(h ^ 3 / 6) * bernoulliB3 (x / h - (m : ℝ)) * b13g2Piece k x)
          ((-(h ^ 2 / 2)) * bernoulliB2 (v / h - (m : ℝ)) * b13g2Piece k v -
            (h ^ 3 / 6) * (bernoulliB3 (v / h - (m : ℝ)) * b13g3Piece k v)) v := fun v hv => by
      have hB3d : HasDerivAt (fun x : ℝ => bernoulliB3 (x / h - (m : ℝ)))
          (3 * bernoulliB2 (v / h - (m : ℝ)) / h) v := by
        unfold bernoulliB3 bernoulliB2
        have hlin : HasDerivAt (fun x : ℝ => x / h - (m : ℝ)) (1 / h) v := by
          simpa using ((hasDerivAt_id' v).div_const h).sub_const (m : ℝ)
        exact (((hlin.mul (hlin.sub_const (1 / 2))).mul (hlin.sub_const 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [Pi.mul_apply]; field_simp [hh.ne']; ring)
      have hg2d := (hasDerivAt_b13g1_eq_g2Piece hk (lt_of_le_of_lt hlo hv.1) (lt_of_lt_of_le hv.2 hhi)).2
      convert ((hB3d.const_mul (-(h ^ 3 / 6))).mul hg2d) using 1; field_simp [hh.ne']; ring
    have hcL : ContinuousOn (fun x : ℝ => -(h ^ 3 / 6) * bernoulliB3 (x / h - (m : ℝ)) * b13g2Piece k x) (Set.Icc (c k) (c (k + 1))) :=
      ((continuous_const.mul (by unfold bernoulliB3; fun_prop)).continuousOn).mul hcont_g2p
    have hc1 : ContinuousOn (fun v : ℝ => -(h ^ 2 / 2) * bernoulliB2 (v / h - (m : ℝ)) * b13g2Piece k v) (Set.Icc (c k) (c (k + 1))) :=
      ((continuous_const.mul (by unfold bernoulliB2; fun_prop)).continuousOn).mul hcont_g2p
    have hc2 : ContinuousOn (fun v : ℝ => (h ^ 3 / 6) * (bernoulliB3 (v / h - (m : ℝ)) * b13g3Piece k v)) (Set.Icc (c k) (c (k + 1))) :=
      continuousOn_const.mul ((by unfold bernoulliB3; fun_prop : Continuous fun v => bernoulliB3 (v / h - (m : ℝ))).continuousOn.mul hcont_g3p)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcL hder
      ((hc1.sub hc2).mono (by rw [Set.uIcc_of_le hlt.le])).intervalIntegrable
    rw [intervalIntegral.integral_sub
      (hc1.mono (by rw [Set.uIcc_of_le hlt.le])).intervalIntegrable
      (hc2.mono (by rw [Set.uIcc_of_le hlt.le])).intervalIntegrable] at hftc
    have hcongr1 : (∫ v in c k..c (k + 1), Φ2 v) =
        ∫ v in c k..c (k + 1), -(h ^ 2 / 2) * bernoulliB2 (v / h - (m : ℝ)) * b13g2Piece k v := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [show ∀ᵐ v ∂volume, v ≠ c (k + 1) by simp [ae_iff]] with v hvb hv
      have hpos : 0 < v := lt_trans ha_pos hv.1
      have hl1 : (k : ℝ) * b13a ≤ Real.log v := by
        have := Real.log_le_log (Real.exp_pos _) (le_trans hlo hv.1.le); rwa [Real.log_exp] at this
      have hl2 : Real.log v < ((k + 1 : ℕ) : ℝ) * b13a := by
        have := Real.log_lt_log hpos (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hvb) hhi); rwa [b13knot, Real.log_exp] at this
      dsimp only [Φ2]; unfold b13g2 b13g2Piece
      rw [ite_eq_left hpos, ite_eq_right (by omega : k ≠ 4),
          b13phi3_eq_p3 hk hl1 hl2, b13phi2_eq_p2 hk hl1 hl2.le, b13phi1_eq_p1 hk hl1 hl2.le]
    have hcongr2 : (∫ v in c k..c (k + 1), Φ3 v) =
        ∫ v in c k..c (k + 1), (h ^ 3 / 6) * (bernoulliB3 (v / h - (m : ℝ)) * b13g3Piece k v) := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [show ∀ᵐ v ∂volume, v ≠ c (k + 1) by simp [ae_iff]] with v hvb hv
      have hpos : 0 < v := lt_trans ha_pos hv.1
      have hl1 : (k : ℝ) * b13a ≤ Real.log v := by
        have := Real.log_le_log (Real.exp_pos _) (le_trans hlo hv.1.le); rwa [Real.log_exp] at this
      have hl2 : Real.log v < ((k + 1 : ℕ) : ℝ) * b13a := by
        have := Real.log_lt_log hpos (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hvb) hhi); rwa [b13knot, Real.log_exp] at this
      dsimp only [Φ3]; unfold b13g3 b13g3Piece
      rw [ite_eq_left hpos, ite_eq_right (by omega : k ≠ 4),
          b13phi3_eq_p3 hk hl1 hl2, b13phi2_eq_p2 hk hl1 hl2.le, b13phi1_eq_p1 hk hl1 hl2.le]
    rw [hcongr1, hcongr2]; linarith
  have hL : (∫ v in a..c 0, Φ2 v) = ∫ v in a..c 0, Φ3 v := by
    by_cases h1 : a ≤ 1
    · have hc0 : c 0 ≤ 1 := by
        dsimp only [c]; rw [b13knot_zero]; exact max_le h1 (min_le_right _ _)
      have h0 : (∫ v in a..c 0, Φ2 v) = 0 := by
        rw [intervalIntegral.integral_of_le (hc_ge 0)]
        refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [show ∀ᵐ v ∂volume, v ≠ c 0 by simp [ae_iff]] with v hvb hv
        simp [Φ2, b13g2_eq_zero_of_lt (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hvb) hc0)]
      have h2 : (∫ v in a..c 0, Φ3 v) = 0 := by
        rw [intervalIntegral.integral_of_le (hc_ge 0)]
        refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [show ∀ᵐ v ∂volume, v ≠ c 0 by simp [ae_iff]] with v hvb hv
        simp [Φ3, b13g3_eq_zero_of_lt (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hvb) hc0)]
      rw [h0, h2]
    · push Not at h1
      have hc0_eq : c 0 = a := by
        dsimp only [c]; rw [b13knot_zero]; exact max_eq_left (le_trans (min_le_right b 1) h1.le)
      rw [hc0_eq]; simp
  have hR : (∫ v in c 4..b, Φ2 v) = ∫ v in c 4..b, Φ3 v := by
    by_cases h4 : 5 / 4 ≤ b
    · have hc4 : 5 / 4 ≤ c 4 := by
        dsimp only [c]; rw [b13knot_four, min_eq_right h4]; exact le_max_right _ _
      have h0 : (∫ v in c 4..b, Φ2 v) = 0 := by
        rw [intervalIntegral.integral_of_le (hc_le 4)]
        refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards with v hv
        simp [Φ2, b13g2_eq_zero_of_ge (le_trans hc4 hv.1.le)]
      have h2 : (∫ v in c 4..b, Φ3 v) = 0 := by
        rw [intervalIntegral.integral_of_le (hc_le 4)]
        refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards with v hv
        simp [Φ3, b13g3_eq_zero_of_ge (le_trans hc4 hv.1.le)]
      rw [h0, h2]
    · push Not at h4
      have hc4_eq : c 4 = b := by
        dsimp only [c]; rw [b13knot_four, min_eq_left h4.le]; exact max_eq_right hab
      rw [hc4_eq]; simp
  have hsum_int : (∫ v in a..b, Φ2 v) =
      (h ^ 3 / 6) * (∑ k ∈ Finset.range 4,
        (bernoulliB3 (c k / h - (m : ℝ)) * b13g2Piece k (c k) -
          bernoulliB3 (c (k + 1) / h - (m : ℝ)) * b13g2Piece k (c (k + 1)))) +
      (∫ v in a..b, Φ3 v) := by
    have hsplit2 : (∫ v in a..b, Φ2 v) =
        (∫ v in a..c 0, Φ2 v) + (∑ k ∈ Finset.range 4, ∫ v in c k..c (k + 1), Φ2 v) +
        (∫ v in c 4..b, Φ2 v) := by
      have hm := (intervalIntegral.sum_integral_adjacent_intervals (a := c) (f := Φ2) (n := 4)
        fun k _ => hΦ2_int _ _).symm
      rw [← hm, intervalIntegral.integral_add_adjacent_intervals (hΦ2_int a (c 0)) (hΦ2_int (c 0) (c 4)),
          intervalIntegral.integral_add_adjacent_intervals (hΦ2_int a (c 4)) (hΦ2_int (c 4) b)]
    have hsplit3 : (∫ v in a..b, Φ3 v) =
        (∫ v in a..c 0, Φ3 v) + (∑ k ∈ Finset.range 4, ∫ v in c k..c (k + 1), Φ3 v) +
        (∫ v in c 4..b, Φ3 v) := by
      have hm := (intervalIntegral.sum_integral_adjacent_intervals (a := c) (f := Φ3) (n := 4)
        fun k _ => hΦ3_int _ _).symm
      rw [← hm, intervalIntegral.integral_add_adjacent_intervals (hΦ3_int a (c 0)) (hΦ3_int (c 0) (c 4)),
          intervalIntegral.integral_add_adjacent_intervals (hΦ3_int a (c 4)) (hΦ3_int (c 4) b)]
    have hmid : (∑ k ∈ Finset.range 4, ∫ v in c k..c (k + 1), Φ2 v) =
        (h ^ 3 / 6) * (∑ k ∈ Finset.range 4,
          (bernoulliB3 (c k / h - (m : ℝ)) * b13g2Piece k (c k) -
            bernoulliB3 (c (k + 1) / h - (m : ℝ)) * b13g2Piece k (c (k + 1)))) +
        (∑ k ∈ Finset.range 4, ∫ v in c k..c (k + 1), Φ3 v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => hpiece k (by have := Finset.mem_range.mp hk; omega)
    rw [hsplit2, hsplit3, hL, hR, hmid]; ring
  have htel : (∑ k ∈ Finset.range 4,
        (bernoulliB3 (c k / h - (m : ℝ)) * b13g2Piece k (c k) -
          bernoulliB3 (c (k + 1) / h - (m : ℝ)) * b13g2Piece k (c (k + 1)))) =
      ∑ j ∈ Finset.range 5,
        if a < b13knot j ∧ b13knot j < b then
          bernoulliB3 (b13knot j / h - (m : ℝ)) *
            ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
        else 0 := by
    let T : ℕ → ℝ := fun j => bernoulliB3 (c j / h - (m : ℝ))
    have hstep1 : (∑ k ∈ Finset.range 4, (T k * b13g2Piece k (c k) - T (k + 1) * b13g2Piece k (c (k + 1)))) =
        ∑ j ∈ Finset.range 5, T j * (b13g2Piece j (c j) - (if j = 0 then 0 else b13g2Piece (j - 1) (c j))) := by
      have hg4 : ∀ x, b13g2Piece 4 x = 0 := fun x => by simp [b13g2Piece]
      simp [Finset.sum_range_succ, hg4]; ring
    rw [hstep1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj4 : j ≤ 4 := by have := Finset.mem_range.mp hj; omega
    by_cases hcond : a < b13knot j ∧ b13knot j < b
    · have hcj : c j = b13knot j := by
        dsimp only [c]; rw [min_eq_right hcond.2.le, max_eq_right hcond.1.le]
      rw [ite_eq_left hcond]; dsimp only [T]; rw [hcj, b13g2_jump_eq hj4]
    · rw [ite_eq_right hcond]
      have hTj0 : T j = 0 := by
        dsimp only [T]
        by_cases hle : b13knot j ≤ a
        · have hcj : c j = a := by dsimp only [c]; exact max_eq_left (le_trans (min_le_right b _) hle)
          rw [hcj, hB3_a]
        · push Not at hle
          have hge : b ≤ b13knot j := by
            by_contra hlt; push Not at hlt; exact hcond ⟨hle, hlt⟩
          have hcj : c j = b := by dsimp only [c]; rw [min_eq_left hge]; exact max_eq_right hab
          rw [hcj, hB3_b]
      rw [hTj0, zero_mul]
  have hLHS : -((h ^ 2 / 2) * ∫ v in a..b, bernoulliB2 (v / h - (m : ℝ)) * b13g2 v) = ∫ v in a..b, Φ2 v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext v; dsimp only [Φ2]; ring
  have hRHS3 : (∫ v in a..b, Φ3 v) = (h ^ 3 / 6) * ∫ v in a..b, bernoulliB3 (v / h - (m : ℝ)) * b13g3 v := by
    exact intervalIntegral.integral_const_mul _ _
  rw [hLHS, hsum_int, htel, hRHS3]

/-- **Unconditional B13 cubic kernel bound:** `|K₄(h)| ≤ (129 / 192) * h ^ 3` for all `h > 0`. -/
theorem b13_quad_err_abs_le {h : ℝ} (hh : 0 < h) :
    |b13QuadErr h| ≤ (129 / 192 : ℝ) * h ^ 3 := by
  let M : ℕ := ⌈(5 / 4 : ℝ) / h⌉₊
  have hMh : 5 / 4 ≤ (M : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hsum_eq : (∫ v in (1 : ℝ)..(5 / 4 : ℝ), b13g v) =
      ∫ v in (0 : ℝ)..((M : ℝ) * h), b13g v := by
    have h1 : (∫ v in (0 : ℝ)..(1 : ℝ), b13g v) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards with v hv; exact b13g_eq_zero_of_le hv.2
    have h2 : (∫ v in (5 / 4 : ℝ)..((M : ℝ) * h), b13g v) = 0 := by
      rw [intervalIntegral.integral_of_le hMh]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards with v hv; exact b13g_eq_zero_of_ge hv.1.le
    have hgi : ∀ x y : ℝ, IntervalIntegrable b13g volume x y := fun x y => continuous_b13g.intervalIntegrable x y
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (hgi 0 1) (hgi 1 (5 / 4))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hgi 0 (5 / 4)) (hgi (5 / 4) ((M : ℝ) * h))
    linarith
  have hsplit_int : (∫ v in (0 : ℝ)..((M : ℝ) * h), b13g v) =
      ∑ m ∈ Finset.range M, ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), b13g v := by
    have hgi_m : ∀ m : ℕ, IntervalIntegrable b13g volume ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) :=
      fun m => continuous_b13g.intervalIntegrable _ _
    have := (intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ) * h)
      (f := b13g) (n := M) fun m _ => hgi_m m).symm
    simpa using this
  have htrap : h * (∑ m ∈ Finset.Icc 1 M, b13g ((m : ℝ) * h)) =
      ∑ m ∈ Finset.range M, h * (b13g ((m : ℝ) * h) + b13g (((m + 1 : ℕ) : ℝ) * h)) / 2 := by
    have hg0 : b13g ((0 : ℝ) * h) = 0 := by simp [b13g_eq_zero_of_le zero_le_one]
    have hgM : b13g ((M : ℝ) * h) = 0 := b13g_eq_zero_of_ge hMh
    have hs1 : (∑ m ∈ Finset.range M, b13g ((m : ℝ) * h)) = ∑ m ∈ Finset.Icc 1 M, b13g ((m : ℝ) * h) := by
      have : ∀ n : ℕ, (∑ m ∈ Finset.range n, b13g ((m : ℝ) * h)) + b13g ((n : ℝ) * h) =
          b13g ((0 : ℝ) * h) + ∑ m ∈ Finset.Icc 1 n, b13g ((m : ℝ) * h) := fun n => by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]; linarith
      have := this M; rw [hg0, hgM] at this; linarith
    have hs2 : (∑ m ∈ Finset.range M, b13g (((m + 1 : ℕ) : ℝ) * h)) = ∑ m ∈ Finset.Icc 1 M, b13g ((m : ℝ) * h) := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro _ _; rfl
    have hsum_add : (∑ m ∈ Finset.range M, h * (b13g ((m : ℝ) * h) + b13g (((m + 1 : ℕ) : ℝ) * h)) / 2) =
        (h / 2) * ((∑ m ∈ Finset.range M, b13g ((m : ℝ) * h)) +
          ∑ m ∈ Finset.range M, b13g (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_add, hs1, hs2]; ring
  have htel_g1 : (∑ m ∈ Finset.range M, (h ^ 2 / 12) * (b13g1 (((m + 1 : ℕ) : ℝ) * h) - b13g1 ((m : ℝ) * h))) = 0 := by
    rw [← Finset.mul_sum]
    have ht : ∀ n : ℕ, (∑ m ∈ Finset.range n, (b13g1 (((m + 1 : ℕ) : ℝ) * h) - b13g1 ((m : ℝ) * h))) =
        b13g1 ((n : ℝ) * h) - b13g1 ((0 : ℝ) * h) := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [ht M, b13g1_eq_zero_of_ge hMh, show (0 : ℝ) * h = 0 by ring, b13g1_eq_zero_of_le zero_le_one]; ring
  have hcell_sum : b13QuadErr h =
      (h ^ 3 / 6) * (∑ m ∈ Finset.range M, ∑ j ∈ Finset.range 5,
        if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
          bernoulliB3 (b13knot j / h - (m : ℝ)) *
            ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
        else 0) +
      (h ^ 3 / 6) * (∑ m ∈ Finset.range M, ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
        bernoulliB3 (v / h - (m : ℝ)) * b13g3 v) := by
    unfold b13QuadErr; change h * (∑ m ∈ Finset.Icc 1 M, b13g ((m : ℝ) * h)) - _ = _
    rw [htrap, hsum_eq, hsplit_int, ← Finset.sum_sub_distrib]
    calc _ = ∑ m ∈ Finset.range M, ((h ^ 2 / 12) * (b13g1 (((m + 1 : ℕ) : ℝ) * h) - b13g1 ((m : ℝ) * h)) +
          ((h ^ 3 / 6) * (∑ j ∈ Finset.range 5,
            if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
              bernoulliB3 (b13knot j / h - (m : ℝ)) *
                ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
            else 0) +
          (h ^ 3 / 6) * ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
            bernoulliB3 (v / h - (m : ℝ)) * b13g3 v)) :=
        Finset.sum_congr rfl fun m _ => by
          rw [b13_cell_B1_to_B2 hh m, sub_eq_add_neg, b13_cell_B2_to_B3 hh m]
      _ = _ := by
          rw [Finset.sum_add_distrib, htel_g1, zero_add, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcell_sum]
  -- Bound jump term by (h^3/6) * (1/8) * 16 and integral term by (h^3/6) * (1/8) * (65/4)
  have hjump_bd : |∑ m ∈ Finset.range M, ∑ j ∈ Finset.range 5,
      if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
        bernoulliB3 (b13knot j / h - (m : ℝ)) *
          ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
      else 0| ≤ 16 / 8 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ j ∈ Finset.range 5, |∑ m ∈ Finset.range M,
            if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
              bernoulliB3 (b13knot j / h - (m : ℝ)) *
                ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 5, (1 / 8 : ℝ) * |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| :=
          Finset.sum_le_sum fun j _ => by
            -- At most one m satisfies m h < x_j < (m+1) h!
            have huniq : ∀ m₁ m₂ : ℕ,
                ((m₁ : ℝ) * h < b13knot j ∧ b13knot j < ((m₁ + 1 : ℕ) : ℝ) * h) →
                ((m₂ : ℝ) * h < b13knot j ∧ b13knot j < ((m₂ + 1 : ℕ) : ℝ) * h) → m₁ = m₂ := by
              intro m₁ m₂ ⟨h1, h2⟩ ⟨h3, h4⟩
              have hl : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by push_cast at h4; nlinarith
              have hr : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by push_cast at h2; nlinarith
              have : m₁ < m₂ + 1 := by exact_mod_cast hl
              have : m₂ < m₁ + 1 := by exact_mod_cast hr
              omega
            by_cases hex : ∃ m ∈ Finset.range M, (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h
            · rcases hex with ⟨m₀, hm₀, hcond⟩
              rw [Finset.sum_eq_single m₀]
              · rw [ite_eq_left hcond, abs_mul, abs_div, abs_of_pos (pow_pos (show 0 < b13knot j from Real.exp_pos _) 3)]
                have hu0 : 0 ≤ b13knot j / h - (m₀ : ℝ) := by
                  have := (lt_div_iff₀ hh).mpr hcond.1; linarith
                have hu1 : b13knot j / h - (m₀ : ℝ) ≤ 1 := by
                  have := (div_lt_iff₀ hh).mpr hcond.2; push_cast at this; linarith
                have hB3 := b13_bernoulli_B3_bound hu0 hu1
                have hge1 : (1 : ℝ) ≤ (b13knot j) ^ 3 :=
                  one_le_pow₀ (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) b13a_pos.le))
                exact mul_le_mul hB3 (div_le_self (abs_nonneg _) hge1) (by positivity) (by norm_num)
              · intro m _ hm; rw [ite_eq_right fun hc => hm (huniq m m₀ hc hcond)]
              · intro hn; exact absurd hm₀ hn
            · push Not at hex
              rw [Finset.sum_eq_zero fun m hm => ite_eq_right fun hc => (not_lt.mpr (hex m hm hc.1)) hc.2, abs_zero]
              positivity
      _ = (1 / 8) * ∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ = 16 / 8 := by rw [b13_binomial_sums.2.2.2]; ring
  have hint_bd : |∑ m ∈ Finset.range M, ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
      bernoulliB3 (v / h - (m : ℝ)) * b13g3 v| ≤ (65 / 4) / 8 := by
    calc _ ≤ ∑ m ∈ Finset.range M, |∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
            bernoulliB3 (v / h - (m : ℝ)) * b13g3 v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
            (1 / 8 : ℝ) * |b13g3 v| :=
          Finset.sum_le_sum fun m _ => by
            have hab : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; linarith
            calc _ ≤ ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
                    |bernoulliB3 (v / h - (m : ℝ)) * b13g3 v| :=
                  intervalIntegral.abs_integral_le_integral_abs hab
              _ ≤ ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), (1 / 8 : ℝ) * |b13g3 v| := by
                  refine intervalIntegral.integral_mono_on hab ?_ ?_ fun v hv => ?_
                  · rw [intervalIntegrable_iff]
                    exact ((integrableOn_const (C := (1 / 8 : ℝ) * 65) (hs := (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))).mono'
                      ((by unfold bernoulliB3; fun_prop : Continuous fun x => bernoulliB3 (x / h - (m : ℝ))).measurable.mul measurable_b13g3 |>.abs.aestronglyMeasurable)
                      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
                          rw [Set.uIoc_of_le hab] at hx
                          have hu0 : 0 ≤ x / h - (m : ℝ) := by have := (le_div_iff₀ hh).mpr hx.1.le; linarith
                          have hu1 : x / h - (m : ℝ) ≤ 1 := by have := (div_le_iff₀ hh).mpr hx.2; push_cast at this; linarith
                          rw [Real.norm_eq_abs, abs_abs, abs_mul]
                          exact mul_le_mul (b13_bernoulli_B3_bound hu0 hu1) (abs_b13g3_le_65 x) (abs_nonneg _) (by norm_num)))
                  · exact (integrable_b13g3_interval ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)).abs.const_mul (1 / 8)
                  · have hu0 : 0 ≤ v / h - (m : ℝ) := by have := (le_div_iff₀ hh).mpr hv.1; linarith
                    have hu1 : v / h - (m : ℝ) ≤ 1 := by have := (div_le_iff₀ hh).mpr hv.2; push_cast at this; linarith
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (b13_bernoulli_B3_bound hu0 hu1) (abs_nonneg _)
      _ = (1 / 8 : ℝ) * ∫ v in (0 : ℝ)..((M : ℝ) * h), |b13g3 v| := by
          have hmerge := (intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ) * h)
            (f := fun v => (1 / 8 : ℝ) * |b13g3 v|) (n := M) fun m _ =>
            ((integrable_b13g3_interval _ _).abs.const_mul (1 / 8)))
          rw [← intervalIntegral.integral_const_mul]
          simpa using hmerge
      _ = (1 / 8 : ℝ) * ∫ v in (1 : ℝ)..(5 / 4 : ℝ), |b13g3 v| := by
          have hL : (∫ v in (0 : ℝ)..(1 : ℝ), |b13g3 v|) = 0 := by
            rw [intervalIntegral.integral_of_le zero_le_one]
            refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
            filter_upwards [show ∀ᵐ v ∂volume, v ≠ (1 : ℝ) by simp [ae_iff]] with v hv1 hv
            simp [b13g3_eq_zero_of_lt (lt_of_le_of_ne hv.2 hv1)]
          have hR : (∫ v in (5 / 4 : ℝ)..((M : ℝ) * h), |b13g3 v|) = 0 := by
            rw [intervalIntegral.integral_of_le hMh]
            refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
            filter_upwards with v hv; simp [b13g3_eq_zero_of_ge hv.1.le]
          congr 1
          have ha1 := intervalIntegral.integral_add_adjacent_intervals ((integrable_b13g3_interval 0 1).abs) ((integrable_b13g3_interval 1 (5 / 4)).abs)
          have ha2 := intervalIntegral.integral_add_adjacent_intervals ((integrable_b13g3_interval 0 (5 / 4)).abs) ((integrable_b13g3_interval (5 / 4) ((M : ℝ) * h)).abs)
          linarith
      _ ≤ (1 / 8 : ℝ) * ∫ _v in (1 : ℝ)..(5 / 4 : ℝ), (65 : ℝ) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
            (integrable_b13g3_interval 1 (5 / 4)).abs intervalIntegrable_const fun v _ => abs_b13g3_le_65 v)
            (by norm_num)
      _ = (65 / 4) / 8 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have htri := abs_add_le
    ((h ^ 3 / 6) * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range 5,
      if (m : ℝ) * h < b13knot j ∧ b13knot j < ((m + 1 : ℕ) : ℝ) * h then
        bernoulliB3 (b13knot j / h - (m : ℝ)) *
          ((((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) / (b13knot j) ^ 3)
      else 0)
    ((h ^ 3 / 6) * ∑ m ∈ Finset.range M, ∫ v in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h),
      bernoulliB3 (v / h - (m : ℝ)) * b13g3 v)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h ^ 3 / 6)] at htri
  have hpos : 0 < h ^ 3 / 6 := by positivity
  calc _ ≤ (h ^ 3 / 6) * (16 / 8) + (h ^ 3 / 6) * ((65 / 4) / 8) := by nlinarith [htri, hjump_bd, hint_bd]
    _ = (129 / 192 : ℝ) * h ^ 3 := by ring

/-- **Unconditional B13 low-pair bound (eliminates `hK` from `KernelLocalization`!):**
for all `X ≥ 1` and `H : ℕ`, the low-product sum `d e ≤ ⌊X^(5/6)⌋₊` with the actual
B13 quadrature kernel `b13QuadErr` satisfies `≤ (129 / 192) * X^(-1/2) * (1 + log X)`. -/
theorem b13_low_pairs_bound_X_five_sixths_uncond {X : ℝ} (hX : 1 ≤ X) (H : ℕ) :
    let Y : ℕ := ⌊X ^ ((5 : ℝ) / 6)⌋₊
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ≤ Y),
      ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * b13QuadErr (((x.1 * x.2 : ℕ) : ℝ) / X)| ≤
    (129 / 192 : ℝ) * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) :=
  b13_low_pairs_bound_X_five_sixths b13QuadErr hX (fun _ hy => b13_quad_err_abs_le hy) H

end CasuCasu.B13KernelTransfer
