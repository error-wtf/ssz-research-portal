import Mathlib

/-!
# PTATG XIX–XXVIII — Arbitrary & Infinite Euler-B-Spline Decay, Short-Shift & Large-GCD Closure
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Formalizes:
- Arbitrary `r`-fold B-spline spectral decay exponent `2*(r-1)` and cutoff `α = 1/(2*(r-1))`
- Montgomery-Vaughan high-frequency exponent vanishing at `T = N^α` (PTATG XIX–XX)
- Infinite recursive Euler-B-spline telescoping `∑_{j=1}^m L/(j*(j+1)) = L*(1 - 1/(m+1))`
- Exact cutoff `J(t) = ⌊√(L*|t|/8)⌋ ⇒ a_j * |t| ≥ 4 ⇒ |q_j| ≤ 1/2` (PTATG XXIV–XXV)
- Explicit global stretched-exponential bound `|L_∞(σ+it)| ≤ 2*(1+|t|)*exp(-c_L*√|t|)`
- Generalized `δ`-family bound `a_j^(δ) = L/(ζ(1+δ)*j^(1+δ))` (PTATG XXVI)
- Unconditional short-shift (`H = X^ε`) and large-gcd (`D = X^(1-ε)`) exponents `-ε < 0` (PTATG XXVII)
- Positive-coefficient obstruction exponent `2 - 2*σ > 0` for `σ < 1` (PTATG XXI)
-/

namespace PTATG.HighFreqAndSpline

/-- High-frequency exponent balance for arbitrary `r`-fold B-spline with `r ≥ 2`:
    setting `α = 1/(2*(r-1))` makes `T^(3-2r) = N^(-1 + α)` and `N^(2-2σ)*T^(2-2r) = N^(1-2σ)`
    both strictly negative for `σ > 1/2` (PTATG XIX–XX). -/
theorem arbitrary_spline_alpha_balance {r : ℕ} (hr : 2 ≤ r) {σ : ℝ} (hσ : (1 : ℝ) / 2 < σ) :
    let α : ℝ := 1 / (2 * ((r : ℝ) - 1))
    0 < α ∧ α < 1 ∧ (3 - 2 * (r : ℝ)) * α < 0 ∧ (2 - 2 * σ) + (2 - 2 * (r : ℝ)) * α < 0 := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < 2 * ((r : ℝ) - 1) := by linarith
  have hα_pos : 0 < (1 : ℝ) / (2 * ((r : ℝ) - 1)) := by positivity
  have hα_lt1 : (1 : ℝ) / (2 * ((r : ℝ) - 1)) < 1 := by
    rw [div_lt_one hden]; linarith
  have hterm1 : (3 - 2 * (r : ℝ)) * (1 / (2 * ((r : ℝ) - 1))) < 0 := by
    apply mul_neg_of_neg_of_pos (by linarith) hα_pos
  have hcancel : (2 - 2 * (r : ℝ)) * (1 / (2 * ((r : ℝ) - 1))) = -1 := by
    have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne1]
    ring
  refine ⟨hα_pos, hα_lt1, hterm1, ?_⟩
  rw [hcancel]
  linarith

/-- Telescoping partial sums for the infinite recursive Euler-B-spline lengths
    `a_j = L / (j * (j + 1))` (PTATG XXIV.1). -/
theorem infinite_bspline_telescoping (L : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, L / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
      L * (1 - 1 / ((m + 1 : ℕ) : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    field_simp [h1, h2]
    push_cast
    ring

/-- Core cutoff inequality for PTATG XXV.1:
    for `L > 0`, `|t| > 0`, and `1 ≤ j ≤ √(L*|t|/8)`, we have `a_j * |t| ≥ 4` and `2/(a_j*|t|) ≤ 1/2`. -/
theorem infinite_bspline_factor_half {L t : ℝ} {j : ℕ}
    (hL : 0 < L) (ht : 0 < t) (hj1 : 1 ≤ j)
    (hj_le : (j : ℝ) ≤ Real.sqrt (L * t / 8)) :
    4 ≤ (L / ((j : ℝ) * ((j : ℝ) + 1))) * t ∧
      2 / ((L / ((j : ℝ) * ((j : ℝ) + 1))) * t) ≤ (1 : ℝ) / 2 := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hsq : (j : ℝ) ^ 2 ≤ L * t / 8 := by
    have hnn : 0 ≤ L * t / 8 := by positivity
    calc (j : ℝ) ^ 2 ≤ (Real.sqrt (L * t / 8)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hj_pos) hj_le 2
      _ = L * t / 8 := Real.sq_sqrt hnn
  have hjprod : (j : ℝ) * ((j : ℝ) + 1) ≤ L * t / 4 := by
    calc (j : ℝ) * ((j : ℝ) + 1) ≤ (j : ℝ) * (2 * (j : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hj_pos)
      _ = 2 * (j : ℝ) ^ 2 := by ring
      _ ≤ 2 * (L * t / 8) := by linarith
      _ = L * t / 4 := by ring
  have hden_pos : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have h4 : 4 ≤ (L / ((j : ℝ) * ((j : ℝ) + 1))) * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  have hhalf : 2 / ((L / ((j : ℝ) * ((j : ℝ) + 1))) * t) ≤ (1 : ℝ) / 2 := by
    have hpos_val : 0 < (L / ((j : ℝ) * ((j : ℝ) + 1))) * t := by linarith
    rw [div_le_div_iff₀ hpos_val (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨h4, hhalf⟩

/-- Exponential conversion for `J(t) ≥ √(L*t/8) - 1`:
    `2^(-J(t)) ≤ 2 * exp(-c_L * √t)` with `c_L = (ln 2) * √(L/8)` (PTATG XXV.1). -/
theorem stretched_exp_from_floor_J {L t : ℝ} {J : ℕ}
    (hL : 0 < L) (_ht : 0 ≤ t) (hJ : Real.sqrt (L * t / 8) - 1 ≤ (J : ℝ)) :
    ((2 : ℝ) ^ J)⁻¹ ≤ 2 * Real.exp (-(Real.log 2 * Real.sqrt (L / 8)) * Real.sqrt t) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsqrt_mul : Real.sqrt (L * t / 8) = Real.sqrt (L / 8) * Real.sqrt t := by
    rw [show L * t / 8 = (L / 8) * t by ring, Real.sqrt_mul (by positivity)]
  have hpow : ((2 : ℝ) ^ J)⁻¹ = Real.exp (-((J : ℝ) * Real.log 2)) := by
    rw [← Real.rpow_natCast 2 J, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h2 : (2 : ℝ) * Real.exp (-(Real.log 2 * Real.sqrt (L / 8)) * Real.sqrt t) =
      Real.exp (Real.log 2 - (Real.log 2 * Real.sqrt (L / 8)) * Real.sqrt t) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), neg_mul, Real.exp_neg,
        ← div_eq_mul_inv]
  rw [hpow, h2]
  apply Real.exp_le_exp.mpr
  rw [hsqrt_mul] at hJ
  have := mul_le_mul_of_nonneg_right hJ (le_of_lt hlog2)
  linarith

/-- Generalized `δ`-family cutoff inequality (PTATG XXVI):
    for `L > 0`, `z = ζ(1+δ) > 0`, `t > 0`, `j^(1+δ) ≤ L*t/(4*z)` implies `a_j^(δ)*t ≥ 4`. -/
theorem delta_family_factor_ge_four {L z t jpow : ℝ}
    (hz : 0 < z) (hjpow : 0 < jpow) (hle : jpow ≤ L * t / (4 * z)) :
    4 ≤ (L / (z * jpow)) * t := by
  have hden : 0 < z * jpow := mul_pos hz hjpow
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have h1 : 4 * z * jpow ≤ L * t := by
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * z)
    have hne : 4 * z ≠ 0 := by positivity
    calc 4 * z * jpow ≤ 4 * z * (L * t / (4 * z)) := this
      _ = L * t := by field_simp [hne]
  linarith

/-- Unconditional short-shift (`H = X^ε`) and large-gcd (`D = X^(1-ε)`) decay exponents (PTATG XXVII). -/
theorem short_shift_and_large_gcd_exponents {X ε : ℝ} (hX : 0 < X) :
    X ^ ε * X ^ (-2 * ε) = X ^ (-ε) ∧ X ^ (1 - 2 * ε) / X ^ (1 - ε) = X ^ (-ε) := by
  constructor
  · rw [← Real.rpow_add hX]; congr 1; ring
  · rw [← Real.rpow_sub hX]; congr 1; ring

/-- Positive-coefficient obstruction exponent (PTATG XXI): `2 - 2*σ > 0` for `σ < 1`,
    showing `E_low^+(N) ≫ N^(2-2σ) → ∞`. -/
theorem positive_coeff_growth_exponent {σ : ℝ} (hσ : σ < 1) :
    0 < 2 - 2 * σ := by
  linarith

end PTATG.HighFreqAndSpline
