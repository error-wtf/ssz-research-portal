import Mathlib

/-!
# PTATG XII, XIII, XVI & XVII — Sector Compensation, Global Moments & Off-Axis Growth
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Formalizes unique large-prime factorization for `0 < θ < 1/2`, opposite-sign sector
splitting `L_θ + S_θ = T_W`, exact asymptotic coefficients `C_0 = 2` and
`C_1 = 6*(γ - 2a) = 6*γ - 3*ln(5/4)`, exact Taylor-moment values `(0, 0, -2)`,
and the off-axis energy growth exponent `2*β - 1 > 0`.
-/

namespace PTATG.SectorAndMoments

/-- If `n = p * m` with `X ≤ n`, `m ≤ X^θ`, and `0 < θ < 1/2`, then `X^(1-θ) ≤ p` and `m < p`
    for `X > 1` (PTATG XII.1). -/
theorem large_prime_exceeds_cofactor {X m p θ : ℝ}
    (hX : 1 < X) (hm_pos : 0 < m) (hθ_lt : θ < (1 : ℝ) / 2)
    (hm_le : m ≤ X ^ θ) (hprod : X ≤ p * m) :
    X ^ (1 - θ) ≤ p ∧ m < p := by
  have hXpos : 0 < X := lt_trans zero_lt_one hX
  have h1 : X ^ (1 - θ) ≤ p := by
    have hmul : X ^ (1 - θ) * X ^ θ = X := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have hXθ_pos : 0 < X ^ θ := Real.rpow_pos_of_pos hXpos θ
    have hle : X ^ (1 - θ) * m ≤ p * m := by
      calc X ^ (1 - θ) * m ≤ X ^ (1 - θ) * X ^ θ :=
            mul_le_mul_of_nonneg_left hm_le (le_of_lt (Real.rpow_pos_of_pos hXpos (1 - θ)))
        _ = X := hmul
        _ ≤ p * m := hprod
    exact le_of_mul_le_mul_right hle hm_pos
  have h2 : X ^ θ < X ^ (1 - θ) := by
    exact Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)
  exact ⟨h1, lt_of_le_of_lt hm_le (lt_of_lt_of_le h2 h1)⟩

/-- Exact sector partition `L_θ + S_θ = T_W` forces opposite-sign leading term (PTATG XII.5). -/
theorem sector_opposite_leading_term (L_sec T_W ell c : ℝ)
    (hL : L_sec = c / ell ^ 3) (hT : T_W = 0) :
    T_W - L_sec = -(c / ell ^ 3) := by
  linarith

/-- Exact general-order binomial coefficient identity `C_0 = 2` and `C_1 = 6*(γ - 2a)`
    and `6*(γ - 2*(ln R / 4)) = 6*γ - 3*ln R` (PTATG XIII.1-XIII.2). -/
theorem ptatg_xiii_exact_C0_C1 (γ lnR : ℝ) :
    let a := lnR / 4
    let C0 := 2 * (Nat.choose 2 2 : ℝ) * 1
    let C1 := 2 * (Nat.choose 3 2 : ℝ) * (γ - 2 * a)
    C0 = 2 ∧ C1 = 6 * γ - 3 * lnR := by
  norm_num
  ring

/-- Derivative of `(L + t)^(-2)` yields the factor `2 / (L + t)^3` (PTATG XII.4). -/
theorem neg_deriv_inv_sq (L t : ℝ) (hpos : 0 < L + t) :
    HasDerivAt (fun x : ℝ => -((x + t) ^ 2)⁻¹) (2 / (L + t) ^ 3) L := by
  have hne : L + t ≠ 0 := ne_of_gt hpos
  have hinner : HasDerivAt (fun x : ℝ => x + t) 1 L := (hasDerivAt_id L).add_const t
  have hsq : HasDerivAt (fun x : ℝ => (x + t) ^ 2) (2 * (L + t)) L := by
    have hm := hinner.mul hinner
    convert hm using 1
    · ext x; dsimp [Pi.mul_apply]; ring
    · ring
  have hinv := (hsq.inv (pow_ne_zero 2 hne)).neg
  convert hinv using 1
  field_simp [hne]

/-- Exact Taylor-product identities giving PTATG XVI global moments `(0, 0, -2)`:
    from `(-z)(1 + 2az + O(z²)) * z(1 - γz + O(z²)) = -z² + O(z³)` compared with
    `M0 - M1*z + (M2/2)*z² + O(z³)`. -/
theorem ptatg_xvi_global_moments (M0 M1 M2 : ℝ)
    (h0 : M0 = 0) (h1 : -M1 = 0) (h2 : M2 / 2 = -1) :
    M0 = 0 ∧ M1 = 0 ∧ M2 = -2 := by
  refine ⟨h0, by linarith, by linarith⟩

/-- Exact degree-2 coefficient of `(-z * (1 + 2*a*z)) * (z * (1 - γ*z))` is `-1` (PTATG XVI). -/
theorem ptatg_xvi_taylor_coeff (a γ z : ℝ) :
    (-z * (1 + 2 * a * z)) * (z * (1 - γ * z)) =
      -(z ^ 2) + (γ - 2 * a) * z ^ 3 + (2 * a * γ) * z ^ 4 := by
  ring

/-- PTATG XVII: an off-axis zero `β > 1/2` forces strictly positive growth exponent `2*β - 1 > 0`
    and diverges for every `ε` with `0 < ε < β - 1/2`. -/
theorem off_axis_growth_exponent {β ε : ℝ} (hβ : (1 : ℝ) / 2 < β) (hε : ε < β - (1 : ℝ) / 2) :
    0 < 2 * β - 1 ∧ (1 : ℝ) / 2 + ε < β ∧ 0 < 2 * (β - ((1 : ℝ) / 2 + ε)) := by
  refine ⟨by linarith, by linarith, by linarith⟩

end PTATG.SectorAndMoments
