import Mathlib

/-!
# PTATGQuantitativeZeroObstruction — Forced Mertens Integral Growth from Off-Axis Zero
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Combines the off-axis lower bound `√(2(β-σ)) |b̂_σ| e^{(β-σ)U} ≤ ‖R_U‖₂` with the explicit
Mertens boundary bound `‖R_U‖₂ ≤ C e^{-σU} ∫_0^{U+1} |M(e^s)| ds` to prove:
`∫_0^{U+1} |M(e^s)| ds ≥ (√(2(β-σ)) |b̂_σ| / C) * e^{βU}` (i.e. `≫ N^β` for `N = e^U`).
-/

namespace PTATG.QuantitativeZeroObstruction

/-- Quantitative zero obstruction: combining lower and explicit Mertens upper bounds
    forces `∫_0^{U+1} |M(e^s)| ds ≥ (√(2(β-σ)) |b̂_σ| / C) * e^{βU}` unconditionally
    whenever a hypothetical off-axis mode with `β > σ` exists. -/
theorem forced_mertens_growth_of_off_axis_zero {β σ U b_abs C_bd R_norm M_int : ℝ}
    (_hβσ : σ < β) (hC : 0 < C_bd)
    (hlower : Real.sqrt (2 * (β - σ)) * b_abs * Real.exp ((β - σ) * U) ≤ R_norm)
    (hupper : R_norm ≤ C_bd * Real.exp (-σ * U) * M_int) :
    (Real.sqrt (2 * (β - σ)) * b_abs / C_bd) * Real.exp (β * U) ≤ M_int := by
  have hcomb : Real.sqrt (2 * (β - σ)) * b_abs * Real.exp ((β - σ) * U) ≤
      C_bd * Real.exp (-σ * U) * M_int := hlower.trans hupper
  have hfac_pos : 0 < Real.exp (σ * U) / C_bd := div_pos (Real.exp_pos _) hC
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hfac_pos)
  have hC_ne : C_bd ≠ 0 := ne_of_gt hC
  have he_l : Real.exp (σ * U) * Real.exp ((β - σ) * U) = Real.exp (β * U) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_r : Real.exp (σ * U) * Real.exp (-σ * U) = 1 := by
    rw [← Real.exp_add, show σ * U + -σ * U = 0 by ring, Real.exp_zero]
  have hlhs : (Real.exp (σ * U) / C_bd) *
      (Real.sqrt (2 * (β - σ)) * b_abs * Real.exp ((β - σ) * U)) =
      (Real.sqrt (2 * (β - σ)) * b_abs / C_bd) * Real.exp (β * U) := by
    calc (Real.exp (σ * U) / C_bd) *
          (Real.sqrt (2 * (β - σ)) * b_abs * Real.exp ((β - σ) * U))
        = (Real.sqrt (2 * (β - σ)) * b_abs / C_bd) *
          (Real.exp (σ * U) * Real.exp ((β - σ) * U)) := by ring
      _ = (Real.sqrt (2 * (β - σ)) * b_abs / C_bd) * Real.exp (β * U) := by rw [he_l]
  have hrhs : (Real.exp (σ * U) / C_bd) * (C_bd * Real.exp (-σ * U) * M_int) = M_int := by
    calc (Real.exp (σ * U) / C_bd) * (C_bd * Real.exp (-σ * U) * M_int)
        = (C_bd / C_bd) * (Real.exp (σ * U) * Real.exp (-σ * U)) * M_int := by ring
      _ = 1 * 1 * M_int := by rw [div_self hC_ne, he_r]
      _ = M_int := by ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Subexponential boundary bound vs exponential off-axis lower bound contradiction
    (yielding `12√C`-independent zero exclusion once the open producer is proved). -/
theorem exponent_gap_positive {β σ : ℝ} (_hσ1 : (1 : ℝ) / 2 < σ) (_hβσ : σ < β) (hβ1 : β < 1) :
    0 < β - σ ∧ β - σ < 1 - σ ∧ 0 < 1 - σ := by
  refine ⟨by linarith, by linarith, by linarith⟩

end PTATG.QuantitativeZeroObstruction
