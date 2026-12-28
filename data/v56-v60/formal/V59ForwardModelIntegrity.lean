import Mathlib

/-!
# SSZ V59 — Forward-Model Integrity, Cash Deviance Non-Negativity & Tukey Scaling
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V59.Integrity

/-- Elementary Gibbs/Cash inequality: for `k > 0` and `λ > 0`,
    `2 * (λ - k + k * log(k / λ)) ≥ 0` (with equality iff `λ = k`). -/
theorem cash_deviance_term_nonneg (k lam : ℝ) (hk : 0 < k) (hlam : 0 < lam) :
    0 ≤ 2 * (lam - k + k * Real.log (k / lam)) := by
  have hlog : Real.log (lam / k) ≤ lam / k - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlam hk)
  have hinv : Real.log (k / lam) = -Real.log (lam / k) := by
    rw [Real.log_div (ne_of_gt hk) (ne_of_gt hlam), Real.log_div (ne_of_gt hlam) (ne_of_gt hk)]
    ring
  have hmul : k * Real.log (lam / k) ≤ lam - k := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hk)
    field_simp [ne_of_gt hk] at this
    linarith
  rw [hinv]
  linarith

/-- Cash deviance vanishes identically when the forward model predicts `λ = k`. -/
theorem cash_deviance_term_eq_zero_self (k : ℝ) (hk : 0 < k) :
    2 * (k - k + k * Real.log (k / k)) = 0 := by
  rw [div_self (ne_of_gt hk), Real.log_one]; ring

/-- Positive window-RMS correction preserves SNR ordering across templates and controls. -/
theorem tukey_normalization_preserves_order (rms rho1 rho2 : ℝ) (hrms : 0 < rms) :
    rho1 / rms ≤ rho2 / rms ↔ rho1 ≤ rho2 :=
  div_le_div_iff_of_pos_right hrms

end SSZ.V59.Integrity
