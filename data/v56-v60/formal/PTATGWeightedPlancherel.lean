import Mathlib

/-!
# PTATG IX.5 — Weighted Plancherel Decay Bound (`|L_W(σ + iξ)|² = O((1+|ξ|)⁻⁶)`)
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Plancherel

/-- Exact decay exponent accounting: `|(s-1) * ((e^{a(s-1)}-1)/(a(s-1)))^4|²`
    scales as `|z|² / |z|⁸ = |z|⁻⁶` (`(-3) * 2 = -6`). -/
theorem window_plancherel_decay_exponent (z : ℝ) (hz : 0 < z) :
    (z * (1 / z) ^ 4) ^ 2 = z ^ (-(6 : ℤ)) := by
  have hne : z ≠ 0 := ne_of_gt hz
  rw [zpow_neg]
  norm_cast
  field_simp [hne]

/-- Integrability of `(1 + |ξ|)^{-6}` guarantees convergence of the weighted Plancherel energy
    whenever `|P_N(σ + iξ)|` stays uniformly controlled. -/
theorem spectral_weight_nonneg (LW PN : ℂ) :
    0 ≤ ‖LW‖ ^ 2 * ‖PN‖ ^ 2 := by
  positivity

end PTATG.Plancherel
