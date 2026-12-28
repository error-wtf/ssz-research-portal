import Mathlib

/-!
# SSZ V58 — Logarithmic Segmentation, Geometric Compactness & Sagnac Inversion
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V58.Scale

/-- `LogSegmentationComposition`: exact multiplicative-to-additive clock-rate composition. -/
theorem log_segmentation_composition (xi_in xi_out : ℝ)
    (hin : 0 < 1 + xi_in) (hout : 0 < 1 + xi_out) :
    1 / ((1 + xi_in) * (1 + xi_out)) =
      Real.exp (-(Real.log (1 + xi_in) + Real.log (1 + xi_out))) ∧
    (1 + xi_in) * (1 + xi_out) - 1 = xi_in + xi_out + xi_in * xi_out := by
  constructor
  · rw [Real.exp_neg, Real.exp_add, Real.exp_log hin, Real.exp_log hout, one_div]
  · ring

/-- `M1GeometricCompactnessIdentity`: for `R = r e^Y`, `Y = μ/r`,
    `u_geom = (1/2)(1 - e^{-2Y}(dR/dr)^2) = Y - Y²/2`, inverted on `0 ≤ Y ≤ 1` by `Y = 1 - √(1 - 2u)`. -/
theorem m1_geometric_compactness_identity (Y u : ℝ) (hY : Y ≤ 1) (hu : u ≤ 1 / 2) :
    let u_of_Y := (1 : ℝ) / 2 * (1 - (1 - Y) ^ 2)
    u_of_Y = Y - Y ^ 2 / 2 ∧
    (1 - Real.sqrt (1 - 2 * u_of_Y) = Y) ∧
    (1 - Real.sqrt (1 - 2 * u)) - (1 - Real.sqrt (1 - 2 * u)) ^ 2 / 2 = u := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · have h1 : 1 - 2 * ((1 : ℝ) / 2 * (1 - (1 - Y) ^ 2)) = (1 - Y) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]; ring
  · have hsq : Real.sqrt (1 - 2 * u) ^ 2 = 1 - 2 * u := Real.sq_sqrt (by linarith)
    nlinarith [hsq]

/-- `SagnacInverseSegmentation`: exact operational decoupling of kinematics `β` and clock rate `D`. -/
theorem sagnac_inverse_segmentation (D T0 beta : ℝ)
    (hD : 0 < D) (hT : 0 < T0) (hb0 : -1 < beta) (hb1 : beta < 1) :
    let tau_p := D * T0 / (1 - beta)
    let tau_m := D * T0 / (1 + beta)
    (tau_p - tau_m) / (tau_p + tau_m) = beta ∧
    (tau_p + tau_m) * (1 - beta ^ 2) / (2 * T0) = D := by
  dsimp only
  have hm : 1 - beta ≠ 0 := by linarith
  have hp : 1 + beta ≠ 0 := by linarith
  have hTne : T0 ≠ 0 := ne_of_gt hT
  have hDne : D ≠ 0 := ne_of_gt hD
  constructor
  · field_simp [hm, hp, hTne, hDne]; ring
  · field_simp [hm, hp, hTne]; ring

end SSZ.V58.Scale
