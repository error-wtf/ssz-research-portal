import Mathlib

/-!
# SSZ V58–V67 — Exact Harmonic Decomposition of Tetrahedral Traversal Dispersion
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V58V67.Harmonic

/-- Fourth-degree cubic harmonic `H_4(kx, ky, kz) = kx⁴ + ky⁴ + kz⁴ - (3/5) |k|⁴`. -/
noncomputable def H4 (kx ky kz : ℝ) : ℝ :=
  kx ^ 4 + ky ^ 4 + kz ^ 4 - (3 : ℝ) / 5 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2

/-- Exact Laplacian `Δ_k H_4 = 0` proved algebraically. -/
theorem laplacian_H4_eq_zero (kx ky kz : ℝ) :
    let d2x := 12 * kx ^ 2 - (3 : ℝ) / 5 * (12 * kx ^ 2 + 4 * ky ^ 2 + 4 * kz ^ 2)
    let d2y := 12 * ky ^ 2 - (3 : ℝ) / 5 * (4 * kx ^ 2 + 12 * ky ^ 2 + 4 * kz ^ 2)
    let d2z := 12 * kz ^ 2 - (3 : ℝ) / 5 * (4 * kx ^ 2 + 4 * ky ^ 2 + 12 * kz ^ 2)
    d2x + d2y + d2z = 0 := by
  dsimp only; ring

/-- Exact decomposition of the `O(h²)` term of `Λ_-(k)`:
    `-(K_4/36 + (kx²ky² + kx²kz² + ky²kz²)/6) = -(1/20)|k|⁴ + (1/18) H_4(k)`. -/
theorem lambda_minus_oh2_harmonic_decomp (kx ky kz : ℝ) :
    -(kx ^ 4 + ky ^ 4 + kz ^ 4) / 36 -
      (kx ^ 2 * ky ^ 2 + kx ^ 2 * kz ^ 2 + ky ^ 2 * kz ^ 2) / 6 =
    -(1 : ℝ) / 20 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 +
      (1 : ℝ) / 18 * H4 kx ky kz := by
  unfold H4; ring

/-- Exact average of `H_4` over the 12 vertices of the regular icosahedron (`H_3` 5-design) is `0`. -/
theorem icosahedron_H4_average_zero :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    H4 0 1 phi + H4 0 1 (-phi) + H4 0 (-1) phi + H4 0 (-1) (-phi) +
    H4 1 phi 0 + H4 1 (-phi) 0 + H4 (-1) phi 0 + H4 (-1) (-phi) 0 +
    H4 phi 0 1 + H4 (-phi) 0 1 + H4 phi 0 (-1) + H4 (-phi) 0 (-1) = 0 := by
  dsimp only [H4]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [h5]
  have h4 : (Real.sqrt 5) ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [h5]; norm_num
  ring_nf
  rw [h4, h3, h5]
  ring

end SSZ.V58V67.Harmonic
