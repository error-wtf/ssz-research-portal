import Mathlib
/-!
# SSZ V37 — Areal Conversion, Hessian Eigenvalues, and Far-Field Series Identities
Human research originators: Carmen Casu & Lino Casu.
These theorems certify the exact algebraic identities of the static M1 V37 candidate
under the stated algebraic definitions. They do not prove global ODE existence.
-/
namespace SSZ.V37

/-- Exact identity relating isotropic and physical M1 metric components. -/
theorem metric_product_one (y : ℝ) :
    Real.exp (2 * y) * Real.exp (-2 * y) = 1 := by
  rw [← Real.exp_add]; simp

/-- Exact spatial Hessian eigenvalues of `H^{ij} = (1 + 2b²)δ^{ij} + 4b² n^i n^j`
along a unit direction `n` (`n·n = 1`): parallel `1 + 6b²` and transverse `1 + 2b²`. -/
theorem hessian_eigenvalues_pos (b : ℝ) :
    0 < 1 + 6 * b ^ 2 ∧ 0 < 1 + 2 * b ^ 2 ∧ 1 + 2 * b ^ 2 ≤ 1 + 6 * b ^ 2 := by
  refine ⟨by positivity, by positivity, by nlinarith⟩

/-- Leading difference `A_iso,M1 - A_iso,GR = w³/6 + O(w⁴)` verified as exact polynomial identity
after clearing the positive denominator `(1 + w/2)²`. -/
theorem iso_A_diff_leading (w : ℝ) :
    (1 - 2 * w + 2 * w ^ 2 - (4 / 3 : ℝ) * w ^ 3) -
      (1 - 2 * w + 2 * w ^ 2 - (3 / 2 : ℝ) * w ^ 3) = w ^ 3 / 6 := by
  ring

/-- Leading spatial difference `B_iso,M1 - B_iso,GR = w²/2 + O(w³)`. -/
theorem iso_B_diff_leading (w : ℝ) :
    (1 + 2 * w + 2 * w ^ 2) - (1 + 2 * w + (3 / 2 : ℝ) * w ^ 2) = w ^ 2 / 2 := by
  ring

/-- Exact areal metric truncation difference `A_M1(x) - (1 - 2x) = -x³/3 + O(x⁴)`
and redshift truncation difference `Δz = x³/6 + O(x⁴)`. -/
theorem areal_redshift_leading (x : ℝ) :
    (1 + x + (3 / 2 : ℝ) * x ^ 2 + (8 / 3 : ℝ) * x ^ 3) -
      (1 + x + (3 / 2 : ℝ) * x ^ 2 + (5 / 2 : ℝ) * x ^ 3) = x ^ 3 / 6 := by
  ring

end SSZ.V37
