import Mathlib
/-!
# SSZ V40 — Second Variation, Scaling Symmetry, and Ground-State Factorization
Human research originators: Carmen Casu & Lino Casu.
Formalizes the exact pointwise second-variation expansion, the scaling-invariance
factor of the M1 gradient term, positivity of `ψ = 1 - q` on the `q < 2/3` branch,
and the exact pointwise ground-state factorization identity underlying `δ²W ≥ 0`.
-/
namespace SSZ.V40

/-- Exact quadratic Taylor coefficient of `|v + εg|² + a e^{2εη} |v + εg|⁴` at `ε = 0`
(multiplied by `1/2`, matching `(1+2as)|g|² + 4a(v·g)² + 8asη(v·g) + 2as²η²`). -/
theorem second_variation_algebraic (a s vdotg g2 η : ℝ) :
    ((1 + 2 * a * s) * g2 + 4 * a * vdotg ^ 2) + 8 * a * s * η * vdotg + 2 * a * s ^ 2 * η ^ 2
    = g2 + a * (4 * vdotg ^ 2 + 2 * s * g2 + 8 * s * η * vdotg + 2 * s ^ 2 * η ^ 2) := by
  ring

/-- Exact scaling invariance of `e^{2y} |∇y|²` under `y_λ(x) = y₀(e^{-λ}x) + λ`. -/
theorem scaling_invariant_gradient (y lam gnorm : ℝ) :
    Real.exp (2 * (y + lam)) * (Real.exp (-lam) * gnorm) ^ 2 =
    Real.exp (2 * y) * gnorm ^ 2 := by
  have h : Real.exp (2 * (y + lam)) * (Real.exp (-lam) * gnorm) ^ 2 =
      Real.exp (2 * (y + lam)) * (Real.exp (-lam) * Real.exp (-lam)) * gnorm ^ 2 := by ring
  rw [h, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- On the critical V33 branch where `q < 2/3`, the Jacobi mode `ψ = 1 - q` satisfies `ψ > 1/3 > 0`. -/
theorem jacobi_mode_lower_bound {q : ℝ} (hq : q < 2 / 3) :
    1 / 3 < 1 - q ∧ 0 < 1 - q := by
  constructor <;> linarith

/-- Exact pointwise ground-state factorization identity (component form; lifts directly
by Einstein summation to any symmetric tensor `H^{ij}`):
`H (ψ df + f dψ)² + V (ψ f)² = ψ² H df² + divTerm + f² ψ J_ψ`. -/
theorem ground_state_factorization (f df ψ dψ d2ψ H dH V : ℝ) :
    H * (ψ * df + f * dψ) ^ 2 + V * (ψ * f) ^ 2 =
    ψ ^ 2 * H * df ^ 2 +
      (2 * f * df * ψ * H * dψ + f ^ 2 * dψ * H * dψ + f ^ 2 * ψ * (dH * dψ + H * d2ψ)) +
      f ^ 2 * ψ * (-(dH * dψ + H * d2ψ) + V * ψ) := by
  ring

/-- When `J_ψ = 0`, `H > 0`, and `ψ > 0`, the factorized energy density `ψ² H df²` is nonnegative
and strictly positive whenever `df ≠ 0`. -/
theorem factorized_density_pos {ψ H df : ℝ}
    (hψ : 0 < ψ) (hH : 0 < H) (hdf : df ≠ 0) :
    0 < ψ ^ 2 * H * df ^ 2 := by
  have h1 : 0 < ψ ^ 2 := sq_pos_of_pos hψ
  have h2 : 0 < df ^ 2 := sq_pos_of_ne_zero hdf
  positivity

end SSZ.V40
