import Mathlib
/-!
# SSZ V41 — Relativistic Polytropic EOS & Enthalpy Identities
Human research originators: Carmen Casu & Lino Casu.
Formalizes exact algebraic identities of `p = κ n²`, `ε = n + κ n²` with `u = 2 κ n`.
-/
namespace SSZ.V41

/-- Dimensionless enthalpy variable `u = 2 κ n` satisfies `ε + p = (u + u²) / (2κ)`
and `ε + 3p = (u + 2 u²) / (2κ)`. -/
theorem polytrope_sources {κ n : ℝ} (hκ : κ ≠ 0) :
    let p := κ * n ^ 2
    let ε := n + κ * n ^ 2
    let u := 2 * κ * n
    ε + p = (u + u ^ 2) / (2 * κ) ∧ ε + 3 * p = (u + 2 * u ^ 2) / (2 * κ) := by
  intro p ε u
  constructor <;> (dsimp [p, ε, u]; field_simp [hκ]; ring)

/-- Exact polytropic enthalpy derivative `d/dn [ln(1 + 2κn)] = 2κ / (1 + 2κn)`. -/
theorem enthalpy_log_deriv {κ n : ℝ} (hpos : 0 < 1 + 2 * κ * n) :
    HasDerivAt (fun x => Real.log (1 + 2 * κ * x)) ((2 * κ) / (1 + 2 * κ * n)) n := by
  have hlin : HasDerivAt (fun x => 1 + 2 * κ * x) (2 * κ) n := by
    have h1 := ((hasDerivAt_id n).const_mul (2 * κ)).const_add 1
    have hv : 2 * κ * 1 = 2 * κ := by ring
    rwa [hv] at h1
  have hlog := hlin.log hpos.ne'
  convert hlog using 1

/-- Strict positivity of the active gravitational source `ε + 3p > 0` for `n > 0, κ > 0`. -/
theorem active_source_pos {κ n : ℝ} (hκ : 0 < κ) (hn : 0 < n) :
    0 < (n + κ * n ^ 2) + 3 * (κ * n ^ 2) := by
  nlinarith [sq_nonneg n]

end SSZ.V41
