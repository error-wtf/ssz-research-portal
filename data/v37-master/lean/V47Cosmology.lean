import Mathlib
/-!
# SSZ V47 — Homogeneous FLRW Reduction, Opposite-Sign Dust Bounce, and Stability Bound
Human research originators: Carmen Casu & Lino Casu.
Certifies the exact homogeneous algebraic identities and obstructions of the V39
cosmological reduction (`H² = C₀/a² - 8πGε`).
-/
namespace SSZ.V47

/-- Exact vacuum reduction: `(e^{-2y})'' = -2 e^{-2y}(y'' - 2(y')²)`. -/
theorem vacuum_Z_second_deriv {y : ℝ → ℝ} {t v a : ℝ}
    (hy : HasDerivAt y v t) (hv : HasDerivAt (deriv y) a t) :
    HasDerivAt (fun s => -2 * Real.exp (-2 * y s) * deriv y s)
      (-2 * Real.exp (-2 * y t) * (a - 2 * v ^ 2)) t := by
  have h1 : HasDerivAt (fun s => -2 * Real.exp (-2 * y s))
      (-2 * (Real.exp (-2 * y t) * (-2 * v))) t := by
    have he := (hy.const_mul (-2)).exp
    exact he.const_mul (-2)
  have h2 := h1.mul hv
  have hv_eq : deriv y t = v := hy.deriv
  rw [hv_eq] at h2
  convert h2 using 1; ring

/-- First integral conservation for dust `ε = ε₀ / a³` under the opposite-sign
V39 equation `a'' = +4πG ε₀ / a²`. -/
theorem dust_first_integral_conserved (a ap app G ε0 : ℝ)
    (ha : a ≠ 0) (heom : app = 4 * Real.pi * G * ε0 / a ^ 2) :
    2 * ap * app - 8 * Real.pi * G * ε0 * ap / a ^ 2 = 0 := by
  rw [heom]; field_simp [ha]; ring

/-- Nonnegativity of `H² = C₀/a² - 8πG ε₀/a³` enforces a bounce lower bound
`a ≥ 8πG ε₀ / C₀` whenever `a > 0, C₀ > 0`. -/
theorem dust_bounce_bound {a C0 G ε0 : ℝ} (ha : 0 < a) (hC0 : 0 < C0) :
    0 ≤ C0 / a ^ 2 - 8 * Real.pi * G * ε0 / a ^ 3 ↔ 8 * Real.pi * G * ε0 / C0 ≤ a := by
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hrw : C0 / a ^ 2 - 8 * Real.pi * G * ε0 / a ^ 3 = (C0 * a - 8 * Real.pi * G * ε0) / a ^ 3 := by
    field_simp [ha.ne']
  rw [hrw, div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · rw [div_le_iff₀ hC0]; linarith
    · linarith
  · intro h
    left
    rw [div_le_iff₀ hC0] at h
    exact ⟨by linarith, ha3.le⟩

/-- Homogeneous V39 gradient stability `1 - 6 ℓ² H² > 0 ↔ (ℓ H)² < 1/6`. -/
theorem homogeneous_stability_iff (ℓ H : ℝ) :
    0 < 1 - 6 * (ℓ * H) ^ 2 ↔ (ℓ * H) ^ 2 < 1 / 6 := by
  constructor <;> intro h <;> linarith

end SSZ.V47
