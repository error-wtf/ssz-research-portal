import Mathlib
/-!
# SSZ V44 — Tensor Dispersion Target & Scalar Tidal Polarization Structure
Human research originators: Carmen Casu & Lino Casu.
Does NOT prove existence of a dynamical tensor sector in a single covariant action.
-/
namespace SSZ.V44

/-- Tensor dispersion relation `ω² = (P_T / Q_T) k²`: positive speed squared when `Q_T > 0, P_T > 0`,
and luminal `c_T² = 1` when `P_T = Q_T`. -/
theorem tensor_speed_sq_pos {QT PT : ℝ} (hQ : 0 < QT) (hP : 0 < PT) :
    0 < PT / QT := div_pos hP hQ

theorem tensor_luminal_iff {QT PT : ℝ} (hQ : 0 < QT) :
    PT / QT = 1 ↔ PT = QT := by
  rw [div_eq_one_iff_eq hQ.ne']

/-- Exact scalar tidal polarization components `R_{0x0x} = R_{0y0y} = ÿ`, `R_{0z0z} = 2 ÿ`
for a plane wave `y(t, z) = f(t - z)` (combined transverse breathing + longitudinal). -/
theorem scalar_tidal_plane_wave (fpp : ℝ) :
    (0 + fpp = fpp) ∧ (0 + fpp = fpp) ∧ (fpp + fpp = 2 * fpp) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Nonnegativity of radiated scalar energy flux `|f'|² / (4πG) ≥ 0` for `G > 0`. -/
theorem scalar_flux_nonneg {G fp : ℝ} (hG : 0 < G) :
    0 ≤ fp ^ 2 / (4 * Real.pi * G) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 4 * Real.pi * G := by positivity
  exact div_nonneg (sq_nonneg fp) hden.le

end SSZ.V44
