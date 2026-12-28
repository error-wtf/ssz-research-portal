import Mathlib

/-!
# SSZ V56 — Covariant Segmentation Action, Metric Reconstruction & Static Obstruction
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V56.Action

/-- `EndpointTransportTrivialHolonomy`: if every transport operator factors through local
    invertible frames `U_{ab} = G_b G_a⁻¹`, every closed triangle holonomy is strictly `1`. -/
theorem endpoint_transport_trivial_holonomy {G : Type*} [Group G] (Ga Gb Gc : G) :
    (Ga * Gc⁻¹) * (Gc * Gb⁻¹) * (Gb * Ga⁻¹) = 1 := by
  group

/-- `KineticDensityMetricReconstruction`: in 4D Lorentzian signature `(-g₀, g₁, g₂, g₃)`
    with `g_i > 0`, `C^{μν} = √(-g) g^{μν}` satisfies `det C = det g` and `g^{μν} = C^{μν}/√(-det C)`. -/
theorem kinetic_density_metric_reconstruction (g0 g1 g2 g3 : ℝ)
    (h0 : 0 < g0) (h1 : 0 < g1) (h2 : 0 < g2) (h3 : 0 < g3) :
    let det_g := -g0 * g1 * g2 * g3
    let s := Real.sqrt (-det_g)
    let C0 := s * (-g0)⁻¹
    let C1 := s * g1⁻¹
    let C2 := s * g2⁻¹
    let C3 := s * g3⁻¹
    let det_C := C0 * C1 * C2 * C3
    det_C = det_g ∧
    C0 / Real.sqrt (-det_C) = (-g0)⁻¹ ∧
    C1 / Real.sqrt (-det_C) = g1⁻¹ ∧
    C2 / Real.sqrt (-det_C) = g2⁻¹ ∧
    C3 / Real.sqrt (-det_C) = g3⁻¹ := by
  dsimp only
  have hneg : 0 < g0 * g1 * g2 * g3 := by positivity
  have hdet_neg : -(-g0 * g1 * g2 * g3) = g0 * g1 * g2 * g3 := by ring
  have hs_pos : 0 < Real.sqrt (g0 * g1 * g2 * g3) := Real.sqrt_pos.mpr hneg
  have hs_sq : Real.sqrt (g0 * g1 * g2 * g3) ^ 2 = g0 * g1 * g2 * g3 := Real.sq_sqrt (le_of_lt hneg)
  have hdet_eq :
      Real.sqrt (-(-g0 * g1 * g2 * g3)) * (-g0)⁻¹ *
      (Real.sqrt (-(-g0 * g1 * g2 * g3)) * g1⁻¹) *
      (Real.sqrt (-(-g0 * g1 * g2 * g3)) * g2⁻¹) *
      (Real.sqrt (-(-g0 * g1 * g2 * g3)) * g3⁻¹) =
      -g0 * g1 * g2 * g3 := by
    rw [hdet_neg]
    have h4 : Real.sqrt (g0 * g1 * g2 * g3) ^ 4 = (g0 * g1 * g2 * g3) ^ 2 := by
      calc Real.sqrt (g0 * g1 * g2 * g3) ^ 4
          = (Real.sqrt (g0 * g1 * g2 * g3) ^ 2) ^ 2 := by ring
        _ = (g0 * g1 * g2 * g3) ^ 2 := by rw [hs_sq]
    field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
    nlinarith [h4]
  refine ⟨hdet_eq, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hdet_eq, hdet_neg]
    have hsne : Real.sqrt (g0 * g1 * g2 * g3) ≠ 0 := ne_of_gt hs_pos
    field_simp [hsne]

/-- `ExponentialStaticActionObstruction`: in `S_stat = (1/16πG) ∫ √q [R(q) + (α - 2) |∇_q λ|²]`,
    forcing flat `q = δ` requires `α = 2`, which annihilates the entire lapse gradient term. -/
theorem exponential_static_action_obstruction (alpha r lp : ℝ) (hr : 0 < r) (hlp : lp ≠ 0) :
    (r ^ 2 * (alpha - 2) * lp ^ 2 = 0 ↔ alpha = 2) ∧
    (alpha = 2 → 1 - alpha / 2 = 0) := by
  constructor
  · have hpos : 0 < r ^ 2 * lp ^ 2 := by positivity
    constructor
    · intro h
      have : alpha - 2 = 0 := by nlinarith
      linarith
    · intro ha; rw [ha]; ring
  · intro ha; rw [ha]; norm_num

end SSZ.V56.Action
