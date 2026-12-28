import Mathlib
/-!
# SSZ V43 — Slow-Rotation Frame-Dragging Coefficient & Newtonian Moment of Inertia
Human research originators: Carmen Casu & Lino Casu.
Conditional on the minimal ADM-like rotational ansatz `S_rot`.
-/
namespace SSZ.V43

/-- Exact derivative identity behind `ω_SSZ / ω_GR = 1 + (3/10) x² + O(x³)`:
`d/dx [ (x³/3)(1 + 3x²/10) ] = x²(1 + x²/2)`. -/
theorem frame_dragging_antiderivative (x : ℝ) :
    HasDerivAt (fun t => (t ^ 3 / 3) * (1 + (3 / 10 : ℝ) * t ^ 2))
      (x ^ 2 * (1 + x ^ 2 / 2)) x := by
  have h : (fun t : ℝ => (t ^ 3 / 3) * (1 + (3 / 10 : ℝ) * t ^ 2)) =
      (fun t : ℝ => t ^ 3 / 3 + t ^ 5 / 10) := by
    ext t; ring
  rw [h]
  have hd1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).div_const 3
  have hd2 : HasDerivAt (fun t : ℝ => t ^ 5 / 10) (x ^ 4 / 2) x := by
    convert (hasDerivAt_pow 5 x).div_const 10 using 1; ring
  convert hd1.add hd2 using 1; ring

/-- Exact antiderivative check for the Newtonian Lane-Emden `n = 1` mass integral
`∫_0^π r sin r dr = π`. -/
theorem lane_emden_mass_integral :
    ∫ r in (0 : ℝ)..Real.pi, r * Real.sin r = Real.pi := by
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => Real.sin t - t * Real.cos t) (r * Real.sin r) r := by
    intro r _
    have h1 : HasDerivAt Real.sin (Real.cos r) r := Real.hasDerivAt_sin r
    have h2 : HasDerivAt (fun t : ℝ => t * Real.cos t) (1 * Real.cos r + r * (-Real.sin r)) r :=
      (hasDerivAt_id r).mul (Real.hasDerivAt_cos r)
    have h3 := h1.sub h2
    have hval : Real.cos r - (1 * Real.cos r + r * -Real.sin r) = r * Real.sin r := by ring
    rwa [hval] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun x : ℝ => x * Real.sin x).intervalIntegrable _ _)]
  simp [Real.sin_pi, Real.cos_pi]

/-- Exact antiderivative check for the Newtonian Lane-Emden `n = 1` inertia integral
`∫_0^π r³ sin r dr = π³ - 6π`, hence `I/(MR_s²) = (2/3)(1 - 6/π²)`. -/
theorem lane_emden_inertia_integral :
    ∫ r in (0 : ℝ)..Real.pi, r ^ 3 * Real.sin r = Real.pi ^ 3 - 6 * Real.pi := by
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => (-t ^ 3 + 6 * t) * Real.cos t + (3 * t ^ 2 - 6) * Real.sin t)
        (r ^ 3 * Real.sin r) r := by
    intro r _
    have hp1 : HasDerivAt (fun t : ℝ => -t ^ 3 + 6 * t) (-3 * r ^ 2 + 6) r := by
      have ha : HasDerivAt (fun t : ℝ => -t ^ 3) (-(3 * r ^ 2)) r := by
        simpa only [Pi.neg_def, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl] using (hasDerivAt_pow 3 r).neg
      have hb : HasDerivAt (fun t : ℝ => 6 * t) 6 r := by
        simpa using (hasDerivAt_id r).const_mul (6 : ℝ)
      have hc := ha.add hb
      have hval : -(3 * r ^ 2) + 6 = -3 * r ^ 2 + 6 := by ring
      rwa [hval] at hc
    have hp2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 6) (6 * r) r := by
      have ha : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * r) r := by
        have htmp := (hasDerivAt_pow 2 r).const_mul (3 : ℝ)
        have hval : (3 : ℝ) * (↑(2 : ℕ) * r ^ (2 - 1)) = 6 * r := by norm_num; ring
        rwa [hval] at htmp
      simpa using ha.sub_const (6 : ℝ)
    have hcomb := (hp1.mul (Real.hasDerivAt_cos r)).add (hp2.mul (Real.hasDerivAt_sin r))
    have hval : (-3 * r ^ 2 + 6) * Real.cos r + (-r ^ 3 + 6 * r) * -Real.sin r +
        (6 * r * Real.sin r + (3 * r ^ 2 - 6) * Real.cos r) = r ^ 3 * Real.sin r := by ring
    rwa [hval] at hcomb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun x : ℝ => x ^ 3 * Real.sin x).intervalIntegrable _ _)]
  simp [Real.sin_pi, Real.cos_pi]
  ring

theorem lane_emden_moment_ratio :
    ((2 / 3 : ℝ) * (∫ r in (0 : ℝ)..Real.pi, r ^ 3 * Real.sin r)) /
      ((∫ r in (0 : ℝ)..Real.pi, r * Real.sin r) * Real.pi ^ 2) =
    (2 / 3 : ℝ) * (1 - 6 / Real.pi ^ 2) := by
  rw [lane_emden_inertia_integral, lane_emden_mass_integral]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end SSZ.V43
