import Mathlib
/-!
# SSZ V42 — Exterior Flux Continuation Bound
Human research originators: Carmen Casu & Lino Casu.
Formalizes the exact algebraic inequalities underlying the V42 sufficient exterior
continuation criterion `F_s < 2 ρ_s`. It does NOT prove global existence of the
interior polytropic star shooting problem.
-/
namespace SSZ.V42

/-- For every `b² ≥ 0`, `0 ≤ b²/(1 + 2b²) ≤ 1/2`. -/
theorem flux_ratio_bound {b2 : ℝ} (hb : 0 ≤ b2) :
    0 ≤ b2 / (1 + 2 * b2) ∧ b2 / (1 + 2 * b2) ≤ 1 / 2 := by
  have hd : 0 < 1 + 2 * b2 := by linarith
  constructor
  · exact div_nonneg hb hd.le
  · rw [div_le_div_iff₀ hd (by norm_num : (0:ℝ) < 2)]
    linarith

/-- Under `0 ≤ F_s < 2 ρ_s` and `ρ ≥ ρ_s > 0`, the V42 lower bound factor
`1 - (F_s/(2ρ_s))(1 - ρ_s/ρ)` stays strictly positive. -/
theorem exterior_factor_pos {Fs ρs ρ : ℝ}
    (hFs0 : 0 ≤ Fs) (hρs : 0 < ρs) (hFs : Fs < 2 * ρs) (hρ : ρs ≤ ρ) :
    0 < 1 - (Fs / (2 * ρs)) * (1 - ρs / ρ) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le hρs hρ
  have hrat_pos : 0 < ρs / ρ := div_pos hρs hρpos
  have hrat_le1 : ρs / ρ ≤ 1 := (div_le_one hρpos).mpr hρ
  have hfrac_lt1 : Fs / (2 * ρs) < 1 := (div_lt_one (by linarith)).mpr hFs
  have hfrac_nn : 0 ≤ Fs / (2 * ρs) := div_nonneg hFs0 (by linarith)
  nlinarith

/-- Asymptotic mass bracket derived from `F_s ≤ μ` and `μ ≤ F_s / (1 - F_s/(2ρ_s))`. -/
theorem mass_bracket_upper_ge_lower {Fs ρs : ℝ}
    (hFs0 : 0 ≤ Fs) (hρs : 0 < ρs) (hFs : Fs < 2 * ρs) :
    Fs ≤ Fs / (1 - Fs / (2 * ρs)) := by
  have hfrac_lt1 : Fs / (2 * ρs) < 1 := (div_lt_one (by linarith)).mpr hFs
  have hfrac_nn : 0 ≤ Fs / (2 * ρs) := div_nonneg hFs0 (by linarith)
  have hden : 0 < 1 - Fs / (2 * ρs) := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

end SSZ.V42
