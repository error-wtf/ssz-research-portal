import Mathlib

namespace EndpointControls

/-- Lokale Kontrollformel; unabhängig vom zu kuratierenden Theorem. -/
noncomputable def bracket (m β α : ℝ) : ℝ :=
  1 + m / (m - β) + |α| / (m - β)

/-- Lokale Kontrollformel; unabhängig vom zu kuratierenden Theorem. -/
noncomputable def c (m β α p₀ : ℝ) : ℝ :=
  1 / (m - β) ^ 2 + 1 / p₀ * (bracket m β α) ^ 2

theorem control_example_basic : c 1 (1/2) 0 1 = 13 := by
  norm_num [c, bracket]

theorem control_example_abs_neg : c 1 (1/2) (-7) 1 = 293 := by
  norm_num [c, bracket]

theorem control_example_abs_pos : c 1 (1/2) 7 1 = 293 := by
  norm_num [c, bracket]

theorem control_abs_sign_invariance (m β α p₀ : ℝ) :
    c m β (-α) p₀ = c m β α p₀ := by
  simp [c, bracket]

theorem control_example_doc_scale : c (3/5) (1/2) 3 (1/4) = 5576 := by
  norm_num [c, bracket]

theorem control_example_gap_blowup : c 1 (999/1000) 0 1 = 2002001 := by
  norm_num [c, bracket]

theorem control_first_summand_pos (m β : ℝ) (hm : m > β) :
    0 < 1 / (m - β) ^ 2 := by
  exact div_pos one_pos (pow_pos (sub_pos.mpr hm) 2)

theorem control_bracket_pos (m β α : ℝ) (hm : m > β) (hβ : β > 0) :
    0 < bracket m β α := by
  have h1 : (0 : ℝ) < m - β := by linarith
  have hq : (0 : ℝ) < m / (m - β) := div_pos (by linarith) h1
  have hq2 : (0 : ℝ) ≤ |α| / (m - β) := div_nonneg (abs_nonneg α) h1.le
  dsimp [bracket]
  linarith

theorem control_second_summand_pos (m β α p₀ : ℝ) (hm : m > β) (hβ : β > 0)
    (hp₀ : p₀ > 0) : 0 < 1 / p₀ * (bracket m β α) ^ 2 := by
  exact mul_pos (div_pos one_pos hp₀) (pow_pos (control_bracket_pos m β α hm hβ) 2)

theorem control_weaker_hypotheses_conclusion (m β α p₀ : ℝ) (hm : m ≠ β)
    (hp₀ : p₀ > 0) : 0 < c m β α p₀ := by
  have hd : m - β ≠ 0 := sub_ne_zero.mpr hm
  have h1 : (0 : ℝ) < 1 / (m - β) ^ 2 :=
    div_pos one_pos (sq_pos_of_ne_zero hd)
  have h2 : (0 : ℝ) ≤ 1 / p₀ * (bracket m β α) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one hp₀.le) (sq_nonneg _)
  dsimp [c]
  linarith

theorem control_p0_negative_counterexample :
    c 2 1 0 (-1) = -8 ∧ c 2 1 0 (-1) < 0 := by
  constructor <;> norm_num [c, bracket]

theorem control_beta_nonpositive_second_zero :
    bracket (-1) (-2) 0 = 0 ∧ c (-1) (-2) 0 1 = 1 := by
  constructor <;> norm_num [c, bracket]

theorem control_p0_zero_totalized : c 2 1 0 0 = 1 := by
  norm_num [c, bracket]

theorem control_m_eq_beta_totalized : c 1 1 7 1 = 1 := by
  norm_num [c, bracket]

theorem control_stronger_lower_bound (m β α p₀ : ℝ) (hm : m > β) (hβ : β > 0)
    (hp₀ : p₀ > 0) : 1 / (m - β) ^ 2 + 1 / p₀ < c m β α p₀ := by
  have h1 : (0 : ℝ) < m - β := by linarith
  have hq : (0 : ℝ) < m / (m - β) := div_pos (by linarith) h1
  have hq2 : (0 : ℝ) ≤ |α| / (m - β) := div_nonneg (abs_nonneg α) h1.le
  have hB : 1 < bracket m β α := by
    dsimp [bracket]
    linarith
  have hsquare : 1 < (bracket m β α) ^ 2 := by
    have hfactor : 0 < (bracket m β α - 1) * (bracket m β α + 1) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hsecond : 1 / p₀ < 1 / p₀ * (bracket m β α) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hsquare (div_pos one_pos hp₀)
    simpa using h
  dsimp [c]
  linarith

end EndpointControls
