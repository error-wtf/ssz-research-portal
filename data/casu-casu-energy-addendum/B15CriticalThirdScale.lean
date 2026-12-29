import Mathlib
import B15CommonFactorTransfer

/-!
# B15CriticalThirdScale — Critical Scale `G = X^{1/3}` Error Bounds (B15.14)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15CommonFactorTransfer`.

Specializes the B15.13 density-transfer error bound to the critical common-factor scale
`G = X^(1/3)`:
1. `largeGcdErr_third_scale_log`:
   `∃ C > 0, ∀ X ≥ 2, |largeGcdErr X (X^(1/3))| ≤ C * X^(-1/2) * (1 + log X)^4`.
2. `largeGcdErr_third_scale_eps` (B15.14):
   `∀ ε > 0, ∃ C_ε > 0, ∀ X ≥ 2, |largeGcdErr X (X^(1/3))| ≤ C_ε * X^(-1/2 + ε)`.
-/

open Real

set_option autoImplicit false

namespace CasuCasu.B15CriticalThirdScale

open CasuCasu.B15CommonFactorTransfer

/-- Logarithmic critical-scale error bound at `G = X^(1/3)`. -/
theorem largeGcdErr_third_scale_log :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |largeGcdErr X (X ^ (1 / 3 : ℝ))| ≤
        C * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) ^ 4 := by
  obtain ⟨C_E, hCE_pos, hCE⟩ := largeGcdErr_abs_le
  refine ⟨16 * C_E, by linarith, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set G : ℝ := X ^ (1 / 3 : ℝ)
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  have hG1 : 1 ≤ G := Real.one_le_rpow hX1 (by norm_num)
  have hG_pow : G ^ (3 / 2 : ℝ) = X ^ (1 / 2 : ℝ) := by
    dsimp only [G]
    rw [← Real.rpow_mul hX_pos.le]
    norm_num
  have hinv_G : 1 / G ^ (3 / 2 : ℝ) = X ^ (-(1 : ℝ) / 2) := by
    rw [hG_pow, one_div, ← Real.rpow_neg hX_pos.le]
    congr 1; ring
  have hH_le_2X : (H : ℝ) ≤ 2 * X := by
    have h1 : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : PTATGKernelAndHybridBridge.eC * X ≤ (2 * X) ^ 2 := by
      unfold PTATGKernelAndHybridBridge.eC; nlinarith
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith)))
  have hmax_le : max 1 ((H : ℝ) / G) ≤ X ^ 2 := by
    refine max_le (by nlinarith) ?_
    have hdiv_le : (H : ℝ) / G ≤ (H : ℝ) := div_le_self (Nat.cast_nonneg H) hG1
    nlinarith
  have hlog_X_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog_le : Real.log (max 1 ((H : ℝ) / G)) ≤ 2 * Real.log X := by
    have h1 : Real.log (max 1 ((H : ℝ) / G)) ≤ Real.log (X ^ 2) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog4 : (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 ≤ 16 * (1 + Real.log X) ^ 4 := by
    have hbase : 1 + Real.log (max 1 ((H : ℝ) / G)) ≤ 2 * (1 + Real.log X) := by linarith
    have hnn : 0 ≤ 1 + Real.log (max 1 ((H : ℝ) / G)) :=
      by linarith [Real.log_nonneg (le_max_left (1 : ℝ) ((H : ℝ) / G))]
    calc (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4
        ≤ (2 * (1 + Real.log X)) ^ 4 := pow_le_pow_left₀ hnn hbase 4
      _ = 16 * (1 + Real.log X) ^ 4 := by ring
  have hraw := hCE X G hX hG1
  dsimp only at hraw
  calc |largeGcdErr X G|
      ≤ C_E * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 / G ^ (3 / 2 : ℝ) := hraw
    _ = C_E * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 * (1 / G ^ (3 / 2 : ℝ)) := by ring
    _ = C_E * (1 + Real.log (max 1 ((H : ℝ) / G))) ^ 4 * X ^ (-(1 : ℝ) / 2) := by rw [hinv_G]
    _ ≤ C_E * (16 * (1 + Real.log X) ^ 4) * X ^ (-(1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog4 hCE_pos.le)
          (Real.rpow_nonneg hX_pos.le _)
    _ = 16 * C_E * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) ^ 4 := by ring

/-- **B15.14 Epsilon-power critical-scale error bound at `G = X^(1/3)`:**
for every `ε > 0`, `∃ C_ε > 0, ∀ X ≥ 2, |largeGcdErr X (X^(1/3))| ≤ C_ε * X^(-1/2 + ε)`. -/
theorem largeGcdErr_third_scale_eps :
    ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 2 ≤ X →
      |largeGcdErr X (X ^ (1 / 3 : ℝ))| ≤ C_ε * X ^ (-1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := largeGcdErr_third_scale_log
  refine ⟨C * (1 + 4 / ε) ^ 4, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hδ_pos : 0 < ε / 4 := by linarith
  have hpow_ge1 : 1 ≤ X ^ (ε / 4) := Real.one_le_rpow hX1 hδ_pos.le
  have hlog_bd : Real.log X ≤ (4 / ε) * X ^ (ε / 4) := by
    have h1 : Real.log (X ^ (ε / 4)) ≤ X ^ (ε / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)
    rw [Real.log_rpow hX_pos] at h1
    have h2 : (ε / 4) * Real.log X ≤ X ^ (ε / 4) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / ε)
    have heq : (4 / ε) * ((ε / 4) * Real.log X) = Real.log X := by
      field_simp [hε.ne']
    linarith
  have hlog4 : (1 + Real.log X) ^ 4 ≤ (1 + 4 / ε) ^ 4 * X ^ ε := by
    have hbase : 1 + Real.log X ≤ (1 + 4 / ε) * X ^ (ε / 4) := by linarith
    have hnn : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
    have hp4 : (X ^ (ε / 4)) ^ 4 = X ^ ε := by
      rw [← Real.rpow_natCast (X ^ (ε / 4)) 4, ← Real.rpow_mul hX_pos.le]
      congr 1; push_cast; ring
    calc (1 + Real.log X) ^ 4
        ≤ ((1 + 4 / ε) * X ^ (ε / 4)) ^ 4 := pow_le_pow_left₀ hnn hbase 4
      _ = (1 + 4 / ε) ^ 4 * (X ^ (ε / 4)) ^ 4 := mul_pow _ _ 4
      _ = (1 + 4 / ε) ^ 4 * X ^ ε := by rw [hp4]
  have hX_comb : X ^ (-(1 : ℝ) / 2) * X ^ ε = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX_pos]
  calc |largeGcdErr X (X ^ (1 / 3 : ℝ))|
      ≤ C * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) ^ 4 := hC X hX
    _ ≤ C * X ^ (-(1 : ℝ) / 2) * ((1 + 4 / ε) ^ 4 * X ^ ε) :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = C * (1 + 4 / ε) ^ 4 * (X ^ (-(1 : ℝ) / 2) * X ^ ε) := by ring
    _ = C * (1 + 4 / ε) ^ 4 * X ^ (-1 / 2 + ε) := by rw [hX_comb]

end CasuCasu.B15CriticalThirdScale
