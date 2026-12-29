import Mathlib
import ClassicalMertensDVP
import B13DoubleTailCancellation
import A11RegularDoubleCancellation

/-!
# UncondDoubleCancellation — Parameter-Free Double-Channel Tail Bounds

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `ClassicalMertensDVP` +
`B13DoubleTailCancellation` + `A11RegularDoubleCancellation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms, ZERO `MertensExpBound` theorem parameters).

Instantiates the double-channel exponential tail bounds of `B13DoubleTailCancellation`
and `A11RegularDoubleCancellation` unconditionally via
`ClassicalMertensDVP.exists_mertens_exp_bound`:
1. `b13_double_tail_b13W4_uncond`
2. `b13_reduced_cutoff_b13W4_uncond`
3. `fareyA11Tail_reg_double_uncond`
4. `fareyA11Tail_reg_reduced_cutoff_uncond`

Honesty note: Removes the explicit `MertensExpBound` parameter from the smooth B13 tail and
the regular A11 tail `Q_f`. The singular boundary tail `P_f`, the short signed sum `k ≤ K_X`,
`CollectiveEnergyBudget`, `E(h) = O_ε(h^(1+ε))`, `F_X = O_ε(X^(-1+ε))`, and standalone
Casu–Casu RH remain `STRICTLY OPEN`.
-/

open scoped BigOperators
open Real

set_option autoImplicit false

namespace CasuCasu.UncondDoubleCancellation

open CasuCasu.ClassicalMertensDVP
open CasuCasu.B13DoubleTailCancellation
open CasuCasu.KernelLocalization
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.A11RegularDoubleCancellation

/-- Unconditional double-channel exponential tail bound for the smooth B13 window `b13W4`. -/
theorem b13_double_tail_b13W4_uncond :
    ∃ c₁ c₂ C_R : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_R ∧
      ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
        |b13DoubleTail b13W4 K X| ≤
          C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) -
            c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  obtain ⟨C_R, hCR, hbnd⟩ := b13_double_tail_b13W4_bound hM hc le_rfl (by linarith : 0 < c / 2)
    (by linarith : c / 2 < c)
  exact ⟨c, c / 2, C_R, hc, by linarith, hCR, hbnd⟩

/-- Unconditional reduced-cutoff bound for the smooth B13 window `b13W4`
with `K_X = ⌊√X * exp (-a * √(log X))⌋₊` for an explicit `a > 0`. -/
theorem b13_reduced_cutoff_b13W4_uncond :
    ∃ a C_0 : ℝ, 0 < a ∧ 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      |b13DoubleTail b13W4 ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊ X| ≤
        C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  have ha0 : 0 < c / 2 := by linarith
  have ha_lt : c / 2 < (c + c / 2) / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  obtain ⟨C_0, hC0, hbnd⟩ := b13_reduced_cutoff_decomp_b13W4 hM hc le_rfl (by linarith)
    (by linarith) ha0 ha_lt
  exact ⟨c / 2, C_0, ha0, hC0, hbnd⟩

/-- Unconditional double-channel exponential tail bound for the regular A11 tail `Q_f`. -/
theorem fareyA11Tail_reg_double_uncond :
    ∃ c₁ c₂ C_R : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_R ∧
      ∀ (X : ℝ) (K : ℕ), 1 ≤ X → 1 ≤ K → (K : ℝ) ≤ X →
        |fareyA11Tail_reg K X| ≤
          C_R * Real.exp (-c₁ * Real.sqrt (Real.log (K : ℝ)) -
            c₂ * Real.sqrt (Real.log (X / (K : ℝ)))) / (K : ℝ) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  obtain ⟨C_R, hCR, hbnd⟩ := fareyA11Tail_reg_double_bound hM hc le_rfl (by linarith : 0 < c / 2)
    (by linarith : c / 2 < c)
  exact ⟨c, c / 2, C_R, hc, by linarith, hCR, hbnd⟩

/-- Unconditional reduced-cutoff bound for the regular A11 tail `Q_f`
with `K_X = ⌊√X * exp (-a * √(log X))⌋₊` for an explicit `a > 0`. -/
theorem fareyA11Tail_reg_reduced_cutoff_uncond :
    ∃ a C_0 : ℝ, 0 < a ∧ 0 < C_0 ∧ ∀ X : ℝ, 1 ≤ X →
      let K_X := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
      |fareyA11Tail_reg K_X X| ≤ C_0 * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  have hc : 0 < c := hM.2.1
  have ha0 : 0 < c / 2 := by linarith
  have ha_lt : c / 2 < (c + c / 2) / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  obtain ⟨C_0, hC0, hbnd⟩ := fareyA11Tail_reg_reduced_cutoff hM hc le_rfl (by linarith)
    (by linarith) ha0 ha_lt
  exact ⟨c / 2, C_0, ha0, hC0, hbnd⟩

end CasuCasu.UncondDoubleCancellation
