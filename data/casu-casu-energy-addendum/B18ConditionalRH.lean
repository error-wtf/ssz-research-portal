import Mathlib
import B18ExactBandlimitedProducer
import A11DirectClosure

/-!
# B18ConditionalRH — Conditional Transfer from B18 Bandlimited Bound to `RiemannHypothesis`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B18ExactBandlimitedProducer` + `A11DirectClosure`.
Status label: `CONDITIONAL_TRANSFER` (zero extra axioms).

Transfers a one-sided upper bound on the exact compactly supported B-spline producer
`bandlimitedProducer X ≤ C * X^(-1/2 + ε)` (for all `ε > 0` and `X ≥ 4`) to Mathlib's
`RiemannHypothesis` via `B18ExactBandlimitedProducer.elemT_eq_bandlimited_producer`,
`B18ExactBandlimitedProducer.abs_elemT_le_four` (for `1 ≤ X < 4`), and
`RH.A11.Closure.riemannHypothesis_of_elem_producer`.

**Honest status:** The required bandlimited upper bound (B18.6) and an unconditional proof of
`RiemannHypothesis` remain `STRICTLY OPEN`.
-/

open Real

set_option autoImplicit false

namespace CasuCasu.B18ConditionalRH

open CasuCasu.B18ExactBandlimitedProducer
open RH.A11.Elem RH.A11.Dirichlet RH.A11.Closure

/-- Conditional transfer: if for every `ε > 0` there exists `C ≥ 0` such that
`bandlimitedProducer X ≤ C * X^(-1/2 + ε)` for all `X ≥ 4`, then `RiemannHypothesis` holds.

B18.6 (proving this bound unconditionally) and standalone RH remain `STRICTLY OPEN`. -/
theorem riemannHypothesis_of_bandlimited_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 4 ≤ X → bandlimitedProducer X ≤ C * X ^ (-1 / 2 + ε)) :
    RiemannHypothesis := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := elemT_eq_bandlimited_producer
  refine RH.A11.Closure.riemannHypothesis_of_elem_producer fun ε hε0 _ => ?_
  obtain ⟨C, hC_nn, hC⟩ := h ε hε0
  refine ⟨max (C + C₀) 8, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hpow_mono : X ^ (-(1 : ℝ) / 2) ≤ X ^ (-1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hpow_nn : 0 ≤ X ^ (-1 / 2 + ε) := Real.rpow_nonneg hX_pos.le _
  by_cases h4 : 4 ≤ X
  · have hdiff := hC₀ X h4
    have hupper : -elemT X - bandlimitedProducer X ≤ C₀ * X ^ (-(1 : ℝ) / 2) :=
      (abs_le.mp hdiff).2
    have hbp := hC X h4
    have hneg : -elemT X ≤ (C + C₀) * X ^ (-1 / 2 + ε) := by
      calc -elemT X
          ≤ bandlimitedProducer X + C₀ * X ^ (-(1 : ℝ) / 2) := by linarith
        _ ≤ C * X ^ (-1 / 2 + ε) + C₀ * X ^ (-1 / 2 + ε) :=
            add_le_add hbp (mul_le_mul_of_nonneg_left hpow_mono hC₀_pos.le)
        _ = (C + C₀) * X ^ (-1 / 2 + ε) := by ring
    have hmax : (C + C₀) * X ^ (-1 / 2 + ε) ≤ max (C + C₀) 8 * X ^ (-1 / 2 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
    linarith
  · push Not at h4
    have hbd : |elemT X| ≤ 4 := abs_elemT_le_four hX_pos
    have hhalf : (1 : ℝ) / 2 ≤ X ^ (-(1 : ℝ) / 2) := by
      have h4pow : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hs]; norm_num
      rw [← h4pow]
      exact Real.rpow_le_rpow_of_nonpos hX_pos h4.le (by norm_num)
    have hge_half : (1 : ℝ) / 2 ≤ X ^ (-1 / 2 + ε) := hhalf.trans hpow_mono
    have h8 : 4 ≤ max (C + C₀) 8 * X ^ (-1 / 2 + ε) := by
      calc (4 : ℝ) = 8 * (1 / 2) := by norm_num
        _ ≤ max (C + C₀) 8 * (1 / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num)
        _ ≤ max (C + C₀) 8 * X ^ (-1 / 2 + ε) :=
            mul_le_mul_of_nonneg_left hge_half (le_trans (by norm_num) (le_max_right _ _))
    linarith [(abs_le.mp hbd).1]

end CasuCasu.B18ConditionalRH
