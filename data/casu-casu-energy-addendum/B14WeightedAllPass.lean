import Mathlib
import A11BoundaryDecomposition
import A11CriticalAllPass

/-!
# B14WeightedAllPass — Weighted α-Line Transfer Symbols, Three Gain Regimes & Causal Filter

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition` + `A11CriticalAllPass`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms).

Formalizes the one-parameter family of weighted logarithmic averaging filters indexed by `α : ℝ`:
- Regular symbol `weightedTransferReg α ω = 1 / ((1 - α) + i ω)`.
- Residual symbol `weightedTransferRand α ω = (-α + i ω) / ((1 - α) + i ω)`.
- Partition of unity `weightedTransferReg α ω + weightedTransferRand α ω = 1` for `α < 1`.
- Exact squared modulus `normSq (weightedTransferRand α ω) = (α^2 + ω^2) / ((1 - α)^2 + ω^2)`
  and difference identity `normSq (weightedTransferRand α ω) - 1 = (2α - 1) / ((1 - α)^2 + ω^2)`.
- Three gain regimes for `α < 1` and all `ω : ℝ`:
  * `α < 1/2`: strictly contractive (`‖H_P^(α)(ω)‖ < 1`),
  * `α = 1/2`: exact all-pass (`‖H_P^(1/2)(ω)‖ = 1`), matching `A11CriticalAllPass.critTransferRand`,
  * `1/2 < α < 1`: strictly amplifying (`1 < ‖H_P^(α)(ω)‖`).
- Weighted causal filter `weightedAvgFilter α u x = ∫ s in Ioi 0, exp(-(1 - α) s) * u (x - s)`,
  exact conjugation identity `weightedAvgFilter_elemQf` for `elemQf`/`elemTf`, and exact
  Fourier eigenfunction identities for `weightedAvgFilter` and `id - weightedAvgFilter`.
-/

open MeasureTheory Set Real Complex intervalIntegral

set_option autoImplicit false

namespace CasuCasu.B14WeightedAllPass

open CasuCasu.A11LogarithmicTransfer
open CasuCasu.A11CriticalAllPass
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.FareyA11Transfer
open RH.A11.Elem

/-- Weighted regular (low-pass) transfer symbol `H_Q^(α)(ω) = 1 / ((1 - α) + i ω)`. -/
noncomputable def weightedTransferReg (α ω : ℝ) : ℂ :=
  1 / (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I)

/-- Weighted residual (high-pass) transfer symbol `H_P^(α)(ω) = (-α + i ω) / ((1 - α) + i ω)`. -/
noncomputable def weightedTransferRand (α ω : ℝ) : ℂ :=
  (-(α : ℂ) + (ω : ℂ) * Complex.I) / (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I)

private lemma one_sub_alpha_add_mul_I_ne_zero {α : ℝ} (hα : α < 1) (ω : ℝ) :
    (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre : (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I).re = 0 := congrArg Complex.re h
  simp at hre
  linarith

private lemma denom_pos {α : ℝ} (hα : α < 1) (ω : ℝ) : 0 < (1 - α) ^ 2 + ω ^ 2 := by
  have : 0 < (1 - α) ^ 2 := sq_pos_of_pos (by linarith)
  positivity

/-- Partition of unity for `α < 1`: `weightedTransferReg α ω + weightedTransferRand α ω = 1`. -/
theorem weightedTransferReg_add_rand {α : ℝ} (hα : α < 1) (ω : ℝ) :
    weightedTransferReg α ω + weightedTransferRand α ω = 1 := by
  unfold weightedTransferReg weightedTransferRand
  have hne := one_sub_alpha_add_mul_I_ne_zero hα ω
  rw [← add_div, show (1 : ℂ) + (-(α : ℂ) + (ω : ℂ) * Complex.I) =
      (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I) by push_cast; ring, div_self hne]

/-- Exact squared modulus of the weighted residual symbol:
`normSq (weightedTransferRand α ω) = (α^2 + ω^2) / ((1 - α)^2 + ω^2)`. -/
theorem weightedTransferRand_normSq (α ω : ℝ) :
    Complex.normSq (weightedTransferRand α ω) = (α ^ 2 + ω ^ 2) / ((1 - α) ^ 2 + ω ^ 2) := by
  unfold weightedTransferRand
  rw [map_div₀]
  have hnum : Complex.normSq (-(α : ℂ) + (ω : ℂ) * Complex.I) = α ^ 2 + ω ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have hden : Complex.normSq (((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I) = (1 - α) ^ 2 + ω ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  rw [hnum, hden]

/-- Exact deviation from unitarity for `α < 1`:
`normSq (weightedTransferRand α ω) - 1 = (2 * α - 1) / ((1 - α)^2 + ω^2)`. -/
theorem weightedTransferRand_normSq_sub_one {α : ℝ} (hα : α < 1) (ω : ℝ) :
    Complex.normSq (weightedTransferRand α ω) - 1 = (2 * α - 1) / ((1 - α) ^ 2 + ω ^ 2) := by
  rw [weightedTransferRand_normSq]
  have hpos : (1 - α) ^ 2 + ω ^ 2 ≠ 0 := (denom_pos hα ω).ne'
  field_simp [hpos]
  ring

/-- Subcritical contraction regime (`α < 1 / 2`): `‖weightedTransferRand α ω‖ < 1`. -/
theorem weightedTransferRand_norm_lt_one {α : ℝ} (hα : α < 1 / 2) (ω : ℝ) :
    ‖weightedTransferRand α ω‖ < 1 := by
  have hα1 : α < 1 := by linarith
  have hsub := weightedTransferRand_normSq_sub_one hα1 ω
  have hneg : (2 * α - 1) / ((1 - α) ^ 2 + ω ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (denom_pos hα1 ω)
  have hsq : ‖weightedTransferRand α ω‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg (weightedTransferRand α ω)]

/-- Exact match between `weightedTransferReg (1 / 2)` and `critTransferReg`. -/
theorem weightedTransferReg_half_eq_crit (ω : ℝ) :
    weightedTransferReg (1 / 2) ω = critTransferReg ω := by
  unfold weightedTransferReg critTransferReg
  congr 1; push_cast; ring

/-- Exact match between `weightedTransferRand (1 / 2)` and `critTransferRand`. -/
theorem weightedTransferRand_half_eq_crit (ω : ℝ) :
    weightedTransferRand (1 / 2) ω = critTransferRand ω := by
  unfold weightedTransferRand critTransferRand
  congr 1 <;> (push_cast; ring)

/-- Critical all-pass regime (`α = 1 / 2`): `‖weightedTransferRand (1 / 2) ω‖ = 1`. -/
theorem weightedTransferRand_norm_eq_one (ω : ℝ) :
    ‖weightedTransferRand (1 / 2) ω‖ = 1 := by
  rw [weightedTransferRand_half_eq_crit]
  exact crit_allpass_norm_eq_one ω

/-- Supercritical amplification regime (`1 / 2 < α < 1`): `1 < ‖weightedTransferRand α ω‖`. -/
theorem weightedTransferRand_norm_gt_one {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) (ω : ℝ) :
    1 < ‖weightedTransferRand α ω‖ := by
  have hsub := weightedTransferRand_normSq_sub_one hα2 ω
  have hpos : 0 < (2 * α - 1) / ((1 - α) ^ 2 + ω ^ 2) :=
    div_pos (by linarith) (denom_pos hα2 ω)
  have hsq : 1 < ‖weightedTransferRand α ω‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg (weightedTransferRand α ω)]

/-- Weighted causal logarithmic averaging filter:
`(weightedAvgFilter α u)(x) = ∫_0^∞ e^{-(1 - α) s} u(x - s) ds`. -/
noncomputable def weightedAvgFilter (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), ((Real.exp (-(1 - α) * s) : ℝ) : ℂ) * u (x - s)

/-- Exact conjugation identity relating `weightedAvgFilter α` to `elemQf` and `elemTf`.
Holds for all `α < 1` and `x : ℝ` (in fact for all `α : ℝ` because `elemTf (exp (x - s))`
vanishes for `s ≥ x + log eC`). -/
theorem weightedAvgFilter_elemQf {α : ℝ} (_hα : α < 1) (x : ℝ) :
    ((Real.exp (α * x) * elemQf (Real.exp x) : ℝ) : ℂ) =
      weightedAvgFilter α (fun y => ((Real.exp (α * y) * elemTf (Real.exp y) : ℝ) : ℂ)) x := by
  have hX_pos : 0 < Real.exp x := Real.exp_pos x
  have havg := avgFilter_eq_log_avg (fun t : ℝ => (elemTf t : ℂ)) hX_pos
  rw [Real.log_exp] at havg
  have hQf_eq : ((elemQf (Real.exp x) : ℝ) : ℂ) =
      (1 / (Real.exp x : ℂ)) * ∫ t in (0 : ℝ)..(Real.exp x), (elemTf t : ℂ) := by
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt hX_pos)]
    push_cast
    rw [intervalIntegral.integral_ofReal]
  rw [Complex.ofReal_mul, hQf_eq, ← havg]
  unfold avgFilter weightedAvgFilter
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hexp : Real.exp (α * x) * Real.exp (-s) =
      Real.exp (-(1 - α) * s) * Real.exp (α * (x - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  dsimp only
  rw [Complex.ofReal_mul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, hexp, Complex.ofReal_mul]

/-- Exact Laplace-Fourier integral of the weighted causal averaging kernel (`α < 1`). -/
theorem weightedAvgKernel_fourier {α : ℝ} (hα : α < 1) (ω : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-(((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * (s : ℂ))) =
      weightedTransferReg α ω := by
  have hre : (-(((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I)).re < 0 := by simp; linarith
  have h := integral_exp_mul_complex_Ioi hre (0 : ℝ)
  have hne := one_sub_alpha_add_mul_I_ne_zero hα ω
  rw [h]; unfold weightedTransferReg
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne]

/-- Exact eigenfunction identity for `weightedAvgFilter α` (`α < 1`). -/
theorem weightedAvgFilter_eigenfunction {α : ℝ} (hα : α < 1) (ω x : ℝ) :
    weightedAvgFilter α (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      weightedTransferReg α ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  unfold weightedAvgFilter
  have hrew : (fun s : ℝ => ((Real.exp (-(1 - α) * s) : ℝ) : ℂ) *
        Complex.exp ((ω : ℂ) * Complex.I * ((x - s : ℝ) : ℂ))) =
      fun s : ℝ => Complex.exp (-(((1 - α : ℝ) : ℂ) + (ω : ℂ) * Complex.I) * (s : ℂ)) *
        Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
    ext s
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrew, MeasureTheory.integral_mul_const, weightedAvgKernel_fourier hα ω]

/-- Exact eigenfunction identity for the weighted residual operator `id - weightedAvgFilter α` (`α < 1`). -/
theorem weightedRand_eigenfunction {α : ℝ} (hα : α < 1) (ω x : ℝ) :
    Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) -
      weightedAvgFilter α (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x =
      weightedTransferRand α ω * Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) := by
  rw [weightedAvgFilter_eigenfunction hα ω x]
  have h1 := weightedTransferReg_add_rand hα ω
  linear_combination -Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) * h1

/-- Exact eigenfunction amplification factor for the weighted residual operator (`α < 1`). -/
theorem weightedRand_eigenfunction_norm {α : ℝ} (hα : α < 1) (ω x : ℝ) :
    ‖Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ)) -
      weightedAvgFilter α (fun u => Complex.exp ((ω : ℂ) * Complex.I * (u : ℂ))) x‖ =
      ‖weightedTransferRand α ω‖ := by
  rw [weightedRand_eigenfunction hα ω x, norm_mul]
  have heq : (ω : ℂ) * Complex.I * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I, mul_one]

end CasuCasu.B14WeightedAllPass
