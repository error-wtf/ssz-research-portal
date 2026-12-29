import Mathlib
import B14CollectiveMellinEnergy
import FareyA11MellinObstruction
import ZetaExplicitZero

/-!
# B14CriticalResidueLowerBound — Quantitative Critical-Zero Residue Lower Bounds

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `B14CollectiveMellinEnergy`
+ `FareyA11MellinObstruction` + `ZetaExplicitZero`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- Critical-zero residue `critResidue ρ = mellinElemW (ρ - 1) * ζ(ρ + 1) / ζ'(ρ)` and
  nonvanishing `critResidue_ne_zero` for every simple zero `ρ` with `ρ.re = 1/2`.
- Sharp weighted Cauchy–Schwarz bound `norm_mellin_Ioi_sq_le` on `∫_{Ioi 1} elemTf(X) X^{-s-1} dX`
  for `ε > 0`, `weightedEnergyTf ε < ⊤`, and `s.re = -1/2 + 2ε`, together with analytic
  continuation `mellin_elemTf_tail_eq_of_weightedEnergyTf_lt_top` to `{s : ℂ | -1/2 + ε < s.re, s ≠ 0}`.
- Quantitative `liminf` lower bounds for any simple critical zero `ρ`:
  - `liminf_eps_mul_weightedEnergyTf_ge_of_simple_zero`:
    `ofReal (‖critResidue ρ‖² / 2) ≤ liminf_{ε ↓ 0} (ofReal ε * weightedEnergyTf ε)`
  - `liminf_eps_sq_mul_collectiveEnergy_ge_of_simple_zero`:
    `ofReal (‖critResidue ρ‖² / (48 Re ζ(3))) ≤ liminf_{ε ↓ 0} (ofReal (ε²) * weightedCollectiveEnergy ε)`
- Divergence to `⊤` for any multiple critical zero `ρ` (`ζ'(ρ) = 0`):
  - `tendsto_eps_mul_weightedEnergyTf_top_of_multiple_zero`
  - `tendsto_eps_sq_mul_collectiveEnergy_top_of_multiple_zero`
- Parameter-free unconditional positive lower bounds via `ZetaExplicitZero.exists_critical_zero_lt_17`:
  - `exists_pos_liminf_eps_mul_weightedEnergyTf_uncond`
  - `exists_pos_liminf_eps_sq_mul_collectiveEnergy_uncond`
-/

open scoped BigOperators Topology NNReal
open Finset Real MeasureTheory Filter Complex

set_option autoImplicit false

namespace CasuCasu.B14CriticalResidueLowerBound

open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11GroundEnergy
open CasuCasu.FareyA11MellinObstruction
open CasuCasu.B14CollectiveMellinEnergy
open RH.A11.Elem

/-- Critical-zero residue `mellinElemW (ρ - 1) * ζ(ρ + 1) / ζ'(ρ)`. -/
noncomputable def critResidue (ρ : ℂ) : ℂ :=
  mellinElemW (ρ - 1) * riemannZeta (ρ + 1) / deriv riemannZeta ρ

/-- Nonvanishing of `critResidue ρ` for any simple critical-line zero `ρ`. -/
theorem critResidue_ne_zero {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    (_hζ : riemannZeta ρ = 0) (hderiv : deriv riemannZeta ρ ≠ 0) :
    critResidue ρ ≠ 0 := by
  unfold critResidue
  have hM : mellinElemW (ρ - 1) ≠ 0 :=
    mellinElemW_ne_zero_of_re_ne_zero (by simp [hρ]; norm_num)
  have hζ1 : riemannZeta (ρ + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [hρ])
  exact div_ne_zero (mul_ne_zero hM hζ1) hderiv

/-- Helper: for `x > 0`, `(x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ))`. -/
private lemma ofReal_cpow_eq_exp' {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

/-- Helper: `AEStronglyMeasurable` of `t ↦ (t : ℂ) ^ w` on a measurable subset of `Ioi 0`. -/
private lemma aestronglyMeasurable_cpow_of_subset {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioi (0 : ℝ)) (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w) (volume.restrict S) := by
  have hm : Measurable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hSm] with t ht
  exact (ofReal_cpow_eq_exp' (hS ht) w).symm

/-- Helper: finiteness of `weightedEnergyTf ε` yields `IntegrableOn` on `Ioi 0` and `(toReal) = ∫`. -/
private lemma integrableOn_weightedEnergyTf_of_lt_top {ε : ℝ}
    (hfin : weightedEnergyTf ε < ⊤) :
    IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 0) volume ∧
    (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) = (weightedEnergyTf ε).toReal := by
  have hmeas : AEStronglyMeasurable (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2)
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const (-2 * ε)).mul (elemTf_measurable.pow_const 2)).aestronglyMeasurable
  have hnn : ∀ᵐ X ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ X ^ (-2 * ε) * elemTf X ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have hlint : (∫⁻ X in Set.Ioi (0 : ℝ), ‖X ^ (-2 * ε) * elemTf X ^ 2‖ₑ) =
      weightedEnergyTf ε := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _))]
  have hInt : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 0) volume :=
    ⟨hmeas, by rw [HasFiniteIntegral, hlint]; exact hfin⟩
  have hEq : ENNReal.ofReal (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) =
      weightedEnergyTf ε :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn
  have hI_nn : 0 ≤ ∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun X hX =>
      mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  exact ⟨hInt, by rw [← hEq, ENNReal.toReal_ofReal hI_nn]⟩

/-- General weighted AM–GM Cauchy–Schwarz bound for the tail Mellin integral on `Ioi 1`:
for `-(1/2) + ε < s.re`,
`‖∫₁^∞ elemTf(X) X^{-s-1} dX‖ ≤ √(∫₁^∞ X^{-2ε} elemTf(X)² dX) / √(2 (s.re + 1/2 - ε))`. -/
private lemma mellin_tail_weighted_integrable_and_bound {ε : ℝ}
    (hI : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 1) volume)
    {s : ℂ} (hs : -(1 / 2 : ℝ) + ε < s.re) :
    IntegrableOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume ∧
    ‖∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)‖ ≤
      Real.sqrt (∫ X in Set.Ioi (1 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) /
        Real.sqrt (2 * (s.re + 1 / 2 - ε)) := by
  set I := ∫ X in Set.Ioi (1 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2
  set D : ℝ := 2 * (s.re + 1 / 2 - ε)
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun X hX =>
    mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hX).le _) (sq_nonneg _)
  have hexp : 2 * (-s.re - 1 + ε) = -(D + 1) := by dsimp only [D]; ring
  have hrpow_int : IntegrableOn (fun X : ℝ => X ^ (-(D + 1))) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hrpow_val : (∫ X in Set.Ioi (1 : ℝ), X ^ (-(D + 1))) = 1 / D := by
    have h := integral_Ioi_rpow_of_lt (a := -(D + 1)) (by linarith) zero_lt_one
    rw [h, Real.one_rpow, show -(D + 1) + 1 = -D by ring, neg_div_neg_eq]
  have hmeas : AEStronglyMeasurable (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi 1)) :=
    (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
      (aestronglyMeasurable_cpow_of_subset measurableSet_Ioi
        (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
  have hamgm : ∀ t : ℝ, 0 < t → ∀ X ∈ Set.Ioi (1 : ℝ),
      ‖(elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)‖ ≤
        (1 / (2 * t)) * (X ^ (-2 * ε) * elemTf X ^ 2) + (t / 2) * X ^ (-(D + 1)) := by
    intro t ht X hX
    have hX_pos : 0 < X := lt_trans zero_lt_one hX
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp]
    set u : ℝ := X ^ (-ε) * |elemTf X|
    set v : ℝ := X ^ (-s.re - 1 + ε)
    have hprod : |elemTf X| * X ^ (-s.re - 1) = u * v := by
      dsimp only [u, v]
      have hpow : X ^ (-ε) * X ^ (-s.re - 1 + ε) = X ^ (-s.re - 1) := by
        rw [← Real.rpow_add hX_pos]; ring_nf
      calc |elemTf X| * X ^ (-s.re - 1)
          = |elemTf X| * (X ^ (-ε) * X ^ (-s.re - 1 + ε)) := by rw [hpow]
        _ = X ^ (-ε) * |elemTf X| * X ^ (-s.re - 1 + ε) := by ring
    have hu2 : u ^ 2 = X ^ (-2 * ε) * elemTf X ^ 2 := by
      dsimp only [u]
      rw [mul_pow, sq_abs, ← Real.rpow_natCast (X ^ (-ε)) 2, ← Real.rpow_mul hX_pos.le]
      congr 2; norm_num; ring
    have hv2 : v ^ 2 = X ^ (-(D + 1)) := by
      dsimp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
          show (-s.re - 1 + ε) * ((2 : ℕ) : ℝ) = 2 * (-s.re - 1 + ε) by norm_num; ring, hexp]
    have hsq : 0 ≤ (u - t * v) ^ 2 := sq_nonneg _
    have hkey : 2 * t * (u * v) ≤ u ^ 2 + t ^ 2 * v ^ 2 := by nlinarith
    rw [hprod, ← hu2, ← hv2,
        show (1 / (2 * t)) * u ^ 2 + (t / 2) * v ^ 2 = (u ^ 2 + t ^ 2 * v ^ 2) / (2 * t) by
          field_simp [ht.ne']]
    exact (le_div_iff₀' (by linarith : 0 < 2 * t)).mpr hkey
  have hint : IntegrableOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by
    refine Integrable.mono' ((hI.const_mul (1 / 2)).add (hrpow_int.const_mul (1 / 2))) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    simpa using hamgm 1 zero_lt_one X hX
  refine ⟨hint, ?_⟩
  by_cases hI0 : I = 0
  · have hnn : ∀ X : ℝ, 0 ≤ X ^ (-2 * ε) * elemTf X ^ 2 := fun X => by
      by_cases hX : 0 ≤ X
      · exact mul_nonneg (Real.rpow_nonneg hX _) (sq_nonneg _)
      · push Not at hX
        rw [elemTf_eq_zero_of_le (le_trans hX.le (div_nonneg zero_le_one eC_pos.le))]; simp
    have hae0 : (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) =ᵐ[volume.restrict (Set.Ioi 1)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hnn hI).mp hI0
    have hint0 : (∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae0] with X hX hx0
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      have hpow_ne : X ^ (-2 * ε) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      have htf0 : elemTf X = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hx0).resolve_left hpow_ne)
      simp [htf0]
    simp [hint0, hI0]
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    set t : ℝ := Real.sqrt (I * D)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos hI_pos hD_pos)
    have hmaj_int : IntegrableOn
        (fun X : ℝ => (1 / (2 * t)) * (X ^ (-2 * ε) * elemTf X ^ 2) + (t / 2) * X ^ (-(D + 1)))
        (Set.Ioi 1) volume :=
      Integrable.add (hI.const_mul _) (hrpow_int.const_mul _)
    calc ‖∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)‖
        ≤ ∫ X in Set.Ioi (1 : ℝ), ‖(elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ X in Set.Ioi (1 : ℝ),
            ((1 / (2 * t)) * (X ^ (-2 * ε) * elemTf X ^ 2) + (t / 2) * X ^ (-(D + 1))) :=
          MeasureTheory.setIntegral_mono_on hint.norm hmaj_int measurableSet_Ioi (hamgm t ht_pos)
      _ = (1 / (2 * t)) * I + (t / 2) * (1 / D) := by
          rw [MeasureTheory.integral_add (hI.const_mul _) (hrpow_int.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hrpow_val]
      _ = Real.sqrt I / Real.sqrt D := by
          have hsI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
          have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
          have ht_eq : t = Real.sqrt I * Real.sqrt D := Real.sqrt_mul hI_nn _
          rw [ht_eq]
          have h1 : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_nn
          have h2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
          field_simp [hsI, hsD]
          nlinarith [h1, h2]

/-- Integrability of the tail Mellin integrand on `Ioi 1` when `weightedEnergyTf ε < ⊤`. -/
theorem integrableOn_mellin_Ioi_of_weightedEnergyTf_lt_top {ε : ℝ}
    (hfin : weightedEnergyTf ε < ⊤) {s : ℂ} (hs : -(1 / 2 : ℝ) + ε < s.re) :
    IntegrableOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume :=
  (mellin_tail_weighted_integrable_and_bound
    ((integrableOn_weightedEnergyTf_of_lt_top hfin).1.mono_set
      (Set.Ioi_subset_Ioi zero_le_one)) hs).1

/-- **Weighted Cauchy–Schwarz Mellin Bound** on `Ioi 1`:
for `ε > 0`, `weightedEnergyTf ε < ⊤`, and `s.re = -1/2 + 2ε`,
`‖∫₁^∞ elemTf(X) X^{-s-1} dX‖² ≤ (weightedEnergyTf ε).toReal / (2ε)`. -/
theorem norm_mellin_Ioi_sq_le {ε : ℝ} (hε : 0 < ε)
    (hfin : weightedEnergyTf ε < ⊤)
    {s : ℂ} (hs : s.re = -(1 / 2 : ℝ) + 2 * ε) :
    ‖∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)‖ ^ 2 ≤
      (weightedEnergyTf ε).toReal / (2 * ε) := by
  have ⟨hI0, hEq⟩ := integrableOn_weightedEnergyTf_of_lt_top hfin
  have hI1 : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 1) volume :=
    hI0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hbd := (mellin_tail_weighted_integrable_and_bound hI1 (s := s) (by linarith)).2
  have hden : 2 * (s.re + 1 / 2 - ε) = 2 * ε := by linarith
  rw [hden] at hbd
  have hI_le : (∫ X in Set.Ioi (1 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) ≤
      (weightedEnergyTf ε).toReal := by
    rw [← hEq]
    refine MeasureTheory.setIntegral_mono_set hI0 ?_ (Filter.Eventually.of_forall fun _ h =>
      Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have hI1_nn : 0 ≤ ∫ X in Set.Ioi (1 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun X hX =>
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hX).le _) (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
  rw [div_pow, Real.sq_sqrt hI1_nn, Real.sq_sqrt (by linarith : 0 ≤ 2 * ε)] at hsq
  exact hsq.trans (div_le_div_of_nonneg_right hI_le (by linarith))

/-- Holomorphicity of the tail Mellin integral on `{s : ℂ | -1/2 + ε < s.re}` when
`X^{-2ε} elemTf(X)² ∈ L¹(1, ∞)`. -/
private lemma mellin_tail_weighted_differentiableOn {ε : ℝ}
    (hI : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 1) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1))
      {s : ℂ | -(1 / 2 : ℝ) + ε < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : -(1 / 2 : ℝ) + ε < s₀.re := hs₀
  set δ : ℝ := (s₀.re + 1 / 2 - ε) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hgt : -(1 / 2 : ℝ) + ε < (((s₀.re - 2 * δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; dsimp only [δ]; linarith
  let bound : ℝ → ℝ := fun X =>
    (1 / δ) * ‖(elemTf X : ℂ) * (X : ℂ) ^ (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1)‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((mellin_tail_weighted_integrable_and_bound hI hgt).1.norm).const_mul (1 / δ)
  let Φ : ℂ → ℝ → ℂ := fun s X => (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s X => -((Real.log X : ℂ) * ((elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)))
  have hF_deriv : HasDerivAt (fun s : ℂ => ∫ X in Set.Ioi (1 : ℝ), Φ s X)
      (∫ X in Set.Ioi (1 : ℝ), Φ' s₀ X) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun s => ?_
      exact (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
        (aestronglyMeasurable_cpow_of_subset measurableSet_Ioi
          (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
    · exact (mellin_tail_weighted_integrable_and_bound hI hs₀_gt).1
    · have hm_tf : AEStronglyMeasurable (fun X : ℝ => (elemTf X : ℂ))
          (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable
      have hm_log : AEStronglyMeasurable (fun X : ℝ => (Real.log X : ℂ))
          (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
      exact (hm_log.mul (hm_tf.mul
        (aestronglyMeasurable_cpow_of_subset measurableSet_Ioi
          (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX s hs_ball
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      have hs_re : s₀.re - δ < s.re := by
        have hd : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
        simp only [Complex.sub_re] at this; linarith [(abs_lt.mp this).1]
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX.le
      have hlog_le : Real.log X ≤ (1 / δ) * X ^ δ := by
        have h1 : Real.log (X ^ δ) ≤ X ^ δ := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos δ)]
        rw [Real.log_rpow hX_pos] at h1
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      dsimp only [Φ', bound]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
          show (-s - 1).re = -s.re - 1 by simp,
          show (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1).re = -(s₀.re - 2 * δ) - 1 by simp]
      calc Real.log X * (|elemTf X| * X ^ (-s.re - 1))
          ≤ ((1 / δ) * X ^ δ) * (|elemTf X| * X ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_right hlog_le
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        _ = (1 / δ) * (|elemTf X| * X ^ (δ - s.re - 1)) := by
            have hxpow : X ^ δ * X ^ (-s.re - 1) = X ^ (δ - s.re - 1) := by
              rw [← Real.rpow_add hX_pos]; ring_nf
            rw [mul_assoc, mul_left_comm (X ^ δ), hxpow]
        _ ≤ (1 / δ) * (|elemTf X| * X ^ (-(s₀.re - 2 * δ) - 1)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX s _
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 := h1.const_cpow (Or.inl (show (X : ℂ) ≠ 0 by exact_mod_cast hX_pos.ne'))
      have h3 := h2.const_mul (elemTf X : ℂ)
      rw [← Complex.ofReal_log hX_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hF_deriv.differentiableAt.differentiableWithinAt

/-- Analytic continuation identity for `ε > 0`, `weightedEnergyTf ε < ⊤`, and any `s : ℂ` with
`-(1/2) + ε < s.re` and `s ≠ 0`:
`((∫₁^∞ elemTf(X) X^{-s-1} dX) + mellinElemW s) * ζ(s + 1) = mellinElemW s * ζ(s + 2)`. -/
theorem mellin_elemTf_tail_eq_of_weightedEnergyTf_lt_top {ε : ℝ} (hε : 0 < ε)
    (hfin : weightedEnergyTf ε < ⊤) {s : ℂ} (hs_re : -(1 / 2 : ℝ) + ε < s.re) (hs_ne : s ≠ 0) :
    ((∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1)) + mellinElemW s) *
        riemannZeta (s + 1) =
      mellinElemW s * riemannZeta (s + 2) := by
  have hI1 : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 1) volume :=
    (integrableOn_weightedEnergyTf_of_lt_top hfin).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  let σ₀ : ℝ := -(1 / 2 : ℝ) + ε
  let U : Set ℂ := {w : ℂ | σ₀ < w.re} \ {0}
  let p : ℂ := ((ε + 1 : ℝ) : ℂ)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hp_mem : p ∈ U := ⟨by change σ₀ < p.re; simp [p, σ₀]; linarith,
    fun h => by have := congrArg Complex.re h; simp [p] at this; linarith⟩
  have hU_conn : IsPreconnected U := by
    have hmem_path : ∀ z ∈ U, JoinedIn U z p := by
      intro z ⟨hz_re, hz_ne⟩
      have hz_re' : σ₀ < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 0 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U z w := by
          have hpc := (convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩
          exact (hpc.joinedIn z (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun u hu => by
            rcases hu with ⟨a, b, _, _, hab, rfl⟩
            have hu_re : (a • z + b • w).re = z.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]
              linear_combination z.re * hab
            exact ⟨by change σ₀ < (a • z + b • w).re; linarith,
              fun h => hre_ne (by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
                rwa [hu_re, Complex.zero_re] at this)⟩
        have h2 : JoinedIn U w p := by
          have hpc := (convex_segment w p).isPathConnected ⟨w, left_mem_segment ℝ w p⟩
          exact (hpc.joinedIn w (left_mem_segment ℝ w p) p (right_mem_segment ℝ w p)).mono fun u hu => by
            rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
            have hu_re : (a • w + b • p).re = a * z.re + b * (ε + 1) := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w, p]
            have hu_im : (a • w + b • p).im = a := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, w, p]; norm_num
            refine ⟨?_, ?_⟩
            · change σ₀ < (a • w + b • p).re; rw [hu_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · have hp_gt : σ₀ < ε + 1 := by dsimp only [σ₀]; linarith
                nlinarith
            · intro h
              have hre0 : a * z.re + b * (ε + 1) = 0 := by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
                rwa [hu_re, Complex.zero_re] at this
              have him0 : a = 0 := by
                have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
                rwa [hu_im, Complex.zero_im] at this
              rw [him0, show b = 1 by linarith] at hre0; linarith
        exact h1.trans h2
      · have hpc := (convex_segment z p).isPathConnected ⟨z, left_mem_segment ℝ z p⟩
        exact (hpc.joinedIn z (left_mem_segment ℝ z p) p (right_mem_segment ℝ z p)).mono fun u hu => by
          rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
          have hu_re : (a • z + b • p).re = a * z.re + b * (ε + 1) := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, p]
          have hu_im : (a • z + b • p).im = a * z.im := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, p]; norm_num
          refine ⟨?_, ?_⟩
          · change σ₀ < (a • z + b • p).re; rw [hu_re]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have : a = 1 := by linarith
              subst this; linarith
            · have hp_gt : σ₀ < ε + 1 := by dsimp only [σ₀]; linarith
              nlinarith
          · intro h
            have hre0 : a * z.re + b * (ε + 1) = 0 := by
              have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
              rwa [hu_re, Complex.zero_re] at this
            have him0 : a * z.im = 0 := by
              have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
              rwa [hu_im, Complex.zero_im] at this
            have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
            rw [ha0, show b = 1 by linarith] at hre0; linarith
    exact (show IsPathConnected U from ⟨p, hp_mem, fun {y} hy => (hmem_path y hy).symm⟩).isConnected.isPreconnected
  let F : ℂ → ℂ := fun w => ∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-w - 1)
  let L : ℂ → ℂ := fun w => (F w + mellinElemW w) * riemannZeta (w + 1)
  let R : ℂ → ℂ := fun w => mellinElemW w * riemannZeta (w + 2)
  have hM_diff : DifferentiableOn ℂ mellinElemW {w : ℂ | w ≠ 0} := by
    intro w hw
    have hcp : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℂ (fun u : ℂ => (r : ℂ) ^ u) w := fun hr =>
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne'))
    have hnum : DifferentiableAt ℂ (fun u : ℂ => 2 * (eB : ℂ) ^ u - (eA : ℂ) ^ u - (eC : ℂ) ^ u) w :=
      (((hcp eB_pos).const_mul 2).sub (hcp eA_pos)).sub (hcp eC_pos)
    exact (hnum.div differentiableAt_id hw).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hF_d := (mellin_tail_weighted_differentiableOn hI1).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1)
    have hM_d := hM_diff.differentiableAt (isOpen_ne.mem_nhds hw.2)
    have hw1 : w + 1 ≠ 1 := fun h => hw.2 (Set.mem_singleton_iff.mpr (by linear_combination h))
    have hz_d : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + 1)) w :=
      (differentiableAt_riemannZeta hw1).comp w (differentiableAt_id.add_const 1)
    exact ((hF_d.add hM_d).mul hz_d).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hM_d := hM_diff.differentiableAt (isOpen_ne.mem_nhds hw.2)
    have hw2 : w + 2 ≠ 1 := fun h => by
      have : w = -1 := by linear_combination h
      have hr : σ₀ < w.re := hw.1
      rw [this, Complex.neg_re, Complex.one_re] at hr; dsimp only [σ₀] at hr; linarith
    have hz_d : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + 2)) w :=
      (differentiableAt_riemannZeta hw2).comp w (differentiableAt_id.add_const 2)
    exact (hM_d.mul hz_d).differentiableWithinAt
  have hev : L =ᶠ[𝓝 p] R := by
    filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re_gt : ε + 1 / 2 < w.re := by
      have hd : ‖w - p‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - p)).trans_lt hd
      simp only [Complex.sub_re, p, Complex.ofReal_re] at this; linarith [(abs_lt.mp this).1]
    have hw_re : 0 < w.re := by linarith
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
    have hzw : riemannZeta (w + 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have hsplit_int :
        (∫ X in Set.Ioi (0 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-w - 1)) =
          mellinElemW w + F w := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      have hi1 : IntegrableOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-w - 1))
          (Set.Ioc (0 : ℝ) 1) volume := by
        have hcongr : Set.EqOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-w - 1))
            (fun X : ℝ => (elemW (1 / X) : ℂ) * (X : ℂ) ^ (-w - 1)) (Set.Ioc 0 1) :=
          fun X hX => by dsimp only; rw [elemTf_eq_elemW_inv_on_Ioc hX.1 hX.2]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
        have hsupp : Set.EqOn (fun X : ℝ => (elemW (1 / X) : ℂ) * (X : ℂ) ^ (-w - 1))
            ((Set.Ioc (1 / eC) (1 / eA)).indicator
              (fun X : ℝ => (elemW (1 / X) : ℂ) * (X : ℂ) ^ (-w - 1)))
            (Set.Ioc 0 1) := by
          intro X hX
          by_cases hm : X ∈ Set.Ioc (1 / eC) (1 / eA)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]
            have hnot : 1 / X ∉ Set.Ico eA eC := fun hmem => hm
              ⟨(div_lt_iff₀ eC_pos).mpr (by have := (div_lt_iff₀ hX.1).mp hmem.2; linarith),
               (le_div_iff₀ eA_pos).mpr (by have := (le_div_iff₀ hX.1).mp hmem.1; linarith)⟩
            dsimp only; rw [elemW_eq_zero_of_not_mem hnot]; simp
        refine IntegrableOn.congr_fun ?_ hsupp.symm measurableSet_Ioc
        have hbound_I : IntegrableOn (fun _ : ℝ => eC ^ (w.re + 1))
            (Set.Ioc (1 / eC) (1 / eA)) volume :=
          integrableOn_const (by simp [Real.volume_Ioc])
        have hmeas_I : AEStronglyMeasurable
            (fun X : ℝ => (elemW (1 / X) : ℂ) * (X : ℂ) ^ (-w - 1))
            (volume.restrict (Set.Ioc (1 / eC) (1 / eA))) :=
          (Complex.continuous_ofReal.measurable.comp
            (elemW_measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
            (aestronglyMeasurable_cpow_of_subset measurableSet_Ioc
              (fun _ ht => lt_trans (div_pos one_pos eC_pos) ht.1) (-w - 1))
        have hdom : IntegrableOn (fun X : ℝ => (elemW (1 / X) : ℂ) * (X : ℂ) ^ (-w - 1))
            (Set.Ioc (1 / eC) (1 / eA)) volume := by
          refine Integrable.mono' hbound_I hmeas_I ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
          have hX_pos : 0 < X := lt_trans (div_pos one_pos eC_pos) hX.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-w - 1).re = -w.re - 1 by simp]
          have hpow : X ^ (-w.re - 1) ≤ (1 / eC) ^ (-w.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos one_pos eC_pos) hX.1.le (by linarith)
          have heq : (1 / eC) ^ (-w.re - 1) = eC ^ (w.re + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, show -w.re - 1 = -(w.re + 1) by ring,
                Real.rpow_neg eC_pos.le, inv_inv]
          calc |elemW (1 / X)| * X ^ (-w.re - 1)
              ≤ 1 * (1 / eC) ^ (-w.re - 1) :=
                mul_le_mul (elemW_abs_le_one _) hpow (Real.rpow_nonneg hX_pos.le _) zero_le_one
            _ = eC ^ (w.re + 1) := by rw [one_mul, heq]
        exact (hdom.integrable_indicator measurableSet_Ioc).integrableOn
      have hi2 : IntegrableOn (fun X : ℝ => (elemTf X : ℂ) * (X : ℂ) ^ (-w - 1))
          (Set.Ioi (1 : ℝ)) volume :=
        (mellin_tail_weighted_integrable_and_bound hI1 (by linarith)).1
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hi1 hi2,
          mellin_elemTf_Ioc_eq_mellinElemW hw0]
    have hmid := mellin_elemTf_eq_mellinElemW_mul_zeta hw_re
    rw [hsplit_int] at hmid
    dsimp only [L, R]
    rw [add_comm (F w) (mellinElemW w), hmid]
    field_simp [hzw]
  have heq_U : Set.EqOn L R U := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn hp_mem hev
  exact heq_U ⟨hs_re, hs_ne⟩

/-- Shared quantitative lower-bound lemma: for any critical zero `ρ` and any `M > 0` satisfying
`√(2 M) * ‖ζ'(ρ)‖ < ‖mellinElemW (ρ - 1) * ζ(ρ + 1)‖`, we have
`ENNReal.ofReal M ≤ ENNReal.ofReal ε * weightedEnergyTf ε` eventually as `ε ↓ 0`. -/
private lemma eventually_ofReal_le_eps_mul_weightedEnergyTf {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) (hζρ : riemannZeta ρ = 0)
    {M : ℝ} (hM : 0 < M)
    (hcmp : Real.sqrt (2 * M) * ‖deriv riemannZeta ρ‖ <
      ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal M ≤ ENNReal.ofReal ε * weightedEnergyTf ε := by
  set s₀ : ℂ := ρ - 1
  have hs₀_re : s₀.re = -(1 / 2 : ℝ) := by simp [s₀, hρ]; norm_num
  have hs₀_ne : s₀ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs₀_re; norm_num at hs₀_re
  have hρ_ne1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hρ; norm_num at hρ
  have hM_diff : DifferentiableOn ℂ mellinElemW {w : ℂ | w ≠ 0} := by
    intro w hw
    have hcp : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℂ (fun u : ℂ => (r : ℂ) ^ u) w := fun hr =>
      differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne'))
    have hnum : DifferentiableAt ℂ (fun u : ℂ => 2 * (eB : ℂ) ^ u - (eA : ℂ) ^ u - (eC : ℂ) ^ u) w :=
      (((hcp eB_pos).const_mul 2).sub (hcp eA_pos)).sub (hcp eC_pos)
    exact (hnum.div differentiableAt_id hw).differentiableWithinAt
  have hM_cont : ContinuousAt mellinElemW s₀ :=
    hM_diff.continuousOn.continuousAt (isOpen_ne.mem_nhds hs₀_ne)
  have hs_tendsto : Tendsto (fun ε : ℝ => s₀ + ((2 * ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 s₀) := by
    have h1 : Tendsto (fun ε : ℝ => (2 * ε : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    have h2 : Tendsto (fun ε : ℝ => s₀ + ((2 * ε : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 s₀) := by
      simpa using (tendsto_const_nhds (x := s₀)).add
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
    exact h2.mono_left nhdsWithin_le_nhds
  have hM_t : Tendsto (fun ε : ℝ => ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ))‖)
      (𝓝[>] 0) (𝓝 ‖mellinElemW s₀‖) :=
    hM_cont.norm.tendsto.comp hs_tendsto
  have hR_t : Tendsto (fun ε : ℝ =>
        ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ)) * riemannZeta (s₀ + ((2 * ε : ℝ) : ℂ) + 2)‖)
      (𝓝[>] 0) (𝓝 ‖mellinElemW s₀ * riemannZeta (ρ + 1)‖) := by
    have hne1 : s₀ + 2 ≠ 1 := fun h => by
      have : s₀ = -1 := by linear_combination h
      rw [this, Complex.neg_re, Complex.one_re] at hs₀_re; norm_num at hs₀_re
    have hζ_cont : ContinuousAt (fun w : ℂ => riemannZeta (w + 2)) s₀ :=
      (differentiableAt_riemannZeta hne1).continuousAt.comp (f := fun w : ℂ => w + 2)
        (continuousAt_id.add continuousAt_const)
    have hlim : s₀ + 2 = ρ + 1 := by dsimp only [s₀]; ring
    rw [← hlim]
    exact (hM_cont.mul hζ_cont).norm.tendsto.comp hs_tendsto
  have hslope_t : Tendsto (fun ε : ℝ =>
        ‖(riemannZeta (ρ + ((2 * ε : ℝ) : ℂ)) - riemannZeta ρ) / ((2 * ε : ℝ) : ℂ)‖)
      (𝓝[>] 0) (𝓝 ‖deriv riemannZeta ρ‖) := by
    have hpath : Tendsto (fun ε : ℝ => ρ + ((2 * ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] ρ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := hs_tendsto.add (tendsto_const_nhds (x := (1 : ℂ)))
        rw [show s₀ + 1 = ρ by dsimp only [s₀]; ring] at this
        exact this.congr fun ε => by dsimp only [s₀]; ring
      · filter_upwards [self_mem_nhdsWithin] with ε hε heq
        have hε_pos : 0 < ε := hε
        have := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re] at this; linarith
    exact (((hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hρ_ne1).hasDerivAt).comp
      hpath).norm).congr fun ε => by
        dsimp only [Function.comp_apply]
        rw [slope_def_field, show ρ + ((2 * ε : ℝ) : ℂ) - ρ = ((2 * ε : ℝ) : ℂ) by ring]
  have hlhs_t : Tendsto (fun ε : ℝ =>
        (Real.sqrt (2 * M) + 2 * ε * ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ))‖) *
          ‖(riemannZeta (ρ + ((2 * ε : ℝ) : ℂ)) - riemannZeta ρ) / ((2 * ε : ℝ) : ℂ)‖)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 * M) * ‖deriv riemannZeta ρ‖)) := by
    have h2ε : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) :=
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ))) :
        Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    have hterm : Tendsto (fun ε : ℝ => 2 * ε * ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ))‖)
        (𝓝[>] 0) (𝓝 0) := by simpa using h2ε.mul hM_t
    have hsum : Tendsto (fun ε : ℝ =>
          Real.sqrt (2 * M) + 2 * ε * ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ))‖)
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 * M))) := by
      simpa using (tendsto_const_nhds (x := Real.sqrt (2 * M))).add hterm
    exact hsum.mul hslope_t
  have hev_cmp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Real.sqrt (2 * M) + 2 * ε * ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ))‖) *
          ‖(riemannZeta (ρ + ((2 * ε : ℝ) : ℂ)) - riemannZeta ρ) / ((2 * ε : ℝ) : ℂ)‖ <
        ‖mellinElemW (s₀ + ((2 * ε : ℝ) : ℂ)) * riemannZeta (s₀ + ((2 * ε : ℝ) : ℂ) + 2)‖ :=
    (hlhs_t.sub hR_t).eventually (gt_mem_nhds (sub_neg.mpr hcmp)) |>.mono fun _ h => by linarith
  have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hev_small, hev_cmp] with ε hε_mem hlt
  have hε_pos : 0 < ε := hε_mem.1
  have hε_lt : ε < 1 / 4 := hε_mem.2
  by_cases htop : weightedEnergyTf ε = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε_pos).ne']
    exact le_top
  · have hfin : weightedEnergyTf ε < ⊤ := lt_top_iff_ne_top.mpr htop
    set sε : ℂ := s₀ + ((2 * ε : ℝ) : ℂ)
    have hsε_re : sε.re = -(1 / 2 : ℝ) + 2 * ε := by
      simp only [sε, Complex.add_re, hs₀_re, Complex.ofReal_re]
    have hsε_gt : -(1 / 2 : ℝ) + ε < sε.re := by linarith
    have hsε_ne : sε ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
    have hcont_id := mellin_elemTf_tail_eq_of_weightedEnergyTf_lt_top hε_pos hfin hsε_gt hsε_ne
    have hcs_sq := norm_mellin_Ioi_sq_le hε_pos hfin hsε_re
    set W : ℝ := (weightedEnergyTf ε).toReal
    have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
    have hcs : ‖∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-sε - 1)‖ ≤
        Real.sqrt (W / (2 * ε)) := by
      have := Real.sqrt_le_sqrt hcs_sq
      rwa [Real.sqrt_sq (norm_nonneg _)] at this
    set q : ℝ := ‖(riemannZeta (ρ + ((2 * ε : ℝ) : ℂ)) - riemannZeta ρ) / ((2 * ε : ℝ) : ℂ)‖
    have hq_nn : 0 ≤ q := norm_nonneg _
    have hζ_norm : ‖riemannZeta (sε + 1)‖ = 2 * ε * q := by
      have heq1 : sε + 1 = ρ + ((2 * ε : ℝ) : ℂ) := by dsimp only [sε, s₀]; ring
      rw [heq1]
      dsimp only [q]
      rw [hζρ, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * ε)]
      field_simp [(by linarith : (2 * ε : ℝ) ≠ 0)]
    have hprod_eq : Real.sqrt (W / (2 * ε)) * (2 * ε) = Real.sqrt (2 * ε * W) := by
      have h1 : Real.sqrt (W / (2 * ε)) * (2 * ε) =
          Real.sqrt (W / (2 * ε)) * Real.sqrt ((2 * ε) ^ 2) := by
        rw [Real.sqrt_sq (by linarith : 0 ≤ 2 * ε)]
      rw [h1, ← Real.sqrt_mul (div_nonneg hW_nn (by linarith : 0 ≤ 2 * ε))]
      congr 1; field_simp [(by linarith : (2 * ε : ℝ) ≠ 0)]
    have hupper : ‖mellinElemW sε * riemannZeta (sε + 2)‖ ≤
        (Real.sqrt (2 * ε * W) + 2 * ε * ‖mellinElemW sε‖) * q := by
      rw [← hcont_id, norm_mul, hζ_norm]
      calc ‖(∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-sε - 1)) + mellinElemW sε‖ *
              (2 * ε * q)
          ≤ (‖∫ X in Set.Ioi (1 : ℝ), (elemTf X : ℂ) * (X : ℂ) ^ (-sε - 1)‖ + ‖mellinElemW sε‖) *
              (2 * ε * q) :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
        _ ≤ (Real.sqrt (W / (2 * ε)) + ‖mellinElemW sε‖) * (2 * ε * q) :=
            mul_le_mul_of_nonneg_right (add_le_add hcs le_rfl) (by positivity)
        _ = (Real.sqrt (W / (2 * ε)) * (2 * ε) + 2 * ε * ‖mellinElemW sε‖) * q := by ring
        _ = (Real.sqrt (2 * ε * W) + 2 * ε * ‖mellinElemW sε‖) * q := by rw [hprod_eq]
    have hcmp' : (Real.sqrt (2 * M) + 2 * ε * ‖mellinElemW sε‖) * q <
        (Real.sqrt (2 * ε * W) + 2 * ε * ‖mellinElemW sε‖) * q :=
      lt_of_lt_of_le hlt hupper
    have hq_pos : 0 < q := by
      refine lt_of_le_of_ne hq_nn fun h0 => ?_
      rw [← h0] at hcmp'; simp at hcmp'
    have hsqrt_lt : Real.sqrt (2 * M) < Real.sqrt (2 * ε * W) := by
      have := lt_of_mul_lt_mul_right hcmp' hq_pos.le
      linarith
    have hM_le : M ≤ ε * W := by
      have hsq : Real.sqrt (2 * M) ^ 2 < Real.sqrt (2 * ε * W) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * M),
          Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 2 * ε) hW_nn)] at hsq
      linarith
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (ε * W) := ENNReal.ofReal_le_ofReal hM_le
      _ = ENNReal.ofReal ε * ENNReal.ofReal W := ENNReal.ofReal_mul hε_pos.le
      _ = ENNReal.ofReal ε * weightedEnergyTf ε := by
          rw [ENNReal.ofReal_toReal htop]

/-- Helper: deduce `ENNReal.ofReal A ≤ liminf f l` from `∀ c, 0 < c < A → ∀ᶠ x in l, ofReal c ≤ f x`. -/
private lemma ofReal_le_liminf_of_forall_lt {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → ENNReal} {A : ℝ} (hA : 0 < A)
    (h : ∀ c : ℝ, 0 < c → c < A → ∀ᶠ x in l, ENNReal.ofReal c ≤ f x) :
    ENNReal.ofReal A ≤ Filter.liminf f l := by
  by_contra hlt
  push Not at hlt
  have hne_top : Filter.liminf f l ≠ ⊤ := ne_top_of_lt hlt
  set L : ℝ := (Filter.liminf f l).toReal
  have hL_lt : L < A := by
    have := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal hA.le] at this
  set c : ℝ := (max L 0 + A) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith [le_max_right L 0]
  have hc_lt : c < A := by dsimp only [c]; linarith [max_lt hL_lt hA]
  have hL_lt_c : L < c := by dsimp only [c]; linarith [le_max_left L 0]
  have hle : ENNReal.ofReal c ≤ Filter.liminf f l :=
    Filter.le_liminf_of_le (by isBoundedDefault) (h c hc_pos hc_lt)
  have hlt_c : Filter.liminf f l < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hL_lt_c
  exact not_lt_of_ge hle hlt_c

/-- Helper: deduce `Tendsto f l (𝓝 ⊤)` from `∀ M, 0 < M → ∀ᶠ x in l, ofReal M ≤ f x`. -/
private lemma tendsto_top_of_forall_ofReal_le {α : Type*} {l : Filter α}
    {f : α → ENNReal}
    (h : ∀ M : ℝ, 0 < M → ∀ᶠ x in l, ENNReal.ofReal M ≤ f x) :
    Tendsto f l (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro x
  filter_upwards [h ((x : ℝ) + 1) (by positivity)] with a ha
  have hlt : (x : ENNReal) < ENNReal.ofReal ((x : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact lt_of_lt_of_le hlt ha

/-- **Quantitative critical-residue lower bound for `weightedEnergyTf`** at any simple zero `ρ`:
`ENNReal.ofReal (‖critResidue ρ‖² / 2) ≤ liminf_{ε ↓ 0} (ENNReal.ofReal ε * weightedEnergyTf ε)`. -/
theorem liminf_eps_mul_weightedEnergyTf_ge_of_simple_zero {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) (hζ : riemannZeta ρ = 0) (hderiv : deriv riemannZeta ρ ≠ 0) :
    ENNReal.ofReal (‖critResidue ρ‖ ^ 2 / 2) ≤
      Filter.liminf (fun ε : ℝ => ENNReal.ofReal ε * weightedEnergyTf ε) (𝓝[>] 0) := by
  have hcr_pos : 0 < ‖critResidue ρ‖ := norm_pos_iff.mpr (critResidue_ne_zero hρ hζ hderiv)
  have hD_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hderiv
  refine ofReal_le_liminf_of_forall_lt (by positivity) fun c hc_pos hc_lt => ?_
  refine eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ hc_pos ?_
  have hnorm_cr : ‖critResidue ρ‖ =
      ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖ / ‖deriv riemannZeta ρ‖ := by
    unfold critResidue; rw [norm_div]
  have h2c : 2 * c < ‖critResidue ρ‖ ^ 2 := by linarith
  have hsqrt : Real.sqrt (2 * c) < ‖critResidue ρ‖ := by
    have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 2 * c) h2c
    rwa [Real.sqrt_sq hcr_pos.le] at this
  rw [hnorm_cr, lt_div_iff₀ hD_pos] at hsqrt
  exact hsqrt

/-- **Quantitative critical-residue lower bound for `weightedCollectiveEnergy`** at any simple zero `ρ`:
`ENNReal.ofReal (‖critResidue ρ‖² / (48 Re ζ(3))) ≤ liminf_{ε ↓ 0} (ENNReal.ofReal (ε²) * weightedCollectiveEnergy ε)`. -/
theorem liminf_eps_sq_mul_collectiveEnergy_ge_of_simple_zero {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) (hζ : riemannZeta ρ = 0) (hderiv : deriv riemannZeta ρ ≠ 0) :
    ENNReal.ofReal (‖critResidue ρ‖ ^ 2 / (48 * (riemannZeta 3).re)) ≤
      Filter.liminf (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε)
        (𝓝[>] 0) := by
  have hz3_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  have hcr_pos : 0 < ‖critResidue ρ‖ := norm_pos_iff.mpr (critResidue_ne_zero hρ hζ hderiv)
  have hD_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hderiv
  set A : ℝ := ‖critResidue ρ‖ ^ 2 / 2
  set B : ℝ := 1 / (24 * (riemannZeta 3).re)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hAB : A * B = ‖critResidue ρ‖ ^ 2 / (48 * (riemannZeta 3).re) := by
    dsimp only [A, B]; ring
  rw [← hAB]
  refine ofReal_le_liminf_of_forall_lt (mul_pos hA_pos hB_pos) fun c hc_pos hc_lt => ?_
  set t : ℝ := Real.sqrt (c / (A * B))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hc_pos (mul_pos hA_pos hB_pos))
  have ht_lt : t < 1 := by
    have : c / (A * B) < 1 := (div_lt_one (mul_pos hA_pos hB_pos)).mpr hc_lt
    simpa [t] using Real.sqrt_lt_sqrt (div_nonneg hc_pos.le (mul_pos hA_pos hB_pos).le) this
  set a : ℝ := t * A
  set b : ℝ := t * B
  have ha_pos : 0 < a := mul_pos ht_pos hA_pos
  have ha_lt : a < A := by dsimp only [a]; nlinarith
  have hb_lt : b < B := by dsimp only [b]; nlinarith
  have hab_eq : a * b = c := by
    dsimp only [a, b, t]
    have hsq : Real.sqrt (c / (A * B)) ^ 2 = c / (A * B) :=
      Real.sq_sqrt (div_nonneg hc_pos.le (mul_pos hA_pos hB_pos).le)
    calc Real.sqrt (c / (A * B)) * A * (Real.sqrt (c / (A * B)) * B)
        = Real.sqrt (c / (A * B)) ^ 2 * (A * B) := by ring
      _ = (c / (A * B)) * (A * B) := by rw [hsq]
      _ = c := div_mul_cancel₀ c (mul_pos hA_pos hB_pos).ne'
  have hcmp : Real.sqrt (2 * a) * ‖deriv riemannZeta ρ‖ <
      ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖ := by
    have hnorm_cr : ‖critResidue ρ‖ =
        ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖ / ‖deriv riemannZeta ρ‖ := by
      unfold critResidue; rw [norm_div]
    have h2a : 2 * a < ‖critResidue ρ‖ ^ 2 := by dsimp only [A] at ha_lt; linarith
    have hsqrt : Real.sqrt (2 * a) < ‖critResidue ρ‖ := by
      have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 2 * a) h2a
      rwa [Real.sqrt_sq hcr_pos.le] at this
    rw [hnorm_cr, lt_div_iff₀ hD_pos] at hsqrt
    exact hsqrt
  have hev_tf := eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ ha_pos hcmp
  have hev_amp : ∀ᶠ ε : ℝ in 𝓝[>] 0, b ≤ ε * energyAmplifier ε :=
    (energyAmplifier_asymp.eventually (lt_mem_nhds hb_lt)).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin, hev_tf, hev_amp] with ε hε htf hamp
  have hε_pos : 0 < ε := hε
  have hfac : ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε =
      ENNReal.ofReal (ε * energyAmplifier ε) * (ENNReal.ofReal ε * weightedEnergyTf ε) := by
    rw [weightedCollectiveEnergy_eq hε_pos, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg ε),
        ← ENNReal.ofReal_mul (mul_nonneg hε_pos.le (energyAmplifier_pos hε_pos).le)]
    congr 2; ring
  rw [hfac, ← hab_eq, mul_comm a b, ENNReal.ofReal_mul (mul_pos ht_pos hB_pos).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hamp) htf

/-- **Divergence to `⊤` for `weightedEnergyTf`** at any multiple critical zero (`ζ'(ρ) = 0`). -/
theorem tendsto_eps_mul_weightedEnergyTf_top_of_multiple_zero {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) (hζ : riemannZeta ρ = 0) (hderiv : deriv riemannZeta ρ = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε * weightedEnergyTf ε) (𝓝[>] 0) (𝓝 ⊤) := by
  refine tendsto_top_of_forall_ofReal_le fun M hM => ?_
  refine eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ hM ?_
  rw [hderiv, norm_zero, mul_zero]
  exact norm_pos_iff.mpr (mul_ne_zero
    (mellinElemW_ne_zero_of_re_ne_zero (by simp [hρ]; norm_num))
    (riemannZeta_ne_zero_of_one_le_re (by simp [hρ])))

/-- **Divergence to `⊤` for `weightedCollectiveEnergy`** at any multiple critical zero (`ζ'(ρ) = 0`). -/
theorem tendsto_eps_sq_mul_collectiveEnergy_top_of_multiple_zero {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) (hζ : riemannZeta ρ = 0) (hderiv : deriv riemannZeta ρ = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε)
      (𝓝[>] 0) (𝓝 ⊤) := by
  have hz3_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  set b : ℝ := 1 / (48 * (riemannZeta 3).re)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hb_lt : b < 1 / (24 * (riemannZeta 3).re) := by
    dsimp only [b]
    exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) hz3_pos) (by linarith)
  have hev_amp : ∀ᶠ ε : ℝ in 𝓝[>] 0, b ≤ ε * energyAmplifier ε :=
    (energyAmplifier_asymp.eventually (lt_mem_nhds hb_lt)).mono fun _ h => h.le
  refine tendsto_top_of_forall_ofReal_le fun M hM => ?_
  have hev_tf : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (M / b) ≤ ENNReal.ofReal ε * weightedEnergyTf ε := by
    refine eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ (div_pos hM hb_pos) ?_
    rw [hderiv, norm_zero, mul_zero]
    exact norm_pos_iff.mpr (mul_ne_zero
      (mellinElemW_ne_zero_of_re_ne_zero (by simp [hρ]; norm_num))
      (riemannZeta_ne_zero_of_one_le_re (by simp [hρ])))
  filter_upwards [self_mem_nhdsWithin, hev_amp, hev_tf] with ε hε hamp htf
  have hε_pos : 0 < ε := hε
  have hfac : ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε =
      ENNReal.ofReal (ε * energyAmplifier ε) * (ENNReal.ofReal ε * weightedEnergyTf ε) := by
    rw [weightedCollectiveEnergy_eq hε_pos, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg ε),
        ← ENNReal.ofReal_mul (mul_nonneg hε_pos.le (energyAmplifier_pos hε_pos).le)]
    congr 2; ring
  rw [hfac, show M = b * (M / b) by field_simp [hb_pos.ne'], ENNReal.ofReal_mul hb_pos.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hamp) htf

/-- **Parameter-free unconditional lower bound** for `ε * weightedEnergyTf ε` as `ε ↓ 0`. -/
theorem exists_pos_liminf_eps_mul_weightedEnergyTf_uncond :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal c ≤ ENNReal.ofReal ε * weightedEnergyTf ε := by
  obtain ⟨ρ, hρ, _, _, hζ⟩ := CasuCasu.ZetaExplicitZero.exists_critical_zero_lt_17
  by_cases hderiv : deriv riemannZeta ρ = 0
  · refine ⟨1, one_pos, ?_⟩
    exact eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ one_pos (by
      rw [hderiv, norm_zero, mul_zero]
      exact norm_pos_iff.mpr (mul_ne_zero
        (mellinElemW_ne_zero_of_re_ne_zero (by simp [hρ]; norm_num))
        (riemannZeta_ne_zero_of_one_le_re (by simp [hρ]))))
  · have hcr_pos : 0 < ‖critResidue ρ‖ := norm_pos_iff.mpr (critResidue_ne_zero hρ hζ hderiv)
    have hD_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hderiv
    refine ⟨‖critResidue ρ‖ ^ 2 / 4, by positivity, ?_⟩
    refine eventually_ofReal_le_eps_mul_weightedEnergyTf hρ hζ (by positivity) ?_
    have hnorm_cr : ‖critResidue ρ‖ =
        ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖ / ‖deriv riemannZeta ρ‖ := by
      unfold critResidue; rw [norm_div]
    have h2c : 2 * (‖critResidue ρ‖ ^ 2 / 4) < ‖critResidue ρ‖ ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (2 * (‖critResidue ρ‖ ^ 2 / 4)) < ‖critResidue ρ‖ := by
      have := Real.sqrt_lt_sqrt (by positivity) h2c
      rwa [Real.sqrt_sq hcr_pos.le] at this
    calc Real.sqrt (2 * (‖critResidue ρ‖ ^ 2 / 4)) * ‖deriv riemannZeta ρ‖
        < ‖critResidue ρ‖ * ‖deriv riemannZeta ρ‖ :=
          mul_lt_mul_of_pos_right hsqrt hD_pos
      _ = ‖mellinElemW (ρ - 1) * riemannZeta (ρ + 1)‖ := by
          rw [hnorm_cr, div_mul_cancel₀ _ hD_pos.ne']

/-- **Parameter-free unconditional lower bound** for `ε² * weightedCollectiveEnergy ε` as `ε ↓ 0`. -/
theorem exists_pos_liminf_eps_sq_mul_collectiveEnergy_uncond :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal c ≤ ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε := by
  obtain ⟨c₀, hc₀, hev_tf⟩ := exists_pos_liminf_eps_mul_weightedEnergyTf_uncond
  have hz3_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  set b : ℝ := 1 / (48 * (riemannZeta 3).re)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hb_lt : b < 1 / (24 * (riemannZeta 3).re) := by
    dsimp only [b]
    exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) hz3_pos) (by linarith)
  have hev_amp : ∀ᶠ ε : ℝ in 𝓝[>] 0, b ≤ ε * energyAmplifier ε :=
    (energyAmplifier_asymp.eventually (lt_mem_nhds hb_lt)).mono fun _ h => h.le
  refine ⟨b * c₀, mul_pos hb_pos hc₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_amp, hev_tf] with ε hε hamp htf
  have hε_pos : 0 < ε := hε
  have hfac : ENNReal.ofReal (ε ^ 2) * weightedCollectiveEnergy ε =
      ENNReal.ofReal (ε * energyAmplifier ε) * (ENNReal.ofReal ε * weightedEnergyTf ε) := by
    rw [weightedCollectiveEnergy_eq hε_pos, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg ε),
        ← ENNReal.ofReal_mul (mul_nonneg hε_pos.le (energyAmplifier_pos hε_pos).le)]
    congr 2; ring
  rw [hfac, ENNReal.ofReal_mul hb_pos.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hamp) htf

end CasuCasu.B14CriticalResidueLowerBound
