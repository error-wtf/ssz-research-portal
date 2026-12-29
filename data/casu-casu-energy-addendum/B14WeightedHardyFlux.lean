import Mathlib
import A11BoundaryDecomposition
import A11FiniteEnergyConservation

/-!
# B14WeightedHardyFlux — Finite-Horizon Weighted Hardy Conservation & Local Flux Derivative

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`
+ `A11FiniteEnergyConservation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`,
0 extra axioms).

Formalizes:
- General weighted finite-horizon Hardy conservation identity `finite_weighted_hardy_conservation`:
  for any `ε > -1/2`, `δ > 0`, `L > 0`, `R : ℝ → ℝ` vanishing on `(0, δ]` with `R, R^2`
  interval integrable on `[0, L]`, letting `S t := ∫ u in 0..t, R u` and `P t := R t - S t / t`:
  `∫ t in 0..L, t ^ (-2 * ε) * R t ^ 2 =
     (∫ t in 0..L, t ^ (-2 * ε) * P t ^ 2) +
     L ^ (1 - 2 * ε) * (S L / L) ^ 2 +
     2 * ε * ∫ t in 0..L, t ^ (-2 * ε) * (S t / t) ^ 2`.
- Specialization `elemTf_weighted_energy_conservation` (and `ε = 0` recovery of
  `A11FiniteEnergyConservation.elemTf_energy_conservation`).
- Specialization `fareyA11Tail_weighted_energy_conservation` for all `K : ℕ`, `ε > -1/2`, `L > 0`.
- Local flux derivative `elemQf_hasDerivAt` and `elemTf_local_flux_hasDerivAt` at any `X > 0`
  where `elemTf` is continuous:
  `HasDerivAt elemQf (elemPf X / X) X` and
  `HasDerivAt (fun t => t * elemQf t ^ 2) (elemTf X ^ 2 - elemPf X ^ 2) X`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.B14WeightedHardyFlux

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.A11FiniteEnergyConservation
open RH.A11.Elem

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Helper: integral of `t ^ (-2 * ε - 2)` over `Ioc a L` for `ε > -1 / 2` and `0 < a ≤ L`. -/
private lemma setIntegral_Ioc_rpow_eq {ε a L : ℝ} (hε : -(1 : ℝ) / 2 < ε)
    (ha : 0 < a) (haL : a ≤ L) :
    (∫ t in Set.Ioc a L, t ^ (-2 * ε - 2)) =
      (a ^ (-2 * ε - 1) - L ^ (-2 * ε - 1)) / (1 + 2 * ε) := by
  rw [← intervalIntegral.integral_of_le haL]
  have h12 : 0 < 1 + 2 * ε := by linarith
  have hne : -2 * ε - 2 ≠ -1 := by linarith
  have h0not : (0 : ℝ) ∉ Set.uIcc a L := by
    rw [Set.uIcc_of_le haL]; intro ⟨h0, _⟩; linarith
  rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
  have hexp : -2 * ε - 2 + 1 = -2 * ε - 1 := by ring
  rw [hexp, show -2 * ε - 1 = -(1 + 2 * ε) by ring]
  field_simp [h12.ne']
  ring

/-- Helper: uniform bound on `t ^ r` on `Ioc δ L` (`0 < δ`, `δ ≤ L`, any `r : ℝ`). -/
private lemma rpow_le_on_Ioc {δ L r t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioc δ L) :
    t ^ r ≤ max (δ ^ r) (L ^ r) := by
  have ht_pos : 0 < t := lt_trans hδ ht.1
  by_cases hr : 0 ≤ r
  · exact le_trans (Real.rpow_le_rpow ht_pos.le ht.2 hr) (le_max_right _ _)
  · push Not at hr
    exact le_trans (Real.rpow_le_rpow_of_nonpos hδ ht.1.le hr.le) (le_max_left _ _)

/-- **General finite-horizon weighted Hardy conservation identity**:
for any `ε > -1 / 2`, `δ > 0`, `L > 0`, and `R : ℝ → ℝ` vanishing on `(0, δ]` with `R, R^2`
interval integrable on `[0, L]`, letting `S t := ∫ u in 0..t, R u` and `P t := R t - S t / t`:
`∫ t in 0..L, t ^ (-2 * ε) * R t ^ 2 =
  (∫ t in 0..L, t ^ (-2 * ε) * P t ^ 2) +
  L ^ (1 - 2 * ε) * (S L / L) ^ 2 +
  2 * ε * ∫ t in 0..L, t ^ (-2 * ε) * (S t / t) ^ 2`. -/
theorem finite_weighted_hardy_conservation {R : ℝ → ℝ} {ε δ L : ℝ}
    (hε : -(1 : ℝ) / 2 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (hzero : ∀ t ∈ Set.Ioc (0 : ℝ) δ, R t = 0)
    (hR : IntervalIntegrable R volume 0 L)
    (hR2 : IntervalIntegrable (fun t => R t ^ 2) volume 0 L) :
    let S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, R u
    let P : ℝ → ℝ := fun t => R t - S t / t
    (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * R t ^ 2) =
      (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * P t ^ 2) +
      L ^ (1 - 2 * ε) * (S L / L) ^ 2 +
      2 * ε * ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * (S t / t) ^ 2 := by
  intro S P
  have h12_pos : 0 < 1 + 2 * ε := by linarith
  have hS_zero : ∀ t ∈ Set.Ioc (0 : ℝ) δ, S t = 0 := by
    intro t ht
    dsimp only [S]
    have hc : (∫ u in (0 : ℝ)..t, R u) = ∫ _u in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le ht.1.le] at hu
        exact hzero u ⟨hu.1, le_trans hu.2 ht.2⟩)
    rw [hc, intervalIntegral.integral_zero]
  by_cases hLδ : L ≤ δ
  · have hzero_int : ∀ (f : ℝ → ℝ), (∀ t ∈ Set.Ioc (0 : ℝ) L, f t = 0) →
        (∫ t in (0 : ℝ)..L, f t) = 0 := fun f hf => by
      have hc : (∫ t in (0 : ℝ)..L, f t) = ∫ _t in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le hL.le] at ht
          exact hf t ht)
      rw [hc, intervalIntegral.integral_zero]
    rw [hzero_int _ (fun t ht => by rw [hzero t ⟨ht.1, le_trans ht.2 hLδ⟩]; ring),
        hzero_int _ (fun t ht => by
          dsimp only [P]
          rw [hzero t ⟨ht.1, le_trans ht.2 hLδ⟩, hS_zero t ⟨ht.1, le_trans ht.2 hLδ⟩]; ring),
        hzero_int _ (fun t ht => by rw [hS_zero t ⟨ht.1, le_trans ht.2 hLδ⟩]; ring),
        hS_zero L ⟨hL, hLδ⟩]
    ring
  · push Not at hLδ
    let ν : Measure ℝ := volume.restrict (Set.Ioc δ L)
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have hsub_0L : Set.Ioc δ L ⊆ Set.Ioc (0 : ℝ) L := fun t ht => ⟨lt_trans hδ ht.1, ht.2⟩
    have hR_int : Integrable R ν :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hR).mono_set hsub_0L
    have hR2_int : Integrable (fun t => R t ^ 2) ν :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hR2).mono_set hsub_0L
    have hS_eq : ∀ t ∈ Set.Icc δ L, S t = ∫ u in Set.Ioc δ t, R u := by
      intro t ht
      dsimp only [S]
      have h0δ := hR.mono_set (by
        rw [Set.uIcc_of_le hδ.le, Set.uIcc_of_le hL.le]
        intro u hu; exact ⟨hu.1, le_trans hu.2 hLδ.le⟩)
      have hδt := hR.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hL.le]
        intro u hu; exact ⟨le_trans hδ.le hu.1, le_trans hu.2 ht.2⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals h0δ hδt,
          show (∫ x in (0 : ℝ)..δ, R x) = S δ from rfl,
          hS_zero δ ⟨hδ, le_rfl⟩, zero_add,
          intervalIntegral.integral_of_le ht.1]
    have hS_bdd : ∀ t ∈ Set.Icc δ L, |S t| ≤ ∫ u in Set.Ioc δ L, |R u| := by
      intro t ht
      rw [hS_eq t ht]
      calc |∫ u in Set.Ioc δ t, R u|
          ≤ ∫ u in Set.Ioc δ t, |R u| := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm R
        _ ≤ ∫ u in Set.Ioc δ L, |R u| :=
            MeasureTheory.setIntegral_mono_set hR_int.abs
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun u hu => ⟨hu.1, le_trans hu.2 ht.2⟩)
    set M_S : ℝ := ∫ u in Set.Ioc δ L, |R u|
    have hM_S_nn : 0 ≤ M_S := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
    have hS_cont : ContinuousOn S (Set.Icc δ L) := by
      have hR_Icc : IntegrableOn R (Set.uIcc (0 : ℝ) L) volume := by
        rw [Set.uIcc_of_le hL.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hR
      have hprim : ContinuousOn S (Set.uIcc (0 : ℝ) L) :=
        intervalIntegral.continuousOn_primitive_interval hR_Icc
      rw [Set.uIcc_of_le hL.le] at hprim
      exact hprim.mono fun t ht => ⟨le_trans hδ.le ht.1, ht.2⟩
    have hS_aem : AEStronglyMeasurable S ν :=
      (hS_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    -- Bounds for t ^ r on Ioc δ L
    set B₀ : ℝ := max (δ ^ (-2 * ε)) (L ^ (-2 * ε))
    set B₁ : ℝ := max (δ ^ (-2 * ε - 1)) (L ^ (-2 * ε - 1))
    set B₂ : ℝ := max (δ ^ (-2 * ε - 2)) (L ^ (-2 * ε - 2))
    have hB₀_nn : 0 ≤ B₀ := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
    have hB₁_nn : 0 ≤ B₁ := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
    have hB₂_nn : 0 ≤ B₂ := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
    -- Key Fubini identity:
    -- (1 + 2ε) * ∫ t ^ (-2ε - 2) * S(t)^2 = 2 * ∫ t ^ (-2ε - 1) * R(t) * S(t) - L ^ (-2ε - 1) * S(L)^2
    have hFubini :
        (1 + 2 * ε) * (∫ t in Set.Ioc δ L, t ^ (-2 * ε - 2) * S t ^ 2) =
          2 * (∫ t in Set.Ioc δ L, t ^ (-2 * ε - 1) * (R t * S t)) -
          L ^ (-2 * ε - 1) * S L ^ 2 := by
      let T : Set ((ℝ × ℝ) × ℝ) := {p | max p.1.1 p.1.2 < p.2}
      have hT_meas : MeasurableSet T :=
        measurableSet_lt (measurable_fst.fst.max measurable_fst.snd) measurable_snd
      let g : (ℝ × ℝ) × ℝ → ℝ := T.indicator fun p => R p.1.1 * R p.1.2 * p.2 ^ (-2 * ε - 2)
      have hRR_int : Integrable (fun q : ℝ × ℝ => R q.1 * R q.2) (ν.prod ν) :=
        hR_int.mul_prod hR_int
      have hrpow2_int : Integrable (fun t : ℝ => t ^ (-2 * ε - 2)) ν := by
        refine (integrable_const B₂).mono'
          ((measurable_id.pow_const (-2 * ε - 2)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lt_trans hδ ht.1).le _)]
        exact rpow_le_on_Ioc hδ ht
      have hg_base : Integrable (fun p : (ℝ × ℝ) × ℝ => R p.1.1 * R p.1.2 * p.2 ^ (-2 * ε - 2))
          ((ν.prod ν).prod ν) := hRR_int.mul_prod hrpow2_int
      have hg_int : Integrable g ((ν.prod ν).prod ν) := hg_base.indicator hT_meas
      have hmem_prod : ∀ᵐ q ∂(ν.prod ν), q ∈ Set.Ioc δ L ×ˢ Set.Ioc δ L := by
        change ∀ᵐ q ∂((volume.restrict (Set.Ioc δ L)).prod (volume.restrict (Set.Ioc δ L))), _
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have hway1 : (∫ p : (ℝ × ℝ) × ℝ, g p ∂((ν.prod ν).prod ν)) =
          ∫ t in Set.Ioc δ L, t ^ (-2 * ε - 2) * S t ^ 2 := by
        rw [MeasureTheory.integral_prod_symm g hg_int]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have hrew : (fun q : ℝ × ℝ => g (q, t)) =
            (Set.Iio t ×ˢ Set.Iio t).indicator (fun q => t ^ (-2 * ε - 2) * (R q.1 * R q.2)) := by
          ext q; dsimp only [g]
          have hmem : (q, t) ∈ T ↔ q ∈ Set.Iio t ×ˢ Set.Iio t := by
            simp only [T, Set.mem_ofPred_eq, max_lt_iff, Set.mem_prod, Set.mem_Iio]
          by_cases h : q ∈ Set.Iio t ×ˢ Set.Iio t
          · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; ring
          · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
        rw [hrew, MeasureTheory.integral_indicator (measurableSet_Iio.prod measurableSet_Iio),
            MeasureTheory.integral_const_mul, ← MeasureTheory.Measure.prod_restrict,
            MeasureTheory.integral_prod_mul]
        have hIio : (∫ u, R u ∂ν.restrict (Set.Iio t)) = S t := by
          have hr : ν.restrict (Set.Iio t) = volume.restrict (Set.Ioo δ t) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
            congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le ht.2⟩⟩
          rw [hr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, hS_eq t ⟨ht.1.le, ht.2⟩]
        rw [hIio]; ring
      have hint_max : Integrable (fun q : ℝ × ℝ => R q.1 * R q.2 * (max q.1 q.2) ^ (-2 * ε - 1))
          (ν.prod ν) := by
        refine (hRR_int.abs.const_mul B₁).mono' ?_ ?_
        · exact hRR_int.aestronglyMeasurable.mul
            (((measurable_fst.max measurable_snd).pow_const (-2 * ε - 1)).aestronglyMeasurable)
        · filter_upwards [hmem_prod] with q hq
          have hm_mem : max q.1 q.2 ∈ Set.Ioc δ L :=
            ⟨lt_max_of_lt_left hq.1.1, max_le hq.1.2 hq.2.2⟩
          rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (lt_trans hδ hm_mem.1).le _), mul_comm]
          exact mul_le_mul_of_nonneg_right (rpow_le_on_Ioc hδ hm_mem) (abs_nonneg _)
      have hway2 : (1 + 2 * ε) * (∫ p : (ℝ × ℝ) × ℝ, g p ∂((ν.prod ν).prod ν)) =
          (∫ q : ℝ × ℝ, R q.1 * R q.2 * (max q.1 q.2) ^ (-2 * ε - 1) ∂(ν.prod ν)) -
          L ^ (-2 * ε - 1) * S L ^ 2 := by
        rw [MeasureTheory.integral_prod g hg_int]
        have hinner_eq : ∀ᵐ q ∂(ν.prod ν),
            (∫ t, g (q, t) ∂ν) =
              (R q.1 * R q.2 * (max q.1 q.2) ^ (-2 * ε - 1) -
               R q.1 * R q.2 * L ^ (-2 * ε - 1)) / (1 + 2 * ε) := by
          filter_upwards [hmem_prod] with q hq
          have hmax_gt : δ < max q.1 q.2 := lt_max_of_lt_left hq.1.1
          have hmax_le : max q.1 q.2 ≤ L := max_le hq.1.2 hq.2.2
          have hrew : (fun t : ℝ => g (q, t)) =
              (Set.Ioi (max q.1 q.2)).indicator
                (fun t => (R q.1 * R q.2) * t ^ (-2 * ε - 2)) := by
            ext t; dsimp only [g]
            have hm : (q, t) ∈ T ↔ t ∈ Set.Ioi (max q.1 q.2) := Iff.rfl
            by_cases h : t ∈ Set.Ioi (max q.1 q.2)
            · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
          rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi,
              MeasureTheory.integral_const_mul]
          have hIoi : ν.restrict (Set.Ioi (max q.1 q.2)) =
              volume.restrict (Set.Ioc (max q.1 q.2) L) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
            congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, lt_trans hmax_gt h1, h3⟩⟩
          rw [hIoi, setIntegral_Ioc_rpow_eq hε (lt_trans hδ hmax_gt) hmax_le]
          ring
        rw [MeasureTheory.integral_congr_ae hinner_eq, MeasureTheory.integral_div,
            mul_div_cancel₀ _ h12_pos.ne',
            MeasureTheory.integral_sub hint_max (hRR_int.mul_const _),
            MeasureTheory.integral_mul_const, MeasureTheory.integral_prod_mul,
            show (∫ u, R u ∂ν) = S L from (hS_eq L ⟨hLδ.le, le_rfl⟩).symm]
        ring
      have hsym : (∫ q : ℝ × ℝ, R q.1 * R q.2 * (max q.1 q.2) ^ (-2 * ε - 1) ∂(ν.prod ν)) =
          2 * ∫ t in Set.Ioc δ L, t ^ (-2 * ε - 1) * (R t * S t) := by
        let D1 : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
        let D2 : Set (ℝ × ℝ) := {q | q.1 < q.2}
        have hD1_m : MeasurableSet D1 := measurableSet_le measurable_snd measurable_fst
        have hD2_m : MeasurableSet D2 := measurableSet_lt measurable_fst measurable_snd
        have hpart : (fun q : ℝ × ℝ => R q.1 * R q.2 * (max q.1 q.2) ^ (-2 * ε - 1)) =
            fun q => D1.indicator (fun p => R p.1 * R p.2 * p.1 ^ (-2 * ε - 1)) q +
                     D2.indicator (fun p => R p.1 * R p.2 * p.2 ^ (-2 * ε - 1)) q := by
          ext q
          by_cases h : q.2 ≤ q.1
          · have h1 : q ∈ D1 := h
            have h2 : q ∉ D2 := fun hlt => not_lt_of_ge h hlt
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero, max_eq_left h]
          · push Not at h
            have h1 : q ∉ D1 := fun hle => not_lt_of_ge hle h
            have h2 : q ∈ D2 := h
            rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add, max_eq_right h.le]
        have hi1 : Integrable
            (D1.indicator fun p : ℝ × ℝ => R p.1 * R p.2 * p.1 ^ (-2 * ε - 1)) (ν.prod ν) := by
          refine (hint_max.indicator hD1_m).congr (Filter.Eventually.of_forall fun q => ?_)
          by_cases h : q ∈ D1
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_left h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        have hi2 : Integrable
            (D2.indicator fun p : ℝ × ℝ => R p.1 * R p.2 * p.2 ^ (-2 * ε - 1)) (ν.prod ν) := by
          refine (hint_max.indicator hD2_m).congr (Filter.Eventually.of_forall fun q => ?_)
          by_cases h : q ∈ D2
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_right h.le]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        have hI1 : (∫ q : ℝ × ℝ,
              D1.indicator (fun p => R p.1 * R p.2 * p.1 ^ (-2 * ε - 1)) q ∂(ν.prod ν)) =
            ∫ u in Set.Ioc δ L, u ^ (-2 * ε - 1) * (R u * S u) := by
          rw [MeasureTheory.integral_prod _ hi1]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          have hrew : (fun v : ℝ => D1.indicator
                (fun p => R p.1 * R p.2 * p.1 ^ (-2 * ε - 1)) (u, v)) =
              (Set.Iic u).indicator (fun v => (u ^ (-2 * ε - 1) * R u) * R v) := by
            ext v
            by_cases h : v ≤ u
            · have h1 : (u, v) ∈ D1 := h
              have h2 : v ∈ Set.Iic u := h
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring
            · have h1 : (u, v) ∉ D1 := h
              have h2 : v ∉ Set.Iic u := h
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          rw [hrew, MeasureTheory.integral_indicator measurableSet_Iic,
              MeasureTheory.integral_const_mul]
          have hIic : ν.restrict (Set.Iic u) = volume.restrict (Set.Ioc δ u) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
            congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2 hu.2⟩⟩
          rw [hIic, ← hS_eq u ⟨hu.1.le, hu.2⟩]; ring
        have hI2 : (∫ q : ℝ × ℝ,
              D2.indicator (fun p => R p.1 * R p.2 * p.2 ^ (-2 * ε - 1)) q ∂(ν.prod ν)) =
            ∫ v in Set.Ioc δ L, v ^ (-2 * ε - 1) * (R v * S v) := by
          rw [MeasureTheory.integral_prod_symm _ hi2]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          have hrew : (fun u : ℝ => D2.indicator
                (fun p => R p.1 * R p.2 * p.2 ^ (-2 * ε - 1)) (u, v)) =
              (Set.Iio v).indicator (fun u => (v ^ (-2 * ε - 1) * R v) * R u) := by
            ext u
            by_cases h : u < v
            · have h1 : (u, v) ∈ D2 := h
              have h2 : u ∈ Set.Iio v := h
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring
            · have h1 : (u, v) ∉ D2 := h
              have h2 : u ∉ Set.Iio v := h
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          rw [hrew, MeasureTheory.integral_indicator measurableSet_Iio,
              MeasureTheory.integral_const_mul]
          have hIio : ν.restrict (Set.Iio v) = volume.restrict (Set.Ioo δ v) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
            congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le hv.2⟩⟩
          rw [hIio, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← hS_eq v ⟨hv.1.le, hv.2⟩]; ring
        rw [hpart, MeasureTheory.integral_add hi1 hi2, hI1, hI2]; ring
      rw [hway1] at hway2
      linarith [hway2, hsym]
    -- Integrability on Ioc δ L
    have hwR2_int : Integrable (fun t => t ^ (-2 * ε) * R t ^ 2) ν := by
      refine (hR2_int.const_mul B₀).mono'
        (((measurable_id.pow_const (-2 * ε)).aestronglyMeasurable).mul hR2_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (lt_trans hδ ht.1).le _),
          abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (rpow_le_on_Ioc hδ ht) (sq_nonneg _)
    have hwRS_int : Integrable (fun t => t ^ (-2 * ε - 1) * (R t * S t)) ν := by
      refine (hR_int.abs.const_mul (B₁ * M_S)).mono'
        (((measurable_id.pow_const (-2 * ε - 1)).aestronglyMeasurable).mul
          (hR_int.aestronglyMeasurable.mul hS_aem)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (lt_trans hδ ht.1).le _)]
      calc t ^ (-2 * ε - 1) * (|R t| * |S t|)
          ≤ B₁ * (|R t| * M_S) :=
            mul_le_mul (rpow_le_on_Ioc hδ ht)
              (mul_le_mul_of_nonneg_left (hS_bdd t ⟨ht.1.le, ht.2⟩) (abs_nonneg _))
              (by positivity) hB₁_nn
        _ = B₁ * M_S * |R t| := by ring
    have hwS2_int : Integrable (fun t => t ^ (-2 * ε - 2) * S t ^ 2) ν := by
      refine (integrable_const (B₂ * M_S ^ 2)).mono'
        (((measurable_id.pow_const (-2 * ε - 2)).aestronglyMeasurable).mul (hS_aem.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (lt_trans hδ ht.1).le _),
          abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul (rpow_le_on_Ioc hδ ht) ?_ (sq_nonneg _) hB₂_nn
      rw [← sq_abs (S t)]
      have := hS_bdd t ⟨ht.1.le, ht.2⟩
      nlinarith [abs_nonneg (S t)]
    -- Helper to split an integral on 0..L into Ioc δ L when vanishing on Ioc 0 δ
    have hsplit_0L : ∀ (f : ℝ → ℝ), (∀ t ∈ Set.Ioc (0 : ℝ) δ, f t = 0) →
        Integrable f ν → (∫ t in (0 : ℝ)..L, f t) = ∫ t in Set.Ioc δ L, f t := fun f hf hfi => by
      have hi_0δ : IntervalIntegrable f volume 0 δ :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht => by
          rw [Set.uIoc_of_le hδ.le] at ht; exact (hf t ht).symm
      have hi_δL : IntervalIntegrable f volume δ L :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hLδ.le).mpr hfi
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0δ hi_δL]
      have hz : (∫ t in (0 : ℝ)..δ, f t) = 0 := by
        have hc : (∫ t in (0 : ℝ)..δ, f t) = ∫ _t in (0 : ℝ)..δ, (0 : ℝ) :=
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
            rw [Set.uIoc_of_le hδ.le] at ht; exact hf t ht)
        rw [hc, intervalIntegral.integral_zero]
      rw [hz, zero_add, intervalIntegral.integral_of_le hLδ.le]
    -- Pointwise rpow identities on Ioc δ L
    have h_eq_RS : ∀ t ∈ Set.Ioc δ L,
        t ^ (-2 * ε) * (R t * S t / t) = t ^ (-2 * ε - 1) * (R t * S t) := fun t ht => by
      have ht_pos : 0 < t := lt_trans hδ ht.1
      rw [show -2 * ε - 1 = -2 * ε + (-1) by ring, Real.rpow_add ht_pos, Real.rpow_neg_one]
      ring
    have h_eq_S2 : ∀ t ∈ Set.Ioc δ L,
        t ^ (-2 * ε) * (S t / t) ^ 2 = t ^ (-2 * ε - 2) * S t ^ 2 := fun t ht => by
      have ht_pos : 0 < t := lt_trans hδ ht.1
      rw [show -2 * ε - 2 = -2 * ε + (-2) by ring, Real.rpow_add ht_pos,
          Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h_eq_P2 : ∀ t ∈ Set.Ioc δ L,
        t ^ (-2 * ε) * P t ^ 2 =
          (t ^ (-2 * ε) * R t ^ 2 - 2 * (t ^ (-2 * ε - 1) * (R t * S t))) +
          t ^ (-2 * ε - 2) * S t ^ 2 := fun t ht => by
      dsimp only [P]
      have h1 := h_eq_RS t ht
      have h2 := h_eq_S2 t ht
      linarith [show t ^ (-2 * ε) * (R t - S t / t) ^ 2 =
        t ^ (-2 * ε) * R t ^ 2 - 2 * (t ^ (-2 * ε) * (R t * S t / t)) +
        t ^ (-2 * ε) * (S t / t) ^ 2 by ring]
    have hwS2_int' : Integrable (fun t => t ^ (-2 * ε) * (S t / t) ^ 2) ν :=
      hwS2_int.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact (h_eq_S2 t ht).symm)
    have hwP2_int : Integrable (fun t => t ^ (-2 * ε) * P t ^ 2) ν :=
      ((hwR2_int.sub (hwRS_int.const_mul 2)).add hwS2_int).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact (h_eq_P2 t ht).symm)
    have hR2_eq := hsplit_0L (fun t => t ^ (-2 * ε) * R t ^ 2)
      (fun t ht => by rw [hzero t ht]; ring) hwR2_int
    have hP2_eq := hsplit_0L (fun t => t ^ (-2 * ε) * P t ^ 2)
      (fun t ht => by dsimp only [P]; rw [hzero t ht, hS_zero t ht]; ring) hwP2_int
    have hS2_eq := hsplit_0L (fun t => t ^ (-2 * ε) * (S t / t) ^ 2)
      (fun t ht => by rw [hS_zero t ht]; ring) hwS2_int'
    have hP2_exp : (∫ t in Set.Ioc δ L, t ^ (-2 * ε) * P t ^ 2) =
        (∫ t in Set.Ioc δ L, t ^ (-2 * ε) * R t ^ 2) -
        2 * (∫ t in Set.Ioc δ L, t ^ (-2 * ε - 1) * (R t * S t)) +
        (∫ t in Set.Ioc δ L, t ^ (-2 * ε - 2) * S t ^ 2) := by
      have hsub := MeasureTheory.integral_sub
        (f := fun t => t ^ (-2 * ε) * R t ^ 2)
        (g := fun t => 2 * (t ^ (-2 * ε - 1) * (R t * S t))) hwR2_int (hwRS_int.const_mul 2)
      have hadd := MeasureTheory.integral_add
        (f := fun t => t ^ (-2 * ε) * R t ^ 2 - 2 * (t ^ (-2 * ε - 1) * (R t * S t)))
        (g := fun t => t ^ (-2 * ε - 2) * S t ^ 2)
        (hwR2_int.sub (hwRS_int.const_mul 2)) hwS2_int
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq_P2, hadd, hsub,
          MeasureTheory.integral_const_mul]
    have hS2_congr : (∫ t in Set.Ioc δ L, t ^ (-2 * ε) * (S t / t) ^ 2) =
        ∫ t in Set.Ioc δ L, t ^ (-2 * ε - 2) * S t ^ 2 :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq_S2
    have hL_term : L ^ (1 - 2 * ε) * (S L / L) ^ 2 = L ^ (-2 * ε - 1) * S L ^ 2 := by
      rw [show 1 - 2 * ε = (-2 * ε - 1) + 2 by ring, Real.rpow_add hL,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hL.ne']
    rw [hR2_eq, hP2_eq, hS2_eq, hP2_exp, hS2_congr, hL_term]
    linarith [hFubini]

/-- **Weighted finite-horizon energy conservation for `elemTf`** (`ε > -1 / 2`, `L > 0`). -/
theorem elemTf_weighted_energy_conservation {ε L : ℝ} (hε : -(1 : ℝ) / 2 < ε) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * elemTf t ^ 2) =
      (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * elemPf t ^ 2) +
      L ^ (1 - 2 * ε) * elemQf L ^ 2 +
      2 * ε * ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * elemQf t ^ 2 := by
  have hcons := finite_weighted_hardy_conservation (R := elemTf) (ε := ε) (δ := 1 / eC) (L := L)
    hε (one_div_pos.mpr eC_pos) hL
    (fun t ht => elemTf_eq_zero_of_le ht.2)
    (intervalIntegrable_elemTf hL.le)
    (intervalIntegrable_elemTf_sq hL.le)
  dsimp only at hcons
  rw [hcons]
  have hP_congr : (∫ t in (0 : ℝ)..L,
        t ^ (-2 * ε) * (elemTf t - (∫ u in (0 : ℝ)..t, elemTf u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * elemPf t ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hL.le] at ht
    have h1 := elemTf_eq_elemPf_add_elemQf ht.1
    unfold elemQf at h1
    rw [ite_eq_right (not_le_of_gt ht.1)] at h1
    have hPeq : elemTf t - (∫ u in (0 : ℝ)..t, elemTf u) / t = elemPf t := by
      have : (1 / t) * ∫ u in (0 : ℝ)..t, elemTf u = (∫ u in (0 : ℝ)..t, elemTf u) / t := by ring
      linarith
    rw [hPeq]
  have hQ_congr : (∫ t in (0 : ℝ)..L,
        t ^ (-2 * ε) * ((∫ u in (0 : ℝ)..t, elemTf u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * elemQf t ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hL.le] at ht
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt ht.1)]
    congr 2; ring
  have hQL : (∫ u in (0 : ℝ)..L, elemTf u) / L = elemQf L := by
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt hL)]
    ring
  rw [hP_congr, hQ_congr, hQL]

/-- At `ε = 0`, `elemTf_weighted_energy_conservation` recovers
`A11FiniteEnergyConservation.elemTf_energy_conservation`. -/
theorem elemTf_weighted_energy_conservation_zero {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, elemTf t ^ 2) =
      (∫ t in (0 : ℝ)..L, elemPf t ^ 2) + L * elemQf L ^ 2 := by
  have h := elemTf_weighted_energy_conservation (ε := 0) (L := L) (by norm_num) hL
  simpa using h

/-- Helper: `∑_{k ∈ Icc 1 M} 1 / k² ≤ 2`. -/
private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : 1 ≤ M
  · have htel : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htel M hM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · have h0 : M = 0 := by omega
    subst h0; simp

/-- **Weighted finite-horizon energy conservation for the A11 tail `fareyA11Tail K`**
(`K : ℕ`, `ε > -1 / 2`, `L > 0`). -/
theorem fareyA11Tail_weighted_energy_conservation (K : ℕ) {ε L : ℝ}
    (hε : -(1 : ℝ) / 2 < ε) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * fareyA11Tail K t ^ 2) =
      (∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * fareyA11Tail_rand K t ^ 2) +
      L ^ (1 - 2 * ε) * fareyA11Tail_reg K L ^ 2 +
      2 * ε * ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * fareyA11Tail_reg K t ^ 2 := by
  have hM_nn : 0 ≤ 1 + Real.log (25 / 16) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have htail_bd : ∀ t : ℝ, 0 < t → |fareyA11Tail K t| ≤ 2 * (1 + Real.log (25 / 16)) := fun t ht => by
    unfold fareyA11Tail
    calc |∑ k ∈ Finset.Ioc K ⌊eC * t⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ))|
        ≤ ∑ k ∈ Finset.Ioc K ⌊eC * t⌋₊, |((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K ⌊eC * t⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            exact_mod_cast this
          rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
          exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _))
            (abs_elemTf_le (div_pos ht hk_pos)) (abs_nonneg _) (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊eC * t⌋₊, (1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg (by positivity) hM_nn
          intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      _ = (∑ k ∈ Finset.Icc 1 ⌊eC * t⌋₊, 1 / (k : ℝ) ^ 2) * (1 + Real.log (25 / 16)) := by
          rw [Finset.sum_mul]
      _ ≤ 2 * (1 + Real.log (25 / 16)) :=
          mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two _) hM_nn
  have hR_int : IntervalIntegrable (fareyA11Tail K) volume 0 L :=
    intervalIntegrable_fareyA11Tail K hL.le
  have hR2_int : IntervalIntegrable (fun t => fareyA11Tail K t ^ 2) volume 0 L := by
    have hm : AEStronglyMeasurable (fareyA11Tail K) (volume.restrict (Set.uIoc (0 : ℝ) L)) := by
      rw [Set.uIoc_of_le hL.le]; exact hR_int.aestronglyMeasurable
    refine (intervalIntegrable_const (c := (2 * (1 + Real.log (25 / 16))) ^ 2)).mono_fun
      (hm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hL.le] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := htail_bd t ht.1
    rw [← sq_abs (fareyA11Tail K t)]
    nlinarith [abs_nonneg (fareyA11Tail K t)]
  have hδ_pos : 0 < ((K + 1 : ℕ) : ℝ) / eC := div_pos (by positivity) eC_pos
  have hcons := finite_weighted_hardy_conservation (R := fareyA11Tail K) (ε := ε)
    (δ := ((K + 1 : ℕ) : ℝ) / eC) (L := L) hε hδ_pos hL
    (fun t ht => fareyA11Tail_eq_zero_of_le K ht.2) hR_int hR2_int
  dsimp only at hcons
  rw [hcons]
  have hP_congr : (∫ t in (0 : ℝ)..L,
        t ^ (-2 * ε) * (fareyA11Tail K t - (∫ u in (0 : ℝ)..t, fareyA11Tail K u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * fareyA11Tail_rand K t ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hL.le] at ht
    have h1 := fareyA11Tail_rand_eq_sub_avg K ht.1
    have hPeq : fareyA11Tail K t - (∫ u in (0 : ℝ)..t, fareyA11Tail K u) / t =
        fareyA11Tail_rand K t := by
      rw [h1]; ring
    rw [hPeq]
  have hQ_congr : (∫ t in (0 : ℝ)..L,
        t ^ (-2 * ε) * ((∫ u in (0 : ℝ)..t, fareyA11Tail K u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, t ^ (-2 * ε) * fareyA11Tail_reg K t ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hL.le] at ht
    have h1 := fareyA11Tail_reg_eq_avg K ht.1
    rw [h1]; congr 2; ring
  have hQL : (∫ u in (0 : ℝ)..L, fareyA11Tail K u) / L = fareyA11Tail_reg K L := by
    rw [fareyA11Tail_reg_eq_avg K hL]; ring
  rw [hP_congr, hQ_congr, hQL]

/-- Derivative of `elemQf` at any `X > 0` where `elemTf` is continuous:
`HasDerivAt elemQf (elemPf X / X) X`. -/
theorem elemQf_hasDerivAt {X : ℝ} (hX : 0 < X) (hcont : ContinuousAt elemTf X) :
    HasDerivAt elemQf (elemPf X / X) X := by
  have hint : IntervalIntegrable elemTf volume 0 X := intervalIntegrable_elemTf hX.le
  have hsm : StronglyMeasurableAtFilter elemTf (𝓝 X) volume := by
    have hmem : Set.Ioc (0 : ℝ) (2 * X) ∈ 𝓝 X := Ioc_mem_nhds hX (by linarith)
    have hae : AEStronglyMeasurable elemTf (volume.restrict (Set.Ioc (0 : ℝ) (2 * X))) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ 2 * X)).mp
        (intervalIntegrable_elemTf (by linarith))).aestronglyMeasurable
    exact ⟨Set.Ioc (0 : ℝ) (2 * X), hmem, hae⟩
  have hprim : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, elemTf u) (elemTf X) X :=
    intervalIntegral.integral_hasDerivAt_right hint hsm hcont
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(X ^ 2)⁻¹) X := by
    simpa [one_div] using hasDerivAt_inv hX.ne'
  have hmul : HasDerivAt (fun t : ℝ => (1 / t) * ∫ u in (0 : ℝ)..t, elemTf u)
      (-(X ^ 2)⁻¹ * (∫ u in (0 : ℝ)..X, elemTf u) + (1 / X) * elemTf X) X :=
    hinv.mul hprim
  have hev : elemQf =ᶠ[𝓝 X] fun t : ℝ => (1 / t) * ∫ u in (0 : ℝ)..t, elemTf u := by
    filter_upwards [Ioi_mem_nhds hX] with t ht
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt ht)]
  have hderiv_eq :
      -(X ^ 2)⁻¹ * (∫ u in (0 : ℝ)..X, elemTf u) + (1 / X) * elemTf X = elemPf X / X := by
    have hsplit := elemTf_eq_elemPf_add_elemQf hX
    unfold elemQf at hsplit
    rw [ite_eq_right (not_le_of_gt hX)] at hsplit
    have hPf : elemPf X = elemTf X - (1 / X) * ∫ u in (0 : ℝ)..X, elemTf u := by linarith
    rw [hPf]
    field_simp [hX.ne']
    ring
  rw [hderiv_eq] at hmul
  exact hmul.congr_of_eventuallyEq hev

/-- Local energy-flux derivative at any `X > 0` where `elemTf` is continuous:
`HasDerivAt (fun t => t * elemQf t ^ 2) (elemTf X ^ 2 - elemPf X ^ 2) X`. -/
theorem elemTf_local_flux_hasDerivAt {X : ℝ} (hX : 0 < X) (hcont : ContinuousAt elemTf X) :
    HasDerivAt (fun t => t * elemQf t ^ 2) (elemTf X ^ 2 - elemPf X ^ 2) X := by
  have hQ := elemQf_hasDerivAt hX hcont
  have hQ2 : HasDerivAt (fun t => elemQf t ^ 2) (2 * elemQf X * (elemPf X / X)) X := by
    have h := hQ.pow 2
    exact h.congr_deriv (by ring)
  have hflux : HasDerivAt (fun t => t * elemQf t ^ 2)
      (1 * elemQf X ^ 2 + X * (2 * elemQf X * (elemPf X / X))) X :=
    (hasDerivAt_id X).mul hQ2
  refine hflux.congr_deriv ?_
  have hsplit := elemTf_eq_elemPf_add_elemQf hX
  rw [hsplit]
  field_simp [hX.ne']
  ring

end CasuCasu.B14WeightedHardyFlux
