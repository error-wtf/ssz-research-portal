import Mathlib
import A11BoundaryDecomposition

/-!
# A11FiniteEnergyConservation — Finite-Horizon Hardy / Energy Conservation Identities

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `A11BoundaryDecomposition`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms).

Formalizes:
- General finite-horizon Hardy conservation identity `finite_hardy_conservation`:
  for any `R : ℝ → ℝ` vanishing on `[0, δ]` (`δ > 0`) with `R` and `R ^ 2` interval integrable
  on `[0, L]` (`L > 0`), letting `S t := ∫ u in 0..t, R u` and `P t := R t - S t / t`:
  `∫ t in 0..L, R t ^ 2 = (∫ t in 0..L, P t ^ 2) + S L ^ 2 / L`.
  (Proved cleanly by Fubini's theorem on the triangle `δ < u, v < t ≤ L` — works for all
  `L²` functions vanishing near `0`, without needing everywhere-differentiability.)
- `elemTf_energy_conservation`:
  `∫ t in 0..L, elemTf t ^ 2 = (∫ t in 0..L, elemPf t ^ 2) + L * elemQf L ^ 2` for all `L > 0`.
- `fareyA11Tail_energy_conservation`:
  `∫ t in 0..L, fareyA11Tail K t ^ 2 = (∫ t in 0..L, fareyA11Tail_rand K t ^ 2) + L * fareyA11Tail_reg K L ^ 2`
  for all `K : ℕ` and `L > 0`.
- Square integrability lemmas `intervalIntegrable_elemTf_sq` and `intervalIntegrable_elemPf_sq`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.A11FiniteEnergyConservation

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.A11BoundaryDecomposition
open RH.A11.Elem

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Helper: integral of `1 / t^2` over `Ioc a L` for `0 < a ≤ L`. -/
private lemma setIntegral_Ioc_inv_sq_eq {a L : ℝ} (ha : 0 < a) (haL : a ≤ L) :
    (∫ t in Set.Ioc a L, (1 : ℝ) / t ^ 2) = 1 / a - 1 / L := by
  rw [← intervalIntegral.integral_of_le haL]
  have hftc : ∀ v ∈ Set.uIcc a L, HasDerivAt (fun t : ℝ => -t⁻¹) (1 / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le haL] at hv
    have hv_ne : v ≠ 0 := (lt_of_lt_of_le ha hv.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (-( -(v ^ 2)⁻¹)) v := (hasDerivAt_inv hv_ne).fun_neg
    simpa [one_div] using h1
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc a L) := by
    rw [Set.uIcc_of_le haL]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun v hv =>
      pow_ne_zero 2 (lt_of_lt_of_le ha hv.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont.intervalIntegrable]
  simp [one_div]; ring

/-- **General finite-horizon Hardy conservation identity**:
if `R : ℝ → ℝ` vanishes on `[0, δ]` (`δ > 0`) and `R, R ^ 2` are interval integrable on `[0, L]`
(`L > 0`), then for `S t := ∫ u in 0..t, R u` and `P t := R t - S t / t`:
`∫ t in 0..L, R t ^ 2 = (∫ t in 0..L, P t ^ 2) + S L ^ 2 / L`. -/
theorem finite_hardy_conservation {R : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) δ, R t = 0)
    (hR : IntervalIntegrable R volume 0 L)
    (hR2 : IntervalIntegrable (fun t => R t ^ 2) volume 0 L) :
    let S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, R u
    let P : ℝ → ℝ := fun t => R t - S t / t
    (∫ t in (0 : ℝ)..L, R t ^ 2) = (∫ t in (0 : ℝ)..L, P t ^ 2) + S L ^ 2 / L := by
  intro S P
  have hS_zero : ∀ t ∈ Set.Icc (0 : ℝ) δ, S t = 0 := by
    intro t ht
    dsimp only [S]
    have hc : (∫ u in (0 : ℝ)..t, R u) = ∫ _u in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le ht.1] at hu
        exact hzero u ⟨hu.1, le_trans hu.2 ht.2⟩
    rw [hc, intervalIntegral.integral_zero]
  by_cases hLδ : L ≤ δ
  · have h1 : (∫ t in (0 : ℝ)..L, R t ^ 2) = 0 := by
      have hc : (∫ t in (0 : ℝ)..L, R t ^ 2) = ∫ _t in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hL.le] at ht
          rw [hzero t ⟨ht.1, le_trans ht.2 hLδ⟩]; simp
      rw [hc, intervalIntegral.integral_zero]
    have h2 : (∫ t in (0 : ℝ)..L, P t ^ 2) = 0 := by
      have hc : (∫ t in (0 : ℝ)..L, P t ^ 2) = ∫ _t in (0 : ℝ)..L, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hL.le] at ht
          dsimp only [P]
          rw [hzero t ⟨ht.1, le_trans ht.2 hLδ⟩, hS_zero t ⟨ht.1, le_trans ht.2 hLδ⟩]; simp
      rw [hc, intervalIntegral.integral_zero]
    rw [h1, h2, hS_zero L ⟨hL.le, hLδ⟩]; simp
  · push Not at hLδ
    -- Work on Ioc δ L with restricted measure ν
    let ν : Measure ℝ := volume.restrict (Set.Ioc δ L)
    have hIoc_fin : volume (Set.Ioc δ L) < ⊤ := measure_Ioc_lt_top
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have hR_int : Integrable R ν := by
      have hsub : Set.Ioc δ L ⊆ Set.Ioc (0 : ℝ) L := fun t ht => ⟨lt_trans hδ ht.1, ht.2⟩
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hR |>.mono_set hsub
    have hR2_int : Integrable (fun t => R t ^ 2) ν := by
      have hsub : Set.Ioc δ L ⊆ Set.Ioc (0 : ℝ) L := fun t ht => ⟨lt_trans hδ ht.1, ht.2⟩
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hR2 |>.mono_set hsub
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
          hS_zero δ ⟨hδ.le, le_rfl⟩, zero_add,
          intervalIntegral.integral_of_le ht.1]
    have hS_bdd : ∀ t ∈ Set.Icc δ L, |S t| ≤ ∫ u in Set.Ioc δ L, |R u| := by
      intro t ht
      rw [hS_eq t ht]
      calc |∫ u in Set.Ioc δ t, R u|
          ≤ ∫ u in Set.Ioc δ t, |R u| := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm R
        _ ≤ ∫ u in Set.Ioc δ L, |R u| :=
            MeasureTheory.setIntegral_mono_set hR_int.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun u hu => ⟨hu.1, le_trans hu.2 ht.2⟩)
    set M_S : ℝ := ∫ u in Set.Ioc δ L, |R u|
    have hM_S_nn : 0 ≤ M_S := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
    -- Continuity of S on [δ, L] (hence measurable / strongly measurable on Ioc δ L)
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
    -- Key Fubini identity: ∫ t in Ioc δ L, S t ^ 2 / t ^ 2 = 2 * ∫ t in Ioc δ L, R t * S t / t - S L ^ 2 / L
    have hFubini : (∫ t in Set.Ioc δ L, S t ^ 2 / t ^ 2) =
        2 * (∫ t in Set.Ioc δ L, R t * S t / t) - S L ^ 2 / L := by
      let T : Set ((ℝ × ℝ) × ℝ) := {p | max p.1.1 p.1.2 < p.2}
      have hT_meas : MeasurableSet T :=
        measurableSet_lt (measurable_fst.fst.max measurable_fst.snd) measurable_snd
      let g : (ℝ × ℝ) × ℝ → ℝ := T.indicator fun p => R p.1.1 * R p.1.2 / p.2 ^ 2
      have hRR_int : Integrable (fun q : ℝ × ℝ => R q.1 * R q.2) (ν.prod ν) :=
        hR_int.mul_prod hR_int
      have hinv_int : Integrable (fun t : ℝ => (1 : ℝ) / t ^ 2) ν := by
        refine (integrable_const (1 / δ ^ 2 : ℝ)).mono' ?_ ?_
        · exact (measurable_const.div (measurable_id.pow_const 2)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [ht.1])
      have hg_base : Integrable (fun p : (ℝ × ℝ) × ℝ => R p.1.1 * R p.1.2 / p.2 ^ 2)
          ((ν.prod ν).prod ν) := by
        have h := hRR_int.mul_prod hinv_int
        convert h using 1; ext p; ring
      have hg_int : Integrable g ((ν.prod ν).prod ν) := hg_base.indicator hT_meas
      have hmem_prod : ∀ᵐ q ∂(ν.prod ν), q ∈ Set.Ioc δ L ×ˢ Set.Ioc δ L := by
        change ∀ᵐ q ∂((volume.restrict (Set.Ioc δ L)).prod (volume.restrict (Set.Ioc δ L))), _
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      -- Way 1: integrate (u, v) first, then t
      have hway1 : (∫ p : (ℝ × ℝ) × ℝ, g p ∂((ν.prod ν).prod ν)) =
          ∫ t in Set.Ioc δ L, S t ^ 2 / t ^ 2 := by
        rw [MeasureTheory.integral_prod_symm g hg_int]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have hrew : (fun q : ℝ × ℝ => g (q, t)) =
            (Set.Iio t ×ˢ Set.Iio t).indicator (fun q => (1 / t ^ 2) * (R q.1 * R q.2)) := by
          ext q
          dsimp only [g]
          have hmem : (q, t) ∈ T ↔ q ∈ Set.Iio t ×ˢ Set.Iio t := by
            simp only [T, Set.mem_ofPred_eq, max_lt_iff, Set.mem_prod, Set.mem_Iio]
          by_cases h : q ∈ Set.Iio t ×ˢ Set.Iio t
          · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]; ring
          · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
        rw [hrew, MeasureTheory.integral_indicator (measurableSet_Iio.prod measurableSet_Iio),
            MeasureTheory.integral_const_mul,
            ← MeasureTheory.Measure.prod_restrict,
            MeasureTheory.integral_prod_mul]
        have hIio : (∫ u, R u ∂ν.restrict (Set.Iio t)) = S t := by
          have hr : ν.restrict (Set.Iio t) = volume.restrict (Set.Ioo δ t) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
            congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le ht.2⟩⟩
          rw [hr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              hS_eq t ⟨ht.1.le, ht.2⟩]
        rw [hIio]; ring
      -- Shared integrability for R(u) * R(v) / max(u, v)
      have hint_max : Integrable (fun q : ℝ × ℝ => R q.1 * R q.2 / max q.1 q.2) (ν.prod ν) := by
        refine (hRR_int.abs.const_mul (1 / δ)).mono' ?_ ?_
        · have hmax_m : Measurable (fun q : ℝ × ℝ => (max q.1 q.2)⁻¹) :=
            (measurable_fst.max measurable_snd).inv
          have h := hRR_int.aestronglyMeasurable.mul hmax_m.aestronglyMeasurable
          exact h.congr (Filter.Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm)
        · filter_upwards [hmem_prod] with q hq
          have hmax_gt : δ < max q.1 q.2 := lt_max_of_lt_left hq.1.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hδ hmax_gt), div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by simpa [one_div] using inv_anti₀ hδ hmax_gt.le) (abs_nonneg _)
      -- Way 2: integrate t first, then (u, v)
      have hway2 : (∫ p : (ℝ × ℝ) × ℝ, g p ∂((ν.prod ν).prod ν)) =
          (∫ q : ℝ × ℝ, R q.1 * R q.2 / max q.1 q.2 ∂(ν.prod ν)) - S L ^ 2 / L := by
        rw [MeasureTheory.integral_prod g hg_int]
        have hinner_eq : ∀ᵐ q ∂(ν.prod ν),
            (∫ t, g (q, t) ∂ν) = R q.1 * R q.2 / max q.1 q.2 - R q.1 * R q.2 / L := by
          filter_upwards [hmem_prod] with q hq
          have hmax_gt : δ < max q.1 q.2 := lt_max_of_lt_left hq.1.1
          have hmax_le : max q.1 q.2 ≤ L := max_le hq.1.2 hq.2.2
          have hrew : (fun t : ℝ => g (q, t)) =
              (Set.Ioi (max q.1 q.2)).indicator (fun t => (R q.1 * R q.2) * (1 / t ^ 2)) := by
            ext t
            dsimp only [g]
            have hm : (q, t) ∈ T ↔ t ∈ Set.Ioi (max q.1 q.2) := Iff.rfl
            by_cases h : t ∈ Set.Ioi (max q.1 q.2)
            · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]; ring
            · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
          rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi,
              MeasureTheory.integral_const_mul]
          have hIoi : ν.restrict (Set.Ioi (max q.1 q.2)) = volume.restrict (Set.Ioc (max q.1 q.2) L) := by
            dsimp only [ν]; rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
            congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, lt_trans hmax_gt h1, h3⟩⟩
          rw [hIoi, setIntegral_Ioc_inv_sq_eq (lt_trans hδ hmax_gt) hmax_le]
          ring
        rw [MeasureTheory.integral_congr_ae hinner_eq,
            MeasureTheory.integral_sub hint_max (hRR_int.div_const L),
            MeasureTheory.integral_div, MeasureTheory.integral_prod_mul,
            show (∫ u, R u ∂ν) = S L by exact (hS_eq L ⟨hLδ.le, le_rfl⟩).symm, sq]
      -- Way 2's first term: split into {q.2 ≤ q.1} and {q.1 < q.2}
      have hsym : (∫ q : ℝ × ℝ, R q.1 * R q.2 / max q.1 q.2 ∂(ν.prod ν)) =
          2 * ∫ t in Set.Ioc δ L, R t * S t / t := by
        let D1 : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
        let D2 : Set (ℝ × ℝ) := {q | q.1 < q.2}
        have hD1_m : MeasurableSet D1 := measurableSet_le measurable_snd measurable_fst
        have hD2_m : MeasurableSet D2 := measurableSet_lt measurable_fst measurable_snd
        have hpart : (fun q : ℝ × ℝ => R q.1 * R q.2 / max q.1 q.2) =
            fun q => D1.indicator (fun p => R p.1 * R p.2 / p.1) q +
                     D2.indicator (fun p => R p.1 * R p.2 / p.2) q := by
          ext q
          by_cases h : q.2 ≤ q.1
          · have h1 : q ∈ D1 := h
            have h2 : q ∉ D2 := fun hlt => not_lt_of_ge h hlt
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero, max_eq_left h]
          · push Not at h
            have h1 : q ∉ D1 := fun hle => not_lt_of_ge hle h
            have h2 : q ∈ D2 := h
            rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add, max_eq_right h.le]
        have hi1 : Integrable (D1.indicator fun p : ℝ × ℝ => R p.1 * R p.2 / p.1) (ν.prod ν) := by
          refine (hint_max.indicator hD1_m).congr (Filter.Eventually.of_forall fun q => ?_)
          by_cases h : q ∈ D1
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_left h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        have hi2 : Integrable (D2.indicator fun p : ℝ × ℝ => R p.1 * R p.2 / p.2) (ν.prod ν) := by
          refine (hint_max.indicator hD2_m).congr (Filter.Eventually.of_forall fun q => ?_)
          by_cases h : q ∈ D2
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_right h.le]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        have hI1 : (∫ q : ℝ × ℝ, D1.indicator (fun p => R p.1 * R p.2 / p.1) q ∂(ν.prod ν)) =
            ∫ u in Set.Ioc δ L, R u * S u / u := by
          rw [MeasureTheory.integral_prod _ hi1]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
          have hrew : (fun v : ℝ => D1.indicator (fun p => R p.1 * R p.2 / p.1) (u, v)) =
              (Set.Iic u).indicator (fun v => (R u / u) * R v) := by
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
        have hI2 : (∫ q : ℝ × ℝ, D2.indicator (fun p => R p.1 * R p.2 / p.2) q ∂(ν.prod ν)) =
            ∫ v in Set.Ioc δ L, R v * S v / v := by
          rw [MeasureTheory.integral_prod_symm _ hi2]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          have hrew : (fun u : ℝ => D2.indicator (fun p => R p.1 * R p.2 / p.2) (u, v)) =
              (Set.Iio v).indicator (fun u => (R v / v) * R u) := by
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
      linarith [hway1, hway2, hsym]
    -- Integrability of R t * S t / t and S t ^ 2 / t ^ 2 on Ioc δ L
    have hRS_int : Integrable (fun t => R t * S t / t) ν := by
      refine (hR_int.abs.const_mul (M_S / δ)).mono' ?_ ?_
      · exact ((hR_int.aestronglyMeasurable.mul hS_aem).mul measurable_id.inv.aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := lt_trans hδ ht.1
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht_pos]
        calc |R t| * |S t| / t
            ≤ |R t| * M_S / δ := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (hS_bdd t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)) hδ ht.1.le
          _ = M_S / δ * |R t| := by ring
    have hS2_int : Integrable (fun t => S t ^ 2 / t ^ 2) ν := by
      refine (integrable_const (M_S ^ 2 / δ ^ 2 : ℝ)).mono' ?_ ?_
      · exact ((hS_aem.pow 2).mul (measurable_id.pow_const 2).inv.aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := lt_trans hδ ht.1
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith [ht.1])
        rw [← sq_abs (S t)]
        have := hS_bdd t ⟨ht.1.le, ht.2⟩
        nlinarith [abs_nonneg (S t)]
    -- Split 0..L into 0..δ (zero) and δ..L
    have hR2_split : (∫ t in (0 : ℝ)..L, R t ^ 2) = ∫ t in Set.Ioc δ L, R t ^ 2 := by
      have h0δ := hR2.mono_set (by
        rw [Set.uIcc_of_le hδ.le, Set.uIcc_of_le hL.le]
        intro t ht; exact ⟨ht.1, le_trans ht.2 hLδ.le⟩)
      have hδL := hR2.mono_set (by
        rw [Set.uIcc_of_le hLδ.le, Set.uIcc_of_le hL.le]
        intro t ht; exact ⟨le_trans hδ.le ht.1, ht.2⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals h0δ hδL]
      have hz : (∫ t in (0 : ℝ)..δ, R t ^ 2) = 0 := by
        have hc : (∫ t in (0 : ℝ)..δ, R t ^ 2) = ∫ _t in (0 : ℝ)..δ, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le hδ.le] at ht; rw [hzero t ht]; simp
        rw [hc, intervalIntegral.integral_zero]
      rw [hz, zero_add, intervalIntegral.integral_of_le hLδ.le]
    have hP2_Ioc : (∫ t in Set.Ioc δ L, P t ^ 2) =
        (∫ t in Set.Ioc δ L, R t ^ 2) - 2 * (∫ t in Set.Ioc δ L, R t * S t / t) +
          (∫ t in Set.Ioc δ L, S t ^ 2 / t ^ 2) := by
      have hexp : ∀ t : ℝ, P t ^ 2 = (R t ^ 2 - 2 * (R t * S t / t)) + S t ^ 2 / t ^ 2 := by
        intro t; dsimp only [P]; ring
      simp_rw [hexp]
      have hsub := MeasureTheory.integral_sub
        (f := fun t => R t ^ 2) (g := fun t => 2 * (R t * S t / t)) hR2_int (hRS_int.const_mul 2)
      have hadd := MeasureTheory.integral_add
        (f := fun t => R t ^ 2 - 2 * (R t * S t / t)) (g := fun t => S t ^ 2 / t ^ 2)
        (hR2_int.sub (hRS_int.const_mul 2)) hS2_int
      rw [hadd, hsub, MeasureTheory.integral_const_mul]
    have hP2_int_δL : IntervalIntegrable (fun t => P t ^ 2) volume δ L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLδ.le]
      have hexp : (fun t => P t ^ 2) = fun t => R t ^ 2 - 2 * (R t * S t / t) + S t ^ 2 / t ^ 2 := by
        ext t; dsimp only [P]; ring
      rw [hexp]
      exact (hR2_int.sub (hRS_int.const_mul 2)).add hS2_int
    have hP2_int_0δ : IntervalIntegrable (fun t => P t ^ 2) volume 0 δ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht => ?_
      rw [Set.uIoc_of_le hδ.le] at ht
      dsimp only [P]
      rw [hzero t ⟨ht.1.le, ht.2⟩, hS_zero t ⟨ht.1.le, ht.2⟩]; simp
    have hP2_split : (∫ t in (0 : ℝ)..L, P t ^ 2) = ∫ t in Set.Ioc δ L, P t ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hP2_int_0δ hP2_int_δL]
      have hz : (∫ t in (0 : ℝ)..δ, P t ^ 2) = 0 := by
        have hc : (∫ t in (0 : ℝ)..δ, P t ^ 2) = ∫ _t in (0 : ℝ)..δ, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le hδ.le] at ht
            dsimp only [P]
            rw [hzero t ht, hS_zero t ht]; simp
        rw [hc, intervalIntegral.integral_zero]
      rw [hz, zero_add, intervalIntegral.integral_of_le hLδ.le]
    rw [hR2_split, hP2_split, hP2_Ioc]
    linarith [hFubini]

/-- `fun t => elemTf t ^ 2` is interval integrable on `0..L` for every `0 ≤ L`. -/
theorem intervalIntegrable_elemTf_sq {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun t => elemTf t ^ 2) volume 0 L := by
  set M : ℝ := 1 + Real.log (25 / 16)
  have hm : AEStronglyMeasurable elemTf (volume.restrict (Set.uIoc (0 : ℝ) L)) := by
    rw [Set.uIoc_of_le hL]; exact (intervalIntegrable_elemTf hL).aestronglyMeasurable
  refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (hm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hL] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hbd : |elemTf t| ≤ M := abs_elemTf_le ht.1
  rw [← sq_abs (elemTf t)]
  nlinarith [abs_nonneg (elemTf t)]

/-- Single-channel finite-horizon energy conservation for `elemTf`:
`∫ t in 0..L, elemTf t ^ 2 = (∫ t in 0..L, elemPf t ^ 2) + L * elemQf L ^ 2` for all `0 < L`. -/
theorem elemTf_energy_conservation {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, elemTf t ^ 2) =
      (∫ t in (0 : ℝ)..L, elemPf t ^ 2) + L * elemQf L ^ 2 := by
  have hcons := finite_hardy_conservation (R := elemTf) (δ := 1 / eC) (L := L)
    (one_div_pos.mpr eC_pos) hL
    (fun t ht => elemTf_eq_zero_of_le ht.2)
    (intervalIntegrable_elemTf hL.le)
    (intervalIntegrable_elemTf_sq hL.le)
  dsimp only at hcons
  rw [hcons]
  have hP_congr : (∫ t in (0 : ℝ)..L,
        (elemTf t - (∫ u in (0 : ℝ)..t, elemTf u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, elemPf t ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
    filter_upwards [hne0] with t ht0 ht
    rw [Set.uIoc_of_le hL.le] at ht
    have hPeq : elemTf t - (∫ u in (0 : ℝ)..t, elemTf u) / t = elemPf t := by
      have h1 := elemTf_eq_elemPf_add_elemQf ht.1
      unfold elemQf at h1
      rw [ite_eq_right (not_le_of_gt ht.1)] at h1
      have h2 : (1 / t) * ∫ u in (0 : ℝ)..t, elemTf u = (∫ u in (0 : ℝ)..t, elemTf u) / t := by ring
      linarith
    rw [hPeq]
  have hQ_eq : (∫ u in (0 : ℝ)..L, elemTf u) ^ 2 / L = L * elemQf L ^ 2 := by
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt hL)]
    field_simp [hL.ne']
  rw [hP_congr, hQ_eq]

/-- `fun t => elemPf t ^ 2` is interval integrable on `0..L` for every `0 ≤ L`. -/
theorem intervalIntegrable_elemPf_sq {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun t => elemPf t ^ 2) volume 0 L := by
  by_cases hpos : 0 < L
  · have hM_nn : 0 ≤ 1 + Real.log (25 / 16) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
    have hP_bd : ∀ t : ℝ, 0 < t → |elemPf t| ≤ 2 * (1 + Real.log (25 / 16)) := fun t ht => by
      have h1 := elemTf_eq_elemPf_add_elemQf ht
      have htf : |elemTf t| ≤ 1 + Real.log (25 / 16) := abs_elemTf_le ht
      have hqf : |elemQf t| ≤ 1 + Real.log (25 / 16) := by
        unfold elemQf; rw [ite_eq_right (not_le_of_gt ht), abs_mul, abs_of_pos (one_div_pos.mpr ht)]
        have hbd : |∫ u in (0 : ℝ)..t, elemTf u| ≤ (1 + Real.log (25 / 16)) * t := by
          calc |∫ u in (0 : ℝ)..t, elemTf u|
              ≤ ∫ u in (0 : ℝ)..t, |elemTf u| := intervalIntegral.abs_integral_le_integral_abs ht.le
            _ ≤ ∫ _u in (0 : ℝ)..t, (1 + Real.log (25 / 16)) :=
                intervalIntegral.integral_mono_on ht.le
                  (intervalIntegrable_elemTf ht.le).abs intervalIntegrable_const fun u hu => by
                  by_cases hu0 : u = 0
                  · subst hu0; rw [elemTf_eq_zero_of_le (by positivity [eC_pos]), abs_zero]; exact hM_nn
                  · exact abs_elemTf_le (lt_of_le_of_ne hu.1 (Ne.symm hu0))
            _ = (1 + Real.log (25 / 16)) * t := by simp; ring
        calc (1 / t) * |∫ u in (0 : ℝ)..t, elemTf u|
            ≤ (1 / t) * ((1 + Real.log (25 / 16)) * t) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = 1 + Real.log (25 / 16) := by field_simp [ht.ne']
      have heq : elemPf t = elemTf t - elemQf t := by linarith
      rw [heq]; linarith [abs_sub (elemTf t) (elemQf t)]
    have hPf_meas : Measurable elemPf := by
      unfold elemPf
      refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
      have hterm : ∀ c : ℝ, Measurable (fun t : ℝ => fareyFLt (c * t) / (c * t)) := fun c =>
        (measurable_fareyFLt.comp (measurable_const.mul measurable_id)).div
          (measurable_const.mul measurable_id)
      have hBterm : Measurable (fun t : ℝ => 2 * fareyFLt (eB * t) / (eB * t)) :=
        (measurable_const.mul (measurable_fareyFLt.comp (measurable_const.mul measurable_id))).div
          (measurable_const.mul measurable_id)
      exact (hBterm.sub (hterm eA)).sub (hterm eC)
    refine (intervalIntegrable_const (c := (2 * (1 + Real.log (25 / 16))) ^ 2)).mono_fun
      (hPf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hL] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := hP_bd t ht.1
    rw [← sq_abs (elemPf t)]
    nlinarith [abs_nonneg (elemPf t)]
  · have hL0 : L = 0 := le_antisymm (le_of_not_gt hpos) hL
    subst hL0; simp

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

/-- **Finite-horizon energy conservation for the A11 tail `fareyA11Tail K`**:
`∫ t in 0..L, fareyA11Tail K t ^ 2 = (∫ t in 0..L, fareyA11Tail_rand K t ^ 2) + L * fareyA11Tail_reg K L ^ 2`
for all `K : ℕ` and `0 < L`. -/
theorem fareyA11Tail_energy_conservation (K : ℕ) {L : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, fareyA11Tail K t ^ 2) =
      (∫ t in (0 : ℝ)..L, fareyA11Tail_rand K t ^ 2) + L * fareyA11Tail_reg K L ^ 2 := by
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
  have hcons := finite_hardy_conservation (R := fareyA11Tail K) (δ := ((K + 1 : ℕ) : ℝ) / eC) (L := L)
    hδ_pos hL (fun t ht => fareyA11Tail_eq_zero_of_le K ht.2) hR_int hR2_int
  dsimp only at hcons
  rw [hcons]
  have hP_congr : (∫ t in (0 : ℝ)..L,
        (fareyA11Tail K t - (∫ u in (0 : ℝ)..t, fareyA11Tail K u) / t) ^ 2) =
      ∫ t in (0 : ℝ)..L, fareyA11Tail_rand K t ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hL.le] at ht
    have hPeq : fareyA11Tail K t - (∫ u in (0 : ℝ)..t, fareyA11Tail K u) / t =
        fareyA11Tail_rand K t := by
      have h1 := fareyA11Tail_rand_eq_sub_avg K ht.1
      rw [h1]; ring
    rw [hPeq]
  have hQ_eq : (∫ u in (0 : ℝ)..L, fareyA11Tail K u) ^ 2 / L = L * fareyA11Tail_reg K L ^ 2 := by
    rw [fareyA11Tail_reg_eq_avg K hL]
    field_simp [hL.ne']
  rw [hP_congr, hQ_eq]

end CasuCasu.A11FiniteEnergyConservation
