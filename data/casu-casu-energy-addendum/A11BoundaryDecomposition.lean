import Mathlib
import FareyA11Transfer

/-!
# A11BoundaryDecomposition — Exact Boundary + Smoothed-Average Split for `elemTf` and `fareyA11Tail`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11Transfer`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms).

Formalizes:
- Strict prefix sum `fareyFLt v := ∑_{1 ≤ n ≤ ⌈v⌉₊, n < v} fareyF n` (vanishing for `v ≤ 1`).
- Exact Abel / integral identity `sum_fareyF_div_lt_eq`:
  `∑_{1 ≤ n ≤ ⌈y⌉₊, n < y} fareyF n / n = fareyFLt y / y + ∫ v in 0..y, fareyFLt v / v ^ 2`
  for all `0 < y`.
- Exact decomposition `elemTf Y = elemPf Y + elemQf Y` for all `0 < Y`, where `elemPf Y` is the
  boundary combination at `eA * Y`, `eB * Y`, `eC * Y`, and
  `elemQf Y = (1 / Y) * ∫ t in 0..Y, elemTf t = ∫ v in 0..(eC * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)`.
- Tail decomposition `fareyA11Tail K X = fareyA11Tail_rand K X + fareyA11Tail_reg K X`, where
  `fareyA11Tail_reg K X = (1 / X) * ∫ t in 0..X, fareyA11Tail K t` and
  `fareyA11Tail_rand K X = fareyA11Tail K X - (1 / X) * ∫ t in 0..X, fareyA11Tail K t`.
- Support and integrability lemmas for `elemTf`, `elemPf`, `elemQf`, and `fareyA11Tail`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.A11BoundaryDecomposition

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open RH.A11.Elem

private lemma intervalIntegrable_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Strict prefix sum of the multiplicative Farey kernel:
`fareyFLt v = ∑_{1 ≤ n < v} fareyF n`. Vanishes for `v ≤ 1`. -/
noncomputable def fareyFLt (v : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v), fareyF n

/-- `fareyFLt v = 0` for all `v ≤ 1`. -/
theorem fareyFLt_eq_zero_of_le_one {v : ℝ} (hv : v ≤ 1) : fareyFLt v = 0 := by
  unfold fareyFLt
  have hemp : (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v) = ∅ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hn1, _⟩ hlt
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  rw [hemp, Finset.sum_empty]

/-- For `v ≤ y`, the filter index set up to `⌈v⌉₊` agrees with the one up to `⌈y⌉₊`. -/
theorem filter_Icc_ceil_eq {v y : ℝ} (hvy : v ≤ y) :
    (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v) =
      (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < v) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    exact ⟨⟨h1, le_trans h2 (Nat.ceil_mono hvy)⟩, hlt⟩
  · rintro ⟨⟨h1, _⟩, hlt⟩
    exact ⟨⟨h1, Nat.le_of_lt (Nat.lt_ceil.mpr hlt)⟩, hlt⟩

/-- Indicator expansion of `fareyFLt v` on `v ≤ y`. -/
theorem fareyFLt_eq_sum_indicator {v y : ℝ} (hvy : v ≤ y) :
    fareyFLt v =
      ∑ n ∈ (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < y),
        fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun _ => (1 : ℝ)) v := by
  unfold fareyFLt
  rw [filter_Icc_ceil_eq hvy, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hlt_v : (n : ℝ) < v
  · have hlt_y : (n : ℝ) < y := lt_of_lt_of_le hlt_v hvy
    have hmem : v ∈ Set.Ioc (n : ℝ) y := ⟨hlt_v, hvy⟩
    simp [hlt_v, hlt_y, Set.indicator_of_mem hmem]
  · simp [hlt_v]

/-- `fareyFLt` is measurable (piecewise constant on `(m, m + 1]` for `m : ℕ`). -/
theorem measurable_fareyFLt : Measurable fareyFLt := by
  have hpw : fareyFLt = fun v : ℝ =>
      ∑' m : ℕ, (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)).indicator
        (fun _ => ∑ n ∈ Finset.Icc 1 m, fareyF n) v := by
    ext v
    by_cases hv : v ≤ 0
    · rw [fareyFLt_eq_zero_of_le_one (by linarith)]
      symm
      rw [show (fun m : ℕ => (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)).indicator
          (fun _ => ∑ n ∈ Finset.Icc 1 m, fareyF n) v) = 0 from funext fun m =>
        Set.indicator_of_notMem (fun hm => by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith [hm.1]) _]
      exact tsum_zero
    · push Not at hv
      let m0 : ℕ := ⌈v⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈v⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      have hm0_mem : v ∈ Set.Ioc (m0 : ℝ) ((m0 + 1 : ℕ) : ℝ) := by
        constructor
        · have hlt : m0 < ⌈v⌉₊ := by omega
          exact Nat.lt_ceil.mp hlt
        · have heq : m0 + 1 = ⌈v⌉₊ := by omega
          rw [heq]; exact Nat.le_ceil v
      rw [tsum_eq_single m0]
      · rw [Set.indicator_of_mem hm0_mem]
        unfold fareyFLt
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, hlt⟩
          refine ⟨h1, ?_⟩
          have : (n : ℝ) < ((m0 + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlt hm0_mem.2
          have : n < m0 + 1 := by exact_mod_cast this
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, by omega⟩, ?_⟩
          have : (n : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast h2
          linarith [hm0_mem.1]
      · intro m hm
        refine Set.indicator_of_notMem (fun hmem => hm ?_) _
        have h1 : (m : ℝ) < ((m0 + 1 : ℕ) : ℝ) := lt_of_lt_of_le hmem.1 hm0_mem.2
        have h2 : (m0 : ℝ) < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hm0_mem.1 hmem.2
        have h1' : m < m0 + 1 := by exact_mod_cast h1
        have h2' : m0 < m + 1 := by exact_mod_cast h2
        omega
  rw [hpw]
  exact Measurable.tsum fun m => measurable_const.indicator measurableSet_Ioc

/-- Helper: `IntervalIntegrable` of `(Ioc a b).indicator (fun v => 1 / v ^ 2)` on `0..y` for `a ≥ 1`. -/
private lemma intervalIntegrable_Ioc_inv_sq {a b y : ℝ} (ha : 1 ≤ a) :
    IntervalIntegrable (fun v : ℝ => (Set.Ioc a b).indicator (fun t => 1 / t ^ 2) v) volume 0 y := by
  have hmeas : Measurable (fun v : ℝ => (Set.Ioc a b).indicator (fun t => 1 / t ^ 2) v) :=
    (measurable_const.div (measurable_id.pow_const 2)).indicator measurableSet_Ioc
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one]
  by_cases hv : v ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hv, abs_of_nonneg (by positivity)]
    have hv1 : 1 ≤ v := le_trans ha hv.1.le
    rw [div_le_one (by positivity)]; nlinarith
  · rw [Set.indicator_of_notMem hv, abs_zero]; exact zero_le_one

/-- Helper: integral of `(Ioc a b).indicator (fun t => 1 / t ^ 2)` on `0..y`. -/
private lemma integral_Ioc_inv_sq {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hby : b ≤ y) :
    (∫ v in (0 : ℝ)..y, (Set.Ioc a b).indicator (fun t => 1 / t ^ 2) v) = 1 / a - 1 / b := by
  have hy0 : 0 ≤ y := le_trans ha.le (le_trans hab hby)
  rw [intervalIntegral.integral_of_le hy0]
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) y := fun v hv => ⟨lt_trans ha hv.1, le_trans hv.2 hby⟩
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub,
      ← intervalIntegral.integral_of_le hab]
  have hftc : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / v ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    have hv_ne : v ≠ 0 := (lt_of_lt_of_le ha hv.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (-( -(v ^ 2)⁻¹)) v := (hasDerivAt_inv hv_ne).fun_neg
    simpa [one_div] using h1
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun v hv =>
      pow_ne_zero 2 (lt_of_lt_of_le ha hv.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont.intervalIntegrable]
  ring

/-- `fun v => fareyFLt v / v ^ 2` is interval integrable on `0..y` for every `0 ≤ y`. -/
theorem intervalIntegrable_fareyFLt_div_sq {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun v : ℝ => fareyFLt v / v ^ 2) volume 0 y := by
  set S : Finset ℕ := (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < y)
  have heq : ∀ v ∈ Set.uIoc (0 : ℝ) y,
      fareyFLt v / v ^ 2 =
        ∑ n ∈ S, fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun t => 1 / t ^ 2) v := by
    intro v hv
    rw [Set.uIoc_of_le hy] at hv
    rw [fareyFLt_eq_sum_indicator hv.2, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hmem : v ∈ Set.Ioc (n : ℝ) y
    · simp [Set.indicator_of_mem hmem]; ring
    · simp [Set.indicator_of_notMem hmem]
  have hterm : ∀ n ∈ S, IntervalIntegrable
      (fun v : ℝ => fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun t => 1 / t ^ 2) v) volume 0 y := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, _⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
    exact (intervalIntegrable_Ioc_inv_sq hn1).const_mul _
  exact (intervalIntegrable_finset_sum' S hterm).congr (fun v hv => (heq v hv).symm)

/-- Integral of `fareyFLt v / v ^ 2` over `0..y` for `0 < y`. -/
private lemma integral_fareyFLt_div_sq_eq {y : ℝ} (hy : 0 < y) :
    (∫ v in (0 : ℝ)..y, fareyFLt v / v ^ 2) =
      (∑ n ∈ (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < y), fareyF n / (n : ℝ)) -
        fareyFLt y / y := by
  set S : Finset ℕ := (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < y)
  have hcongr : (∫ v in (0 : ℝ)..y, fareyFLt v / v ^ 2) =
      ∫ v in (0 : ℝ)..y, ∑ n ∈ S, fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun t => 1 / t ^ 2) v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hy.le] at hv
    rw [fareyFLt_eq_sum_indicator hv.2, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hmem : v ∈ Set.Ioc (n : ℝ) y
    · simp [Set.indicator_of_mem hmem]; ring
    · simp [Set.indicator_of_notMem hmem]
  have hint_term : ∀ n ∈ S, IntervalIntegrable
      (fun v : ℝ => fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun t => 1 / t ^ 2) v) volume 0 y := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, _⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
    exact (intervalIntegrable_Ioc_inv_sq hn1).const_mul _
  rw [hcongr, intervalIntegral.integral_finsetSum hint_term]
  have hterm : ∀ n ∈ S,
      (∫ v in (0 : ℝ)..y, fareyF n * (Set.Ioc (n : ℝ) y).indicator (fun t => 1 / t ^ 2) v) =
        fareyF n / (n : ℝ) - fareyF n / y := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hlt⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
    rw [intervalIntegral.integral_const_mul, integral_Ioc_inv_sq hn_pos hlt.le le_rfl]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  rfl

/-- Exact Abel / integral identity for the strict partial sum `∑_{1 ≤ n < y} fareyF n / n`:
`∑_{1 ≤ n < y} fareyF n / n = fareyFLt y / y + ∫ v in 0..y, fareyFLt v / v ^ 2` for all `0 < y`. -/
theorem sum_fareyF_div_lt_eq {y : ℝ} (hy : 0 < y) :
    (∑ n ∈ (Finset.Icc 1 ⌈y⌉₊).filter (fun n : ℕ => (n : ℝ) < y), fareyF n / (n : ℝ)) =
      fareyFLt y / y + ∫ v in (0 : ℝ)..y, fareyFLt v / v ^ 2 := by
  linarith [integral_fareyFLt_div_sq_eq hy]

/-- Boundary component of `elemTf Y` (vanishing for `Y ≤ 0`). -/
noncomputable def elemPf (Y : ℝ) : ℝ :=
  if Y ≤ 0 then 0 else
    2 * fareyFLt (eB * Y) / (eB * Y) - fareyFLt (eA * Y) / (eA * Y) - fareyFLt (eC * Y) / (eC * Y)

/-- Smoothed-average component of `elemTf Y` (vanishing for `Y ≤ 0`). -/
noncomputable def elemQf (Y : ℝ) : ℝ :=
  if Y ≤ 0 then 0 else (1 / Y) * ∫ t in (0 : ℝ)..Y, elemTf t

/-- Helper: `elemTf Y` vanishes for all `Y ≤ 1 / eC`. -/
theorem elemTf_eq_zero_of_le {Y : ℝ} (hY : Y ≤ 1 / eC) : elemTf Y = 0 := by
  by_cases hpos : 0 < Y
  · rw [elemTf_eq_finset_sum hpos]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnot : (n : ℝ) / Y ∉ Set.Ico eA eC := fun hmem => by
      have hlt : (n : ℝ) < eC * Y := (div_lt_iff₀ hpos).mp hmem.2
      have hle : eC * Y ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hY eC_pos.le
        rwa [mul_one_div_cancel eC_pos.ne'] at this
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
  · unfold elemTf
    rw [show (fun n : ℕ => if n = 0 then (0 : ℝ) else (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / Y)) = 0 from
      funext fun n => by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          have hnot : (n : ℝ) / Y ∉ Set.Ico eA eC := fun hmem => by
            have hle0 : (n : ℝ) / Y ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt hpos)
            linarith [hmem.1, eA_pos]
          rw [elemW_eq_zero_of_not_mem hnot, mul_zero]; rfl]
    exact tsum_zero

/-- Helper: integral of `1_{[α, β)}(n / t)` over `t ∈ [0, Y]` matches the `1 / v²` window integral. -/
private lemma avg_indicator_window_eq {n : ℕ} (hn : 1 ≤ n) {α β Y : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβC : β ≤ eC) (hY : 0 < Y) :
    IntervalIntegrable (fun t : ℝ => (Set.Ico α β).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) volume 0 Y ∧
    (1 / ((n : ℝ) * Y)) *
        (∫ t in (0 : ℝ)..Y, (Set.Ico α β).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) =
      ∫ v in (0 : ℝ)..(eC * Y),
        (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v *
          (Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ_pos : 0 < β := lt_trans hα hαβ
  have hαY_lt : α * Y < β * Y := mul_lt_mul_of_pos_right hαβ hY
  have hβY_le : β * Y ≤ eC * Y := mul_le_mul_of_nonneg_right hβC hY.le
  have hrew_t : ∀ t ∈ Set.Ioc (0 : ℝ) Y,
      (Set.Ico α β).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t) =
        (Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α)).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    by_cases h1 : (n : ℝ) / t ∈ Set.Ico α β
    · have h2 : t ∈ Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α) := by
        constructor
        · rw [div_lt_iff₀ hβ_pos]; have := (div_lt_iff₀ ht.1).mp h1.2; linarith
        · rw [le_div_iff₀ hα]; have := (le_div_iff₀ ht.1).mp h1.1; linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : t ∉ Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α) := fun hm => h1 ⟨by
        rw [le_div_iff₀ ht.1]; have := (le_div_iff₀ hα).mp hm.2; linarith, by
        rw [div_lt_iff₀ ht.1]; have := (div_lt_iff₀ hβ_pos).mp hm.1; linarith⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hint_ind : IntervalIntegrable
      (fun t : ℝ => (Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α)).indicator (fun _ => (1 : ℝ)) t) volume 0 Y := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one]
    by_cases hm : t ∈ Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α) <;> simp [hm]
  have hint_t : IntervalIntegrable
      (fun t : ℝ => (Set.Ico α β).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) volume 0 Y :=
    hint_ind.congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with t ht
      rw [Set.uIoc_of_le hY.le] at ht
      exact (hrew_t t ht).symm)
  refine ⟨hint_t, ?_⟩
  have hlhs_eq : (∫ t in (0 : ℝ)..Y, (Set.Ico α β).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) =
      ∫ t in (0 : ℝ)..Y, (Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α)).indicator (fun _ => (1 : ℝ)) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hY.le] at ht
    exact hrew_t t ht
  rw [hlhs_eq, intervalIntegral.integral_of_le hY.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hrhs_ae : (∫ v in (0 : ℝ)..(eC * Y),
      (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v *
        (Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v) =
      ∫ v in (0 : ℝ)..(eC * Y),
        (Set.Ioc (max (n : ℝ) (α * Y)) (β * Y)).indicator (fun w => 1 / w ^ 2) v := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnen : ∀ᵐ v ∂volume, v ≠ (n : ℝ) := by simp [ae_iff]
    have hneα : ∀ᵐ v ∂volume, v ≠ α * Y := by simp [ae_iff]
    have hneβ : ∀ᵐ v ∂volume, v ≠ β * Y := by simp [ae_iff]
    filter_upwards [hnen, hneα, hneβ] with v _ hvα hvβ hv
    rw [Set.uIoc_of_le (by positivity [eC_pos])] at hv
    by_cases hv1 : v ∈ Set.Ioc (n : ℝ) (eC * Y)
    · by_cases hv2 : v ∈ Set.Ico (α * Y) (β * Y)
      · have hv3 : v ∈ Set.Ioc (max (n : ℝ) (α * Y)) (β * Y) :=
          ⟨max_lt hv1.1 (lt_of_le_of_ne hv2.1 (Ne.symm hvα)), hv2.2.le⟩
        simp [Set.indicator_of_mem hv1, Set.indicator_of_mem hv2, Set.indicator_of_mem hv3]
      · have hv3 : v ∉ Set.Ioc (max (n : ℝ) (α * Y)) (β * Y) := fun h =>
          hv2 ⟨le_trans (le_max_right _ _) h.1.le, lt_of_le_of_ne h.2 hvβ⟩
        simp [Set.indicator_of_mem hv1, Set.indicator_of_notMem hv2, Set.indicator_of_notMem hv3]
    · have hv3 : v ∉ Set.Ioc (max (n : ℝ) (α * Y)) (β * Y) := fun h =>
        hv1 ⟨lt_of_le_of_lt (le_max_left _ _) h.1, le_trans h.2 hβY_le⟩
      simp [Set.indicator_of_notMem hv1, Set.indicator_of_notMem hv3]
  rw [hrhs_ae]
  by_cases h1 : β * Y ≤ (n : ℝ)
  · have h_inter : Set.Ioc (0 : ℝ) Y ∩ Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht hlo _
      have : Y ≤ (n : ℝ) / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
      linarith
    have h_empty : Set.Ioc (max (n : ℝ) (α * Y)) (β * Y) = ∅ :=
      Set.Ioc_eq_empty_of_le (le_trans h1 (le_max_left _ _))
    rw [h_inter, h_empty]; simp
  · push Not at h1
    have hmax_lt : max (n : ℝ) (α * Y) < β * Y := max_lt h1 hαY_lt
    have hmax_pos : 0 < max (n : ℝ) (α * Y) := lt_of_lt_of_le hn_pos (le_max_left _ _)
    rw [integral_Ioc_inv_sq hmax_pos hmax_lt.le hβY_le]
    have h_inter : Set.Ioc (0 : ℝ) Y ∩ Set.Ioc ((n : ℝ) / β) ((n : ℝ) / α) =
        Set.Ioc ((n : ℝ) / β) (min Y ((n : ℝ) / α)) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨_, hY'⟩, ⟨hlo, hhi⟩⟩; exact ⟨hlo, hY', hhi⟩
      · rintro ⟨hlo, hY', hhi⟩; exact ⟨⟨lt_trans (div_pos hn_pos hβ_pos) hlo, hY'⟩, ⟨hlo, hhi⟩⟩
    have hlo_lt_hi : (n : ℝ) / β ≤ min Y ((n : ℝ) / α) := by
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hβ_pos]; linarith
      · exact div_le_div_of_nonneg_left hn_pos.le hα hαβ.le
    rw [h_inter, Real.volume_real_Ioc_of_le hlo_lt_hi]
    by_cases h2 : α * Y ≤ (n : ℝ)
    · have hmin_eq : min Y ((n : ℝ) / α) = Y := min_eq_left ((le_div_iff₀ hα).mpr (by linarith))
      have hmax_eq : max (n : ℝ) (α * Y) = (n : ℝ) := max_eq_left h2
      rw [hmin_eq, hmax_eq]; field_simp [hn_pos.ne', hY.ne', hβ_pos.ne']
    · push Not at h2
      have hmin_eq : min Y ((n : ℝ) / α) = (n : ℝ) / α := min_eq_right ((div_le_iff₀ hα).mpr (by linarith))
      have hmax_eq : max (n : ℝ) (α * Y) = α * Y := max_eq_right h2.le
      rw [hmin_eq, hmax_eq]; field_simp [hn_pos.ne', hY.ne', hα.ne', hβ_pos.ne']

/-- Helper: interval integrability of `elemTf` on `0..Y` for any `0 ≤ Y`. -/
theorem intervalIntegrable_elemTf {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable elemTf volume 0 Y := by
  by_cases hpos : 0 < Y
  · set N := ⌊eC * Y⌋₊
    have hrew : ∀ t ∈ Set.Ioc (0 : ℝ) Y,
        elemTf t = ∑ n ∈ Finset.Icc 1 N,
          (fareyF n / (n : ℝ)) *
            ((Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t) -
             (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) := by
      intro t ht
      rw [elemTf_eq_finset_sum ht.1]
      have hsub : Finset.Icc 1 ⌊eC * t⌋₊ ⊆ Finset.Icc 1 N := fun n hn =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
          le_trans (Finset.mem_Icc.mp hn).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 eC_pos.le))⟩
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n _ => by unfold elemW; rfl
      · intro n hn hnot
        have hgt : ⌊eC * t⌋₊ < n := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          have := (Finset.mem_Icc.mp hn).1; omega
        have hnm : (n : ℝ) / t ∉ Set.Ico eA eC := fun hmem => by
          have hle : n ≤ ⌊eC * t⌋₊ := Nat.le_floor ((div_lt_iff₀ ht.1).mp hmem.2).le
          omega
        change (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / t) = 0
        rw [elemW_eq_zero_of_not_mem hnm, mul_zero]
    have hterm : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
        (fun t : ℝ => (fareyF n / (n : ℝ)) *
          ((Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t) -
           (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t))) volume 0 Y := fun n hn => by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have h1 := (avg_indicator_window_eq hn1 eA_pos elem_order.2.1 elem_order.2.2.1.le hpos).1
      have h2 := (avg_indicator_window_eq hn1 eB_pos elem_order.2.2.1 le_rfl hpos).1
      exact (h1.sub h2).const_mul _
    exact (intervalIntegrable_finset_sum' (Finset.Icc 1 N) hterm).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with t ht
      rw [Set.uIoc_of_le hY] at ht
      exact (hrew t ht).symm)
  · have hY0 : Y = 0 := le_antisymm (le_of_not_gt hpos) hY
    subst hY0; simp

/-- Integral representation of `elemQf Y` for all `0 < Y`:
`elemQf Y = ∫ v in 0..(eC * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)`. -/
theorem elemQf_eq_integral_fareyFLt {Y : ℝ} (hY : 0 < Y) :
    elemQf Y = ∫ v in (0 : ℝ)..(eC * Y), (fareyFLt v / v ^ 2) * elemW (v / Y) := by
  unfold elemQf
  rw [ite_eq_right (not_le_of_gt hY)]
  set N := ⌊eC * Y⌋₊
  have hrew_t : ∀ t ∈ Set.Ioc (0 : ℝ) Y,
      elemTf t = ∑ n ∈ Finset.Icc 1 N,
        (fareyF n / (n : ℝ)) *
          ((Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t) -
           (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) := by
    intro t ht
    rw [elemTf_eq_finset_sum ht.1]
    have hsub : Finset.Icc 1 ⌊eC * t⌋₊ ⊆ Finset.Icc 1 N := fun n hn =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        le_trans (Finset.mem_Icc.mp hn).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 eC_pos.le))⟩
    symm
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => by unfold elemW; rfl
    · intro n hn hnot
      have hgt : ⌊eC * t⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        have := (Finset.mem_Icc.mp hn).1; omega
      have hnm : (n : ℝ) / t ∉ Set.Ico eA eC := fun hmem => by
        have hle : n ≤ ⌊eC * t⌋₊ := Nat.le_floor ((div_lt_iff₀ ht.1).mp hmem.2).le
        omega
      change (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / t) = 0
      rw [elemW_eq_zero_of_not_mem hnm, mul_zero]
  have hint_AB : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun t : ℝ => (Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) volume 0 Y :=
    fun n hn => (avg_indicator_window_eq (Finset.mem_Icc.mp hn).1 eA_pos elem_order.2.1 elem_order.2.2.1.le hY).1
  have hint_BC : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun t : ℝ => (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) volume 0 Y :=
    fun n hn => (avg_indicator_window_eq (Finset.mem_Icc.mp hn).1 eB_pos elem_order.2.2.1 le_rfl hY).1
  have hlhs :
      (1 / Y) * (∫ t in (0 : ℝ)..Y, elemTf t) =
      ∑ n ∈ Finset.Icc 1 N, fareyF n *
        (∫ v in (0 : ℝ)..(eC * Y),
          (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v * elemW (v / Y)) := by
    have hcongr_t : (∫ t in (0 : ℝ)..Y, elemTf t) =
        ∫ t in (0 : ℝ)..Y, ∑ n ∈ Finset.Icc 1 N,
          (fareyF n / (n : ℝ)) *
            ((Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t) -
             (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hY.le] at ht
      exact hrew_t t ht
    rw [hcongr_t,
        intervalIntegral.integral_finsetSum (fun n hn => ((hint_AB n hn).sub (hint_BC n hn)).const_mul _),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hAB := (avg_indicator_window_eq hn1 eA_pos elem_order.2.1 elem_order.2.2.1.le hY).2
    have hBC := (avg_indicator_window_eq hn1 eB_pos elem_order.2.2.1 le_rfl hY).2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint_AB n hn) (hint_BC n hn)]
    have halg : (1 / Y) * ((fareyF n / (n : ℝ)) *
          ((∫ t in (0 : ℝ)..Y, (Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) -
           (∫ t in (0 : ℝ)..Y, (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)))) =
        fareyF n *
          ((1 / ((n : ℝ) * Y)) * (∫ t in (0 : ℝ)..Y, (Set.Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t)) -
           (1 / ((n : ℝ) * Y)) * (∫ t in (0 : ℝ)..Y, (Set.Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) / t))) := by
      ring
    rw [halg, hAB, hBC]
    congr 1
    have hi_w : ∀ {α β : ℝ},
        IntervalIntegrable (fun v : ℝ =>
          (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v *
            (Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v) volume 0 (eC * Y) := by
      intro α β
      have hmeas : Measurable (fun v : ℝ =>
          (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v *
            (Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v) :=
        ((measurable_const.div (measurable_id.pow_const 2)).indicator measurableSet_Ioc).mul
          (measurable_const.indicator measurableSet_Ico)
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, abs_mul]
      have h1 : |(Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v| ≤ 1 := by
        by_cases hv : v ∈ Set.Ioc (n : ℝ) (eC * Y)
        · rw [Set.indicator_of_mem hv, abs_of_nonneg (by positivity)]
          have : (1 : ℝ) ≤ v := le_trans (by exact_mod_cast hn1) hv.1.le
          rw [div_le_one (by positivity)]; nlinarith
        · rw [Set.indicator_of_notMem hv, abs_zero]; exact zero_le_one
      have h2 : |(Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v| ≤ 1 := by
        by_cases hv : v ∈ Set.Ico (α * Y) (β * Y) <;> simp [hv]
      nlinarith [abs_nonneg ((Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v),
                 abs_nonneg ((Set.Ico (α * Y) (β * Y)).indicator (fun _ => (1 : ℝ)) v)]
    rw [← intervalIntegral.integral_sub (hi_w (α := eA) (β := eB)) (hi_w (α := eB) (β := eC))]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← mul_sub]
    congr 1
    unfold elemW
    have hiff : ∀ {α β : ℝ}, v / Y ∈ Set.Ico α β ↔ v ∈ Set.Ico (α * Y) (β * Y) := fun {α β} =>
      ⟨fun h => ⟨(le_div_iff₀ hY).mp h.1, (div_lt_iff₀ hY).mp h.2⟩,
       fun h => ⟨(le_div_iff₀ hY).mpr h.1, (div_lt_iff₀ hY).mpr h.2⟩⟩
    by_cases h1 : v ∈ Set.Ico (eA * Y) (eB * Y)
    · have h2 : v ∉ Set.Ico (eB * Y) (eC * Y) := fun h => not_lt_of_ge h.1 h1.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_mem (hiff.mpr h1), Set.indicator_of_notMem (mt hiff.mp h2)]
    · by_cases h2 : v ∈ Set.Ico (eB * Y) (eC * Y)
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
              Set.indicator_of_notMem (mt hiff.mp h1), Set.indicator_of_mem (hiff.mpr h2)]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (mt hiff.mp h1), Set.indicator_of_notMem (mt hiff.mp h2)]
  rw [hlhs]
  have hint_v : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun v : ℝ => fareyF n *
        ((Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v * elemW (v / Y))) volume 0 (eC * Y) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hmeas : Measurable (fun v : ℝ =>
        fareyF n * ((Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v * elemW (v / Y))) :=
      measurable_const.mul (((measurable_const.div (measurable_id.pow_const 2)).indicator measurableSet_Ioc).mul
        (elemW_measurable.comp (measurable_id.div_const Y)))
    refine (intervalIntegrable_const (c := |fareyF n|)).mono_fun hmeas.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_mul]
    have h1 : |(Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v| ≤ 1 := by
      by_cases hv : v ∈ Set.Ioc (n : ℝ) (eC * Y)
      · rw [Set.indicator_of_mem hv, abs_of_nonneg (by positivity)]
        have : (1 : ℝ) ≤ v := le_trans hn1 hv.1.le
        rw [div_le_one (by positivity)]; nlinarith
      · rw [Set.indicator_of_notMem hv, abs_zero]; exact zero_le_one
    have h2 : |elemW (v / Y)| ≤ 1 := elemW_abs_le_one _
    calc |fareyF n| * (|(Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v| * |elemW (v / Y)|)
        ≤ |fareyF n| * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = |fareyF n| := by ring
  have hpush : (∑ n ∈ Finset.Icc 1 N, fareyF n *
        ∫ v in (0 : ℝ)..(eC * Y),
          (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v * elemW (v / Y)) =
      ∫ v in (0 : ℝ)..(eC * Y), ∑ n ∈ Finset.Icc 1 N,
        fareyF n * ((Set.Ioc (n : ℝ) (eC * Y)).indicator (fun w => 1 / w ^ 2) v * elemW (v / Y)) := by
    rw [intervalIntegral.integral_finsetSum hint_v]
    refine Finset.sum_congr rfl fun n _ => (intervalIntegral.integral_const_mul _ _).symm
  rw [hpush]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with v hv
  rw [Set.uIoc_of_le (by positivity [eC_pos])] at hv
  set S : Finset ℕ := (Finset.Icc 1 ⌈eC * Y⌉₊).filter (fun n : ℕ => (n : ℝ) < eC * Y)
  have hsub : S ⊆ Finset.Icc 1 N := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hlt⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, Nat.le_floor hlt.le⟩
  rw [fareyFLt_eq_sum_indicator hv.2, Finset.sum_div, Finset.sum_mul]
  have hsub_eq : (∑ n ∈ S, fareyF n * (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun _ => (1 : ℝ)) v / v ^ 2 * elemW (v / Y)) =
      ∑ n ∈ Finset.Icc 1 N, fareyF n * (Set.Ioc (n : ℝ) (eC * Y)).indicator (fun _ => (1 : ℝ)) v / v ^ 2 * elemW (v / Y) := by
    refine Finset.sum_subset hsub fun n hn hnot => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hge : eC * Y ≤ (n : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_lt (Nat.lt_ceil.mpr hlt)⟩, hlt⟩)
    have hnotmem : v ∉ Set.Ioc (n : ℝ) (eC * Y) := fun hm => by linarith [hm.1, hv.2]
    simp [Set.indicator_of_notMem hnotmem]
  rw [hsub_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hmem : v ∈ Set.Ioc (n : ℝ) (eC * Y)
  · simp [Set.indicator_of_mem hmem]; ring
  · simp [Set.indicator_of_notMem hmem]

/-- Exact boundary + smoothed-average decomposition for `elemTf Y` (`0 < Y`):
`elemTf Y = elemPf Y + elemQf Y`. -/
theorem elemTf_eq_elemPf_add_elemQf {Y : ℝ} (hY : 0 < Y) :
    elemTf Y = elemPf Y + elemQf Y := by
  have hAB : eA * Y < eB * Y := mul_lt_mul_of_pos_right elem_order.2.1 hY
  have hBC : eB * Y < eC * Y := mul_lt_mul_of_pos_right elem_order.2.2.1 hY
  have hApos : 0 < eA * Y := mul_pos eA_pos hY
  have hBpos : 0 < eB * Y := mul_pos eB_pos hY
  have hCpos : 0 < eC * Y := mul_pos eC_pos hY
  have hsum_eq : ∀ {α : ℝ}, α ≤ eC →
      (∑ n ∈ (Finset.Icc 1 ⌊eC * Y⌋₊).filter (fun n : ℕ => (n : ℝ) < α * Y), fareyF n / (n : ℝ)) =
      (∑ n ∈ (Finset.Icc 1 ⌈α * Y⌉₊).filter (fun n : ℕ => (n : ℝ) < α * Y), fareyF n / (n : ℝ)) := by
    intro α hαC
    congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hlt⟩
      exact ⟨⟨h1, Nat.le_of_lt (Nat.lt_ceil.mpr hlt)⟩, hlt⟩
    · rintro ⟨⟨h1, _⟩, hlt⟩
      exact ⟨⟨h1, Nat.le_floor (le_trans hlt.le (mul_le_mul_of_nonneg_right hαC hY.le))⟩, hlt⟩
  have htf_split : elemTf Y =
      2 * (∑ n ∈ (Finset.Icc 1 ⌈eB * Y⌉₊).filter (fun n : ℕ => (n : ℝ) < eB * Y), fareyF n / (n : ℝ)) -
      (∑ n ∈ (Finset.Icc 1 ⌈eA * Y⌉₊).filter (fun n : ℕ => (n : ℝ) < eA * Y), fareyF n / (n : ℝ)) -
      (∑ n ∈ (Finset.Icc 1 ⌈eC * Y⌉₊).filter (fun n : ℕ => (n : ℝ) < eC * Y), fareyF n / (n : ℝ)) := by
    rw [elemTf_eq_finset_sum hY,
        ← hsum_eq elem_order.2.2.1.le,
        ← hsum_eq (le_trans elem_order.2.1.le elem_order.2.2.1.le),
        ← hsum_eq le_rfl]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold elemW
    have hiff : ∀ {α β : ℝ}, (n : ℝ) / Y ∈ Set.Ico α β ↔ α * Y ≤ (n : ℝ) ∧ (n : ℝ) < β * Y :=
      fun {α β} => ⟨fun h => ⟨(le_div_iff₀ hY).mp h.1, (div_lt_iff₀ hY).mp h.2⟩,
                    fun h => ⟨(le_div_iff₀ hY).mpr h.1, (div_lt_iff₀ hY).mpr h.2⟩⟩
    by_cases hA : (n : ℝ) < eA * Y
    · have hB : (n : ℝ) < eB * Y := lt_trans hA hAB
      have hC : (n : ℝ) < eC * Y := lt_trans hB hBC
      have h1 : (n : ℝ) / Y ∉ Set.Ico eA eB := fun h => by linarith [(hiff.mp h).1]
      have h2 : (n : ℝ) / Y ∉ Set.Ico eB eC := fun h => by linarith [(hiff.mp h).1]
      simp [hA, hB, hC, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; ring
    · by_cases hB : (n : ℝ) < eB * Y
      · have hC : (n : ℝ) < eC * Y := lt_trans hB hBC
        have h1 : (n : ℝ) / Y ∈ Set.Ico eA eB := hiff.mpr ⟨le_of_not_gt hA, hB⟩
        have h2 : (n : ℝ) / Y ∉ Set.Ico eB eC := fun h => by linarith [(hiff.mp h).1]
        simp [hA, hB, hC, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; ring
      · by_cases hC : (n : ℝ) < eC * Y
        · have h1 : (n : ℝ) / Y ∉ Set.Ico eA eB := fun h => hB (hiff.mp h).2
          have h2 : (n : ℝ) / Y ∈ Set.Ico eB eC := hiff.mpr ⟨le_of_not_gt hB, hC⟩
          simp [hA, hB, hC, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
        · have h1 : (n : ℝ) / Y ∉ Set.Ico eA eB := fun h => hB (hiff.mp h).2
          have h2 : (n : ℝ) / Y ∉ Set.Ico eB eC := fun h => hC (hiff.mp h).2
          simp [hA, hB, hC, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [htf_split, sum_fareyF_div_lt_eq hBpos, sum_fareyF_div_lt_eq hApos, sum_fareyF_div_lt_eq hCpos,
      elemQf_eq_integral_fareyFLt hY]
  unfold elemPf
  rw [ite_eq_right (not_le_of_gt hY)]
  have hi_0C : IntervalIntegrable (fun v : ℝ => fareyFLt v / v ^ 2) volume 0 (eC * Y) :=
    intervalIntegrable_fareyFLt_div_sq hCpos.le
  have hi_0A := hi_0C.mono_set (by
    rw [Set.uIcc_of_le hApos.le, Set.uIcc_of_le hCpos.le]
    intro v hv; exact ⟨hv.1, le_trans hv.2 (le_trans hAB.le hBC.le)⟩)
  have hi_AB := hi_0C.mono_set (by
    rw [Set.uIcc_of_le hAB.le, Set.uIcc_of_le hCpos.le]
    intro v hv; exact ⟨le_trans hApos.le hv.1, le_trans hv.2 hBC.le⟩)
  have hi_BC := hi_0C.mono_set (by
    rw [Set.uIcc_of_le hBC.le, Set.uIcc_of_le hCpos.le]
    intro v hv; exact ⟨le_trans (le_trans hApos.le hAB.le) hv.1, hv.2⟩)
  have hsplit_B : (∫ v in (0 : ℝ)..(eB * Y), fareyFLt v / v ^ 2) =
      (∫ v in (0 : ℝ)..(eA * Y), fareyFLt v / v ^ 2) +
      (∫ v in (eA * Y)..(eB * Y), fareyFLt v / v ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_0A hi_AB).symm
  have hsplit_C : (∫ v in (0 : ℝ)..(eC * Y), fareyFLt v / v ^ 2) =
      (∫ v in (0 : ℝ)..(eA * Y), fareyFLt v / v ^ 2) +
      (∫ v in (eA * Y)..(eB * Y), fareyFLt v / v ^ 2) +
      (∫ v in (eB * Y)..(eC * Y), fareyFLt v / v ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_0A.trans hi_AB) hi_BC, hsplit_B]
  have hW_int : (∫ v in (0 : ℝ)..(eC * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)) =
      (∫ v in (eA * Y)..(eB * Y), fareyFLt v / v ^ 2) -
      (∫ v in (eB * Y)..(eC * Y), fareyFLt v / v ^ 2) := by
    have hi_w : IntervalIntegrable (fun v : ℝ => (fareyFLt v / v ^ 2) * elemW (v / Y)) volume 0 (eC * Y) :=
      hi_0C.mono_fun (by
        have hm := (measurable_fareyFLt.div (measurable_id.pow_const 2)).mul
          (elemW_measurable.comp (measurable_id.div_const Y))
        exact hm.aestronglyMeasurable) (by
        filter_upwards with v
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (elemW_abs_le_one _))
    have h0A := hi_w.mono_set (by
      rw [Set.uIcc_of_le hApos.le, Set.uIcc_of_le hCpos.le]
      intro v hv; exact ⟨hv.1, le_trans hv.2 (le_trans hAB.le hBC.le)⟩)
    have hAB' := hi_w.mono_set (by
      rw [Set.uIcc_of_le hAB.le, Set.uIcc_of_le hCpos.le]
      intro v hv; exact ⟨le_trans hApos.le hv.1, le_trans hv.2 hBC.le⟩)
    have hBC' := hi_w.mono_set (by
      rw [Set.uIcc_of_le hBC.le, Set.uIcc_of_le hCpos.le]
      intro v hv; exact ⟨le_trans (le_trans hApos.le hAB.le) hv.1, hv.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h0A.trans hAB') hBC',
        ← intervalIntegral.integral_add_adjacent_intervals h0A hAB']
    have hz : (∫ v in (0 : ℝ)..(eA * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)) = 0 := by
      have hcon : (∫ v in (0 : ℝ)..(eA * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)) =
          ∫ _v in (0 : ℝ)..(eA * Y), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ v ∂volume, v ≠ eA * Y := by simp [ae_iff]
        filter_upwards [hne] with v hvne hv
        rw [Set.uIoc_of_le hApos.le] at hv
        have hnot : v / Y ∉ Set.Ico eA eC := fun h => by
          have : eA * Y ≤ v := (le_div_iff₀ hY).mp h.1
          exact hvne (le_antisymm hv.2 this)
        rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    have h1 : (∫ v in (eA * Y)..(eB * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)) =
        ∫ v in (eA * Y)..(eB * Y), fareyFLt v / v ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ v ∂volume, v ≠ eB * Y := by simp [ae_iff]
      filter_upwards [hne] with v hvne hv
      rw [Set.uIoc_of_le hAB.le] at hv
      have hm1 : v / Y ∈ Set.Ico eA eB :=
        ⟨(le_div_iff₀ hY).mpr hv.1.le, (div_lt_iff₀ hY).mpr (lt_of_le_of_ne hv.2 hvne)⟩
      have hm2 : v / Y ∉ Set.Ico eB eC := fun h => not_lt_of_ge h.1 hm1.2
      unfold elemW; simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
    have h2 : (∫ v in (eB * Y)..(eC * Y), (fareyFLt v / v ^ 2) * elemW (v / Y)) =
        -(∫ v in (eB * Y)..(eC * Y), fareyFLt v / v ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ v ∂volume, v ≠ eC * Y := by simp [ae_iff]
      filter_upwards [hne] with v hvne hv
      rw [Set.uIoc_of_le hBC.le] at hv
      have hm2 : v / Y ∈ Set.Ico eB eC :=
        ⟨(le_div_iff₀ hY).mpr hv.1.le, (div_lt_iff₀ hY).mpr (lt_of_le_of_ne hv.2 hvne)⟩
      have hm1 : v / Y ∉ Set.Ico eA eB := fun h => not_lt_of_ge hm2.1 h.2
      unfold elemW; simp [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
    rw [hz, h1, h2]; ring
  rw [hW_int, hsplit_B, hsplit_C]
  ring

/-- Boundary (high-frequency) part of the A11 tail `fareyA11Tail K X`. -/
noncomputable def fareyA11Tail_rand (K : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))

/-- Regular (smoothed-average) part of the A11 tail `fareyA11Tail K X`. -/
noncomputable def fareyA11Tail_reg (K : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemQf (X / (k : ℝ))

/-- Exact decomposition of the A11 tail into boundary and regular parts (`0 < X`). -/
theorem fareyA11Tail_eq_rand_add_reg (K : ℕ) {X : ℝ} (hX : 0 < X) :
    fareyA11Tail K X = fareyA11Tail_rand K X + fareyA11Tail_reg K X := by
  unfold fareyA11Tail fareyA11Tail_rand fareyA11Tail_reg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    exact_mod_cast this
  rw [elemTf_eq_elemPf_add_elemQf (div_pos hX hk_pos), mul_add]

/-- For `t ≤ X`, `fareyA11Tail K t` can be summed up to the fixed upper limit `⌊eC * X⌋₊`. -/
theorem fareyA11Tail_eq_sum_upper (K : ℕ) {t X : ℝ} (htX : t ≤ X) :
    fareyA11Tail K t =
      ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ)) := by
  unfold fareyA11Tail
  have hsub : Finset.Ioc K ⌊eC * t⌋₊ ⊆ Finset.Ioc K ⌊eC * X⌋₊ := fun k hk =>
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,
      le_trans (Finset.mem_Ioc.mp hk).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left htX eC_pos.le))⟩
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  have hk_gt : ⌊eC * t⌋₊ < k := by
    simp only [Finset.mem_Ioc, not_and_or, not_le] at hnot
    have := (Finset.mem_Ioc.mp hk).1; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    exact_mod_cast this
  have htk : t / (k : ℝ) ≤ 1 / eC := by
    have h1 : eC * t < (k : ℝ) := Nat.lt_of_floor_lt hk_gt
    rw [div_le_div_iff₀ hk_pos eC_pos]
    linarith
  rw [elemTf_eq_zero_of_le htk, mul_zero]

/-- `fareyA11Tail K` vanishes for all `t ≤ ((K + 1 : ℕ) : ℝ) / eC`. -/
theorem fareyA11Tail_eq_zero_of_le (K : ℕ) {t : ℝ} (ht : t ≤ ((K + 1 : ℕ) : ℝ) / eC) :
    fareyA11Tail K t = 0 := by
  unfold fareyA11Tail
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 : K + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htk : t / (k : ℝ) ≤ 1 / eC := by
    have h1 : t * eC ≤ ((K + 1 : ℕ) : ℝ) := (le_div_iff₀ eC_pos).mp ht
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [div_le_div_iff₀ hk_pos eC_pos]
    linarith
  rw [elemTf_eq_zero_of_le htk, mul_zero]

/-- Helper: `IntervalIntegrable` of `fun t => elemTf (t / c)` on `0..X` for `0 < c`, `0 ≤ X`. -/
private lemma intervalIntegrable_elemTf_div {c X : ℝ} (hc : 0 < c) (hX : 0 ≤ X) :
    IntervalIntegrable (fun t : ℝ => elemTf (t / c)) volume 0 X := by
  have hi : IntervalIntegrable elemTf volume (0 * c⁻¹) (X * c⁻¹) := by
    rw [zero_mul]; exact intervalIntegrable_elemTf (by positivity)
  have hcomp := hi.comp_mul_right (c := c⁻¹)
  rw [zero_mul, zero_div, mul_div_cancel_right₀ X (inv_ne_zero hc.ne')] at hcomp
  simpa [div_eq_mul_inv] using hcomp

/-- Interval integrability of `fareyA11Tail K` on `0..X` for every `0 ≤ X`. -/
theorem intervalIntegrable_fareyA11Tail (K : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fareyA11Tail K) volume 0 X := by
  have hterm : ∀ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
      IntervalIntegrable (fun t : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ))) volume 0 X := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      exact_mod_cast this
    exact (intervalIntegrable_elemTf_div hk_pos hX).const_mul ((μ k : ℝ) / (k : ℝ) ^ 2)
  exact (intervalIntegrable_finset_sum' _ hterm).congr fun t ht => by
    rw [Set.uIoc_of_le hX] at ht
    exact (fareyA11Tail_eq_sum_upper K ht.2).symm

/-- Exact average identity for the regular tail part (`0 < X`):
`fareyA11Tail_reg K X = (1 / X) * ∫ t in 0..X, fareyA11Tail K t`. -/
theorem fareyA11Tail_reg_eq_avg (K : ℕ) {X : ℝ} (hX : 0 < X) :
    fareyA11Tail_reg K X = (1 / X) * ∫ t in (0 : ℝ)..X, fareyA11Tail K t := by
  have hcongr : (∫ t in (0 : ℝ)..X, fareyA11Tail K t) =
      ∫ t in (0 : ℝ)..X, ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
        ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hX.le] at ht
    exact fareyA11Tail_eq_sum_upper K ht.2
  have hterm_int : ∀ k ∈ Finset.Ioc K ⌊eC * X⌋₊,
      IntervalIntegrable (fun t : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ))) volume 0 X := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      exact_mod_cast this
    exact (intervalIntegrable_elemTf_div hk_pos hX.le).const_mul ((μ k : ℝ) / (k : ℝ) ^ 2)
  rw [hcongr, intervalIntegral.integral_finsetSum hterm_int, Finset.mul_sum]
  unfold fareyA11Tail_reg
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    exact_mod_cast this
  rw [intervalIntegral.integral_const_mul]
  have hsub : (∫ t in (0 : ℝ)..X, elemTf (t / (k : ℝ))) =
      (k : ℝ) * ∫ s in (0 : ℝ)..(X / (k : ℝ)), elemTf s := by
    have := intervalIntegral.integral_comp_div (f := elemTf) (a := (0 : ℝ)) (b := X) hk_pos.ne'
    simpa [smul_eq_mul] using this
  rw [hsub]
  unfold elemQf
  rw [ite_eq_right (not_le_of_gt (div_pos hX hk_pos))]
  field_simp [hX.ne', hk_pos.ne']

/-- Exact residual identity for the boundary tail part (`0 < X`):
`fareyA11Tail_rand K X = fareyA11Tail K X - (1 / X) * ∫ t in 0..X, fareyA11Tail K t`. -/
theorem fareyA11Tail_rand_eq_sub_avg (K : ℕ) {X : ℝ} (hX : 0 < X) :
    fareyA11Tail_rand K X = fareyA11Tail K X - (1 / X) * ∫ t in (0 : ℝ)..X, fareyA11Tail K t := by
  linarith [fareyA11Tail_eq_rand_add_reg K hX, fareyA11Tail_reg_eq_avg K hX]

end CasuCasu.A11BoundaryDecomposition
