import Mathlib
import FareyA11Transfer
import FareyCriticalEnergyDivergence

/-!
# FareyA11MellinObstruction — Mellin Transform & Critical-Strip `L²` Divergence of `elemTf`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11Transfer`
+ `FareyCriticalEnergyDivergence` (and transitive dependencies `ElementaryMellinKernel`,
`FareyScaleDecomposition`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- `mellinElemW s = (2 * eB^s - eA^s - eC^s) / s`, its factorization
  `mellinElemW_factor`: `-(eA^s / s) * (1 - (5/4)^s)^2`, equality with `elemMellinClosed`,
  and nonvanishing `mellinElemW_ne_zero_of_re_ne_zero` for `s.re ≠ 0`.
- Measurability, compact-low-end support (`elemTf x = 0` for `x ≤ 1 / eC`), and exact
  identity `elemTf x = elemW (1 / x)` on `(0, 1]`.
- Exact Mellin transform identity `mellin_elemTf_eq_mellinElemW_mul_zeta`:
  for `0 < s.re`,
  `∫ x in Ioi 0, (elemTf x : ℂ) * x^(-s-1) = mellinElemW s * (ζ(s + 2) / ζ(s + 1))`.
- Sharp AM–GM Cauchy–Schwarz bound on `∫_{Ioi 1} (elemTf x : ℂ) * x^(-s-1) dx` for
  `-1/2 < s.re`, holomorphicity, and analytic continuation to `{-1/2 < s.re, s ≠ 0}`.
- Critical-strip `L²` obstruction from any zero `ρ` with `1/2 ≤ ρ.re < 1, ζ(ρ) = 0`:
  `not_integrableOn_elemTf_sq_of_nontrivial_zero` and
  `tendsto_integral_elemTf_sq_atTop_of_nontrivial_zero`.
-/

open scoped BigOperators
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.FareyA11MellinObstruction

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyCriticalEnergyDivergence
open RH.A11.Elem

/-- Mellin transform of the elementary A11 window `elemW`:
`M_{W_*}(s) = (2 * eB^s - eA^s - eC^s) / s`. -/
noncomputable def mellinElemW (s : ℂ) : ℂ :=
  (2 * (eB : ℂ) ^ s - (eA : ℂ) ^ s - (eC : ℂ) ^ s) / s

/-- Exact factorization of `mellinElemW s` for `s ≠ 0`:
`mellinElemW s = -(eA^s / s) * (1 - (5/4)^s)^2`. -/
theorem mellinElemW_factor {s : ℂ} (hs : s ≠ 0) :
    mellinElemW s = -((eA : ℂ) ^ s / s) * (1 - ((5 / 4 : ℂ)) ^ s) ^ 2 := by
  unfold mellinElemW
  have hq : (eQ : ℂ) = (5 / 4 : ℂ) := by unfold eQ; push_cast; norm_num
  have hB : (eB : ℂ) ^ s = (eA : ℂ) ^ s * (5 / 4 : ℂ) ^ s := by
    rw [elem_ratios.2.2.1, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg eA_pos.le (by linarith [eQ_gt_one]), hq]
  have hC : (eC : ℂ) ^ s = (eA : ℂ) ^ s * ((5 / 4 : ℂ) ^ s) ^ 2 := by
    rw [elem_ratios.2.2.2, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg eA_pos.le (by positivity : 0 ≤ eQ ^ 2)]
    congr 1
    have hq_pos : 0 < eQ := by linarith [eQ_gt_one]
    rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq_pos.le hq_pos.le,
        hq, pow_two]
  rw [hB, hC]
  field_simp [hs]
  ring

/-- Agreement with `RH.A11.Elem.elemMellinClosed` for `s ≠ 0`. -/
theorem mellinElemW_eq_closed {s : ℂ} (hs : s ≠ 0) :
    mellinElemW s = elemMellinClosed s := by
  rw [mellinElemW_factor hs]
  unfold elemMellinClosed
  simp only [hs, ↓reduceIte]
  have hq : (eQ : ℂ) = (5 / 4 : ℂ) := by unfold eQ; push_cast; norm_num
  rw [hq]
  ring

/-- Nonvanishing of `mellinElemW s` off the imaginary axis (`s.re ≠ 0`). -/
theorem mellinElemW_ne_zero_of_re_ne_zero {s : ℂ} (hs : s.re ≠ 0) :
    mellinElemW s ≠ 0 := by
  have hs_ne : s ≠ 0 := by rintro rfl; exact hs rfl
  rw [mellinElemW_eq_closed hs_ne]
  exact elemMellinClosed_ne_zero_of_re_ne_zero hs

/-- Helper: `elemTf x = 0` for all `x ≤ 1 / eC`. -/
theorem elemTf_eq_zero_of_le {x : ℝ} (hx : x ≤ 1 / eC) : elemTf x = 0 := by
  unfold elemTf
  have hzero : (fun n : ℕ => if n = 0 then (0 : ℝ) else (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / x)) =
      fun _ => 0 := by
    ext n
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnot : (n : ℝ) / x ∉ Set.Ico eA eC := by
        intro hmem
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        by_cases hx_pos : 0 < x
        · have hlt : (n : ℝ) < eC * x := (div_lt_iff₀ hx_pos).mp hmem.2
          have hle : eC * x ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hx eC_pos.le
            rwa [mul_one_div_cancel eC_pos.ne'] at this
          linarith
        · have hle : (n : ℝ) / x ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hx_pos)
          linarith [eA_pos, hmem.1]
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
  rw [hzero, tsum_zero]

/-- Helper: on `(0, 1]`, `elemTf x = elemW (1 / x)` (since `eC = 15/8 < 2`). -/
theorem elemTf_eq_elemW_inv_on_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    elemTf x = elemW (1 / x) := by
  rw [elemTf_eq_finset_sum hx0]
  have hlt2 : eC * x < 2 := by
    have := mul_le_mul_of_nonneg_left hx1 eC_pos.le
    linarith [elem_order.2.2.2]
  have hfl_le : ⌊eC * x⌋₊ ≤ 1 := by
    have : ⌊eC * x⌋₊ < 2 :=
      (Nat.floor_lt (mul_nonneg eC_pos.le hx0.le)).mpr (by norm_num; exact hlt2)
    omega
  by_cases hfl0 : ⌊eC * x⌋₊ = 0
  · rw [hfl0]
    have hgt : eC < 1 / x := by
      have h1 : eC * x < 1 := (Nat.floor_eq_zero (a := eC * x)).mp hfl0
      rw [lt_div_iff₀ hx0]; exact h1
    have hnot : 1 / x ∉ Set.Ico eA eC := fun h => not_lt_of_ge hgt.le h.2
    rw [elemW_eq_zero_of_not_mem hnot]
    simp
  · have hfl1 : ⌊eC * x⌋₊ = 1 := by omega
    rw [hfl1, Finset.Icc_self, Finset.sum_singleton, fareyF_one]
    simp

/-- Helper: `elemTf` is Borel measurable on `ℝ`. -/
theorem elemTf_measurable : Measurable elemTf := by
  let S : ℕ → ℝ → ℝ := fun N x =>
    ∑ n ∈ Finset.range N, if n = 0 then 0 else (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / x)
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N =>
    Finset.measurable_sum _ fun n _ => by
      by_cases h0 : n = 0
      · simp [h0, measurable_const]
      · simp only [h0, ↓reduceIte]
        exact measurable_const.mul (elemW_measurable.comp (measurable_const.div measurable_id))
  have htend : ∀ x : ℝ, Filter.Tendsto (fun N : ℕ => S N x) Filter.atTop (nhds (elemTf x)) := by
    intro x
    let K : ℕ := if 0 < x then ⌊eC * x⌋₊ + 1 else 0
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun N hN => ?_
    dsimp only [S]
    unfold elemTf
    symm
    refine tsum_eq_sum (s := Finset.range N) fun n hn => ?_
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnot : (n : ℝ) / x ∉ Set.Ico eA eC := by
        intro hmem
        by_cases hx_pos : 0 < x
        · have hK : ⌊eC * x⌋₊ + 1 ≤ N := by simpa [K, hx_pos] using hN
          have hn_ge : N ≤ n := by simpa [Finset.mem_range] using hn
          have hlt : (n : ℝ) < eC * x := (div_lt_iff₀ hx_pos).mp hmem.2
          have hle : n ≤ ⌊eC * x⌋₊ := Nat.le_floor hlt.le
          omega
        · have hle : (n : ℝ) / x ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt hx_pos)
          linarith [eA_pos, hmem.1]
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

/-- Helper: `elemTf x ^ 2` is interval integrable on `[0, L]` for any `0 ≤ L`. -/
theorem elemTf_sq_intervalIntegrable {L : ℝ} (_hL : 0 ≤ L) :
    IntervalIntegrable (fun x : ℝ => elemTf x ^ 2) volume 0 L := by
  let B : ℝ := (1 + Real.log (25 / 16)) ^ 2
  refine (intervalIntegrable_const (c := B)).mono_fun
    (elemTf_measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hbd : |elemTf x| ≤ 1 + Real.log (25 / 16) := by
    by_cases hx : 0 < x
    · exact abs_elemTf_le hx
    · rw [elemTf_eq_zero_of_le (le_trans (le_of_not_gt hx) (div_nonneg zero_le_one eC_pos.le))]
      simp only [abs_zero]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  rw [← sq_abs (elemTf x)]
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2

/-- Helper: for `x > 0`, `(x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ))`. -/
private lemma ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

private lemma continuousOn_ofReal_cpow (w : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.Ioi (0 : ℝ)) := by
  refine ContinuousOn.congr (f := fun x : ℝ => Complex.exp (w * (Real.log x : ℂ))) ?_
    (fun x hx => ofReal_cpow_eq_exp hx w)
  intro x hx
  have hlog : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx.ne')
  exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)).continuousWithinAt

/-- Helper: `AEStronglyMeasurable` of `t ↦ (t : ℂ) ^ w` on any measurable subset of `Ioi 0`. -/
private lemma aestronglyMeasurable_ofReal_cpow' {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioi (0 : ℝ)) (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w) (volume.restrict S) := by
  have hm : Measurable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hSm] with t ht
  exact (ofReal_cpow_eq_exp (hS ht) w).symm

/-- Helper: elementary antiderivative `∫_{a}^{b} x^{-s-1} dx = (a^{-s} - b^{-s}) / s`
for `0 < a ≤ b`, `s ≠ 0`. -/
private lemma integral_Ioc_cpow_neg_sub_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hs : s ≠ 0) :
    (∫ x in Set.Ioc a b, (x : ℂ) ^ (-s - 1)) = ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (-s)) / s) ((x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
    have hlog : HasDerivAt (fun t : ℝ => (-s) * (Real.log t : ℂ)) ((-s) * ((x⁻¹ : ℝ) : ℂ)) x :=
      ((Real.hasDerivAt_log hx_pos.ne').ofReal_comp).const_mul (-s)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((-s) * (Real.log t : ℂ)))
        (Complex.exp ((-s) * (Real.log x : ℂ)) * ((-s) * ((x⁻¹ : ℝ) : ℂ))) x :=
      (Complex.hasDerivAt_exp _).comp x hlog
    have hcp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hev : (fun t : ℝ => Complex.exp ((-s) * (Real.log t : ℂ))) =ᶠ[𝓝 x]
          (fun t : ℝ => (t : ℂ) ^ (-s)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht
        exact (ofReal_cpow_eq_exp ht (-s)).symm
      have hval : Complex.exp ((-s) * (Real.log x : ℂ)) * ((-s) * ((x⁻¹ : ℝ) : ℂ)) =
          (-s) * (x : ℂ) ^ (-s - 1) := by
        rw [← ofReal_cpow_eq_exp hx_pos (-s), Complex.ofReal_inv, sub_eq_add_neg,
            Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]; ring
      rw [hval] at hexp
      exact hexp.congr_of_eventuallyEq hev.symm
    convert hcp.neg.div_const s using 1
    field_simp [hs]
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_ofReal_cpow (-s - 1)).mono fun x hx => lt_of_lt_of_le ha hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Helper: exact Mellin integral of a single shifted window `elemW (c / x)` for `c > 0`, `s ≠ 0`. -/
private lemma integral_elemW_div_mul_cpow {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 0) :
    (∫ x in Set.Ioi (0 : ℝ), (elemW (c / x) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (c : ℂ) ^ (-s) * mellinElemW s := by
  have hrew : ∀ x ∈ Set.Ioi (0 : ℝ),
      (elemW (c / x) : ℂ) * (x : ℂ) ^ (-s - 1) =
        (Set.Ioc (c / eB) (c / eA)).indicator (fun t => (t : ℂ) ^ (-s - 1)) x -
        (Set.Ioc (c / eC) (c / eB)).indicator (fun t => (t : ℂ) ^ (-s - 1)) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hm1 : c / x ∈ Set.Ico eA eB ↔ x ∈ Set.Ioc (c / eB) (c / eA) := by
      simp only [Set.mem_Ico, Set.mem_Ioc, le_div_iff₀ hx_pos, div_lt_iff₀ hx_pos,
        div_lt_iff₀ eB_pos, le_div_iff₀ eA_pos]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hm2 : c / x ∈ Set.Ico eB eC ↔ x ∈ Set.Ioc (c / eC) (c / eB) := by
      simp only [Set.mem_Ico, Set.mem_Ioc, le_div_iff₀ hx_pos, div_lt_iff₀ hx_pos,
        div_lt_iff₀ eC_pos, le_div_iff₀ eB_pos]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    unfold elemW
    by_cases h1 : c / x ∈ Set.Ico eA eB
    · have h2 : c / x ∉ Set.Ico eB eC := fun h => not_lt_of_ge h.1 h1.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem (hm1.mp h1), Set.indicator_of_notMem (mt hm2.mpr h2)]
    · by_cases h2 : c / x ∈ Set.Ico eB eC
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (mt hm1.mpr h1), Set.indicator_of_mem (hm2.mp h2)]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (mt hm1.mpr h1), Set.indicator_of_notMem (mt hm2.mpr h2)]
  have hint_seg : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (Set.Ioc a b |>.indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1))) (Set.Ioi 0) volume := by
    intro a b ha hab
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Icc a b) :=
      (continuousOn_ofReal_cpow (-s - 1)).mono fun t ht => lt_of_lt_of_le ha ht.1
    have hIoc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioc a b) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (hIoc.integrable_indicator measurableSet_Ioc).integrableOn
  have hcBA : c / eB ≤ c / eA := div_le_div_of_nonneg_left hc.le eA_pos elem_order.2.1.le
  have hcCB : c / eC ≤ c / eB := div_le_div_of_nonneg_left hc.le eB_pos elem_order.2.2.1.le
  have hsub1 : Set.Ioc (c / eB) (c / eA) ⊆ Set.Ioi (0 : ℝ) :=
    fun t ht => lt_trans (div_pos hc eB_pos) ht.1
  have hsub2 : Set.Ioc (c / eC) (c / eB) ⊆ Set.Ioi (0 : ℝ) :=
    fun t ht => lt_trans (div_pos hc eC_pos) ht.1
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew,
      MeasureTheory.integral_sub (hint_seg (div_pos hc eB_pos) hcBA)
        (hint_seg (div_pos hc eC_pos) hcCB),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub1,
      Set.inter_eq_self_of_subset_right hsub2,
      integral_Ioc_cpow_neg_sub_one (div_pos hc eB_pos) hcBA hs,
      integral_Ioc_cpow_neg_sub_one (div_pos hc eC_pos) hcCB hs]
  have hdiv_pow : ∀ {r : ℝ}, 0 < r → ((c / r : ℝ) : ℂ) ^ (-s) = (c : ℂ) ^ (-s) * (r : ℂ) ^ s := by
    intro r hr
    rw [show c / r = c * r⁻¹ by rw [div_eq_mul_inv], Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc.le (by positivity),
        ofReal_cpow_eq_exp (inv_pos.mpr hr) (-s), Real.log_inv, Complex.ofReal_neg,
        show (-s) * (-(Real.log r : ℂ)) = s * (Real.log r : ℂ) by ring,
        ← ofReal_cpow_eq_exp hr s]
  rw [hdiv_pow eB_pos, hdiv_pow eA_pos, hdiv_pow eC_pos]
  unfold mellinElemW
  field_simp [hs]
  ring

/-- Helper: integral over `(0, 1]` equals `mellinElemW s` for all `s ≠ 0`
(since `elemTf x = elemW (1 / x)` on `(0, 1]` and `supp(elemW (1/·)) ⊆ (1/eC, 1/eA] ⊆ (0, 1]`). -/
theorem mellin_elemTf_Ioc_eq_mellinElemW {s : ℂ} (hs : s ≠ 0) :
    (∫ x in Set.Ioc (0 : ℝ) 1, (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) = mellinElemW s := by
  have h1 : (∫ x in Set.Ioc (0 : ℝ) 1, (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) =
      ∫ x in Set.Ioc (0 : ℝ) 1, (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-s - 1) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      rw [elemTf_eq_elemW_inv_on_Ioc hx.1 hx.2]
  have h2 : (∫ x in Set.Ioc (0 : ℝ) 1, (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      ∫ x in Set.Ioi (0 : ℝ), (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
    rw [← Set.inter_eq_self_of_subset_right hsub,
        ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    by_cases hx1 : x ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx, hx1⟩)]
    · rw [Set.indicator_of_notMem (fun hm => hx1 hm.2)]
      have hnot : 1 / x ∉ Set.Ico eA eC := by
        intro hmem
        have : 1 / x < 1 := by rw [div_lt_one hx]; linarith
        linarith [elem_order.1, hmem.1]
      rw [elemW_eq_zero_of_not_mem hnot]; simp
  rw [h1, h2, integral_elemW_div_mul_cpow one_pos hs]
  simp

/-- Exact Mellin transform identity for `elemTf` on `{s : ℂ | 0 < s.re}`:
`∫ x in Ioi 0, (elemTf x : ℂ) * x^(-s-1) = mellinElemW s * (ζ(s + 2) / ζ(s + 1))`. -/
theorem mellin_elemTf_eq_mellinElemW_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Set.Ioi (0 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) =
      mellinElemW s * (riemannZeta (s + 2) / riemannZeta (s + 1)) := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
  let g : ℕ → ℝ → ℂ := fun n x =>
    (((fareyF (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      (elemW (((n + 1 : ℕ) : ℝ) / x) : ℂ)) * (x : ℂ) ^ (-s - 1)
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1) = ∑' n : ℕ, g n x := by
    intro x hx
    have hx_pos : 0 < x := hx
    rw [elemTf_eq_finset_sum hx_pos, Complex.ofReal_sum, Finset.sum_mul]
    have hsupp : ∀ n : ℕ, g n x ≠ 0 → n < ⌊eC * x⌋₊ := by
      intro n hne
      by_contra hge; push Not at hge
      have hnot : ((n + 1 : ℕ) : ℝ) / x ∉ Set.Ico eA eC := by
        intro hm
        have hlt : ((n + 1 : ℕ) : ℝ) < eC * x := (div_lt_iff₀ hx_pos).mp hm.2
        have hle : n + 1 ≤ ⌊eC * x⌋₊ := Nat.le_floor hlt.le
        omega
      apply hne; dsimp only [g]; rw [elemW_eq_zero_of_not_mem hnot]; simp
    have hfin : (∑' n : ℕ, g n x) = ∑ n ∈ Finset.range ⌊eC * x⌋₊, g n x :=
      tsum_eq_sum fun n hn => by_contra fun hne => hn (Finset.mem_range.mpr (hsupp n hne))
    rw [hfin]
    refine Finset.sum_nbij' (fun k => k - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro _ _; omega
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [g]
      rw [show k - 1 + 1 = k by omega]; push_cast; rfl
  have hmeas_g : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n => by
    have hm1 : Measurable (fun x : ℝ =>
        ((fareyF (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (elemW (((n + 1 : ℕ) : ℝ) / x) : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (elemW_measurable.comp (measurable_const.div measurable_id)))
    exact hm1.aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow' measurableSet_Ioi (fun _ h => h) (-s - 1))
  let K : ℝ := eC ^ (s.re + 1) * (1 / eA - 1 / eC)
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (Real.rpow_nonneg eC_pos.le _)
      (sub_nonneg.mpr (one_div_le_one_div_of_le eA_pos (lt_trans elem_order.2.1 elem_order.2.2.1).le))
  have hint_norm : ∀ n : ℕ,
      (∫⁻ x in Set.Ioi (0 : ℝ), ‖g n x‖ₑ) ≤
        ENNReal.ofReal (K * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) := by
    intro n
    set c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := by dsimp only [c]; exact_mod_cast Nat.succ_pos n
    let B : ℝ := (1 / c) * (c / eC) ^ (-s.re - 1)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (div_nonneg zero_le_one hc_pos.le)
        (Real.rpow_nonneg (div_nonneg hc_pos.le eC_pos.le) _)
    have hbd : ∀ x : ℝ, ‖g n x‖ ≤ (Set.Ioc (c / eC) (c / eA)).indicator (fun _ => B) x := by
      intro x
      dsimp only [g]
      by_cases hm : x ∈ Set.Ioc (c / eC) (c / eA)
      · rw [Set.indicator_of_mem hm]
        have hx_pos : 0 < x := lt_trans (div_pos hc_pos eC_pos) hm.1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hc_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
        have hpow : x ^ (-s.re - 1) ≤ (c / eC) ^ (-s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hc_pos eC_pos) hm.1.le (by linarith)
        have hf : |fareyF (n + 1)| / c ≤ 1 / c :=
          div_le_div_of_nonneg_right (abs_fareyF_le_one _) hc_pos.le
        have hw : |elemW (c / x)| ≤ 1 := elemW_abs_le_one _
        calc (|fareyF (n + 1)| / c) * |elemW (c / x)| * x ^ (-s.re - 1)
            ≤ (1 / c) * 1 * (c / eC) ^ (-s.re - 1) :=
              mul_le_mul (mul_le_mul hf hw (abs_nonneg _) (by positivity)) hpow
                (Real.rpow_nonneg hx_pos.le _) (by positivity)
          _ = B := by dsimp only [B]; ring
      · rw [Set.indicator_of_notMem hm]
        have hnot : c / x ∉ Set.Ico eA eC := by
          intro hmem
          by_cases hx_pos : 0 < x
          · apply hm
            have h1 : c / eC < x := (div_lt_iff₀ eC_pos).mpr (by
              have := (div_lt_iff₀ hx_pos).mp hmem.2; linarith)
            have h2 : x ≤ c / eA := (le_div_iff₀ eA_pos).mpr (by
              have := (le_div_iff₀ hx_pos).mp hmem.1; linarith)
            exact ⟨h1, h2⟩
          · have hle : c / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc_pos.le (le_of_not_gt hx_pos)
            linarith [eA_pos, hmem.1]
        rw [elemW_eq_zero_of_not_mem hnot]; simp
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ‖g n x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal ((Set.Ioc (c / eC) (c / eA)).indicator (fun _ => B) x) :=
          (lintegral_mono fun x => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd x)).trans
            (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal B * volume (Set.Ioc (c / eC) (c / eA)) := by
          have : (fun x => ENNReal.ofReal ((Set.Ioc (c / eC) (c / eA)).indicator (fun _ => B) x)) =
              (Set.Ioc (c / eC) (c / eA)).indicator (fun _ => ENNReal.ofReal B) := by
            ext x; by_cases hm : x ∈ Set.Ioc (c / eC) (c / eA) <;> simp [hm]
          rw [this, lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ = ENNReal.ofReal (K * c ^ (-(s.re + 1))) := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hB_nn]
          congr 1
          have hdiv : (c / eC) ^ (-s.re - 1) = eC ^ (s.re + 1) * c ^ (-(s.re + 1)) := by
            rw [Real.div_rpow hc_pos.le eC_pos.le,
                show -s.re - 1 = -(s.re + 1) by ring,
                Real.rpow_neg eC_pos.le, div_inv_eq_mul, mul_comm]
          dsimp only [B, K]
          rw [hdiv]
          field_simp [hc_pos.ne']
  have hsum_fin : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖g n x‖ₑ) ≠ ⊤ := by
    have hsumR : Summable (fun n : ℕ => K * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s.re + 1)) :=
        Real.summable_one_div_nat_rpow.mpr (by linarith)
      refine ((h1.comp_injective Nat.succ_injective).congr fun n => ?_).mul_left K
      simp only [Function.comp_apply, Nat.succ_eq_add_one, one_div,
        Real.rpow_neg (Nat.cast_nonneg _)]
    have hle : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖g n x‖ₑ) ≤
        ∑' n : ℕ, ENNReal.ofReal (K * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) :=
      ENNReal.tsum_le_tsum hint_norm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumR] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.integral_tsum hmeas_g hsum_fin]
  have hterm : ∀ n : ℕ, (∫ x in Set.Ioi (0 : ℝ), g n x) =
      mellinElemW s * LSeries.term (fun k => (fareyF k : ℂ)) (s + 1) (n + 1) := by
    intro n
    set c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := by dsimp only [c]; exact_mod_cast Nat.succ_pos n
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hpull : (∫ x in Set.Ioi (0 : ℝ), g n x) =
        ((fareyF (n + 1) / c : ℝ) : ℂ) *
          ∫ x in Set.Ioi (0 : ℝ), (elemW (c / x) : ℂ) * (x : ℂ) ^ (-s - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        dsimp only [g]; ring
    rw [hpull, integral_elemW_div_mul_cpow hc_pos hs0,
        LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
    have hpow : (c : ℂ) ^ (-s) / (c : ℂ) = 1 / (c : ℂ) ^ (s + 1) := by
      rw [Complex.cpow_add _ _ hc_ne, Complex.cpow_one, Complex.cpow_neg]
      field_simp [hc_ne]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    calc ((fareyF (n + 1) : ℂ) / (c : ℂ)) * ((c : ℂ) ^ (-s) * mellinElemW s)
        = mellinElemW s * ((fareyF (n + 1) : ℂ) * ((c : ℂ) ^ (-s) / (c : ℂ))) := by ring
      _ = mellinElemW s * ((fareyF (n + 1) : ℂ) / (c : ℂ) ^ (s + 1)) := by rw [hpow]; ring
      _ = mellinElemW s * ((fareyF (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (s + 1)) := rfl
  simp_rw [hterm, tsum_mul_left]
  have hs1_gt : 1 < (s + 1).re := by simp; linarith
  have hLf : LSeriesSummable (fun k => (fareyF k : ℂ)) (s + 1) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun k _ => ?_) hs1_gt
    simpa [Complex.norm_real] using abs_fareyF_le_one k
  have hshift := (hasSum_nat_add_iff' 1).mpr hLf.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  rw [hshift.tsum_eq, show (∑' n, LSeries.term (fun k => (fareyF k : ℂ)) (s + 1) n) =
        LSeries (fun k => (fareyF k : ℂ)) (s + 1) from rfl,
      LSeries_fareyF_eq hs1_gt, show s + 1 + 1 = s + 2 by ring]

/-- Helper: sharp AM–GM Cauchy–Schwarz bound for the tail Mellin integral on `Ioi 1`:
`‖∫₁^∞ elemTf(x) x^{-s-1} dx‖ ≤ √I / √(2 Re(s) + 1)` for `Re(s) > -1/2`. -/
private lemma mellin_elemTf_tail_integrable_and_bound
    (hI : IntegrableOn (fun x : ℝ => elemTf x ^ 2) (Set.Ioi 1) volume)
    {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume ∧
    ‖∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
      Real.sqrt (∫ x in Set.Ioi (1 : ℝ), elemTf x ^ 2) / Real.sqrt (2 * s.re + 1) := by
  set I := ∫ x in Set.Ioi (1 : ℝ), elemTf x ^ 2
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hden_pos : 0 < 2 * s.re + 1 := by linarith
  have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-(2 * s.re + 2))) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hrpow_val : (∫ x in Set.Ioi (1 : ℝ), x ^ (-(2 * s.re + 2))) = 1 / (2 * s.re + 1) := by
    have h := integral_Ioi_rpow_of_lt (a := -(2 * s.re + 2)) (by linarith) zero_lt_one
    rw [h, Real.one_rpow, show -(2 * s.re + 2) + 1 = -(2 * s.re + 1) by ring, neg_div_neg_eq]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow' measurableSet_Ioi (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
  have hamgm : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖(elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
        (1 / (2 * t)) * (elemTf x ^ 2) + (t / 2) * x ^ (-(2 * s.re + 2)) := by
    intro t ht x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
    have hsq : 0 ≤ (|elemTf x| - t * x ^ (-s.re - 1)) ^ 2 := sq_nonneg _
    have ha2 : |elemTf x| ^ 2 = elemTf x ^ 2 := sq_abs _
    have hb2 : (x ^ (-s.re - 1)) ^ 2 = x ^ (-(2 * s.re + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; ring_nf
    have hkey : 2 * t * (|elemTf x| * x ^ (-s.re - 1)) ≤
        elemTf x ^ 2 + t ^ 2 * x ^ (-(2 * s.re + 2)) := by
      rw [← ha2, ← hb2]; nlinarith
    rw [show (1 / (2 * t)) * elemTf x ^ 2 + (t / 2) * x ^ (-(2 * s.re + 2)) =
        (elemTf x ^ 2 + t ^ 2 * x ^ (-(2 * s.re + 2))) / (2 * t) by field_simp [ht.ne']]
    exact (le_div_iff₀' (by linarith : 0 < 2 * t)).mpr hkey
  have hint : IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by
    refine Integrable.mono' ((hI.const_mul (1 / 2)).add (hrpow_int.const_mul (1 / 2))) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa using hamgm 1 zero_lt_one x hx
  refine ⟨hint, ?_⟩
  by_cases hI0 : I = 0
  · have hae0 : (fun x : ℝ => elemTf x ^ 2) =ᵐ[volume.restrict (Set.Ioi 1)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hI).mp hI0
    have hint0 : (∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with x hx0
      simp [sq_eq_zero_iff.mp hx0]
    simp [hint0, hI0]
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    set t := Real.sqrt (I * (2 * s.re + 1))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos hI_pos hden_pos)
    have hmaj_int : IntegrableOn
        (fun x : ℝ => (1 / (2 * t)) * elemTf x ^ 2 + (t / 2) * x ^ (-(2 * s.re + 2)))
        (Set.Ioi 1) volume :=
      Integrable.add (hI.const_mul _) (hrpow_int.const_mul _)
    calc ‖∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖(elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ),
            ((1 / (2 * t)) * elemTf x ^ 2 + (t / 2) * x ^ (-(2 * s.re + 2))) :=
          MeasureTheory.setIntegral_mono_on hint.norm hmaj_int measurableSet_Ioi (hamgm t ht_pos)
      _ = (1 / (2 * t)) * I + (t / 2) * (1 / (2 * s.re + 1)) := by
          rw [MeasureTheory.integral_add (hI.const_mul _) (hrpow_int.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hrpow_val]
      _ = Real.sqrt I / Real.sqrt (2 * s.re + 1) := by
          have hsI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
          have hsD : Real.sqrt (2 * s.re + 1) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
          have ht_eq : t = Real.sqrt I * Real.sqrt (2 * s.re + 1) := Real.sqrt_mul hI_nn _
          rw [ht_eq]
          have h1 : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_nn
          have h2 : Real.sqrt (2 * s.re + 1) ^ 2 = 2 * s.re + 1 := Real.sq_sqrt hden_pos.le
          field_simp [hsI, hsD]
          nlinarith [h1, h2]

/-- Holomorphicity of the tail Mellin integral on `{s : ℂ | -1/2 < s.re}` when `elemTf ∈ L²(1, ∞)`. -/
private lemma mellin_elemTf_tail_differentiableOn
    (hI : IntegrableOn (fun x : ℝ => elemTf x ^ 2) (Set.Ioi 1) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : -(1 / 2 : ℝ) < s₀.re := hs₀
  set δ : ℝ := (s₀.re + 1 / 2) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hgt : -(1 / 2 : ℝ) < (((s₀.re - 2 * δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; dsimp only [δ]; linarith
  let bound : ℝ → ℝ := fun x =>
    (1 / δ) * ‖(elemTf x : ℂ) * (x : ℂ) ^ (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1)‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((mellin_elemTf_tail_integrable_and_bound hI hgt).1.norm).const_mul (1 / δ)
  let Φ : ℂ → ℝ → ℂ := fun s x => (elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s x => -((Real.log x : ℂ) * ((elemTf x : ℂ) * (x : ℂ) ^ (-s - 1)))
  have hF_deriv : HasDerivAt (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), Φ s x)
      (∫ x in Set.Ioi (1 : ℝ), Φ' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun s => ?_
      exact (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow' measurableSet_Ioi (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
    · exact (mellin_elemTf_tail_integrable_and_bound hI hs₀_gt).1
    · have hm_tf : AEStronglyMeasurable (fun x : ℝ => (elemTf x : ℂ)) (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp elemTf_measurable).aestronglyMeasurable
      have hm_log : AEStronglyMeasurable (fun x : ℝ => (Real.log x : ℂ)) (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
      exact (hm_log.mul (hm_tf.mul
        (aestronglyMeasurable_ofReal_cpow' measurableSet_Ioi (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs_ball
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hs_re : s₀.re - δ < s.re := by
        have hd : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
        simp only [Complex.sub_re] at this; linarith [(abs_lt.mp this).1]
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := by
        have h1 : Real.log (x ^ δ) ≤ x ^ δ := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)]
        rw [Real.log_rpow hx_pos] at h1
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      dsimp only [Φ', bound]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          show (-s - 1).re = -s.re - 1 by simp,
          show (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1).re = -(s₀.re - 2 * δ) - 1 by simp]
      calc Real.log x * (|elemTf x| * x ^ (-s.re - 1))
          ≤ ((1 / δ) * x ^ δ) * (|elemTf x| * x ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_right hlog_le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx_pos.le _))
        _ = (1 / δ) * (|elemTf x| * x ^ (δ - s.re - 1)) := by
            have hxpow : x ^ δ * x ^ (-s.re - 1) = x ^ (δ - s.re - 1) := by
              rw [← Real.rpow_add hx_pos]; ring_nf
            rw [mul_assoc, mul_left_comm (x ^ δ), hxpow]
        _ ≤ (1 / δ) * (|elemTf x| * x ^ (-(s₀.re - 2 * δ) - 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 := h1.const_cpow (Or.inl (show (x : ℂ) ≠ 0 by exact_mod_cast hx_pos.ne'))
      have h3 := h2.const_mul (elemTf x : ℂ)
      rw [← Complex.ofReal_log hx_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hF_deriv.differentiableAt.differentiableWithinAt

/-- Critical-strip `L²` obstruction: given any zero `ρ` of `riemannZeta` with
`1/2 ≤ ρ.re < 1`, `elemTf ^ 2` is NOT integrable on `(1, ∞)`. -/
theorem not_integrableOn_elemTf_sq_of_nontrivial_zero
    {ρ : ℂ} (hρ_lo : 1 / 2 ≤ ρ.re) (hρ_hi : ρ.re < 1) (hζρ : riemannZeta ρ = 0) :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => elemTf x ^ 2) (Set.Ioi (1 : ℝ))
      MeasureTheory.volume := by
  intro hI
  let U : Set ℂ := {w : ℂ | -(1 / 2 : ℝ) < w.re} \ {0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    have hmem_path : ∀ z ∈ U, JoinedIn U z (1 : ℂ) := by
      intro z ⟨hz_re, hz_ne⟩
      have hz_re' : -(1 / 2 : ℝ) < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 0 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U z w := by
          have hpc := (convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩
          exact (hpc.joinedIn z (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun p hp => by
            rcases hp with ⟨a, b, _, _, hab, rfl⟩
            have hp_re : (a • z + b • w).re = z.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]
              linear_combination z.re * hab
            exact ⟨by change -(1 / 2 : ℝ) < (a • z + b • w).re; linarith,
              fun h => hre_ne (by have := congrArg Complex.re (Set.mem_singleton_iff.mp h); rwa [hp_re, Complex.zero_re] at this)⟩
        have h2 : JoinedIn U w (1 : ℂ) := by
          have hpc := (convex_segment w (1 : ℂ)).isPathConnected ⟨w, left_mem_segment ℝ w 1⟩
          exact (hpc.joinedIn w (left_mem_segment ℝ w 1) 1 (right_mem_segment ℝ w 1)).mono fun p hp => by
            rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
            have hp_re : (a • w + b • (1 : ℂ)).re = a * z.re + b * 1 := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]; norm_num
            have hp_im : (a • w + b • (1 : ℂ)).im = a := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, w]; norm_num
            refine ⟨?_, ?_⟩
            · change -(1 / 2 : ℝ) < (a • w + b • (1 : ℂ)).re; rw [hp_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · nlinarith
            · intro h
              have hre0 : a * z.re + b * 1 = 0 := by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h); rwa [hp_re, Complex.zero_re] at this
              have him0 : a = 0 := by
                have := congrArg Complex.im (Set.mem_singleton_iff.mp h); rwa [hp_im, Complex.zero_im] at this
              rw [him0, show b = 1 by linarith] at hre0; norm_num at hre0
        exact h1.trans h2
      · have hpc := (convex_segment z (1 : ℂ)).isPathConnected ⟨z, left_mem_segment ℝ z 1⟩
        exact (hpc.joinedIn z (left_mem_segment ℝ z 1) 1 (right_mem_segment ℝ z 1)).mono fun p hp => by
          rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
          have hp_re : (a • z + b • (1 : ℂ)).re = a * z.re + b * 1 := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]; norm_num
          have hp_im : (a • z + b • (1 : ℂ)).im = a * z.im := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; norm_num
          refine ⟨?_, ?_⟩
          · change -(1 / 2 : ℝ) < (a • z + b • (1 : ℂ)).re; rw [hp_re]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have : a = 1 := by linarith
              subst this; linarith
            · nlinarith
          · intro h
            have hre0 : a * z.re + b * 1 = 0 := by
              have := congrArg Complex.re (Set.mem_singleton_iff.mp h); rwa [hp_re, Complex.zero_re] at this
            have him0 : a * z.im = 0 := by
              have := congrArg Complex.im (Set.mem_singleton_iff.mp h); rwa [hp_im, Complex.zero_im] at this
            have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
            rw [ha0, show b = 1 by linarith] at hre0; norm_num at hre0
    have h1in : (1 : ℂ) ∈ U := ⟨by show -(1 / 2 : ℝ) < (1 : ℂ).re; norm_num, by norm_num⟩
    exact (show IsPathConnected U from ⟨1, h1in, fun {y} hy => (hmem_path y hy).symm⟩).isConnected.isPreconnected
  let F : ℂ → ℂ := fun w => ∫ x in Set.Ioi (1 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1)
  let L : ℂ → ℂ := fun w => (F w + mellinElemW w) * riemannZeta (w + 1)
  let R : ℂ → ℂ := fun w => mellinElemW w * riemannZeta (w + 2)
  have hM_diff : DifferentiableOn ℂ mellinElemW {w : ℂ | w ≠ 0} := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    have hcp : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℂ (fun u : ℂ => (r : ℂ) ^ u) w := fun hr =>
      (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne')))
    have hnum : DifferentiableAt ℂ (fun u : ℂ => 2 * (eB : ℂ) ^ u - (eA : ℂ) ^ u - (eC : ℂ) ^ u) w :=
      (((hcp eB_pos).const_mul 2).sub (hcp eA_pos)).sub (hcp eC_pos)
    exact (hnum.div differentiableAt_id hw0).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro w hw
    have hF_d := (mellin_elemTf_tail_differentiableOn hI).differentiableAt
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
      have hr : -(1 / 2 : ℝ) < w.re := hw.1
      rw [this, Complex.neg_re, Complex.one_re] at hr; norm_num at hr
    have hz_d : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + 2)) w :=
      (differentiableAt_riemannZeta hw2).comp w (differentiableAt_id.add_const 2)
    exact (hM_d.mul hz_d).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ U := ⟨by show -(1 / 2 : ℝ) < (1 : ℂ).re; norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (1 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re : 0 < w.re := by
      have hd : ‖w - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - 1)).trans_lt hd
      simp only [Complex.sub_re, Complex.one_re] at this; linarith [(abs_lt.mp this).1]
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
    have hzw : riemannZeta (w + 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have hsplit_int :
        (∫ x in Set.Ioi (0 : ℝ), (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1)) =
          mellinElemW w + F w := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      have hi1 : IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
          (Set.Ioc (0 : ℝ) 1) volume := by
        have hcongr : Set.EqOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
            (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1)) (Set.Ioc 0 1) :=
          fun x hx => by dsimp only; rw [elemTf_eq_elemW_inv_on_Ioc hx.1 hx.2]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
        have hsupp : Set.EqOn (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            ((Set.Ioc (1 / eC) (1 / eA)).indicator (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1)))
            (Set.Ioc 0 1) := by
          intro x hx
          by_cases hm : x ∈ Set.Ioc (1 / eC) (1 / eA)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]
            have hnot : 1 / x ∉ Set.Ico eA eC := fun hmem => hm
              ⟨(div_lt_iff₀ eC_pos).mpr (by have := (div_lt_iff₀ hx.1).mp hmem.2; linarith),
               (le_div_iff₀ eA_pos).mpr (by have := (le_div_iff₀ hx.1).mp hmem.1; linarith)⟩
            dsimp only; rw [elemW_eq_zero_of_not_mem hnot]; simp
        refine IntegrableOn.congr_fun ?_ hsupp.symm measurableSet_Ioc
        have hbound_I : IntegrableOn (fun _ : ℝ => eC ^ (w.re + 1)) (Set.Ioc (1 / eC) (1 / eA)) volume :=
          integrableOn_const (by simp [Real.volume_Ioc])
        have hmeas_I : AEStronglyMeasurable
            (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            (volume.restrict (Set.Ioc (1 / eC) (1 / eA))) :=
          (Complex.continuous_ofReal.measurable.comp
            (elemW_measurable.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
            (aestronglyMeasurable_ofReal_cpow' measurableSet_Ioc
              (fun _ ht => lt_trans (div_pos one_pos eC_pos) ht.1) (-w - 1))
        have hdom : IntegrableOn (fun x : ℝ => (elemW (1 / x) : ℂ) * (x : ℂ) ^ (-w - 1))
            (Set.Ioc (1 / eC) (1 / eA)) volume := by
          refine Integrable.mono' hbound_I hmeas_I ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx_pos : 0 < x := lt_trans (div_pos one_pos eC_pos) hx.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-w - 1).re = -w.re - 1 by simp]
          have hpow : x ^ (-w.re - 1) ≤ (1 / eC) ^ (-w.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos one_pos eC_pos) hx.1.le (by linarith)
          have heq : (1 / eC) ^ (-w.re - 1) = eC ^ (w.re + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, show -w.re - 1 = -(w.re + 1) by ring,
                Real.rpow_neg eC_pos.le, inv_inv]
          calc |elemW (1 / x)| * x ^ (-w.re - 1)
              ≤ 1 * (1 / eC) ^ (-w.re - 1) :=
                mul_le_mul (elemW_abs_le_one _) hpow (Real.rpow_nonneg hx_pos.le _) zero_le_one
            _ = eC ^ (w.re + 1) := by rw [one_mul, heq]
        exact (hdom.integrable_indicator measurableSet_Ioc).integrableOn
      have hi2 : IntegrableOn (fun x : ℝ => (elemTf x : ℂ) * (x : ℂ) ^ (-w - 1))
          (Set.Ioi (1 : ℝ)) volume :=
        (mellin_elemTf_tail_integrable_and_bound hI (by linarith)).1
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hi1 hi2,
          mellin_elemTf_Ioc_eq_mellinElemW hw0]
    have hmid := mellin_elemTf_eq_mellinElemW_mul_zeta hw_re
    rw [hsplit_int] at hmid
    dsimp only [L, R]
    rw [add_comm (F w) (mellinElemW w), hmid]
    field_simp [hzw]
  have heq_U : Set.EqOn L R U := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h1_mem hev
  -- Evaluate along `s_n = s₀ + δ_n → s₀ = ρ - 1`
  set s₀ : ℂ := ρ - 1
  have hs₀_lo : -(1 / 2 : ℝ) ≤ s₀.re := by simp [s₀]; linarith
  have hs₀_hi : s₀.re < 0 := by simp [s₀]; linarith
  have hs₀_ne0 : s₀ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs₀_hi; linarith
  have hRHS_ne : R s₀ ≠ 0 := by
    dsimp only [R]
    have hM_ne : mellinElemW s₀ ≠ 0 := mellinElemW_ne_zero_of_re_ne_zero hs₀_hi.ne
    have hζ_ne : riemannZeta (s₀ + 2) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp [s₀]; linarith)
    exact mul_ne_zero hM_ne hζ_ne
  set I := ∫ x in Set.Ioi (1 : ℝ), elemTf x ^ 2
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  let δ : ℕ → ℝ := fun n => (-s₀.re) / ((n : ℝ) + 2)
  let sn : ℕ → ℂ := fun n => s₀ + ((δ n : ℝ) : ℂ)
  have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hsn_gt : ∀ n, -(1 / 2 : ℝ) < (sn n).re := fun n => by
    simp only [sn, Complex.add_re, Complex.ofReal_re]; linarith [hδ_pos n]
  have hsn_lt0 : ∀ n, (sn n).re < 0 := fun n => by
    simp only [sn, Complex.add_re, Complex.ofReal_re, δ]
    have hfrac : (-s₀.re) / ((n : ℝ) + 2) < -s₀.re :=
      div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hsn_mem : ∀ n, sn n ∈ U := fun n =>
    ⟨hsn_gt n, fun h => by have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [hsn_lt0 n]⟩
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsn_tendsto : Tendsto sn atTop (𝓝 s₀) := by
    simpa [sn] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_tendsto)
  have hM_tendsto : Tendsto (fun n => ‖mellinElemW (sn n)‖) atTop (𝓝 ‖mellinElemW s₀‖) :=
    (hM_diff.continuousOn.continuousAt (isOpen_ne.mem_nhds hs₀_ne0)).norm.tendsto.comp hsn_tendsto
  have hRHS_tendsto : Tendsto (fun n => ‖R (sn n)‖) atTop (𝓝 ‖R s₀‖) := by
    have hM_c : ContinuousAt mellinElemW s₀ :=
      hM_diff.continuousOn.continuousAt (isOpen_ne.mem_nhds hs₀_ne0)
    have hne1 : s₀ + 2 ≠ 1 := fun h => by
      have : s₀ = -1 := by linear_combination h
      rw [this, Complex.neg_re, Complex.one_re] at hs₀_lo; norm_num at hs₀_lo
    have hζ_c : ContinuousAt (fun w : ℂ => riemannZeta (w + 2)) s₀ :=
      (differentiableAt_riemannZeta hne1).continuousAt.comp (f := fun w : ℂ => w + 2)
        (continuousAt_id.add continuousAt_const)
    exact (hM_c.mul hζ_c).norm.tendsto.comp hsn_tendsto
  have hρ_ne1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hρ_hi; norm_num at hρ_hi
  have hslope : Tendsto (fun n => ‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖)
      atTop (𝓝 ‖deriv riemannZeta ρ‖) := by
    have hsn1_t : Tendsto (fun n => sn n + 1) atTop (𝓝 ρ) := by
      have := hsn_tendsto.add tendsto_const_nhds (b := (1 : ℂ))
      simpa [s₀] using this
    have hsub : ∀ n, sn n + 1 ≠ ρ := fun n h => by
      have := congrArg Complex.re h
      simp only [sn, s₀, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at this
      linarith [hδ_pos n]
    exact (((hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hρ_ne1).hasDerivAt).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn1_t
        (Filter.Eventually.of_forall hsub))).norm).congr fun n => by simp [slope_def_field]
  let g_bd : ℕ → ℝ := fun n =>
    ((Real.sqrt I / Real.sqrt 2) * Real.sqrt (δ n) + ‖mellinElemW (sn n)‖ * δ n) *
      ‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖
  have hsqrt_t : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hδ_tendsto
  have hbd_tendsto : Tendsto g_bd atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (Real.sqrt I / Real.sqrt 2) * Real.sqrt (δ n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.sqrt I / Real.sqrt 2)).mul hsqrt_t
    have h2 : Tendsto (fun n => ‖mellinElemW (sn n)‖ * δ n) atTop (𝓝 0) := by
      simpa using hM_tendsto.mul hδ_tendsto
    have h3 : Tendsto (fun n => (Real.sqrt I / Real.sqrt 2) * Real.sqrt (δ n) +
        ‖mellinElemW (sn n)‖ * δ n) atTop (𝓝 0) := by
      simpa using h1.add h2
    simpa [g_bd] using h3.mul hslope
  have hLHS_tendsto : Tendsto (fun n => ‖R (sn n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbd_tendsto
    rw [← heq_U (hsn_mem n)]
    dsimp only [L]
    rw [norm_mul]
    have hF_bd := (mellin_elemTf_tail_integrable_and_bound hI (hsn_gt n)).2
    have h2re : 2 * δ n ≤ 2 * (sn n).re + 1 := by
      simp only [sn, Complex.add_re, Complex.ofReal_re]; linarith
    have hF_bd' : ‖F (sn n)‖ ≤ Real.sqrt I / Real.sqrt (2 * δ n) :=
      hF_bd.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg I)
        (Real.sqrt_pos.mpr (by linarith [hδ_pos n])) (Real.sqrt_le_sqrt h2re))
    have hζ_eq : ‖riemannZeta (sn n + 1)‖ =
        ‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖ * δ n := by
      have hdiff : sn n + 1 - ρ = ((δ n : ℝ) : ℂ) := by dsimp only [sn, s₀]; ring
      rw [hζρ, sub_zero, hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hδ_pos n).le]
      field_simp [(hδ_pos n).ne']
    have hsimp : (Real.sqrt I / Real.sqrt (2 * δ n)) * δ n =
        (Real.sqrt I / Real.sqrt 2) * Real.sqrt (δ n) := by
      have hsq2 : Real.sqrt (2 * δ n) = Real.sqrt 2 * Real.sqrt (δ n) := Real.sqrt_mul (by norm_num) _
      have hsδ_ne : Real.sqrt (δ n) ≠ 0 := (Real.sqrt_pos.mpr (hδ_pos n)).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hδ_eq : δ n = Real.sqrt (δ n) * Real.sqrt (δ n) := (Real.mul_self_sqrt (hδ_pos n).le).symm
      rw [hsq2]; conv_lhs => rw [hδ_eq]
      field_simp [hsδ_ne, hs2_ne]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hmul_nn : 0 ≤ ‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖ * δ n :=
      mul_nonneg (norm_nonneg _) (hδ_pos n).le
    calc ‖F (sn n) + mellinElemW (sn n)‖ * ‖riemannZeta (sn n + 1)‖
        ≤ (‖F (sn n)‖ + ‖mellinElemW (sn n)‖) *
            (‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖ * δ n) := by
          rw [hζ_eq]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hmul_nn
      _ ≤ (Real.sqrt I / Real.sqrt (2 * δ n) + ‖mellinElemW (sn n)‖) *
            (‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖ * δ n) :=
          mul_le_mul_of_nonneg_right (add_le_add hF_bd' le_rfl) hmul_nn
      _ = ((Real.sqrt I / Real.sqrt (2 * δ n)) * δ n + ‖mellinElemW (sn n)‖ * δ n) *
            ‖(riemannZeta (sn n + 1) - riemannZeta ρ) / (sn n + 1 - ρ)‖ := by ring
      _ = g_bd n := by rw [hsimp]
  have hRHS_pos : 0 < ‖R s₀‖ := norm_pos_iff.mpr hRHS_ne
  have hzero_eq : ‖R s₀‖ = 0 := tendsto_nhds_unique hRHS_tendsto hLHS_tendsto
  linarith

/-- Divergence of `∫₀^L elemTf(x)² dx → +∞` from any zero `ρ` with `1/2 ≤ ρ.re < 1, ζ(ρ) = 0`. -/
theorem tendsto_integral_elemTf_sq_atTop_of_nontrivial_zero
    {ρ : ℂ} (hρ_lo : 1 / 2 ≤ ρ.re) (hρ_hi : ρ.re < 1) (hζρ : riemannZeta ρ = 0) :
    Filter.Tendsto (fun L : ℝ => ∫ x in (0 : ℝ)..L, elemTf x ^ 2) Filter.atTop Filter.atTop := by
  have hnot := not_integrableOn_elemTf_sq_of_nontrivial_zero hρ_lo hρ_hi hζρ
  rw [Filter.tendsto_atTop]
  intro M
  by_contra hnot_ev
  have hle_all : ∀ L : ℝ, 0 ≤ L → (∫ x in (0 : ℝ)..L, elemTf x ^ 2) ≤ max M 0 := by
    intro L hL
    by_contra hgt; push Not at hgt
    apply hnot_ev
    refine Filter.eventually_atTop.mpr ⟨L, fun L' hLL' => ?_⟩
    have hmono : (∫ x in (0 : ℝ)..L, elemTf x ^ 2) ≤ ∫ x in (0 : ℝ)..L', elemTf x ^ 2 := by
      have hi1 := elemTf_sq_intervalIntegrable hL
      have hi2 : IntervalIntegrable (fun x : ℝ => elemTf x ^ 2) volume L L' :=
        (elemTf_sq_intervalIntegrable (le_trans hL hLL')).mono_set
          (by rw [Set.uIcc_of_le hLL', Set.uIcc_of_le (le_trans hL hLL')]
              exact Set.Icc_subset_Icc hL le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hnn : 0 ≤ ∫ x in L..L', elemTf x ^ 2 :=
        intervalIntegral.integral_nonneg hLL' fun _ _ => sq_nonneg _
      linarith
    exact le_trans (le_max_left M 0) (le_trans hgt.le hmono)
  apply hnot
  refine ⟨(elemTf_measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  let S : ℕ → Set ℝ := fun k => Set.Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    have : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((a + 2 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 2 ≤ b + 1)
        linarith
      · have : ((b + 2 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 2 ≤ a + 1)
        linarith
    exact hab this
  have hunion : (⋃ k : ℕ, S k) = Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨k, hk, _⟩; exact lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hk
    · intro hx
      let k : ℕ := ⌈x⌉₊ - 2
      have hc2 : 2 ≤ ⌈x⌉₊ := by
        have : 1 < ⌈x⌉₊ := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
          ⟨(Nat.ceil_pos.mpr (by linarith)).ne', fun h1 => by
            have := Nat.le_ceil x; rw [h1, Nat.cast_one] at this; linarith⟩
        omega
      refine ⟨k, ?_, ?_⟩
      · have hk1 : k + 1 = ⌈x⌉₊ - 1 := by omega
        rw [hk1]
        by_contra hle; push Not at hle
        have : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr hle
        omega
      · have hk2 : k + 2 = ⌈x⌉₊ := by omega
        rw [hk2]; exact Nat.le_ceil x
  have hpiece_eq : ∀ k : ℕ,
      (∫⁻ x in S k, ‖elemTf x ^ 2‖ₑ) =
        ENNReal.ofReal (∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), elemTf x ^ 2) := by
    intro k
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
    have hI : IntegrableOn (fun x : ℝ => elemTf x ^ 2) (S k) volume :=
      ((elemTf_sq_intervalIntegrable (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).mono_set
        (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by positivity)]
            exact Set.Icc_subset_Icc (by positivity) le_rfl)).1
    have hnn : ∀ᵐ x ∂(volume.restrict (S k)), 0 ≤ elemTf x ^ 2 :=
      Filter.Eventually.of_forall fun _ => sq_nonneg _
    rw [show (fun x => ‖elemTf x ^ 2‖ₑ) = fun x => ENNReal.ofReal (elemTf x ^ 2) from
          funext fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)],
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hI hnn,
        ← intervalIntegral.integral_of_le hle]
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), elemTf x ^ 2)) ≤
        max M 0 := by
    intro N
    have htel : (∑ k ∈ Finset.range N,
          (∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), elemTf x ^ 2)) =
        ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), elemTf x ^ 2 := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hi1 : IntervalIntegrable (fun x : ℝ => elemTf x ^ 2) volume 1 ((m + 1 : ℕ) : ℝ) :=
          (elemTf_sq_intervalIntegrable (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))).mono_set
            (by rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ m + 1)),
                    Set.uIcc_of_le (by positivity)]
                exact Set.Icc_subset_Icc zero_le_one le_rfl)
        have hi2 : IntervalIntegrable (fun x : ℝ => elemTf x ^ 2) volume
            ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) :=
          (elemTf_sq_intervalIntegrable (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))).mono_set
            (by rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)),
                    Set.uIcc_of_le (by positivity)]
                exact Set.Icc_subset_Icc (by positivity) le_rfl)
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [htel]
    have h01 := elemTf_sq_intervalIntegrable (L := 1) zero_le_one
    have h1N : IntervalIntegrable (fun x : ℝ => elemTf x ^ 2) volume 1 ((N + 1 : ℕ) : ℝ) :=
      (elemTf_sq_intervalIntegrable (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))).mono_set
        (by rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N + 1)),
                Set.uIcc_of_le (by positivity)]
            exact Set.Icc_subset_Icc zero_le_one le_rfl)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h1N
    have h01_nn : 0 ≤ ∫ x in (0 : ℝ)..1, elemTf x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    linarith [hle_all ((N + 1 : ℕ) : ℝ) (by positivity)]
  have hsum_nn : ∀ k : ℕ, 0 ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), elemTf x ^ 2 :=
    fun k => intervalIntegral.integral_nonneg (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
      fun _ _ => sq_nonneg _
  have hsumm : Summable (fun k : ℕ =>
      ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), elemTf x ^ 2) :=
    summable_of_sum_range_le hsum_nn hpart
  show (∫⁻ x in Set.Ioi (1 : ℝ), ‖elemTf x ^ 2‖ₑ) < ⊤
  rw [← hunion, MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
  rw [tsum_congr hpiece_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg hsum_nn hsumm]
  exact ENNReal.ofReal_lt_top

end CasuCasu.FareyA11MellinObstruction
