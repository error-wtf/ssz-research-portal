import Mathlib
import FareyDyadicSampling
import FareyCriticalEnergyDivergence

/-!
# FareyLogarithmicEnergy — Log-Laplace Energy, Residue Lower Bound & Quantitative Divergence

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyDyadicSampling` + `FareyCriticalEnergyDivergence`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms;
note: zero-driven lower bounds take the critical/off-critical zero explicitly as a theorem parameter).

Strengthens `FareyCriticalEnergyDivergence.lean` from `E(h) / h → +∞` to quantitative
logarithmic growth (using the sharp `δ / 2` Cauchy–Schwarz splitting):

- `logStateU t = exp(-t / 2) * scaleCReal (exp t)` and `cumLogU T = ∫₀ᵀ u(t)² dt`.
- Change of variables: `cumLogU T = ∫₁^{eᵀ} C(x)² / x² dx ≤ cumScaleI ⌊eᵀ⌋₊`.
- Laplace–Dirichlet identity for `Re s > 1`:
  `∫₀^∞ u(t) e^{-(s - 1/2) t} dt = ((1 - 2^{-s}) / s) * ζ(s + 1) / ζ(s)`.
- Linear-growth Laplace continuation & sharp bound
  `δ ‖F(ρ + δ)‖ ≤ √(M₀ δ + M · δ / (1 - e^{-δ}))` whenever `U(T) ≤ M₀ + M T`.
- Single simple critical zero lower bounds:
  `limsup_{J→∞} I(J) / ln J ≥ |R_ρ|²` and `limsup_{h→∞} E(h) / (h ln h) ≥ |R_ρ|² / (108 π²)`,
  where `R_ρ = (1 - 2^{-ρ}) ζ(ρ + 1) / (ρ ζ'(ρ))`.
- Off-critical zero (`1/2 < Re ρ < 1`) or multiple critical zero (`Re ρ = 1/2`, `ζ'(ρ) = 0`)
  forces unbounded `I(J) / ln J` and `E(h) / (h ln h)`.

**Honesty note:** Does not refute `E(h) = O_ε(h^{1+ε})` and does not resolve
`CollectiveEnergyBudget` or standalone Casu–Casu RH.
-/

open scoped BigOperators
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.FareyLogarithmicEnergy

open CasuCasu.FareyRamanujan
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyCriticalEnergyDivergence
open CasuCasu.FareyDyadicSampling

/-- Renormalized log-coordinate state `u(t) = e^{-t / 2} * C(e^t)`. -/
noncomputable def logStateU (t : ℝ) : ℝ :=
  Real.exp (-t / 2) * scaleCReal (Real.exp t)

/-- Cumulative logarithmic energy `U(T) = ∫₀ᵀ u(t)² dt`. -/
noncomputable def cumLogU (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, logStateU t ^ 2

/-- Mellin residue `R_ρ = (1 - 2^{-ρ}) ζ(ρ + 1) / (ρ ζ'(ρ))` at a simple critical zero `ρ`. -/
noncomputable def resRho (ρ : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-ρ)) * riemannZeta (ρ + 1) / (ρ * deriv riemannZeta ρ)

/-- Helper: `(x : ℂ) ^ w = exp (w * log x)` for `x > 0`. -/
lemma ofReal_cpow_eq_exp' {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

lemma abs_scaleCReal_le {x : ℝ} (hx : 1 ≤ x) : |scaleCReal x| ≤ x := by
  unfold scaleCReal scaleC
  calc |∑ n ∈ Finset.Ioc (⌊x⌋₊ / 2) ⌊x⌋₊, fareyF n|
      ≤ ∑ n ∈ Finset.Ioc (⌊x⌋₊ / 2) ⌊x⌋₊, |fareyF n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc (⌊x⌋₊ / 2) ⌊x⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => abs_fareyF_le_one n
    _ = ((⌊x⌋₊ - ⌊x⌋₊ / 2 : ℕ) : ℝ) := by simp [Nat.card_Ioc]
    _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    _ ≤ x := Nat.floor_le (by linarith)

lemma abs_logStateU_le {t : ℝ} (ht : 0 ≤ t) :
    |logStateU t| ≤ Real.exp (t / 2) := by
  unfold logStateU
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-t / 2) * |scaleCReal (Real.exp t)|
      ≤ Real.exp (-t / 2) * Real.exp t :=
        mul_le_mul_of_nonneg_left (abs_scaleCReal_le (Real.one_le_exp ht)) (Real.exp_pos _).le
    _ = Real.exp (t / 2) := by rw [← Real.exp_add]; congr 1; ring

lemma measurable_scaleCReal : Measurable scaleCReal := by
  unfold scaleCReal
  exact (measurable_of_countable scaleC).comp Nat.measurable_floor

lemma measurable_logStateU : Measurable logStateU := by
  unfold logStateU
  exact (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).mul
    (measurable_scaleCReal.comp Real.continuous_exp.measurable)

lemma integrableOn_logStateU_sq_Ioc {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => logStateU t ^ 2) (Set.Ioc a b) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ => logStateU t ^ 2) (volume.restrict (Set.Ioc a b)) :=
    (measurable_logStateU.pow_const 2).aestronglyMeasurable
  refine (integrableOn_const (C := Real.exp (max a b)) (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := abs_logStateU_le (le_trans ha ht.1.le)
  have h2 : logStateU t ^ 2 ≤ Real.exp t := by
    calc logStateU t ^ 2 = |logStateU t| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.exp (t / 2)) ^ 2 := by nlinarith [abs_nonneg (logStateU t), Real.exp_pos (t / 2)]
      _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact h2.trans (Real.exp_le_exp.mpr (le_trans ht.2 (le_max_right a b)))

/-- Exact real change of variables via `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`. -/
theorem cumLogU_eq_scale_int {T : ℝ} (hT : 0 ≤ T) :
    cumLogU T = ∫ x in (1 : ℝ)..Real.exp T, scaleCReal x ^ 2 / x ^ 2 := by
  unfold cumLogU
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (Real.one_le_exp hT)]
  have himg : Real.exp '' Set.Ioc (0 : ℝ) T = Set.Ioc (1 : ℝ) (Real.exp T) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩; exact ⟨Real.one_lt_exp_iff.mpr ht0, Real.exp_le_exp.mpr htT⟩
    · rintro ⟨hx1, hxT⟩
      exact ⟨Real.log x, ⟨Real.log_pos hx1, (Real.log_le_iff_le_exp (by linarith)).mpr hxT⟩,
        Real.exp_log (by linarith)⟩
  rw [← himg]
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioc (0 : ℝ) T)
    measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_injective.injOn)
    (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2)
  rw [hcv]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  unfold logStateU
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, mul_pow,
      show (Real.exp (-t / 2)) ^ 2 = Real.exp (-t) by rw [← Real.exp_nat_mul]; congr 1; ring]
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [Real.exp_neg]; field_simp [he]

/-- Helper: `cumScaleI K = ∫_{Ico 1 (K+1)} C(x)² / x² dx` for all `K ≥ 1`. -/
private lemma cumScaleI_eq_integral_Ico {K : ℕ} (hK : 1 ≤ K) :
    cumScaleI K = ∫ x in Set.Ico (1 : ℝ) ((K + 1 : ℕ) : ℝ), scaleCReal x ^ 2 / x ^ 2 := by
  have hint_all : ∀ j : ℕ, 1 ≤ j →
      (∫ x in Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ), scaleCReal x ^ 2 / x ^ 2) =
      scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := fun j hj => by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcongr : (∫ x in Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ), scaleCReal x ^ 2 / x ^ 2) =
        ∫ x in Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ), scaleC j ^ 2 * x ^ (-2 : ℤ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      rw [scaleCReal_eq_on_Ico hx.1 (by exact_mod_cast hx.2)]
      simp [div_eq_mul_inv, zpow_neg]
    rw [hcongr, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by push_cast; linarith),
        intervalIntegral.integral_const_mul]
    have hder : ∀ x ∈ Set.uIcc (j : ℝ) ((j + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ (-2 : ℤ)) x := fun x hx => by
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le hj_pos hx.1).ne'
      convert (hasDerivAt_inv hx_ne).neg using 1; simp [zpow_neg]
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-2 : ℤ)) (Set.uIcc (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le (by push_cast; linarith)]
      exact ContinuousOn.zpow₀ continuousOn_id (-2) (fun x hx => Or.inl (lt_of_lt_of_le hj_pos hx.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    push_cast; field_simp [hj_pos.ne', hj1_pos.ne']; ring
  unfold cumScaleI
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simpa using (hint_all 1 le_rfl).symm
  | succ m hm ih =>
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih, ← hint_all (m + 1) (by omega), add_comm]
    have hunion : Set.Ico (1 : ℝ) ((m + 1 + 1 : ℕ) : ℝ) =
        Set.Ico (1 : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Set.Ico ((m + 1 : ℕ) : ℝ) ((m + 1 + 1 : ℕ) : ℝ) :=
      (Set.Ico_union_Ico_eq_Ico (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by push_cast; linarith)).symm
    have hInt : ∀ a b : ℝ, 1 ≤ a →
        IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ico a b) volume := fun a b ha => by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
        ((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_le_one (by
        have hx1 : 1 ≤ x := le_trans ha hx.1; positivity)]
      have hC := abs_scaleCReal_le (le_trans ha hx.1)
      calc scaleCReal x ^ 2 = |scaleCReal x| ^ 2 := (sq_abs _).symm
        _ ≤ x ^ 2 := by nlinarith [abs_nonneg (scaleCReal x)]
    rw [hunion, MeasureTheory.setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
        (hInt 1 _ le_rfl) (hInt _ _ (by exact_mod_cast (by omega : 1 ≤ m + 1)))]

/-- Exact comparison between `cumLogU T` and the discrete scale energy `cumScaleI`. -/
theorem cumLogU_le_cumScaleI {T : ℝ} (hT : 0 ≤ T) :
    cumLogU T ≤ cumScaleI ⌊Real.exp T⌋₊ := by
  rw [cumLogU_eq_scale_int hT, intervalIntegral.integral_of_le (Real.one_le_exp hT)]
  set J := ⌊Real.exp T⌋₊
  have hJ1 : 1 ≤ J := Nat.le_floor (by push_cast; exact Real.one_le_exp hT)
  have hsub : Set.Ioc (1 : ℝ) (Real.exp T) ⊆ Set.Ioc (1 : ℝ) ((J + 1 : ℕ) : ℝ) :=
    Set.Ioc_subset_Ioc_right (by push_cast; exact (Nat.lt_floor_add_one (Real.exp T)).le)
  have hInt_big : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2)
      (Set.Ioc (1 : ℝ) ((J + 1 : ℕ) : ℝ)) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_le_one (by positivity)]
    have hC := abs_scaleCReal_le hx.1.le
    calc scaleCReal x ^ 2 = |scaleCReal x| ^ 2 := (sq_abs _).symm
      _ ≤ x ^ 2 := by nlinarith [abs_nonneg (scaleCReal x)]
  rw [cumScaleI_eq_integral_Ico hJ1, MeasureTheory.integral_Ico_eq_integral_Ioc]
  exact MeasureTheory.setIntegral_mono_set hInt_big
    (Filter.Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE

/-- Discrete lower comparison: `cumScaleI (⌊eᵀ⌋₊ - 1) ≤ cumLogU T` for `T ≥ 0`. -/
theorem cumScaleI_le_cumLogU {T : ℝ} (hT : 0 ≤ T) :
    cumScaleI (⌊Real.exp T⌋₊ - 1) ≤ cumLogU T := by
  rw [cumLogU_eq_scale_int hT, intervalIntegral.integral_of_le (Real.one_le_exp hT)]
  set J := ⌊Real.exp T⌋₊
  by_cases hJ2 : 2 ≤ J
  · set K := J - 1
    have hK1 : 1 ≤ K := by omega
    have hsub : Set.Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ) ⊆ Set.Ioc (1 : ℝ) (Real.exp T) :=
      Set.Ioc_subset_Ioc_right (by
        have heq : K + 1 = J := by omega
        rw [heq]; exact Nat.floor_le (Real.exp_pos T).le)
    have hInt_big : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2)
        (Set.Ioc (1 : ℝ) (Real.exp T)) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        ((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_le_one (by positivity)]
      have hC := abs_scaleCReal_le hx.1.le
      calc scaleCReal x ^ 2 = |scaleCReal x| ^ 2 := (sq_abs _).symm
        _ ≤ x ^ 2 := by nlinarith [abs_nonneg (scaleCReal x)]
    rw [cumScaleI_eq_integral_Ico hK1, MeasureTheory.integral_Ico_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set hInt_big
      (Filter.Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
  · have h0 : J - 1 = 0 := by omega
    rw [h0]; unfold cumScaleI
    simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity

/-- Laplace–Dirichlet identity on `Re s > 1`:
`∫₀^∞ u(t) e^{-(s - 1/2) t} dt = ((1 - 2^{-s}) / s) * ζ(s + 1) / ζ(s)`. -/
theorem laplace_logStateU_eq {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))) =
      ((1 - (2 : ℂ) ^ (-s)) / s) * (riemannZeta (s + 1) / riemannZeta s) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.one_lt_exp_iff.mpr ht
    · intro hx; exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (by linarith)⟩
  rw [← mellin_scaleCReal_eq hs, ← himg]
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_injective.injOn)
    (fun x : ℝ => (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1))
  rw [hcv]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold logStateU
  rw [abs_of_pos (Real.exp_pos t), Complex.real_smul,
      ofReal_cpow_eq_exp' (Real.exp_pos t) (-s - 1), Real.log_exp]
  push_cast
  calc Complex.exp (-(t : ℂ) / 2) * (scaleCReal (Real.exp t) : ℂ) *
        Complex.exp (-(s - 1 / 2) * (t : ℂ))
      = (scaleCReal (Real.exp t) : ℂ) *
        (Complex.exp (-(t : ℂ) / 2) * Complex.exp (-(s - 1 / 2) * (t : ℂ))) := by ring
    _ = (scaleCReal (Real.exp t) : ℂ) *
        (Complex.exp (t : ℂ) * Complex.exp ((-s - 1) * (t : ℂ))) := by
          congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    _ = Complex.exp (t : ℂ) * ((scaleCReal (Real.exp t) : ℂ) *
        Complex.exp ((-s - 1) * (t : ℂ))) := by ring

/-- **Sharp damped `L²` bound from linear cumulative energy** (`U(T) ≤ M₀ + M T`):
uses unit-interval summation by parts (zero Fubini needed!). -/
theorem damped_L2_le_of_linear_growth {M₀ M δ : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T) :
    IntegrableOn (fun t : ℝ => logStateU t ^ 2 * Real.exp (-δ * t)) (Set.Ioi 0) volume ∧
      δ * (∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) ≤
        M₀ * δ + M * (δ / (1 - Real.exp (-δ))) := by
  let a : ℕ → ℝ := fun k => ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k =>
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hsum_a : ∀ N : ℕ, (∑ k ∈ Finset.range N, a k) = cumLogU (N : ℝ) := fun N => by
    induction N with
    | zero => simp [cumLogU]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold cumLogU
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg m),
          intervalIntegral.integral_of_le (Nat.cast_nonneg (m + 1))]
      have hunion : Set.Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Set.Ioc (0 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg m) (by push_cast; linarith)).symm
      rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_logStateU_sq_Ioc le_rfl) (integrableOn_logStateU_sq_Ioc (Nat.cast_nonneg m))]
  set r : ℝ := Real.exp (-δ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), a k * r ^ k) ≤ M₀ + M / (1 - r) := fun N => by
    have hsbp : (∑ k ∈ Finset.range (N + 1), a k * r ^ k) =
        cumLogU ((N + 1 : ℕ) : ℝ) * r ^ N +
          (1 - r) * ∑ k ∈ Finset.range N, cumLogU ((k + 1 : ℕ) : ℝ) * r ^ k := by
      induction N with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        simpa using hsum_a 1
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have ha_eq : a (m + 1) = cumLogU ((m + 2 : ℕ) : ℝ) - cumLogU ((m + 1 : ℕ) : ℝ) := by
          rw [← hsum_a (m + 2), ← hsum_a (m + 1), Finset.sum_range_succ]; ring
        rw [ha_eq, pow_succ]; ring
    rw [hsbp]
    have hbd1 : cumLogU ((N + 1 : ℕ) : ℝ) * r ^ N ≤ (M₀ + M * ((N + 1 : ℕ) : ℝ)) * r ^ N :=
      mul_le_mul_of_nonneg_right (hU _ (Nat.cast_nonneg _)) (pow_nonneg hr_pos.le _)
    have hbd2 : (∑ k ∈ Finset.range N, cumLogU ((k + 1 : ℕ) : ℝ) * r ^ k) ≤
        ∑ k ∈ Finset.range N, (M₀ + M * ((k + 1 : ℕ) : ℝ)) * r ^ k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hU _ (Nat.cast_nonneg _)) (pow_nonneg hr_pos.le _)
    have hsplit_sbp : ∀ n : ℕ,
        (M₀ + M * ((n + 1 : ℕ) : ℝ)) * r ^ n +
          (1 - r) * ∑ k ∈ Finset.range n, (M₀ + M * ((k + 1 : ℕ) : ℝ)) * r ^ k =
        M₀ + M * ∑ k ∈ Finset.range (n + 1), r ^ k := fun n => by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
        have hstep : (M₀ + M * ((m + 1 + 1 : ℕ) : ℝ)) * (r ^ m * r) +
            (1 - r) * ((M₀ + M * ((m + 1 : ℕ) : ℝ)) * r ^ m) =
            (M₀ + M * ((m + 1 : ℕ) : ℝ)) * r ^ m + M * (r ^ m * r) := by push_cast; ring
        linarith
    have hgeo : (∑ k ∈ Finset.range (N + 1), r ^ k) ≤ (1 - r)⁻¹ := by
      have hg := hasSum_geometric_of_lt_one hr_pos.le hr_lt
      exact (hg.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ => pow_nonneg hr_pos.le _).trans_eq hg.tsum_eq
    calc cumLogU ((N + 1 : ℕ) : ℝ) * r ^ N +
          (1 - r) * ∑ k ∈ Finset.range N, cumLogU ((k + 1 : ℕ) : ℝ) * r ^ k
        ≤ (M₀ + M * ((N + 1 : ℕ) : ℝ)) * r ^ N +
          (1 - r) * ∑ k ∈ Finset.range N, (M₀ + M * ((k + 1 : ℕ) : ℝ)) * r ^ k :=
          add_le_add hbd1 (mul_le_mul_of_nonneg_left hbd2 h1r_pos.le)
      _ = M₀ + M * ∑ k ∈ Finset.range (N + 1), r ^ k := hsplit_sbp N
      _ ≤ M₀ + M * (1 - r)⁻¹ := by linarith [mul_le_mul_of_nonneg_left hgeo hM]
      _ = M₀ + M / (1 - r) := by rw [div_eq_mul_inv]
  have hunion : Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases hint : ∃ n : ℕ, t = (n : ℝ)
      · rcases hint with ⟨n, rfl⟩
        have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
        exact ⟨n - 1, by exact_mod_cast (by omega : n - 1 < n), by exact_mod_cast (by omega : n ≤ n - 1 + 1)⟩
      · refine ⟨⌊t⌋₊, ?_, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
        exact lt_of_le_of_ne (Nat.floor_le ht.le) fun heq => hint ⟨⌊t⌋₊, heq.symm⟩
    · rintro ⟨k, hk0, _⟩; exact lt_of_le_of_lt (Nat.cast_nonneg k) hk0
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
      linarith [hi.2, hj.1]
    · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
      linarith [hj.2, hi.1]
  have hmeas_g : Measurable (fun t : ℝ => logStateU t ^ 2 * Real.exp (-δ * t)) :=
    (measurable_logStateU.pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hpiece_int : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ => logStateU t ^ 2 * Real.exp (-δ * t))
        (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) volume := fun k => by
    refine ((integrableOn_logStateU_sq_Ioc (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (Nat.cast_nonneg k)).const_mul (1 : ℝ)).mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), one_mul]
    have he1 : Real.exp (-δ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) k])
    exact mul_le_of_le_one_right (sq_nonneg _) he1
  have hpiece_le : ∀ k : ℕ,
      (∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) ≤
      a k * r ^ k := fun k => by
    have hconst : (∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2 * r ^ k) = a k * r ^ k :=
      MeasureTheory.integral_mul_const _ _
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on (hpiece_int k)
      ((integrableOn_logStateU_sq_Ioc (Nat.cast_nonneg k)).mul_const _) measurableSet_Ioc fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hrk : r ^ k = Real.exp (-δ * (k : ℝ)) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hrk]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hsum_le : Summable (fun k : ℕ => a k * r ^ k) :=
    summable_of_sum_range_le (c := M₀ + M / (1 - r))
      (fun k => mul_nonneg (ha_nn k) (pow_nonneg hr_pos.le _))
      (fun N => by
        cases N with
        | zero => simp; positivity
        | succ m => exact hpart m)
  have htsum_bd : (∑' k : ℕ, a k * r ^ k) ≤ M₀ + M / (1 - r) :=
    hsum_le.tsum_le_of_sum_range_le fun N => by
      cases N with
      | zero => simp; positivity
      | succ m => exact hpart m
  have hInt_global : IntegrableOn (fun t : ℝ => logStateU t ^ 2 * Real.exp (-δ * t)) (Set.Ioi 0) volume := by
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    show (∫⁻ t in Set.Ioi (0 : ℝ), ‖logStateU t ^ 2 * Real.exp (-δ * t)‖ₑ) < ⊤
    rw [hunion, MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
    have hle : (∑' k : ℕ, ∫⁻ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖logStateU t ^ 2 * Real.exp (-δ * t)‖ₑ) ≤
        ∑' k : ℕ, ENNReal.ofReal (a k * r ^ k) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      have h1 : (∫⁻ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖logStateU t ^ 2 * Real.exp (-δ * t)‖ₑ) =
          ENNReal.ofReal (∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hpiece_int k)
          (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun _ _ => by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      rw [h1]; exact ENNReal.ofReal_le_ofReal (hpiece_le k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha_nn k) (pow_nonneg hr_pos.le _)) hsum_le] at hle
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hInt_global, ?_⟩
  have hsplit_int : (∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) =
      ∑' k : ℕ, ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2 * Real.exp (-δ * t) := by
    rw [hunion]
    exact MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) hdisj (hunion ▸ hInt_global)
  have hsumm_p : Summable (fun k : ℕ =>
      ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) :=
    Summable.of_nonneg_of_le (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hpiece_le hsum_le
  have hint_le : (∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)) ≤ M₀ + M / (1 - r) := by
    rw [hsplit_int]
    exact (hsumm_p.tsum_le_tsum hpiece_le hsum_le).trans htsum_bd
  calc δ * ∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * Real.exp (-δ * t)
      ≤ δ * (M₀ + M / (1 - r)) := mul_le_mul_of_nonneg_left hint_le hδ.le
    _ = M₀ * δ + M * (δ / (1 - Real.exp (-δ))) := by dsimp only [r]; ring

/-- Exact sharp `η = s.re - 1/2` Laplace bound under `U(T) ≤ M₀ + M T`:
`(s.re - 1/2) * ‖F(s)‖ ≤ √(M₀ (s.re - 1/2) + M · (s.re - 1/2) / (1 - e^{-(s.re - 1/2)}))`. -/
theorem laplace_integrable_and_bound_sharp {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T) {s : ℂ} (hs : 1 / 2 < s.re) :
    let η := s.re - 1 / 2
    IntegrableOn (fun t : ℝ => (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ)))
        (Set.Ioi 0) volume ∧
      η * ‖∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))‖ ≤
        Real.sqrt (M₀ * η + M * (η / (1 - Real.exp (-η)))) := by
  intro η
  have hη : 0 < η := by dsimp only [η]; linarith
  have hL2_η := damped_L2_le_of_linear_growth hM₀ hM hη hU
  have hE_η : IntegrableOn (fun t : ℝ => Real.exp (-η * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hE_η_val : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t)) = 1 / η := by
    rw [integral_exp_mul_Ioi (by linarith) 0]; simp
  have hnorm_eq : ∀ t : ℝ, ‖(logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))‖ =
      |logStateU t| * Real.exp (-η * t) := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
  set A : ℝ := ∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * Real.exp (-η * t)
  have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hamgm : ∀ α : ℝ, 0 < α → ∀ t : ℝ,
      |logStateU t| * Real.exp (-η * t) ≤
        (α / 2) * (logStateU t ^ 2 * Real.exp (-η * t)) + (1 / (2 * α)) * Real.exp (-η * t) := by
    intro α hα t
    have h1 : |logStateU t| ≤ (α / 2) * logStateU t ^ 2 + 1 / (2 * α) := by
      have h2 : 2 * α * |logStateU t| ≤ α ^ 2 * logStateU t ^ 2 + 1 := by
        rw [← sq_abs (logStateU t)]; nlinarith [sq_nonneg (α * |logStateU t| - 1)]
      rw [show (α / 2) * logStateU t ^ 2 + 1 / (2 * α) = (α ^ 2 * logStateU t ^ 2 + 1) / (2 * α) by
        field_simp [hα.ne']]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc |logStateU t| * Real.exp (-η * t)
        ≤ ((α / 2) * logStateU t ^ 2 + 1 / (2 * α)) * Real.exp (-η * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (α / 2) * (logStateU t ^ 2 * Real.exp (-η * t)) + (1 / (2 * α)) * Real.exp (-η * t) := by ring
  have hInt_F : IntegrableOn
      (fun t : ℝ => (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))) (Set.Ioi 0) volume := by
    have hm : AEStronglyMeasurable
        (fun t : ℝ => (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ)))
        (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.measurable.comp measurable_logStateU).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    refine ((hL2_η.1.const_mul (1 / 2)).add (hE_η.const_mul (1 / 2))).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [hnorm_eq t]; simpa using hamgm 1 one_pos t
  refine ⟨hInt_F, ?_⟩
  have hbd_α : ∀ α : ℝ, 0 < α →
      (∫ t in Set.Ioi (0 : ℝ), |logStateU t| * Real.exp (-η * t)) ≤ (α / 2) * A + (1 / (2 * α)) * (1 / η) := by
    intro α hα
    have hl_int : IntegrableOn (fun t : ℝ => |logStateU t| * Real.exp (-η * t)) (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun hInt_F.norm (fun t _ => hnorm_eq t) measurableSet_Ioi
    have hr_int : IntegrableOn
        (fun t : ℝ => (α / 2) * (logStateU t ^ 2 * Real.exp (-η * t)) + (1 / (2 * α)) * Real.exp (-η * t))
        (Set.Ioi 0) volume :=
      (hL2_η.1.const_mul (α / 2)).add (hE_η.const_mul (1 / (2 * α)))
    have h1 := MeasureTheory.setIntegral_mono_on hl_int hr_int measurableSet_Ioi (fun t _ => hamgm α hα t)
    rw [MeasureTheory.integral_add (hL2_η.1.const_mul _) (hE_η.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hE_η_val] at h1
    exact h1
  have hCS : (∫ t in Set.Ioi (0 : ℝ), |logStateU t| * Real.exp (-η * t)) ≤ Real.sqrt A / Real.sqrt η := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      set L0 := ∫ t in Set.Ioi (0 : ℝ), |logStateU t| * Real.exp (-η * t)
      have hL0_pos : 0 < L0 := by simp [hA0] at hgt; exact hgt
      have h := hbd_α (1 / (η * L0)) (by positivity)
      rw [hA0] at h; field_simp [hη.ne', hL0_pos.ne'] at h
      have hpos : 0 < L0 ^ 2 * η := by positivity
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hbd_α (1 / Real.sqrt (A * η)) (by positivity)
      refine h.trans_eq ?_
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      rw [Real.sqrt_mul hA_nn]
      field_simp [hsA, hsη, hη.ne']
      have h1 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
      have h2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
      nlinarith
  have hF_norm : ‖∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))‖ ≤
      Real.sqrt A / Real.sqrt η := by
    calc _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi (0 : ℝ), |logStateU t| * Real.exp (-η * t) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => hnorm_eq t
      _ ≤ Real.sqrt A / Real.sqrt η := hCS
  calc η * _ ≤ η * (Real.sqrt A / Real.sqrt η) := mul_le_mul_of_nonneg_left hF_norm hη.le
    _ = Real.sqrt (η * A) := by
        rw [Real.sqrt_mul hη.le]
        have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
        have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
        field_simp [hsη]; nlinarith [Real.sqrt_nonneg A]
    _ ≤ Real.sqrt (M₀ * η + M * (η / (1 - Real.exp (-η)))) := Real.sqrt_le_sqrt hL2_η.2

/-- Holomorphicity of the Laplace transform on `Re s > 1/2` whenever `U(T) ≤ M₀ + M T`. -/
theorem laplace_differentiableOn_of_linear {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ)))
      {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : 1 / 2 < s₀.re := hs₀
  set δ : ℝ := (s₀.re - 1 / 2) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hgt : 1 / 2 < (((s₀.re - 2 * δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; dsimp only [δ]; linarith
  let Φ : ℂ → ℝ → ℂ := fun s t => (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))
  let Φ' : ℂ → ℝ → ℂ := fun s t => -((t : ℂ) * Φ s t)
  let bound : ℝ → ℝ := fun t => (1 / δ) * ‖Φ ((s₀.re - 2 * δ : ℝ) : ℂ) t‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((laplace_integrable_and_bound_sharp hM₀ hM hU hgt).1.norm).const_mul (1 / δ)
  have hF_deriv : HasDerivAt (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), Φ s t)
      (∫ t in Set.Ioi (0 : ℝ), Φ' s₀ t) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun s =>
        ((Complex.continuous_ofReal.measurable.comp measurable_logStateU).mul
          (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · exact (laplace_integrable_and_bound_sharp hM₀ hM hU hs₀_gt).1
    · exact ((Complex.continuous_ofReal.measurable.mul
        ((Complex.continuous_ofReal.measurable.comp measurable_logStateU).mul
          (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable)))).neg).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs_ball
      have ht_nn : 0 ≤ t := ht.le
      have hs_re : s₀.re - δ < s.re := by
        have hd : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
        simp only [Complex.sub_re] at this; linarith [(abs_lt.mp this).1]
      have ht_le : t ≤ (1 / δ) * Real.exp (δ * t) := by
        have := Real.add_one_le_exp (δ * t)
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      dsimp only [Φ', Φ, bound]
      have hre_norm : ∀ w : ℂ,
          ‖(logStateU t : ℂ) * Complex.exp (-(w - 1 / 2) * (t : ℂ))‖ =
          |logStateU t| * Real.exp (-(w.re - 1 / 2) * t) := fun w => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        congr 2
        simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
        rw [hhalf]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hre_norm s,
          hre_norm ((s₀.re - 2 * δ : ℝ) : ℂ), Complex.ofReal_re]
      calc t * (|logStateU t| * Real.exp (-(s.re - 1 / 2) * t))
          ≤ ((1 / δ) * Real.exp (δ * t)) * (|logStateU t| * Real.exp (-(s.re - 1 / 2) * t)) :=
            mul_le_mul_of_nonneg_right ht_le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ = (1 / δ) * (|logStateU t| * Real.exp ((δ - (s.re - 1 / 2)) * t)) := by
            have : Real.exp (δ * t) * Real.exp (-(s.re - 1 / 2) * t) =
                Real.exp ((δ - (s.re - 1 / 2)) * t) := by rw [← Real.exp_add]; congr 1; ring
            rw [mul_assoc, mul_left_comm (Real.exp (δ * t)), this]
        _ ≤ (1 / δ) * (|logStateU t| * Real.exp (-((s₀.re - 2 * δ) - 1 / 2) * t)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact Real.exp_le_exp.mpr (by nlinarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
      have h1 : HasDerivAt (fun w : ℂ => -(w - 1 / 2) * (t : ℂ)) (-(t : ℂ)) s := by
        simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).neg.mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (logStateU t : ℂ)
      dsimp only [Φ, Φ']
      convert h2 using 1; ring
  exact hF_deriv.differentiableAt.differentiableWithinAt

/-- Analytic continuation of `F(s) * s * ζ(s) = (1 - 2^{-s}) ζ(s + 1)` to `Re s > 1/2, s ≠ 1`
under linear cumulative energy `U(T) ≤ M₀ + M T`. -/
theorem laplace_identity_half_plane_of_linear {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    (∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(s - 1 / 2) * (t : ℂ))) *
        s * riemannZeta s =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta (s + 1) := by
  let U : Set ℂ := {w : ℂ | 1 / 2 < w.re}
  let F : ℂ → ℂ := fun w =>
    ∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-(w - 1 / 2) * (t : ℂ))
  let U1 : Set ℂ := U \ {1}
  have hU1_open : IsOpen U1 := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU1_conn : IsPreconnected U1 := by
    have hmem_path : ∀ z ∈ U1, JoinedIn U1 z (2 : ℂ) := by
      intro z ⟨hz_re, hz_ne⟩
      have hz_re' : 1 / 2 < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 1 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U1 z w := by
          have hpc := (convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩
          exact (hpc.joinedIn z (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun p hp => by
            rcases hp with ⟨a, b, _, _, hab, rfl⟩
            have hp_re : (a • z + b • w).re = z.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]
              linear_combination z.re * hab
            refine ⟨by change 1 / 2 < (a • z + b • w).re; linarith, fun h => ?_⟩
            have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
            rw [hp_re, Complex.one_re] at this; exact hre_ne this
        have h2 : JoinedIn U1 w (2 : ℂ) := by
          have hpc := (convex_segment w (2 : ℂ)).isPathConnected ⟨w, left_mem_segment ℝ w 2⟩
          exact (hpc.joinedIn w (left_mem_segment ℝ w 2) 2 (right_mem_segment ℝ w 2)).mono fun p hp => by
            rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
            have hp_re : (a • w + b • (2 : ℂ)).re = a * z.re + b * 2 := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]; norm_num
            have hp_im : (a • w + b • (2 : ℂ)).im = a := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, w]; norm_num
            refine ⟨by
              change 1 / 2 < (a • w + b • (2 : ℂ)).re; rw [hp_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · nlinarith, fun h => ?_⟩
            have hmem := Set.mem_singleton_iff.mp h
            have hre1 : a * z.re + b * 2 = 1 := by have := congrArg Complex.re hmem; rwa [hp_re, Complex.one_re] at this
            have him0 : a = 0 := by have := congrArg Complex.im hmem; rwa [hp_im, Complex.one_im] at this
            rw [him0, show b = 1 by linarith] at hre1; norm_num at hre1
        exact h1.trans h2
      · have hpc := (convex_segment z (2 : ℂ)).isPathConnected ⟨z, left_mem_segment ℝ z 2⟩
        exact (hpc.joinedIn z (left_mem_segment ℝ z 2) 2 (right_mem_segment ℝ z 2)).mono fun p hp => by
          rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
          have hp_re : (a • z + b • (2 : ℂ)).re = a * z.re + b * 2 := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]; norm_num
          have hp_im : (a • z + b • (2 : ℂ)).im = a * z.im := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; norm_num
          refine ⟨by
            change 1 / 2 < (a • z + b • (2 : ℂ)).re; rw [hp_re]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have : a = 1 := by linarith
              subst this; linarith
            · nlinarith, fun h => ?_⟩
          have hmem := Set.mem_singleton_iff.mp h
          have hre1 : a * z.re + b * 2 = 1 := by have := congrArg Complex.re hmem; rwa [hp_re, Complex.one_re] at this
          have him0 : a * z.im = 0 := by have := congrArg Complex.im hmem; rwa [hp_im, Complex.one_im] at this
          have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
          rw [ha0, show b = 1 by linarith] at hre1; norm_num at hre1
    have h2in : (2 : ℂ) ∈ U1 := ⟨by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
    exact (show IsPathConnected U1 from ⟨2, h2in, fun {y} hy => (hmem_path y hy).symm⟩).isConnected.isPreconnected
  let L : ℂ → ℂ := fun w => F w * w * riemannZeta w
  let R : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (-w)) * riemannZeta (w + 1)
  have hF_diff : DifferentiableOn ℂ F U1 := (laplace_differentiableOn_of_linear hM₀ hM hU).mono Set.sdiff_subset
  have hL_an : AnalyticOnNhd ℂ L U1 := DifferentiableOn.analyticOnNhd (fun w hw =>
    (((hF_diff.differentiableAt (hU1_open.mem_nhds hw)).mul differentiableAt_id).mul
      (differentiableAt_riemannZeta hw.2)).differentiableWithinAt) hU1_open
  have hR_an : AnalyticOnNhd ℂ R U1 := DifferentiableOn.analyticOnNhd (fun w hw => by
    have hw1 : w + 1 ≠ 1 := fun h => by
      have hw0 : w = 0 := by linear_combination h
      have hr : 1 / 2 < w.re := hw.1; rw [hw0, Complex.zero_re] at hr; norm_num at hr
    exact (((differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num)))).mul
      ((differentiableAt_riemannZeta hw1).comp w (differentiableAt_id.add_const 1))).differentiableWithinAt) hU1_open
  have h2_mem : (2 : ℂ) ∈ U1 := ⟨by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re : 1 < w.re := by
      have hd : ‖w - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - 2)).trans_lt hd
      simp only [Complex.sub_re] at this; norm_num at this; linarith [(abs_lt.mp this).1]
    have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re; norm_num at hw_re
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re.le
    dsimp only [L, R, F]; rw [laplace_logStateU_eq hw_re]; field_simp [hw0, hzw]
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU1_conn h2_mem hev ⟨hs, hs1⟩

/-- Helper: `δ / (1 - exp (-δ)) → 1` as `δ → 0⁺`. -/
lemma tendsto_div_one_sub_exp_neg :
    Tendsto (fun δ : ℝ => δ / (1 - Real.exp (-δ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    simpa using this
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hgt : Tendsto (fun δ : ℝ => (δ⁻¹ * (1 - Real.exp (-δ)))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (1⁻¹)) := by
    have h1 := hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => hx.ne')
    have h2 := h1.inv₀ one_ne_zero
    exact h2.congr fun δ => by simp [smul_eq_mul]
  rw [inv_one] at hgt
  refine hgt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδp : 0 < δ := Set.mem_Ioi.mp hδ
  have hne : 1 - Real.exp (-δ) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -δ < 0)]
  field_simp [hδp.ne', hne]

/-- Helper: `(1 - 2^{-ρ}) ζ(ρ + 1) ≠ 0` whenever `1/2 ≤ Re ρ`. -/
lemma numerator_ne_zero {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    (1 - (2 : ℂ) ^ (-ρ)) * riemannZeta (ρ + 1) ≠ 0 := by
  refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  intro h
  have hn : ‖(2 : ℂ) ^ (-ρ)‖ = 1 := by rw [show (2 : ℂ) ^ (-ρ) = 1 by linear_combination -h, norm_one]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re] at hn
  have hlt : (2 : ℝ) ^ (-ρ.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  linarith

private lemma tendsto_add_ofReal_nhdsGT (ρ : ℂ) :
    Tendsto (fun δ : ℝ => ρ + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
  have h0 : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := ρ)).add h0

/-- Helper: `δ * F(ρ + δ) → resRho ρ` as `δ → 0⁺` for a simple critical zero `ρ`. -/
lemma tendsto_mul_laplace_resRho {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T)
    {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) (hζρ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0) :
    Tendsto (fun δ : ℝ => (δ : ℂ) *
      (∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-((ρ + (δ : ℂ)) - 1 / 2) * (t : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (resRho ρ)) := by
  have hρ_ne0 : ρ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hρ_re; norm_num at hρ_re
  have hρ_ne1 : ρ ≠ 1 := by intro h; rw [h, Complex.one_re] at hρ_re; norm_num at hρ_re
  have hnum_t : Tendsto (fun δ : ℝ => (1 - (2 : ℂ) ^ (-(ρ + (δ : ℂ)))) * riemannZeta ((ρ + (δ : ℂ)) + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (2 : ℂ) ^ (-ρ)) * riemannZeta (ρ + 1))) := by
    have hc1 : ContinuousAt (fun w : ℂ => 1 - (2 : ℂ) ^ (-w)) ρ :=
      continuousAt_const.sub (continuousAt_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
    have hc2 : ContinuousAt (fun w : ℂ => riemannZeta (w + 1)) ρ :=
      (differentiableAt_riemannZeta (fun h => hρ_ne0 (by linear_combination h))).continuousAt.comp
        (f := fun w : ℂ => w + 1) (continuousAt_id.add continuousAt_const)
    exact (hc1.mul hc2).tendsto.comp (tendsto_add_ofReal_nhdsGT ρ)
  have hden_t : Tendsto (fun δ : ℝ => (ρ + (δ : ℂ)) * ((riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ * deriv riemannZeta ρ)) := by
    have hadd_ne : Tendsto (fun δ : ℝ => ρ + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] ρ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_ofReal_nhdsGT ρ)
        (by filter_upwards [self_mem_nhdsWithin] with δ hδ h
            have := congrArg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re] at this
            linarith [Set.mem_Ioi.mp hδ])
    have hsl := ((hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hρ_ne1).hasDerivAt).comp hadd_ne).congr
      (fun δ => by simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]; rfl)
    exact (tendsto_add_ofReal_nhdsGT ρ).mul hsl
  have hquot := hnum_t.div hden_t (mul_ne_zero hρ_ne0 hζ')
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
  have hre_gt : 1 / 2 < (ρ + (δ : ℂ)).re := by simp [hρ_re, hδ.1]
  have hne1 : ρ + (δ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hρ_re] at this; linarith [hδ.2]
  have hid := laplace_identity_half_plane_of_linear hM₀ hM hU hre_gt hne1
  have hδc_ne : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  show ((1 - (2 : ℂ) ^ (-(ρ + (δ : ℂ)))) * riemannZeta ((ρ + (δ : ℂ)) + 1)) /
      ((ρ + (δ : ℂ)) * ((riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ))) =
    (δ : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-((ρ + (δ : ℂ)) - 1 / 2) * (t : ℂ))
  rw [hζρ, sub_zero]
  by_cases hz : riemannZeta (ρ + (δ : ℂ)) = 0
  · rw [hz, mul_zero] at hid
    exfalso; exact numerator_ne_zero hre_gt.le hid.symm
  · have hρδ_ne : ρ + (δ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [hρ_re] at this; linarith [hδ.1]
    have hmul : (ρ + (δ : ℂ)) * (riemannZeta (ρ + (δ : ℂ)) / (δ : ℂ)) ≠ 0 :=
      mul_ne_zero hρδ_ne (div_ne_zero hz hδc_ne)
    rw [div_eq_iff hmul, ← hid]; field_simp [hδc_ne]

/-- **Sharp linear-growth lower bound from a single simple critical zero:**
if `U(T) ≤ M₀ + M T` for all `T ≥ 0`, then `‖R_ρ‖² ≤ M`. -/
theorem single_zero_linear_coeff_ge {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T)
    {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) (hζρ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0) :
    ‖resRho ρ‖ ^ 2 ≤ M := by
  have hlhs := (tendsto_mul_laplace_resRho hM₀ hM hU hρ_re hζρ hζ').norm
  have hrhs : Tendsto (fun δ : ℝ => Real.sqrt (M₀ * δ + M * (δ / (1 - Real.exp (-δ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt M)) := by
    have hid0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun δ : ℝ => M₀ * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M₀)).mul hid0
    have h2 : Tendsto (fun δ : ℝ => M * (δ / (1 - Real.exp (-δ)))) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).mul tendsto_div_one_sub_exp_neg
    have h3 : Tendsto (fun δ : ℝ => M₀ * δ + M * (δ / (1 - Real.exp (-δ)))) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
      simpa using h1.add h2
    exact Real.continuous_sqrt.continuousAt.tendsto.comp h3
  have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ‖(δ : ℂ) * (∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-((ρ + (δ : ℂ)) - 1 / 2) * (t : ℂ)))‖ ≤
      Real.sqrt (M₀ * δ + M * (δ / (1 - Real.exp (-δ)))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hre : 1 / 2 < (ρ + (δ : ℂ)).re := by simp [hρ_re, Set.mem_Ioi.mp hδ]
    have hη : (ρ + (δ : ℂ)).re - 1 / 2 = δ := by simp [hρ_re]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Set.mem_Ioi.mp hδ).le]
    have hb := (laplace_integrable_and_bound_sharp hM₀ hM hU hre).2
    rwa [hη] at hb
  have hnorm_le : ‖resRho ρ‖ ≤ Real.sqrt M := le_of_tendsto_of_tendsto hlhs hrhs hle
  calc ‖resRho ρ‖ ^ 2 ≤ Real.sqrt M ^ 2 := by nlinarith [norm_nonneg (resRho ρ), Real.sqrt_nonneg M]
    _ = M := Real.sq_sqrt hM

/-- **Sharp `limsup` bound on `I(J) / ln J`:** for any simple critical zero `ρ`,
every `M < ‖R_ρ‖²` is exceeded by `I(J) / ln J` for arbitrarily large `J`. -/
theorem single_zero_cumScaleI_limsup_ge
    {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) (hζρ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0)
    {M : ℝ} (hM_lt : M < ‖resRho ρ‖ ^ 2) :
    ∀ J0 : ℕ, ∃ J : ℕ, J0 ≤ J ∧ 2 ≤ J ∧ M ≤ cumScaleI J / Real.log (J : ℝ) := by
  by_contra h
  push Not at h
  rcases h with ⟨J0, hJ0⟩
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hM'_lt : M' < ‖resRho ρ‖ ^ 2 := max_lt hM_lt (by
    have hne : resRho ρ ≠ 0 := div_ne_zero (numerator_ne_zero hρ_re.ge)
      (mul_ne_zero (fun h0 => by rw [h0, Complex.zero_re] at hρ_re; norm_num at hρ_re) hζ')
    exact sq_pos_of_pos (norm_pos_iff.mpr hne))
  set M₀ : ℝ := cumScaleI (max J0 2)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => by positivity
  have hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M' * T := fun T hT => by
    have hle1 := cumLogU_le_cumScaleI hT
    set J := ⌊Real.exp T⌋₊
    by_cases hJ : max J0 2 ≤ J
    · have hJ0' : J0 ≤ J := le_trans (le_max_left _ _) hJ
      have hJ2' : 2 ≤ J := le_trans (le_max_right _ _) hJ
      have hlog_pos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
      have hlt : cumScaleI J / Real.log (J : ℝ) < M := hJ0 J hJ0' hJ2'
      have hlog_le_T : Real.log (J : ℝ) ≤ T :=
        (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < J))).mpr (Nat.floor_le (Real.exp_pos T).le)
      have hbd : cumScaleI J ≤ M' * T := by
        have h1 : cumScaleI J ≤ M * Real.log (J : ℝ) := ((div_lt_iff₀ hlog_pos).mp hlt).le
        have h2 : M * Real.log (J : ℝ) ≤ M' * Real.log (J : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
        linarith [mul_le_mul_of_nonneg_left hlog_le_T hM'_nn]
      linarith
    · have hmono : cumScaleI J ≤ M₀ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity
      linarith [mul_nonneg hM'_nn hT]
  linarith [single_zero_linear_coeff_ge hM₀_nn hM'_nn hU hρ_re hζρ hζ']

/-- **Sharp `limsup` bound on `E(h) / (h ln h)` (corrected `δ / 2` constant `108 π²`):**
for any simple critical zero `ρ` and any `c < ‖R_ρ‖² / (108 π²)`, there exist
arbitrarily large `h` with `E(h) / (h ln h) ≥ c`. -/
theorem single_zero_farey_log_lower_bound
    {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) (hζρ : riemannZeta ρ = 0) (hζ' : deriv riemannZeta ρ ≠ 0)
    {c : ℝ} (hc_lt : c < ‖resRho ρ‖ ^ 2 / (108 * Real.pi ^ 2)) :
    ∀ h0 : ℕ, ∃ h : ℕ, h0 ≤ h ∧ 2 ≤ h ∧
      c ≤ (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) / ((h : ℝ) * Real.log (h : ℝ)) := by
  have hpi2 : 0 < 108 * Real.pi ^ 2 := by positivity
  by_cases hc_nn : c ≤ 0
  · intro h0
    refine ⟨max h0 2, le_max_left _ _, le_max_right _ _, ?_⟩
    have hlog : 0 < Real.log ((max h0 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < max h0 2))
    exact hc_nn.trans (div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hlog.le))
  · push Not at hc_nn
    set M1 : ℝ := c * (108 * Real.pi ^ 2)
    have hM1_pos : 0 < M1 := mul_pos hc_nn hpi2
    have hM1_lt : M1 < ‖resRho ρ‖ ^ 2 := (lt_div_iff₀ hpi2).mp hc_lt
    set M : ℝ := (M1 + ‖resRho ρ‖ ^ 2) / 2
    have hM_gt : M1 < M := by dsimp only [M]; linarith
    have hM_lt : M < ‖resRho ρ‖ ^ 2 := by dsimp only [M]; linarith
    have hratio : 1 < M / M1 := (one_lt_div hM1_pos).mpr hM_gt
    obtain ⟨H1, hH1⟩ := Filter.eventually_atTop.mp (by
      have ht1 : Tendsto (fun H : ℕ => (1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ))) atTop (𝓝 1) := by
        have ha : Tendsto (fun H : ℕ => (1 : ℝ) + 1 / (H : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hb : Tendsto (fun H : ℕ => (1 : ℝ) + Real.log 2 / Real.log (H : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := Real.log 2)).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
        simpa using ha.mul hb
      exact ht1.eventually (gt_mem_nhds hratio))
    intro h0
    set Hbase := max (max h0 H1) 2
    obtain ⟨J, hJ_ge, hJ2, hI_ge⟩ := single_zero_cumScaleI_limsup_ge hρ_re hζρ hζ' hM_lt (2 * Hbase)
    set H := (J + 1) / 2
    have hH_ge : Hbase ≤ H := by omega
    have hH_ge_h0 : h0 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
    have hH_ge_H1 : H1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
    have hH2 : 2 ≤ H := le_trans (le_max_right _ _) hH_ge
    have hJ_le_2H : J ≤ 2 * H := by omega
    have hI_2H : M * Real.log (H : ℝ) ≤ cumScaleI (2 * H) := by
      have hlogJ_pos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
      have h1 : M * Real.log (J : ℝ) ≤ cumScaleI J := (le_div_iff₀ hlogJ_pos).mp hI_ge
      have h2 : Real.log (H : ℝ) ≤ Real.log (J : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : H ≤ J))
      have h3 : cumScaleI J ≤ cumScaleI (2 * H) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hJ_le_2H) fun _ _ _ => by positivity
      have hM_nn : 0 ≤ M := by linarith
      linarith [mul_le_mul_of_nonneg_left h2 hM_nn]
    have hdy := (farey_dyadic_sampling_bounds (H := H) (by omega)).1
    by_contra hnone
    push Not at hnone
    have hsum_lt : (∑ h ∈ Finset.Icc H (2 * H),
        ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) <
        ∑ h ∈ Finset.Icc H (2 * H), c * ((h : ℝ) * Real.log (h : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨H, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun h hh => ?_
      rcases Finset.mem_Icc.mp hh with ⟨hh1, _⟩
      have hlog_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      exact (div_lt_iff₀ (mul_pos hh_pos hlog_pos)).mp (hnone h (le_trans hH_ge_h0 hh1) (le_trans hH2 hh1))
    have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have hsum_h : (∑ h ∈ Finset.Icc H (2 * H), (h : ℝ)) = (3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) := by
      have hnat : 2 * ∑ h ∈ Finset.Icc H (2 * H), h = 3 * H * (H + 1) := by
        have h1 : (∑ h ∈ Finset.range (2 * H + 1), h) * 2 = (2 * H + 1) * (2 * H) := by
          simpa using Finset.sum_range_id_mul_two (2 * H + 1)
        have h2 : (∑ h ∈ Finset.range H, h) * 2 = H * (H - 1) := Finset.sum_range_id_mul_two H
        have hu : Finset.range (2 * H + 1) = Finset.range H ∪ Finset.Icc H (2 * H) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hd : Disjoint (Finset.range H) (Finset.Icc H (2 * H)) := by
          rw [Finset.disjoint_left]; intro k a b
          have := Finset.mem_range.mp a; have := (Finset.mem_Icc.mp b).1; omega
        rw [hu, Finset.sum_union hd] at h1
        have hsub : H * (H - 1) + H = H * H := by
          cases H with
          | zero => omega
          | succ n => rw [Nat.add_sub_cancel]; ring
        nlinarith
      have hr : (2 : ℝ) * ∑ h ∈ Finset.Icc H (2 * H), (h : ℝ) = 3 * (H : ℝ) * ((H : ℝ) + 1) := by
        rw [← Nat.cast_sum]; exact_mod_cast hnat
      linarith
    have hsum_bd : (∑ h ∈ Finset.Icc H (2 * H), c * ((h : ℝ) * Real.log (h : ℝ))) ≤
        c * ((3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ)) := by
      calc _ ≤ ∑ h ∈ Finset.Icc H (2 * H), c * ((h : ℝ) * Real.log ((2 * H : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.log_le_log (by exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 0 < h))
                  (by exact_mod_cast (Finset.mem_Icc.mp hh).2))
                (Nat.cast_nonneg _)) hc_nn.le
        _ = c * (Real.log ((2 * H : ℕ) : ℝ) * ∑ h ∈ Finset.Icc H (2 * H), (h : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = c * ((3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ)) := by
            rw [hsum_h]; ring
    have hlog2H : Real.log ((2 * H : ℕ) : ℝ) = Real.log (H : ℝ) * (1 + Real.log 2 / Real.log (H : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      field_simp [hlogH_pos.ne']; ring
    have hrat_H := hH1 H hH_ge_H1
    have hdy' : (H : ℝ) ^ 2 * (cumScaleI (2 * H) / (72 * Real.pi ^ 2)) ≤
        ∑ h ∈ Finset.Icc H (2 * H), ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2 := by
      unfold dyadicFareyE at hdy
      have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
      calc (H : ℝ) ^ 2 * (cumScaleI (2 * H) / (72 * Real.pi ^ 2))
          ≤ (H : ℝ) ^ 2 * ((1 / (H : ℝ) ^ 2) * ∑ h ∈ Finset.Icc H (2 * H),
              ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) :=
            mul_le_mul_of_nonneg_left hdy hH2_pos.le
        _ = _ := by field_simp [hH2_pos.ne']
    have hlow_H : (M / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) ≤
        ∑ h ∈ Finset.Icc H (2 * H), ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2 := by
      calc _ = (H : ℝ) ^ 2 * (M * Real.log (H : ℝ) / (72 * Real.pi ^ 2)) := by ring
        _ ≤ (H : ℝ) ^ 2 * (cumScaleI (2 * H) / (72 * Real.pi ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI_2H (by positivity)) (sq_nonneg _)
        _ ≤ _ := hdy'
    have hup_H : c * ((3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ)) <
        (M / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hfac : c * ((3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ)) =
          (M1 / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) *
            ((1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ))) := by
        rw [hlog2H]; dsimp only [M1]; field_simp [hH_pos.ne', Real.pi_ne_zero]; ring
      rw [hfac]
      have hM1_mul : M1 * ((1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ))) < M := by
        have := (lt_div_iff₀ hM1_pos).mp hrat_H; linarith
      have hscale : 0 < (H : ℝ) ^ 2 * Real.log (H : ℝ) / (72 * Real.pi ^ 2) := by positivity
      calc (M1 / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) *
              ((1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ)))
          = (M1 * ((1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ)))) *
              ((H : ℝ) ^ 2 * Real.log (H : ℝ) / (72 * Real.pi ^ 2)) := by ring
        _ < M * ((H : ℝ) ^ 2 * Real.log (H : ℝ) / (72 * Real.pi ^ 2)) :=
            mul_lt_mul_of_pos_right hM1_mul hscale
        _ = (M / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) := by ring
    linarith

/-- **Off-critical or multiple critical zero forces unbounded `I(J) / ln J`:**
if `ζ(ρ) = 0` with either `1/2 < Re ρ < 1` or (`Re ρ = 1/2` and `ζ'(ρ) = 0`),
then `cumScaleI J / ln J` is unbounded above. -/
theorem off_critical_or_multiple_zero_unbounded
    {ρ : ℂ} (hρ_lo : 1 / 2 ≤ ρ.re) (hρ_hi : ρ.re < 1) (hζρ : riemannZeta ρ = 0)
    (hbad : 1 / 2 < ρ.re ∨ deriv riemannZeta ρ = 0) (M : ℝ) :
    ∃ J : ℕ, 2 ≤ J ∧ M < cumScaleI J / Real.log (J : ℝ) := by
  by_contra h
  push Not at h
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  set M₀ : ℝ := cumScaleI 2
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => by positivity
  have hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M' * T := fun T hT => by
    have hle1 := cumLogU_le_cumScaleI hT
    set J := ⌊Real.exp T⌋₊
    by_cases hJ2 : 2 ≤ J
    · have hlog_pos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
      have h1 : cumScaleI J ≤ M * Real.log (J : ℝ) := (div_le_iff₀ hlog_pos).mp (h J hJ2)
      have h2 : M * Real.log (J : ℝ) ≤ M' * Real.log (J : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
      have h3 : Real.log (J : ℝ) ≤ T :=
        (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < J))).mpr (Nat.floor_le (Real.exp_pos T).le)
      linarith [mul_le_mul_of_nonneg_left h3 hM'_nn]
    · have hmono : cumScaleI J ≤ M₀ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity
      linarith [mul_nonneg hM'_nn hT]
  have hρ_ne0 : ρ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hρ_lo; norm_num at hρ_lo
  have hρ_ne1 : ρ ≠ 1 := by intro h1; rw [h1, Complex.one_re] at hρ_hi; norm_num at hρ_hi
  by_cases hoff : 1 / 2 < ρ.re
  · have hid := laplace_identity_half_plane_of_linear hM₀_nn hM'_nn hU hoff hρ_ne1
    rw [hζρ, mul_zero] at hid
    exact numerator_ne_zero hρ_lo hid.symm
  · have hmult : deriv riemannZeta ρ = 0 := hbad.resolve_left hoff
    have hρ_re : ρ.re = 1 / 2 := le_antisymm (not_lt.mp hoff) hρ_lo
    have hnum_pos : 0 < ‖(1 - (2 : ℂ) ^ (-ρ)) * riemannZeta (ρ + 1)‖ :=
      norm_pos_iff.mpr (numerator_ne_zero hρ_lo)
    have hnum_t : Tendsto (fun δ : ℝ => ‖(1 - (2 : ℂ) ^ (-(ρ + (δ : ℂ)))) * riemannZeta ((ρ + (δ : ℂ)) + 1)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(1 - (2 : ℂ) ^ (-ρ)) * riemannZeta (ρ + 1)‖) := by
      have hc1 : ContinuousAt (fun w : ℂ => 1 - (2 : ℂ) ^ (-w)) ρ :=
        continuousAt_const.sub (continuousAt_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
      have hc2 : ContinuousAt (fun w : ℂ => riemannZeta (w + 1)) ρ :=
        (differentiableAt_riemannZeta (fun h0 => hρ_ne0 (by linear_combination h0))).continuousAt.comp
          (f := fun w : ℂ => w + 1) (continuousAt_id.add continuousAt_const)
      exact ((hc1.mul hc2).tendsto.comp (tendsto_add_ofReal_nhdsGT ρ)).norm
    have hslope_t : Tendsto (fun δ : ℝ => ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hadd_ne : Tendsto (fun δ : ℝ => ρ + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] ρ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_ofReal_nhdsGT ρ)
          (by filter_upwards [self_mem_nhdsWithin] with δ hδ heq
              have := congrArg Complex.re heq; simp only [Complex.add_re, Complex.ofReal_re] at this
              linarith [Set.mem_Ioi.mp hδ])
      have hsl := ((hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hρ_ne1).hasDerivAt).comp hadd_ne).norm
      rw [hmult, norm_zero] at hsl
      exact hsl.congr fun δ => by
        simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    have hbd_t : Tendsto (fun δ : ℝ =>
        Real.sqrt (M₀ * δ + M' * (δ / (1 - Real.exp (-δ)))) * ‖ρ + (δ : ℂ)‖ *
          ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hs : Tendsto (fun δ : ℝ => Real.sqrt (M₀ * δ + M' * (δ / (1 - Real.exp (-δ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt M')) := by
        have h1 : Tendsto (fun δ : ℝ => M₀ * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := M₀)).mul hid0
        have h2 : Tendsto (fun δ : ℝ => M' * (δ / (1 - Real.exp (-δ)))) (𝓝[>] (0 : ℝ)) (𝓝 M') := by
          simpa using (tendsto_const_nhds (x := M')).mul tendsto_div_one_sub_exp_neg
        exact Real.continuous_sqrt.continuousAt.tendsto.comp (by simpa using h1.add h2)
      have hρn : Tendsto (fun δ : ℝ => ‖ρ + (δ : ℂ)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖ρ‖) :=
        (tendsto_add_ofReal_nhdsGT ρ).norm
      simpa using (hs.mul hρn).mul hslope_t
    have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        ‖(1 - (2 : ℂ) ^ (-(ρ + (δ : ℂ)))) * riemannZeta ((ρ + (δ : ℂ)) + 1)‖ ≤
        Real.sqrt (M₀ * δ + M' * (δ / (1 - Real.exp (-δ)))) * ‖ρ + (δ : ℂ)‖ *
          ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
      have hre : 1 / 2 < (ρ + (δ : ℂ)).re := by simp [hρ_re, hδ.1]
      have hne1 : ρ + (δ : ℂ) ≠ 1 := fun h1 => by
        have := congrArg Complex.re h1; simp [hρ_re] at this; linarith [hδ.2]
      rw [← laplace_identity_half_plane_of_linear hM₀_nn hM'_nn hU hre hne1, norm_mul, norm_mul]
      have hF := (laplace_integrable_and_bound_sharp hM₀_nn hM'_nn hU hre).2
      have hη : (ρ + (δ : ℂ)).re - 1 / 2 = δ := by simp [hρ_re]
      rw [hη] at hF
      have hζ_eq : ‖riemannZeta (ρ + (δ : ℂ))‖ =
          δ * ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖ := by
        rw [hζρ, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
        field_simp [hδ.1.ne']
      rw [hζ_eq]
      calc ‖∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-((ρ + (δ : ℂ)) - 1 / 2) * (t : ℂ))‖ *
              ‖ρ + (δ : ℂ)‖ * (δ * ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖)
          = (δ * ‖∫ t in Set.Ioi (0 : ℝ), (logStateU t : ℂ) * Complex.exp (-((ρ + (δ : ℂ)) - 1 / 2) * (t : ℂ))‖) *
              ‖ρ + (δ : ℂ)‖ * ‖(riemannZeta (ρ + (δ : ℂ)) - riemannZeta ρ) / (δ : ℂ)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (norm_nonneg _)
    linarith [le_of_tendsto_of_tendsto hnum_t hbd_t hle]

end CasuCasu.FareyLogarithmicEnergy
