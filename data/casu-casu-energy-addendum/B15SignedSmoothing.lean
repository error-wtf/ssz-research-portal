import Mathlib
import A11CoprimeReduction

/-!
# B15SignedSmoothing — Fejér Triangular Smoothing of `elemT`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 `HybridB4` / `PTATGHybrid` / `grh-compact` imports,
0 `RiemannHypothesis`, 0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 custom axioms).

Formalizes:
1. `triKernel δ u = max 0 (1 - |u| / δ) / δ` and basic properties:
   `triKernel_nonneg`, `triKernel_eq_zero_of_abs_ge`, `triKernel_even`,
   `triKernel_continuous`, `triKernel_integrable`, `triKernel_integral_eq_one`.
2. `triKernel_fourier`: exact Fourier transform of the triangular kernel
   `∫ u, triKernel δ u * exp(i ω u) = if ω = 0 then 1 else (sin(δω/2) / (δω/2))^2`.
3. `elemTSmooth δ X = ∫ u, triKernel δ u * elemT (X * exp(-u))`.
4. `abs_elemT_sub_scale_le`: for `X ≥ 1` and `|u| ≤ 1/4`,
   `|elemT (X * exp(-u)) - elemT X| ≤ 12 * (|u| + 1 / X)`.
5. `abs_elemTSmooth_sub_elemT_le` (B15.19):
   `∃ C > 0, ∀ δ X, 0 < δ → δ ≤ 1/4 → 1 ≤ X → |elemTSmooth δ X - elemT X| ≤ C * (δ + 1 / X)`.
6. `elemTSmooth_sqrt_diff_le`:
   `∃ C > 0, ∀ X, 16 ≤ X → |elemTSmooth (X^(-1/2)) X - elemT X| ≤ C * X^(-1/2)`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real MeasureTheory Set Filter

set_option autoImplicit false

namespace CasuCasu.B15SignedSmoothing

open RH.A11.Elem RH.A11.Dirichlet RH.A11.Arith

/-- Normalized triangular (Fejér) smoothing kernel of half-width `δ`. -/
noncomputable def triKernel (δ u : ℝ) : ℝ :=
  max 0 (1 - |u| / δ) / δ

/-- Nonnegativity of `triKernel δ` for `δ > 0`. -/
theorem triKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ triKernel δ u := by
  unfold triKernel
  exact div_nonneg (le_max_left _ _) hδ.le

/-- Compact support of `triKernel δ`: vanishes for `|u| ≥ δ`. -/
theorem triKernel_eq_zero_of_abs_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) :
    triKernel δ u = 0 := by
  unfold triKernel
  have h1 : 1 ≤ |u| / δ := (one_le_div hδ).mpr hu
  rw [max_eq_left (by linarith), zero_div]

/-- Evenness of `triKernel δ`. -/
theorem triKernel_even (δ u : ℝ) : triKernel δ (-u) = triKernel δ u := by
  unfold triKernel
  rw [abs_neg]

/-- Continuity of `triKernel δ`. -/
theorem triKernel_continuous (δ : ℝ) : Continuous (triKernel δ) := by
  unfold triKernel
  exact (continuous_const.max (continuous_const.sub (continuous_abs.div_const δ))).div_const δ

/-- Pointwise upper bound `triKernel δ u ≤ 1 / δ` for `δ > 0`. -/
theorem triKernel_le_inv {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : triKernel δ u ≤ 1 / δ := by
  unfold triKernel
  have h0 : 0 ≤ |u| / δ := div_nonneg (abs_nonneg u) hδ.le
  have hm : max (0 : ℝ) (1 - |u| / δ) ≤ 1 := max_le zero_le_one (by linarith)
  exact div_le_div_of_nonneg_right hm hδ.le

/-- Integrability of `triKernel δ` on `ℝ` for `δ > 0`. -/
theorem triKernel_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (triKernel δ) volume := by
  have hsupp : Function.support (triKernel δ) ⊆ Set.Icc (-δ) δ := by
    intro u hu
    by_contra hnot
    apply hu
    have habs : δ ≤ |u| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact triKernel_eq_zero_of_abs_ge hδ habs
  have hcs : HasCompactSupport (triKernel δ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  exact (triKernel_continuous δ).integrable_of_hasCompactSupport hcs

/-- Helper: reduce a full-line integral of a function vanishing for `|u| ≥ δ` to `[-δ, δ]`. -/
private lemma integral_eq_interval_of_abs_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} (hzero : ∀ u : ℝ, δ ≤ |u| → f u = 0) :
    ∫ u : ℝ, f u = ∫ u in (-δ)..δ, f u := by
  rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  ext u
  by_cases hm : u ∈ Set.Ioc (-δ) δ
  · simp [Set.indicator_of_mem hm]
  · simp only [Set.indicator_of_notMem hm, Set.mem_Ioc, not_and_or, not_lt, not_le] at hm ⊢
    refine hzero u ?_
    rcases hm with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Normalization: `∫ u : ℝ, triKernel δ u = 1` for `δ > 0`. -/
theorem triKernel_integral_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, triKernel δ u = 1 := by
  rw [integral_eq_interval_of_abs_ge hδ (fun u hu => triKernel_eq_zero_of_abs_ge hδ hu)]
  have hsplit : ∫ u in (-δ)..δ, triKernel δ u =
      (∫ u in (-δ)..0, triKernel δ u) + (∫ u in (0 : ℝ)..δ, triKernel δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((triKernel_continuous δ).intervalIntegrable _ _)
      ((triKernel_continuous δ).intervalIntegrable _ _)).symm
  rw [hsplit]
  have hpos : ∫ u in (0 : ℝ)..δ, triKernel δ u = 1 / 2 := by
    have hcongr : Set.EqOn (triKernel δ) (fun u => 1 / δ - u / δ ^ 2) (Set.uIcc 0 δ) := by
      intro u hu
      rw [Set.uIcc_of_le hδ.le] at hu
      unfold triKernel
      rw [abs_of_nonneg hu.1]
      have hle : u / δ ≤ 1 := (div_le_one hδ).mpr hu.2
      rw [max_eq_right (by linarith)]
      field_simp [hδ.ne']
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x / δ - x ^ 2 / (2 * δ ^ 2))
        (1 / δ - u / δ ^ 2) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => x / δ) (1 / δ) u := by
        simpa using (hasDerivAt_id u).div_const δ
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * δ ^ 2)) (u / δ ^ 2) u := by
        refine ((hasDerivAt_pow 2 u).div_const (2 * δ ^ 2)).congr_deriv ?_
        norm_num
        field_simp [hδ.ne']
      exact h1.sub h2
    have hcont : Continuous (fun u : ℝ => 1 / δ - u / δ ^ 2) :=
      continuous_const.sub (continuous_id.div_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable _ _)]
    field_simp [hδ.ne']; ring
  have hneg : ∫ u in (-δ)..0, triKernel δ u = 1 / 2 := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ) (f := triKernel δ)
    simp only [neg_zero] at this
    rw [show (∫ u in (-δ)..0, triKernel δ u) = ∫ u in (0 : ℝ)..δ, triKernel δ (-u) from this.symm]
    simp_rw [triKernel_even]
    exact hpos
  rw [hneg, hpos]; norm_num

/-- Helper: exact half-line integral `∫_0^δ ((1 - u/δ)/δ) * exp(a * u) du = (exp(a*δ) - 1 - a*δ)/(δ^2 * a^2)`
for `δ > 0` and `a ≠ 0`. -/
private lemma integral_tri_half_exp {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..δ, (triKernel δ u : ℂ) * Complex.exp (a * (u : ℂ)) =
      (Complex.exp (a * (δ : ℂ)) - 1 - a * (δ : ℂ)) / ((δ : ℂ) ^ 2 * a ^ 2) := by
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  let f : ℝ → ℂ := fun u =>
    (((1 - u / δ) / δ : ℝ) : ℂ) * Complex.exp (a * (u : ℂ))
  have hcongr : Set.EqOn (fun u => (triKernel δ u : ℂ) * Complex.exp (a * (u : ℂ)))
      f (Set.uIcc 0 δ) := by
    intro u hu
    rw [Set.uIcc_of_le hδ.le] at hu
    dsimp only [f]
    congr 2
    unfold triKernel
    rw [abs_of_nonneg hu.1, max_eq_right (by linarith [(div_le_one hδ).mpr hu.2])]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℂ := fun u =>
    ((1 - (u : ℂ) / (δ : ℂ)) / ((δ : ℂ) * a) + 1 / ((δ : ℂ) ^ 2 * a ^ 2)) *
      Complex.exp (a * (u : ℂ))
  have hd : ∀ u : ℝ, HasDerivAt F (f u) u := fun u => by
    have hlin : HasDerivAt (fun x : ℝ => (1 - (x : ℂ) / (δ : ℂ)) / ((δ : ℂ) * a) +
        1 / ((δ : ℂ) ^ 2 * a ^ 2)) (-(1 / ((δ : ℂ) ^ 2 * a))) u := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / (δ : ℂ)) (1 / (δ : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).div_const (δ : ℂ)
      have h2 := (h1.const_sub 1).div_const ((δ : ℂ) * a) |>.add_const (1 / ((δ : ℂ) ^ 2 * a ^ 2))
      refine h2.congr_deriv ?_
      field_simp [hδc, ha]
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)))
        (Complex.exp (a * (u : ℂ)) * a) u := by
      have h1 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul a
      exact (Complex.hasDerivAt_exp _).comp u h1
    refine (hlin.mul hexp).congr_deriv ?_
    dsimp only [f]
    push_cast
    field_simp [hδc, ha]
    ring
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_id.div_const δ)).div_const δ)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hf_cont.intervalIntegrable _ _)]
  dsimp only [F]
  push_cast
  field_simp [hδc, ha]
  rw [mul_zero, Complex.exp_zero]
  ring

/-- Exact Fourier transform of the triangular kernel:
`∫ u, triKernel δ u * exp(i ω u) = if ω = 0 then 1 else (sin(δω/2) / (δω/2))^2`. -/
theorem triKernel_fourier {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ∫ u : ℝ, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) =
      if ω = 0 then 1 else ((Real.sin (δ * ω / 2) / (δ * ω / 2) : ℝ) : ℂ) ^ 2 := by
  by_cases hω : ω = 0
  · subst hω
    simp only [ite_true, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [show (∫ u : ℝ, (triKernel δ u : ℂ)) = ((∫ u : ℝ, triKernel δ u : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm (triKernel_integrable hδ),
        triKernel_integral_eq_one hδ, Complex.ofReal_one]
  · simp only [ite_eq_right hω]
    have hcont : Continuous (fun u : ℝ =>
        (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp (triKernel_continuous δ)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    rw [integral_eq_interval_of_abs_ge hδ (fun u hu => by
      rw [triKernel_eq_zero_of_abs_ge hδ hu, Complex.ofReal_zero, zero_mul])]
    have hsplit : ∫ u in (-δ)..δ, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) =
        (∫ u in (-δ)..0, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) +
        (∫ u in (0 : ℝ)..δ, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    rw [hsplit]
    set a : ℂ := (ω : ℂ) * Complex.I
    have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
    have hpos : ∫ u in (0 : ℝ)..δ, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) =
        (Complex.exp (a * (δ : ℂ)) - 1 - a * (δ : ℂ)) / ((δ : ℂ) ^ 2 * a ^ 2) := by
      have heq : ∀ u : ℝ, (ω : ℂ) * (u : ℂ) * Complex.I = a * (u : ℂ) := fun u => by dsimp only [a]; ring
      simp_rw [heq]
      exact integral_tri_half_exp hδ ha
    have hneg : ∫ u in (-δ)..0, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) =
        (Complex.exp ((-a) * (δ : ℂ)) - 1 - (-a) * (δ : ℂ)) / ((δ : ℂ) ^ 2 * (-a) ^ 2) := by
      have hswap := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
        (f := fun u : ℝ => (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I))
      simp only [neg_zero] at hswap
      rw [← hswap]
      have heq : ∀ u : ℝ,
          (triKernel δ (-u) : ℂ) * Complex.exp ((ω : ℂ) * ((-u : ℝ) : ℂ) * Complex.I) =
          (triKernel δ u : ℂ) * Complex.exp ((-a) * (u : ℂ)) := fun u => by
        rw [triKernel_even]; dsimp only [a]; push_cast; ring_nf
      simp_rw [heq]
      exact integral_tri_half_exp hδ (neg_ne_zero.mpr ha)
    rw [hneg, hpos]
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have hsq : (-a) ^ 2 = a ^ 2 := by ring
    rw [hsq, ← add_div]
    have hnum : (Complex.exp ((-a) * (δ : ℂ)) - 1 - (-a) * (δ : ℂ)) +
        (Complex.exp (a * (δ : ℂ)) - 1 - a * (δ : ℂ)) =
        2 * Complex.cos ((δ * ω : ℝ) : ℂ) - 2 := by
      have h1 : Complex.exp (a * (δ : ℂ)) = Complex.exp (((δ * ω : ℝ) : ℂ) * Complex.I) := by
        dsimp only [a]; push_cast; ring_nf
      have h2 : Complex.exp ((-a) * (δ : ℂ)) = Complex.exp (-(((δ * ω : ℝ) : ℂ) * Complex.I)) := by
        dsimp only [a]; push_cast; ring_nf
      rw [h1, h2, Complex.cos]
      ring
    have hden : (δ : ℂ) ^ 2 * a ^ 2 = -((δ * ω : ℝ) : ℂ) ^ 2 := by
      dsimp only [a]; push_cast
      linear_combination (δ : ℂ) ^ 2 * (ω : ℂ) ^ 2 * Complex.I_sq
    rw [hnum, hden]
    -- Use 1 - cos(x) = 2 sin(x/2)^2
    have htrig : 1 - Real.cos (δ * ω) = 2 * Real.sin (δ * ω / 2) ^ 2 := by
      have h := Real.cos_two_mul (δ * ω / 2)
      rw [show 2 * (δ * ω / 2) = δ * ω by ring] at h
      have hps := Real.sin_sq_add_cos_sq (δ * ω / 2)
      linarith
    have hrew_l : (2 * Complex.cos ((δ * ω : ℝ) : ℂ) - 2) / -((δ * ω : ℝ) : ℂ) ^ 2 =
        (((2 - 2 * Real.cos (δ * ω)) / (δ * ω) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos]; push_cast
      rw [div_neg, ← neg_div]; congr 1; ring
    rw [hrew_l]
    have hreal : (2 - 2 * Real.cos (δ * ω)) / (δ * ω) ^ 2 =
        (Real.sin (δ * ω / 2) / (δ * ω / 2)) ^ 2 := by
      have hδω : δ * ω ≠ 0 := mul_ne_zero hδ.ne' hω
      rw [show 2 - 2 * Real.cos (δ * ω) = 2 * (1 - Real.cos (δ * ω)) by ring, htrig]
      field_simp [hδω]
    rw [hreal, Complex.ofReal_pow]

/-- Log-scale Fejér smoothing of `elemT`. -/
noncomputable def elemTSmooth (δ X : ℝ) : ℝ :=
  ∫ u : ℝ, triKernel δ u * elemT (X * Real.exp (-u))

/-- Helper: `|exp(-u) - 1| ≤ 2 * |u|` and `3/4 ≤ exp(-u)` for `|u| ≤ 1/4`. -/
private lemma exp_neg_bounds {u : ℝ} (hu : |u| ≤ 1 / 4) :
    3 / 4 ≤ Real.exp (-u) ∧ |Real.exp (-u) - 1| ≤ 2 * |u| := by
  have hu' := abs_le.mp hu
  have hlo : 3 / 4 ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  refine ⟨hlo, ?_⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_neg hu0]
    set t := -u
    have ht0 : 0 < t := by linarith
    have ht1 : t ≤ 1 / 4 := by linarith
    have hge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
    have hinv_lo : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hprod : Real.exp t * (1 - t) ≤ 1 := by
      calc Real.exp t * (1 - t)
          ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_left hinv_lo (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- Helper: elementary variation bound for `mertensHarm` between `⌈a⌉₊` and `⌈b⌉₊`. -/
private lemma abs_mertensHarm_ceil_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |mertensHarm ⌈b⌉₊ - mertensHarm ⌈a⌉₊| ≤ ((b - a) + 1) / a := by
  have hle : ⌈a⌉₊ ≤ ⌈b⌉₊ := Nat.ceil_mono hab
  have hdiff : mertensHarm ⌈b⌉₊ - mertensHarm ⌈a⌉₊ =
      ∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊,
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
    unfold mertensHarm
    have hunion : Finset.range ⌈a⌉₊ ∪ Finset.Ico ⌈a⌉₊ ⌈b⌉₊ = Finset.range ⌈b⌉₊ := by
      ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range ⌈a⌉₊) (Finset.Ico ⌈a⌉₊ ⌈b⌉₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    have hsum := Finset.sum_union hdj
      (f := fun n => if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ))
    rw [hunion] at hsum; linarith
  rw [hdiff]
  calc |∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)|
      ≤ ∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, |if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, (1 / a) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hna : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
        have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hna; linarith
        rw [ite_eq_right hn0, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
        have hmu : |((μ n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        exact div_le_div₀ zero_le_one hmu ha hna
    _ = ((⌈b⌉₊ - ⌈a⌉₊ : ℕ) : ℝ) * (1 / a) := by simp [Nat.card_Ico]
    _ ≤ ((b - a) + 1) * (1 / a) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (⌈b⌉₊ : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        rw [Nat.cast_sub hle]; linarith
    _ = ((b - a) + 1) / a := by ring

/-- Helper: symmetric bound on `|mertensHarm ⌈c * Y⌉₊ - mertensHarm ⌈c * X⌉₊|` for `c ≥ 1`. -/
private lemma abs_mertensHarm_scale_sub_le {c X u : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X)
    (hu : |u| ≤ 1 / 4) :
    |mertensHarm ⌈c * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈c * X⌉₊| ≤ (8 / 3) * (|u| + 1 / X) := by
  set Y := X * Real.exp (-u)
  have ⟨hlo_e, hdiff_e⟩ := exp_neg_bounds hu
  have hX_pos : 0 < X := by linarith
  have hc_pos : 0 < c := by linarith
  have hY_lo : (3 / 4) * X ≤ Y := by dsimp only [Y]; nlinarith
  have hXY_diff : |Y - X| ≤ 2 * |u| * X := by
    have heq : Y - X = X * (Real.exp (-u) - 1) := by dsimp only [Y]; ring
    rw [heq, abs_mul, abs_of_pos hX_pos]
    nlinarith
  set a := min (c * Y) (c * X)
  set b := max (c * Y) (c * X)
  have ha_lo : (3 / 4) * c * X ≤ a := by
    dsimp only [a]; exact le_min (by nlinarith) (by nlinarith)
  have ha_pos : 0 < a := by nlinarith
  have hba : b - a = c * |Y - X| := by
    dsimp only [a, b]
    rcases le_total (c * Y) (c * X) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by nlinarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by nlinarith)]; ring
  have hsym : |mertensHarm ⌈c * Y⌉₊ - mertensHarm ⌈c * X⌉₊| =
      |mertensHarm ⌈b⌉₊ - mertensHarm ⌈a⌉₊| := by
    dsimp only [a, b]
    rcases le_total (c * Y) (c * X) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
    · rw [min_eq_right h, max_eq_left h]
  rw [hsym]
  calc |mertensHarm ⌈b⌉₊ - mertensHarm ⌈a⌉₊|
      ≤ ((b - a) + 1) / a := abs_mertensHarm_ceil_sub_le ha_pos (min_le_max)
    _ ≤ (2 * c * |u| * X + 1) / ((3 / 4) * c * X) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) ha_lo
        rw [hba]; nlinarith
    _ = (8 / 3) * |u| + 4 / (3 * c * X) := by
        field_simp [hc_pos.ne', hX_pos.ne']; ring
    _ ≤ (8 / 3) * (|u| + 1 / X) := by
        have h1 : 4 / (3 * c * X) ≤ (8 / 3) * (1 / X) := by
          rw [show (8 / 3 : ℝ) * (1 / X) = 8 / (3 * X) by ring]
          exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by nlinarith)
        linarith

/-- Scale-shift Lipschitz bound for `elemT`:
for `X ≥ 1` and `|u| ≤ 1/4`, `|elemT (X * exp(-u)) - elemT X| ≤ 12 * (|u| + 1 / X)`. -/
theorem abs_elemT_sub_scale_le {X u : ℝ} (hX : 1 ≤ X) (hu : |u| ≤ 1 / 4) :
    |elemT (X * Real.exp (-u)) - elemT X| ≤ 12 * (|u| + 1 / X) := by
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < X * Real.exp (-u) := mul_pos hX_pos (Real.exp_pos _)
  rw [elemT_eq_second_diff_mertensHarm hY_pos, elemT_eq_second_diff_mertensHarm hX_pos]
  have hdecomp :
      (2 * mertensHarm ⌈eB * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eA * (X * Real.exp (-u))⌉₊ -
          mertensHarm ⌈eC * (X * Real.exp (-u))⌉₊) -
        (2 * mertensHarm ⌈eB * X⌉₊ - mertensHarm ⌈eA * X⌉₊ - mertensHarm ⌈eC * X⌉₊) =
      2 * (mertensHarm ⌈eB * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eB * X⌉₊) -
        (mertensHarm ⌈eA * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eA * X⌉₊) -
        (mertensHarm ⌈eC * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eC * X⌉₊) := by ring
  rw [hdecomp]
  have hA := abs_mertensHarm_scale_sub_le (show (1 : ℝ) ≤ eA by unfold eA; norm_num) hX hu
  have hB := abs_mertensHarm_scale_sub_le (show (1 : ℝ) ≤ eB by unfold eB; norm_num) hX hu
  have hC := abs_mertensHarm_scale_sub_le (show (1 : ℝ) ≤ eC by unfold eC; norm_num) hX hu
  have htri1 := abs_sub
    (2 * (mertensHarm ⌈eB * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eB * X⌉₊) -
      (mertensHarm ⌈eA * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eA * X⌉₊))
    (mertensHarm ⌈eC * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eC * X⌉₊)
  have htri2 := abs_sub
    (2 * (mertensHarm ⌈eB * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eB * X⌉₊))
    (mertensHarm ⌈eA * (X * Real.exp (-u))⌉₊ - mertensHarm ⌈eA * X⌉₊)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
  have hnn : 0 ≤ |u| + 1 / X := by positivity
  linarith

/-- Helper: `u ↦ elemT (X * exp(-u))` is Borel measurable for `X > 0`. -/
theorem elemT_scale_measurable {X : ℝ} (hX : 0 < X) :
    Measurable (fun u : ℝ => elemT (X * Real.exp (-u))) := by
  have heq : (fun u : ℝ => elemT (X * Real.exp (-u))) =
      fun u : ℝ =>
        2 * mertensHarm ⌈eB * (X * Real.exp (-u))⌉₊ -
        mertensHarm ⌈eA * (X * Real.exp (-u))⌉₊ -
        mertensHarm ⌈eC * (X * Real.exp (-u))⌉₊ := by
    funext u
    exact elemT_eq_second_diff_mertensHarm (mul_pos hX (Real.exp_pos _))
  rw [heq]
  have hm_term : ∀ c : ℝ, Measurable (fun u : ℝ => mertensHarm ⌈c * (X * Real.exp (-u))⌉₊) := by
    intro c
    have hcont : Continuous (fun u : ℝ => c * (X * Real.exp (-u))) :=
      continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hceil : Measurable (fun u : ℝ => ⌈c * (X * Real.exp (-u))⌉₊) :=
      (Nat.ceil_mono : Monotone (Nat.ceil (α := ℝ))).measurable.comp hcont.measurable
    exact (measurable_from_nat (f := mertensHarm)).comp hceil
  exact (((hm_term eB).const_mul 2).sub (hm_term eA)).sub (hm_term eC)

/-- Helper: integrability of `u ↦ triKernel δ u * elemT (X * exp(-u))`. -/
theorem triKernel_mul_elemT_integrable {δ X : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hX : 1 ≤ X) :
    Integrable (fun u : ℝ => triKernel δ u * elemT (X * Real.exp (-u))) volume := by
  set M : ℝ := |elemT X| + 12 * (δ + 1 / X)
  refine Integrable.mono' ((triKernel_integrable hδ).const_mul M)
    (((triKernel_continuous δ).measurable.mul (elemT_scale_measurable (by linarith))).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg hδ u)]
  by_cases hu : |u| < δ
  · have hdiff := abs_elemT_sub_scale_le hX (by linarith : |u| ≤ 1 / 4)
    have hbd : |elemT (X * Real.exp (-u))| ≤ M := by
      have htri := abs_add_le (elemT (X * Real.exp (-u)) - elemT X) (elemT X)
      simp only [sub_add_cancel] at htri
      dsimp only [M]; linarith
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hbd (triKernel_nonneg hδ u)
  · push Not at hu
    rw [triKernel_eq_zero_of_abs_ge hδ hu, zero_mul, mul_zero]

/-- Explicit B15.19 smoothing error bound with constant `C = 12`. -/
theorem abs_elemTSmooth_sub_elemT_le_twelve {δ X : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hX : 1 ≤ X) :
    |elemTSmooth δ X - elemT X| ≤ 12 * (δ + 1 / X) := by
  have hint1 := triKernel_mul_elemT_integrable hδ hδ1 hX
  have hint2 : Integrable (fun u : ℝ => triKernel δ u * elemT X) volume :=
    (triKernel_integrable hδ).mul_const (elemT X)
  have hsub : elemTSmooth δ X - elemT X =
      ∫ u : ℝ, triKernel δ u * (elemT (X * Real.exp (-u)) - elemT X) := by
    calc elemTSmooth δ X - elemT X
        = (∫ u : ℝ, triKernel δ u * elemT (X * Real.exp (-u))) -
            (∫ u : ℝ, triKernel δ u) * elemT X := by
            rw [triKernel_integral_eq_one hδ, one_mul]; rfl
      _ = (∫ u : ℝ, triKernel δ u * elemT (X * Real.exp (-u))) -
            (∫ u : ℝ, triKernel δ u * elemT X) := by
            rw [MeasureTheory.integral_mul_const]
      _ = ∫ u : ℝ, (triKernel δ u * elemT (X * Real.exp (-u)) - triKernel δ u * elemT X) :=
            (MeasureTheory.integral_sub hint1 hint2).symm
      _ = ∫ u : ℝ, triKernel δ u * (elemT (X * Real.exp (-u)) - elemT X) := by
            congr 1; funext u; ring
  rw [hsub]
  calc |∫ u : ℝ, triKernel δ u * (elemT (X * Real.exp (-u)) - elemT X)|
      ≤ ∫ u : ℝ, ‖triKernel δ u * (elemT (X * Real.exp (-u)) - elemT X)‖ := by
        rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, triKernel δ u * (12 * (δ + 1 / X)) := by
        refine MeasureTheory.integral_mono_ae ((hint1.sub hint2).congr (Filter.Eventually.of_forall fun u => show triKernel δ u * elemT (X * Real.exp (-u)) - triKernel δ u * elemT X = triKernel δ u * (elemT (X * Real.exp (-u)) - elemT X) by ring)).norm
          ((triKernel_integrable hδ).mul_const _) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg hδ u)]
        by_cases hu : |u| < δ
        · have hdiff := abs_elemT_sub_scale_le hX (by linarith : |u| ≤ 1 / 4)
          exact mul_le_mul_of_nonneg_left (by linarith) (triKernel_nonneg hδ u)
        · push Not at hu
          rw [triKernel_eq_zero_of_abs_ge hδ hu, zero_mul, zero_mul]
    _ = (∫ u : ℝ, triKernel δ u) * (12 * (δ + 1 / X)) :=
        MeasureTheory.integral_mul_const _ _
    _ = 12 * (δ + 1 / X) := by rw [triKernel_integral_eq_one hδ, one_mul]

/-- B15.19: `|elemTSmooth δ X - elemT X| ≤ C * (δ + 1 / X)` uniformly for `0 < δ ≤ 1/4`, `X ≥ 1`. -/
theorem abs_elemTSmooth_sub_elemT_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ X : ℝ, 0 < δ → δ ≤ 1 / 4 → 1 ≤ X →
      |elemTSmooth δ X - elemT X| ≤ C * (δ + 1 / X) :=
  ⟨12, by norm_num, fun _ _ hδ hδ1 hX => abs_elemTSmooth_sub_elemT_le_twelve hδ hδ1 hX⟩

/-- Specialization to `δ = X^(-1/2)` for `X ≥ 16`:
`|elemTSmooth (X^(-1/2)) X - elemT X| ≤ C * X^(-1/2)`. -/
theorem elemTSmooth_sqrt_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
      |elemTSmooth (X ^ (-(1 : ℝ) / 2)) X - elemT X| ≤ C * X ^ (-(1 : ℝ) / 2) := by
  refine ⟨24, by norm_num, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX_pos _
  have hsqrt_ge4 : 4 ≤ Real.sqrt X := by
    nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
  have hδ_eq : δ = 1 / Real.sqrt X := by
    dsimp only [δ]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX_pos.le,
        ← Real.sqrt_eq_rpow X, one_div]
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_eq]
    exact one_div_le_one_div_of_le (by norm_num) hsqrt_ge4
  have hinv_le : 1 / X ≤ δ := by
    rw [hδ_eq]
    have hle : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
    exact one_div_le_one_div_of_le (by linarith) hle
  calc |elemTSmooth δ X - elemT X|
      ≤ 12 * (δ + 1 / X) := abs_elemTSmooth_sub_elemT_le_twelve hδ_pos hδ_le hX1
    _ ≤ 12 * (δ + δ) := by linarith
    _ = 24 * δ := by ring

end CasuCasu.B15SignedSmoothing
