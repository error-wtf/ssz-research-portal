import Mathlib
import B15DirectedFourierBridge
import B15KernelVariation

/-!
# B18ExactBandlimitedProducer — Exact Bandlimited B-Spline Producer (B18.1–B18.5)

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15DirectedFourierBridge` + `B15KernelVariation`.
Status label: `UNCONDITIONAL_STRUCTURE` (pure unconditional analytic identities and bounds;
zero conditional hypotheses, zero extra axioms).

Formalizes:
1. Normalized sinc kernel `sincHalf u = sin(u/2)/(u/2)` (`1` at `0`), quartic smoothing kernel
   `etaKernel u = (3 / (4 * π)) * sincHalf(u)^4`, scaled kernel `etaScaled δ u = δ⁻¹ * etaKernel (u / δ)`,
   cubic centered B-spline `bSpline4 t`, bilinear Vaughan sum `vaughanBilinear H Y`, and exact
   compactly supported spectral producer `bandlimitedProducer X`.
2. Properties of `bSpline4`: convolution identity `bSpline4 = triKernel 1 * triKernel 1`,
   `bSpline4_continuous`, `bSpline4_nonneg`, `bSpline4_support`, `bSpline4_integral_eq_one`,
   and exact Fourier transform `bSpline4_fourier_eq_sincHalf_pow_four`.
3. Properties of `etaKernel`: `etaKernel_nonneg`, `etaKernel_continuous`,
   `etaKernel_le_inv_pow_four`, `etaKernel_integrable`, `mul_abs_etaKernel_integrable`,
   `sinc_four_fourier_bspline`, `sinc_four_normalized`, `bandlimited_support`,
   and `etaScaled_tail_bound`.
4. Uniform bounds `abs_elemT_le_four` and `abs_vaughanBilinear_le`.
5. `nonlocal_vaughan_error` (B18.3): tail contribution on `{|u| > 1/4}` is
   `O(X^(-3/2) * (1 + log (2 * X))^2)`.
6. `bandlimited_smoothing_error` (B18.4): `|-elemT X - ∫ η_δ(u) V_H(X e^{-u}) du| ≤ C_sm * X^(-1/2)`.
7. `bandlimitedProducer_eq_eta_conv`, `bandlimitedProducer_im_eq_zero` (with conjugate symmetry
   `kernelFourier_neg_eq_conj`), and `elemT_eq_bandlimited_producer` (B18.5):
   `|-elemT X - bandlimitedProducer X| ≤ C * X^(-1/2)` for all `X ≥ 4`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology FourierTransform
open Finset Real MeasureTheory Set Filter Complex

set_option autoImplicit false

namespace CasuCasu.B18ExactBandlimitedProducer

open CasuCasu.B15DirectedFourierBridge
open CasuCasu.B15SignedSmoothing
open CasuCasu.B15KernelVariation
open CasuCasu.EnergyToA11
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge
open RH.A11.Elem RH.A11.Dirichlet RH.A11.Arith

/-! ## Core Definitions -/

/-- Half-angle normalized sinc function: `1` at `0`, `sin(u/2)/(u/2)` otherwise. -/
noncomputable def sincHalf (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sin (u / 2) / (u / 2)

/-- Quartic sinc smoothing kernel `η(u) = (3 / (4π)) * (sincHalf u)^4`. -/
noncomputable def etaKernel (u : ℝ) : ℝ :=
  (3 / (4 * Real.pi)) * (sincHalf u) ^ 4

/-- Scale-normalized quartic sinc kernel `η_δ(u) = δ⁻¹ * η(u / δ)`. -/
noncomputable def etaScaled (δ u : ℝ) : ℝ :=
  δ⁻¹ * etaKernel (u / δ)

/-- Centered cubic B-spline `B₄` supported on `[-2, 2]` with `B₄(0) = 2/3`. -/
noncomputable def bSpline4 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 2 / 3 - t ^ 2 + |t| ^ 3 / 2
  else if |t| ≤ 2 then (2 - |t|) ^ 3 / 6
  else 0

/-- Bilinear Vaughan sum `V_H(Y) = ∑_{d, e ∈ [1, H]} (μ(d) μ(e) / (d e)) * K_*(d e / Y)`. -/
noncomputable def vaughanBilinear (H : ℕ) (Y : ℝ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
    ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
      elemKStar ((x.1 : ℝ) * (x.2 : ℝ) / Y)

/-- Exact compactly supported bandlimited B-spline producer on `[-2√X, 2√X]`. -/
noncomputable def bandlimitedProducer (X : ℝ) : ℝ :=
  let δ := X ^ (-(1 : ℝ) / 2)
  let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
  ((1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-2 * Real.sqrt X)..(2 * Real.sqrt X),
      kernelFourier t * ((3 / 2 * bSpline4 (δ * t) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
        moebiusPoly H t ^ 2).re

/-! ## Cubic B-Spline as Self-Convolution of `triKernel 1` -/

private lemma triKernel_one_eq (u : ℝ) : triKernel 1 u = max 0 (1 - |u|) := by
  unfold triKernel; simp

private lemma integral_eq_interval_of_outside_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hzero : ∀ s : ℝ, s < a ∨ b < s → f s = 0) :
    ∫ s : ℝ, f s = ∫ s in a..b, f s := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ a := by
    rw [ae_iff]; simp
  filter_upwards [hne] with s hs
  by_cases hm : s ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hm
    rcases hm with h1 | h2
    · exact hzero s (Or.inl (lt_of_le_of_ne h1 hs))
    · exact hzero s (Or.inr h2)

/-- Evenness of `bSpline4`. -/
theorem bSpline4_even (t : ℝ) : bSpline4 (-t) = bSpline4 t := by
  unfold bSpline4; rw [abs_neg, neg_sq]

/-- Nonnegativity of `bSpline4`. -/
theorem bSpline4_nonneg (t : ℝ) : 0 ≤ bSpline4 t := by
  unfold bSpline4
  split_ifs with h1 h2
  · have h0 : 0 ≤ |t| := abs_nonneg t
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [hsq]
    nlinarith [sq_nonneg (|t| - 1), mul_nonneg h0 (sq_nonneg (|t| - 1))]
  · have h0 : 0 ≤ 2 - |t| := by linarith
    positivity
  · exact le_rfl

/-- Compact support of `bSpline4`: vanishes for `|t| ≥ 2`. -/
theorem bSpline4_support {t : ℝ} (ht : 2 ≤ |t|) : bSpline4 t = 0 := by
  unfold bSpline4
  by_cases h1 : |t| ≤ 1
  · linarith
  · rw [ite_eq_right h1]
    by_cases h2 : |t| ≤ 2
    · have heq : |t| = 2 := le_antisymm h2 ht
      rw [ite_eq_left h2, heq]; norm_num
    · rw [ite_eq_right h2]

private lemma bSpline4_eq_conv_nonneg {t : ℝ} (ht : 0 ≤ t) :
    bSpline4 t = ∫ s : ℝ, triKernel 1 s * triKernel 1 (t - s) := by
  have hcont : Continuous (fun s : ℝ => triKernel 1 s * triKernel 1 (t - s)) :=
    (triKernel_continuous 1).mul ((triKernel_continuous 1).comp (continuous_const.sub continuous_id))
  by_cases h2 : 2 < t
  · rw [bSpline4_support (by rw [abs_of_nonneg ht]; linarith)]
    symm
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
    have hor : 1 ≤ |s| ∨ 1 ≤ |t - s| := by
      by_contra hnot
      push Not at hnot
      have htri := abs_add_le s (t - s)
      rw [add_sub_cancel, abs_of_nonneg ht] at htri
      linarith
    dsimp only
    rcases hor with hs | hts
    · rw [triKernel_eq_zero_of_abs_ge zero_lt_one hs, zero_mul]; rfl
    · rw [triKernel_eq_zero_of_abs_ge zero_lt_one hts, mul_zero]; rfl
  · push Not at h2
    have hred : ∫ s : ℝ, triKernel 1 s * triKernel 1 (t - s) =
        ∫ s in (t - 1)..1, triKernel 1 s * triKernel 1 (t - s) := by
      refine integral_eq_interval_of_outside_ae (by linarith) fun s hs => ?_
      rcases hs with hlt | hgt
      · have : 1 ≤ |t - s| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [triKernel_eq_zero_of_abs_ge zero_lt_one this, mul_zero]
      · have : 1 ≤ |s| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [triKernel_eq_zero_of_abs_ge zero_lt_one this, zero_mul]
    rw [hred]
    by_cases h1 : t ≤ 1
    · have hval : bSpline4 t = 2 / 3 - t ^ 2 + t ^ 3 / 2 := by
        unfold bSpline4; rw [abs_of_nonneg ht, ite_eq_left h1]
      rw [hval]
      have hsp1 : ∫ s in (t - 1)..1, triKernel 1 s * triKernel 1 (t - s) =
          (∫ s in (t - 1)..0, triKernel 1 s * triKernel 1 (t - s)) +
          (∫ s in (0 : ℝ)..1, triKernel 1 s * triKernel 1 (t - s)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      have hsp2 : ∫ s in (0 : ℝ)..1, triKernel 1 s * triKernel 1 (t - s) =
          (∫ s in (0 : ℝ)..t, triKernel 1 s * triKernel 1 (t - s)) +
          (∫ s in t..1, triKernel 1 s * triKernel 1 (t - s)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      rw [hsp1, hsp2]
      have hi1 : ∫ s in (t - 1)..0, triKernel 1 s * triKernel 1 (t - s) =
          (1 - t) * (1 - t) - (2 - t) * (t - 1) ^ 2 / 2 - (t - 1) ^ 3 / 3 := by
        have hcg : Set.EqOn (fun s => triKernel 1 s * triKernel 1 (t - s))
            (fun s => (1 - t) + (2 - t) * s + s ^ 2) (Set.uIcc (t - 1) 0) := by
          intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; rcases hs with ⟨hs1, hs2⟩; dsimp only
          rw [triKernel_one_eq, triKernel_one_eq, abs_of_nonpos hs2,
              abs_of_nonneg (by linarith : 0 ≤ t - s),
              max_eq_right (by linarith : 0 ≤ 1 - -s),
              max_eq_right (by linarith : 0 ≤ 1 - (t - s))]; ring
        rw [intervalIntegral.integral_congr hcg]
        let F : ℝ → ℝ := fun s => (1 - t) * s + (2 - t) * s ^ 2 / 2 + s ^ 3 / 3
        have hd : ∀ s : ℝ, HasDerivAt F ((1 - t) + (2 - t) * s + s ^ 2) s := fun s => by
          have d1 : HasDerivAt (fun x : ℝ => (1 - t) * x) (1 - t) s := by
            simpa using (hasDerivAt_id s).const_mul (1 - t)
          have d2 : HasDerivAt (fun x : ℝ => (2 - t) * x ^ 2 / 2) ((2 - t) * s) s := by
            refine (((hasDerivAt_pow 2 s).const_mul (2 - t)).div_const 2).congr_deriv ?_; ring
          have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
            refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_; ring
          exact (d1.add d2).add d3
        have hc : Continuous (fun s : ℝ => (1 - t) + (2 - t) * s + s ^ 2) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
        dsimp only [F]; ring
      have hi2 : ∫ s in (0 : ℝ)..t, triKernel 1 s * triKernel 1 (t - s) =
          (1 - t) * t + t ^ 3 / 2 - t ^ 3 / 3 := by
        have hcg : Set.EqOn (fun s => triKernel 1 s * triKernel 1 (t - s))
            (fun s => (1 - t) + t * s - s ^ 2) (Set.uIcc 0 t) := by
          intro s hs; rw [Set.uIcc_of_le ht] at hs; rcases hs with ⟨hs1, hs2⟩; dsimp only
          rw [triKernel_one_eq, triKernel_one_eq, abs_of_nonneg hs1,
              abs_of_nonneg (by linarith : 0 ≤ t - s),
              max_eq_right (by linarith : 0 ≤ 1 - s),
              max_eq_right (by linarith : 0 ≤ 1 - (t - s))]; ring
        rw [intervalIntegral.integral_congr hcg]
        let F : ℝ → ℝ := fun s => (1 - t) * s + t * s ^ 2 / 2 - s ^ 3 / 3
        have hd : ∀ s : ℝ, HasDerivAt F ((1 - t) + t * s - s ^ 2) s := fun s => by
          have d1 : HasDerivAt (fun x : ℝ => (1 - t) * x) (1 - t) s := by
            simpa using (hasDerivAt_id s).const_mul (1 - t)
          have d2 : HasDerivAt (fun x : ℝ => t * x ^ 2 / 2) (t * s) s := by
            refine (((hasDerivAt_pow 2 s).const_mul t).div_const 2).congr_deriv ?_; ring
          have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
            refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_; ring
          exact (d1.add d2).sub d3
        have hc : Continuous (fun s : ℝ => (1 - t) + t * s - s ^ 2) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
        dsimp only [F]; ring
      have hi3 : ∫ s in t..1, triKernel 1 s * triKernel 1 (t - s) =
          ((1 + t) - (2 + t) / 2 + 1 / 3) -
          ((1 + t) * t - (2 + t) * t ^ 2 / 2 + t ^ 3 / 3) := by
        have hcg : Set.EqOn (fun s => triKernel 1 s * triKernel 1 (t - s))
            (fun s => (1 + t) - (2 + t) * s + s ^ 2) (Set.uIcc t 1) := by
          intro s hs; rw [Set.uIcc_of_le h1] at hs; rcases hs with ⟨hs1, hs2⟩; dsimp only
          rw [triKernel_one_eq, triKernel_one_eq, abs_of_nonneg (by linarith : 0 ≤ s),
              abs_of_nonpos (by linarith : t - s ≤ 0),
              max_eq_right (by linarith : 0 ≤ 1 - s),
              max_eq_right (by linarith : 0 ≤ 1 - -(t - s))]; ring
        rw [intervalIntegral.integral_congr hcg]
        let F : ℝ → ℝ := fun s => (1 + t) * s - (2 + t) * s ^ 2 / 2 + s ^ 3 / 3
        have hd : ∀ s : ℝ, HasDerivAt F ((1 + t) - (2 + t) * s + s ^ 2) s := fun s => by
          have d1 : HasDerivAt (fun x : ℝ => (1 + t) * x) (1 + t) s := by
            simpa using (hasDerivAt_id s).const_mul (1 + t)
          have d2 : HasDerivAt (fun x : ℝ => (2 + t) * x ^ 2 / 2) ((2 + t) * s) s := by
            refine (((hasDerivAt_pow 2 s).const_mul (2 + t)).div_const 2).congr_deriv ?_; ring
          have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
            refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_; ring
          exact (d1.sub d2).add d3
        have hc : Continuous (fun s : ℝ => (1 + t) - (2 + t) * s + s ^ 2) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
        dsimp only [F]; ring
      rw [hi1, hi2, hi3]; ring
    · push Not at h1
      have hval : bSpline4 t = (2 - t) ^ 3 / 6 := by
        unfold bSpline4; rw [abs_of_nonneg ht, ite_eq_right (not_le.mpr h1), ite_eq_left h2]
      rw [hval]
      have hcg : Set.EqOn (fun s => triKernel 1 s * triKernel 1 (t - s))
          (fun s => (1 - t) + t * s - s ^ 2) (Set.uIcc (t - 1) 1) := by
        intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs; rcases hs with ⟨hs1, hs2⟩; dsimp only
        rw [triKernel_one_eq, triKernel_one_eq, abs_of_nonneg (by linarith : 0 ≤ s),
            abs_of_nonneg (by linarith : 0 ≤ t - s),
            max_eq_right (by linarith : 0 ≤ 1 - s),
            max_eq_right (by linarith : 0 ≤ 1 - (t - s))]; ring
      rw [intervalIntegral.integral_congr hcg]
      let F : ℝ → ℝ := fun s => (1 - t) * s + t * s ^ 2 / 2 - s ^ 3 / 3
      have hd : ∀ s : ℝ, HasDerivAt F ((1 - t) + t * s - s ^ 2) s := fun s => by
        have d1 : HasDerivAt (fun x : ℝ => (1 - t) * x) (1 - t) s := by
          simpa using (hasDerivAt_id s).const_mul (1 - t)
        have d2 : HasDerivAt (fun x : ℝ => t * x ^ 2 / 2) (t * s) s := by
          refine (((hasDerivAt_pow 2 s).const_mul t).div_const 2).congr_deriv ?_; ring
        have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
          refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_; ring
        exact (d1.add d2).sub d3
      have hc : Continuous (fun s : ℝ => (1 - t) + t * s - s ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
      dsimp only [F]; ring

/-- Exact convolution identity `bSpline4 t = (triKernel 1 * triKernel 1) t` for all `t : ℝ`. -/
theorem bSpline4_eq_conv (t : ℝ) :
    bSpline4 t = ∫ s : ℝ, triKernel 1 s * triKernel 1 (t - s) := by
  rcases le_or_gt 0 t with ht | ht
  · exact bSpline4_eq_conv_nonneg ht
  · rw [← bSpline4_even t, bSpline4_eq_conv_nonneg (by linarith : 0 ≤ -t)]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun s : ℝ => triKernel 1 s * triKernel 1 (t - s)) volume
    rw [← hneg]
    congr 1; funext s
    rw [triKernel_even 1 s, show t - -s = -(-t - s) by ring, triKernel_even 1 (-t - s)]

/-- Continuity of `bSpline4` on `ℝ`. -/
theorem bSpline4_continuous : Continuous bSpline4 := by
  have heq : bSpline4 = fun t : ℝ => ∫ s : ℝ, triKernel 1 s * triKernel 1 (t - s) :=
    funext bSpline4_eq_conv
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun s => triKernel 1 s) ?_ ?_
    (triKernel_integrable zero_lt_one) ?_
  · intro t
    exact ((triKernel_continuous 1).mul
      ((triKernel_continuous 1).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro t
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg zero_lt_one s),
        abs_of_nonneg (triKernel_nonneg zero_lt_one (t - s))]
    have hle : triKernel 1 (t - s) ≤ 1 := by
      simpa using triKernel_le_inv zero_lt_one (t - s)
    nlinarith [triKernel_nonneg zero_lt_one s]
  · filter_upwards with s
    exact continuous_const.mul ((triKernel_continuous 1).comp (continuous_id.sub continuous_const))

/-- `L¹(ℝ)` integrability of `bSpline4`. -/
theorem bSpline4_integrable : Integrable bSpline4 volume := by
  have hsupp : Function.support bSpline4 ⊆ Set.Icc (-2) 2 := by
    intro t ht
    by_contra hnot
    apply ht
    apply bSpline4_support
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact bSpline4_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

private lemma triKernel_mul_triKernel_prod_integrable :
    Integrable (fun p : ℝ × ℝ => triKernel 1 p.2 * triKernel 1 (p.1 - p.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => triKernel 1 p.2 * triKernel 1 (p.1 - p.2))
      (volume.prod volume) :=
    (((triKernel_continuous 1).comp continuous_snd).mul
      ((triKernel_continuous 1).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun u =>
    ((triKernel_integrable zero_lt_one).comp_sub_right u).const_mul (triKernel 1 u), ?_⟩
  have hconst : (fun u : ℝ => ∫ t : ℝ, ‖triKernel 1 u * triKernel 1 (t - u)‖) =
      fun u : ℝ => triKernel 1 u * ∫ v : ℝ, triKernel 1 v := by
    funext u
    simp_rw [norm_mul, Real.norm_of_nonneg (triKernel_nonneg zero_lt_one u),
      Real.norm_of_nonneg (triKernel_nonneg zero_lt_one _)]
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (triKernel 1) u]
  rw [hconst]
  exact (triKernel_integrable zero_lt_one).mul_const _

/-- Normalization of `bSpline4`: `∫ t : ℝ, bSpline4 t = 1`. -/
theorem bSpline4_integral_eq_one : ∫ t : ℝ, bSpline4 t = 1 := by
  simp_rw [bSpline4_eq_conv]
  rw [MeasureTheory.integral_integral_swap triKernel_mul_triKernel_prod_integrable]
  have hinner : ∀ s : ℝ, (∫ t : ℝ, triKernel 1 s * triKernel 1 (t - s)) = triKernel 1 s := by
    intro s
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (triKernel 1) s,
        triKernel_integral_eq_one zero_lt_one, mul_one]
  simp_rw [hinner]
  exact triKernel_integral_eq_one zero_lt_one

/-- Exact Fourier transform of `triKernel 1` expressed via `sincHalf`. -/
private lemma triKernel_one_fourier_neg (u : ℝ) :
    ∫ t : ℝ, (triKernel 1 t : ℂ) * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) =
      (sincHalf u : ℂ) ^ 2 := by
  have heven : (∫ t : ℝ, (triKernel 1 t : ℂ) * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, (triKernel 1 t : ℂ) * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun t : ℝ => (triKernel 1 t : ℂ) * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I)) volume
    rw [← h]; congr 1; funext t; rw [triKernel_even]; push_cast; ring_nf
  rw [heven, triKernel_fourier zero_lt_one u]
  unfold sincHalf
  by_cases hu : u = 0
  · simp [hu]
  · simp [hu]

/-- Exact Fourier transform of `bSpline4`: `∫ t, bSpline4 t * exp(-i u t) dt = (sincHalf u)^4`. -/
theorem bSpline4_fourier_eq_sincHalf_pow_four (u : ℝ) :
    ∫ t : ℝ, (bSpline4 t : ℂ) * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) =
      (sincHalf u : ℂ) ^ 4 := by
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (triKernel 1 p.2 : ℂ) * (triKernel 1 (p.1 - p.2) : ℂ) *
        Complex.exp (-(u : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (triKernel 1 p.2 : ℂ) * (triKernel 1 (p.1 - p.2) : ℂ) *
          Complex.exp (-(u : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) :=
      (((Complex.continuous_ofReal.comp ((triKernel_continuous 1).comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((triKernel_continuous 1).comp (continuous_fst.sub continuous_snd)))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)))
        |>.aestronglyMeasurable
    refine Integrable.mono' triKernel_mul_triKernel_prod_integrable.norm hm ?_
    filter_upwards with p
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        show (-(u : ℂ) * (p.1 : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one, ← norm_mul]
  have hcast : ∀ t : ℝ, (bSpline4 t : ℂ) * Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) =
      ∫ s : ℝ, (triKernel 1 s : ℂ) * (triKernel 1 (t - s) : ℂ) *
        Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) := by
    intro t
    have hint_t : Integrable (fun s : ℝ => triKernel 1 s * triKernel 1 (t - s)) volume := by
      refine Integrable.mono' (triKernel_integrable zero_lt_one)
        (((triKernel_continuous 1).mul ((triKernel_continuous 1).comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg zero_lt_one s),
          abs_of_nonneg (triKernel_nonneg zero_lt_one (t - s))]
      have hle : triKernel 1 (t - s) ≤ 1 := by simpa using triKernel_le_inv zero_lt_one (t - s)
      nlinarith [triKernel_nonneg zero_lt_one s]
    rw [bSpline4_eq_conv t,
        show ((∫ s : ℝ, triKernel 1 s * triKernel 1 (t - s) : ℝ) : ℂ) =
          ∫ s : ℝ, ((triKernel 1 s * triKernel 1 (t - s) : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hint_t).symm,
        ← MeasureTheory.integral_mul_const]
    congr 1; funext s; push_cast; rfl
  simp_rw [hcast]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ s : ℝ,
      (∫ t : ℝ, (triKernel 1 s : ℂ) * (triKernel 1 (t - s) : ℂ) *
        Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I)) =
      (sincHalf u : ℂ) ^ 2 * ((triKernel 1 s : ℂ) * Complex.exp (-(u : ℂ) * (s : ℂ) * Complex.I)) := by
    intro s
    have hrew : (fun t : ℝ => (triKernel 1 s : ℂ) * (triKernel 1 (t - s) : ℂ) *
          Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ => ((triKernel 1 s : ℂ) * Complex.exp (-(u : ℂ) * (s : ℂ) * Complex.I)) *
          ((triKernel 1 (t - s) : ℂ) * Complex.exp (-(u : ℂ) * ((t - s : ℝ) : ℂ) * Complex.I)) := by
      funext t
      have hexp : Complex.exp (-(u : ℂ) * (s : ℂ) * Complex.I) *
          Complex.exp (-(u : ℂ) * ((t - s : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(u : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self
          (fun v : ℝ => (triKernel 1 v : ℂ) * Complex.exp (-(u : ℂ) * (v : ℂ) * Complex.I)) s,
        triKernel_one_fourier_neg u, mul_comm]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul, triKernel_one_fourier_neg u]
  ring

/-! ## Properties of `sincHalf`, `etaKernel`, and `etaScaled` -/

theorem sincHalf_even (u : ℝ) : sincHalf (-u) = sincHalf u := by
  unfold sincHalf
  by_cases hu : u = 0
  · simp [hu]
  · simp [hu, neg_div, Real.sin_neg, div_neg]

theorem abs_sincHalf_le_one (u : ℝ) : |sincHalf u| ≤ 1 := by
  unfold sincHalf
  by_cases hu : u = 0
  · simp [hu]
  · rw [ite_eq_right hu, abs_div]
    exact (div_le_one (abs_pos.mpr (div_ne_zero hu two_ne_zero))).mpr Real.abs_sin_le_abs

theorem abs_sincHalf_le_two_div_abs {u : ℝ} (hu : u ≠ 0) : |sincHalf u| ≤ 2 / |u| := by
  unfold sincHalf
  rw [ite_eq_right hu, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |Real.sin (u / 2)| / (|u| / 2)
      ≤ 1 / (|u| / 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = 2 / |u| := by field_simp [abs_ne_zero.mpr hu]

theorem sincHalf_continuous : Continuous sincHalf := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [ContinuousAt, show sincHalf 0 = 1 by simp [sincHalf], tendsto_iff_eventually]
    intro p hp
    have hsin : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, inv_mul_eq_div] using
        hd.tendsto_slope_zero
    have hhalf : Tendsto (fun u : ℝ => u / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_id.div_const 2).continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Set.mem_compl_singleton_iff.mpr (div_ne_zero (Set.mem_compl_singleton_iff.mp hu) two_ne_zero)
    have hlim := hsin.comp hhalf
    have hev : ∀ᶠ u : ℝ in 𝓝[≠] (0 : ℝ), p (sincHalf u) := by
      filter_upwards [hlim.eventually hp, self_mem_nhdsWithin] with u hup hune
      have hne : u ≠ 0 := Set.mem_compl_singleton_iff.mp hune
      simpa [sincHalf, ite_eq_right hne] using hup
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with u hu
    by_cases h : u = 0
    · subst h; simpa [sincHalf] using mem_of_mem_nhds hp
    · exact hu h
  · have hc : ContinuousAt (fun u : ℝ => Real.sin (u / 2) / (u / 2)) u₀ :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.div
        (continuous_id.div_const 2).continuousAt (div_ne_zero hu₀ two_ne_zero)
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hu₀] with u hu
    simp [sincHalf, ite_eq_right hu]

theorem etaKernel_even (u : ℝ) : etaKernel (-u) = etaKernel u := by
  unfold etaKernel; rw [sincHalf_even]

theorem etaKernel_nonneg (u : ℝ) : 0 ≤ etaKernel u := by
  unfold etaKernel
  exact mul_nonneg (by positivity) (by positivity)

theorem etaKernel_continuous : Continuous etaKernel := by
  unfold etaKernel
  exact continuous_const.mul (sincHalf_continuous.pow 4)

theorem etaKernel_le_const (u : ℝ) : etaKernel u ≤ 3 / (4 * Real.pi) := by
  unfold etaKernel
  have h1 : (sincHalf u) ^ 4 ≤ 1 := by
    have ha := abs_sincHalf_le_one u
    have hsq : (sincHalf u) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (sincHalf u)]
    nlinarith [sq_nonneg (sincHalf u)]
  calc (3 / (4 * Real.pi)) * (sincHalf u) ^ 4
      ≤ (3 / (4 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 / (4 * Real.pi) := mul_one _

/-- Quartic decay bound `etaKernel u ≤ 12 / (π * u^4)` for `u ≠ 0`. -/
theorem etaKernel_le_inv_pow_four {u : ℝ} (hu : u ≠ 0) :
    etaKernel u ≤ 12 / (Real.pi * u ^ 4) := by
  unfold etaKernel
  have h1 : |sincHalf u| ^ 4 ≤ (2 / |u|) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sincHalf_le_two_div_abs hu) 4
  have hpow : (sincHalf u) ^ 4 = |sincHalf u| ^ 4 := by
    have := sq_abs (sincHalf u)
    calc (sincHalf u) ^ 4 = ((sincHalf u) ^ 2) ^ 2 := by ring
      _ = (|sincHalf u| ^ 2) ^ 2 := by rw [this]
      _ = |sincHalf u| ^ 4 := by ring
  have hu4 : |u| ^ 4 = u ^ 4 := by
    have := sq_abs u
    calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [this]
      _ = u ^ 4 := by ring
  rw [hpow]
  calc (3 / (4 * Real.pi)) * |sincHalf u| ^ 4
      ≤ (3 / (4 * Real.pi)) * (2 / |u|) ^ 4 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (3 / (4 * Real.pi)) * (16 / u ^ 4) := by rw [div_pow, hu4]; norm_num
    _ = 12 / (Real.pi * u ^ 4) := by field_simp [Real.pi_ne_zero, hu]; ring

private lemma mul_abs_etaKernel_le_dom (u : ℝ) :
    |u| * etaKernel u ≤ (24 / Real.pi) * (1 + u ^ 2)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hu1 : |u| ≤ 1
  · have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    calc |u| * etaKernel u
        ≤ 1 * (3 / (4 * Real.pi)) :=
          mul_le_mul hu1 (etaKernel_le_const u) (etaKernel_nonneg u) zero_le_one
      _ = 3 / (4 * Real.pi) := one_mul _
      _ ≤ 12 / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) hpi]; linarith
      _ = (24 / Real.pi) * (2 : ℝ)⁻¹ := by field_simp [hpi.ne']; ring
      _ ≤ (24 / Real.pi) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  · push Not at hu1
    have hu_ne : u ≠ 0 := by intro h0; subst h0; simp at hu1; linarith
    have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
    have hu2 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    have hu3 : u ^ 2 ≤ |u| ^ 3 := by rw [← sq_abs]; nlinarith
    have hpow4 : u ^ 4 = |u| * |u| ^ 3 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |u| * |u| ^ 3 := by ring
    calc |u| * etaKernel u
        ≤ |u| * (12 / (Real.pi * u ^ 4)) :=
          mul_le_mul_of_nonneg_left (etaKernel_le_inv_pow_four hu_ne) hu_pos.le
      _ = 12 / (Real.pi * |u| ^ 3) := by rw [hpow4]; field_simp [hpi.ne', hu_pos.ne']
      _ ≤ 12 / (Real.pi * u ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hu3 hpi.le)
      _ = (24 / Real.pi) * (2 * u ^ 2)⁻¹ := by field_simp [hpi.ne', hu_ne]; ring
      _ ≤ (24 / Real.pi) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)

private lemma etaKernel_le_dom (u : ℝ) :
    etaKernel u ≤ (24 / Real.pi) * (1 + u ^ 2)⁻¹ := by
  by_cases hu1 : |u| ≤ 1
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    calc etaKernel u
        ≤ 3 / (4 * Real.pi) := etaKernel_le_const u
      _ ≤ 12 / Real.pi := by rw [div_le_div_iff₀ (by positivity) hpi]; linarith
      _ = (24 / Real.pi) * (2 : ℝ)⁻¹ := by field_simp [hpi.ne']; ring
      _ ≤ (24 / Real.pi) * (1 + u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  · push Not at hu1
    have h1 : etaKernel u ≤ |u| * etaKernel u := by nlinarith [etaKernel_nonneg u]
    exact h1.trans (mul_abs_etaKernel_le_dom u)

/-- `L¹(ℝ)` integrability of `etaKernel`. -/
theorem etaKernel_integrable : Integrable etaKernel volume := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (24 / Real.pi))
    etaKernel_continuous.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (etaKernel_nonneg u)]
  exact etaKernel_le_dom u

/-- Finite first absolute moment: `u ↦ |u| * etaKernel u` is integrable on `ℝ`. -/
theorem mul_abs_etaKernel_integrable : Integrable (fun u : ℝ => |u| * etaKernel u) volume := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (24 / Real.pi))
    (continuous_abs.mul etaKernel_continuous).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (etaKernel_nonneg u))]
  exact mul_abs_etaKernel_le_dom u

/-- Exact Fourier transform of `etaKernel`:
`∫ u, etaKernel u * exp(i t u) du = (3 / 2) * bSpline4 t`. -/
theorem sinc_four_fourier_bspline (t : ℝ) :
    ∫ u : ℝ, (etaKernel u : ℂ) * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) =
      ((3 / 2 * bSpline4 t : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun v => (bSpline4 v : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp bSpline4_continuous
  have hf_int : Integrable f volume := bSpline4_integrable.ofReal
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ = (sincHalf (2 * Real.pi * ξ) : ℂ) ^ 4 := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v
        = ∫ v : ℝ, (bSpline4 v : ℂ) *
            Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (v : ℂ) * Complex.I) := by
            congr 1; funext v; dsimp only [f]; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = (sincHalf (2 * Real.pi * ξ) : ℂ) ^ 4 :=
            bSpline4_fourier_eq_sincHalf_pow_four (2 * Real.pi * ξ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_int : Integrable (𝓕 f) volume := by
    have hfun : 𝓕 f = fun ξ : ℝ =>
        ((4 * Real.pi / 3 : ℝ) : ℂ) * (etaKernel (2 * Real.pi * ξ) : ℂ) := by
      funext ξ; rw [hF_eq ξ]; unfold etaKernel; push_cast; field_simp [Real.pi_ne_zero]
    rw [hfun]
    exact (etaKernel_integrable.comp_mul_left' h2pi_pos.ne').ofReal.const_mul _
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) t
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hF_eq] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => (sincHalf u : ℂ) ^ 4 * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  have hrel : (bSpline4 t : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u : ℝ, (sincHalf u : ℂ) ^ 4 * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) := by
    symm
    calc (1 / (2 * Real.pi : ℂ)) *
            ∫ u : ℝ, (sincHalf u : ℂ) ^ 4 * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)
        = ((2 * Real.pi)⁻¹ : ℝ) •
            ∫ u : ℝ, (sincHalf u : ℂ) ^ 4 * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) := by
            rw [Complex.real_smul]; push_cast; ring
      _ = ∫ ξ : ℝ, (sincHalf (2 * Real.pi * ξ) : ℂ) ^ 4 *
            Complex.exp ((t : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := hsub.symm
      _ = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) •
            (sincHalf (2 * Real.pi * ξ) : ℂ) ^ 4 := by
            congr 1; funext ξ; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = f t := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinv
  have hpull : (∫ u : ℝ, (etaKernel u : ℂ) * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)) =
      ((3 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, (sincHalf u : ℂ) ^ 4 * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext u; unfold etaKernel; push_cast; ring
  have hcoeff : ((3 / (4 * Real.pi) : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ)) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp [hpi_ne]; ring
  rw [hpull, hcoeff, mul_assoc, ← hrel, Complex.ofReal_mul]

/-- Normalization of `etaKernel`: `∫ u : ℝ, etaKernel u = 1`. -/
theorem sinc_four_normalized : ∫ u : ℝ, etaKernel u = 1 := by
  have h := sinc_four_fourier_bspline 0
  have hb0 : bSpline4 0 = 2 / 3 := by unfold bSpline4; norm_num
  rw [hb0] at h
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [show (∫ u : ℝ, (etaKernel u : ℂ)) = ((∫ u : ℝ, etaKernel u : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm etaKernel_integrable] at h
  have hr := congrArg Complex.re h
  simpa using hr

theorem etaScaled_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ etaScaled δ u :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (etaKernel_nonneg _)

theorem etaScaled_even (δ u : ℝ) : etaScaled δ (-u) = etaScaled δ u := by
  unfold etaScaled; rw [neg_div, etaKernel_even]

theorem etaScaled_continuous (δ : ℝ) : Continuous (etaScaled δ) :=
  continuous_const.mul (etaKernel_continuous.comp (continuous_id.div_const δ))

theorem etaScaled_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (etaScaled δ) volume :=
  (etaKernel_integrable.comp_div hδ.ne').const_mul δ⁻¹

theorem etaScaled_integral_eq_one {δ : ℝ} (hδ : 0 < δ) : ∫ u : ℝ, etaScaled δ u = 1 := by
  unfold etaScaled
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_div etaKernel δ,
      abs_of_pos hδ, smul_eq_mul, sinc_four_normalized, mul_one, inv_mul_cancel₀ hδ.ne']

theorem mul_abs_etaScaled_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ => |u| * etaScaled δ u) volume := by
  have heq : (fun u : ℝ => |u| * etaScaled δ u) =
      fun u : ℝ => |u / δ| * etaKernel (u / δ) := by
    funext u; unfold etaScaled
    rw [abs_div, abs_of_pos hδ]; field_simp [hδ.ne']
  rw [heq]
  exact mul_abs_etaKernel_integrable.comp_div hδ.ne'

theorem integral_mul_abs_etaScaled {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, |u| * etaScaled δ u = δ * ∫ v : ℝ, |v| * etaKernel v := by
  have heq : (fun u : ℝ => |u| * etaScaled δ u) =
      fun u : ℝ => |u / δ| * etaKernel (u / δ) := by
    funext u; unfold etaScaled
    rw [abs_div, abs_of_pos hδ]; field_simp [hδ.ne']
  rw [heq, Measure.integral_comp_div (fun v : ℝ => |v| * etaKernel v) δ,
      abs_of_pos hδ, smul_eq_mul]

/-- Exact Fourier transform of `etaScaled δ`. -/
theorem etaScaled_fourier {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∫ u : ℝ, (etaScaled δ u : ℂ) * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) =
      ((3 / 2 * bSpline4 (δ * t) : ℝ) : ℂ) := by
  have heq : (fun u : ℝ => (etaScaled δ u : ℂ) * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)) =
      fun u : ℝ => (δ⁻¹ : ℝ) • ((etaKernel (u / δ) : ℂ) *
        Complex.exp (((δ * t : ℝ) : ℂ) * ((u / δ : ℝ) : ℂ) * Complex.I)) := by
    funext u; unfold etaScaled; rw [Complex.real_smul]; push_cast
    have harg : (δ : ℂ) * (t : ℂ) * ((u : ℂ) / (δ : ℂ)) * Complex.I = (t : ℂ) * (u : ℂ) * Complex.I := by
      have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      field_simp [hδc]
    rw [harg]; ring
  rw [heq, MeasureTheory.integral_smul,
      Measure.integral_comp_div
        (fun v : ℝ => (etaKernel v : ℂ) * Complex.exp (((δ * t : ℝ) : ℂ) * (v : ℂ) * Complex.I)) δ,
      abs_of_pos hδ, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  exact sinc_four_fourier_bspline (δ * t)

/-- Exact compact bandlimit of `etaScaled δ`: vanishes for `δ * |t| ≥ 2`. -/
theorem bandlimited_support {δ t : ℝ} (hδ : 0 < δ) (ht : 2 ≤ δ * |t|) :
    ∫ u : ℝ, (etaScaled δ u : ℂ) * Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) = 0 := by
  rw [etaScaled_fourier hδ t]
  have habs : 2 ≤ |δ * t| := by rwa [abs_mul, abs_of_pos hδ]
  rw [bSpline4_support habs, mul_zero, Complex.ofReal_zero]

/-- Specialization of `bandlimited_support` to `δ = X^(-1/2)` and `|t| ≥ 2√X`. -/
theorem bandlimited_support_sqrt {X t : ℝ} (hX : 0 < X) (ht : 2 * Real.sqrt X ≤ |t|) :
    ∫ u : ℝ, (etaScaled (X ^ (-(1 : ℝ) / 2)) u : ℂ) *
      Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) = 0 := by
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX _
  have hδ_eq : δ = (Real.sqrt X)⁻¹ := by
    dsimp only [δ]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow X]
  refine bandlimited_support hδ_pos ?_
  rw [hδ_eq]
  have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have h := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hsq_pos.le)
  calc (2 : ℝ) = (Real.sqrt X)⁻¹ * (2 * Real.sqrt X) := by field_simp [hsq_pos.ne']
    _ ≤ (Real.sqrt X)⁻¹ * |t| := h

/-- Tail integral bound for `etaScaled δ`:
`∫_{|u| > r} etaScaled δ u du ≤ 8 * δ^3 / (π * r^3)` for `δ, r > 0`. -/
theorem etaScaled_tail_bound {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∫ u in {u : ℝ | r < |u|}, etaScaled δ u ≤ 8 * δ ^ 3 / (Real.pi * r ^ 3) := by
  set a : ℝ := r / δ
  have ha : 0 < a := div_pos hr hδ
  have hmeas_tail : ∀ c : ℝ, MeasurableSet {u : ℝ | c < |u|} := fun c =>
    measurableSet_lt measurable_const continuous_abs.measurable
  have hscale : (∫ u in {u : ℝ | r < |u|}, etaScaled δ u) =
      ∫ v in {v : ℝ | a < |v|}, etaKernel v := by
    rw [← MeasureTheory.integral_indicator (hmeas_tail r),
        ← MeasureTheory.integral_indicator (hmeas_tail a)]
    have heq : {u : ℝ | r < |u|}.indicator (etaScaled δ) =
        fun u : ℝ => (δ⁻¹ : ℝ) • ({v : ℝ | a < |v|}.indicator etaKernel (u / δ)) := by
      funext u
      have hiff : r < |u| ↔ a < |u / δ| := by
        dsimp only [a]; rw [abs_div, abs_of_pos hδ, div_lt_div_iff_of_pos_right hδ]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff, smul_eq_mul, etaScaled]
      split_ifs <;> ring
    rw [heq, MeasureTheory.integral_smul,
        Measure.integral_comp_div ({v : ℝ | a < |v|}.indicator etaKernel) δ,
        abs_of_pos hδ, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [hscale]
  have hsplit_set : {v : ℝ | a < |v|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdj : Disjoint (Set.Iio (-a)) (Set.Ioi a) := by
    rw [Set.disjoint_left]; intro v h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hsym : ∫ v in Set.Iio (-a), etaKernel v = ∫ v in Set.Ioi a, etaKernel v := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have h := MeasureTheory.integral_neg_eq_self ((Set.Ioi a).indicator etaKernel) volume
    rw [← h]; congr 1; funext v
    have hiff : v ∈ Set.Iio (-a) ↔ -v ∈ Set.Ioi a := by simp [lt_neg]
    simp only [Set.indicator_apply, hiff, etaKernel_even]
  rw [hsplit_set,
      MeasureTheory.setIntegral_union hdj measurableSet_Ioi
        etaKernel_integrable.integrableOn etaKernel_integrable.integrableOn,
      hsym]
  have hpow_int : ∫ v in Set.Ioi a, (12 / Real.pi) * v ^ (-(4 : ℝ)) =
      4 / (Real.pi * a ^ 3) := by
    rw [MeasureTheory.integral_const_mul]
    have hIoi : ∫ v in Set.Ioi a, v ^ (-(4 : ℝ)) = -a ^ (-(4 : ℝ) + 1) / (-(4 : ℝ) + 1) :=
      integral_Ioi_rpow_of_lt (by norm_num) ha
    rw [hIoi]
    have hrew : a ^ (-(4 : ℝ) + 1) = (a ^ 3)⁻¹ := by
      rw [show (-(4 : ℝ) + 1) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
    rw [hrew]; field_simp [Real.pi_ne_zero, ha.ne']; ring
  have hdom_int : IntegrableOn (fun v : ℝ => (12 / Real.pi) * v ^ (-(4 : ℝ))) (Set.Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) ha).const_mul (12 / Real.pi)
  have hIoi_le : ∫ v in Set.Ioi a, etaKernel v ≤ 4 / (Real.pi * a ^ 3) := by
    rw [← hpow_int]
    refine MeasureTheory.setIntegral_mono_on etaKernel_integrable.integrableOn hdom_int
      measurableSet_Ioi fun v hv => ?_
    have hv_pos : 0 < v := lt_trans ha (Set.mem_Ioi.mp hv)
    have h1 := etaKernel_le_inv_pow_four hv_pos.ne'
    have hrew : (12 / Real.pi) * v ^ (-(4 : ℝ)) = 12 / (Real.pi * v ^ 4) := by
      rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv_pos.le, Real.rpow_natCast]
      ring
    linarith
  have hfin : 2 * (4 / (Real.pi * a ^ 3)) = 8 * δ ^ 3 / (Real.pi * r ^ 3) := by
    dsimp only [a]; field_simp [Real.pi_ne_zero, hr.ne', hδ.ne']; ring
  linarith

/-! ## Uniform Bounds on `elemT` and `vaughanBilinear` -/

/-- Global uniform bound `|elemT Y| ≤ 4` for all `Y > 0` (in fact `≤ 5/2`). -/
theorem abs_elemT_le_four {Y : ℝ} (hY : 0 < Y) : |elemT Y| ≤ 4 := by
  rw [elemT_eq_finset_two_intervals hY]
  have hblock : ∀ α β : ℝ, 0 < α → β = (5 / 4 : ℝ) * α →
      |∑ n ∈ Finset.Ico ⌈α * Y⌉₊ ⌈β * Y⌉₊,
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 + Real.log (5 / 4 : ℝ) := by
    intro α β hα hβα
    have h1 : |∑ n ∈ Finset.Ico ⌈α * Y⌉₊ ⌈β * Y⌉₊,
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤
        ∑ n ∈ Finset.Ico ⌈α * Y⌉₊ ⌈β * Y⌉₊, (1 : ℝ) / (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      by_cases h0 : n = 0
      · simp [h0]
      · rw [ite_eq_right h0, abs_div,
            abs_of_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero h0)]
        have hmu : |((μ n : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        exact div_le_div_of_nonneg_right hmu (Nat.cast_nonneg n)
    have hm1 : 1 ≤ ⌈α * Y⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hα hY)).ne'
    have hbd : ((⌈β * Y⌉₊ - 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (⌈α * Y⌉₊ : ℝ) := by
      by_cases hcb : ⌈β * Y⌉₊ = 0
      · rw [hcb]; simp
      · have hlt : ((⌈β * Y⌉₊ - 1 : ℕ) : ℝ) < β * Y :=
          Nat.lt_ceil.mp (by omega : ⌈β * Y⌉₊ - 1 < ⌈β * Y⌉₊)
        have hle : α * Y ≤ (⌈α * Y⌉₊ : ℝ) := Nat.le_ceil _
        have hmul_eq : β * Y = (5 / 4 : ℝ) * (α * Y) := by rw [hβα]; ring
        linarith
    exact h1.trans (sum_inv_Ico_le_one_add_log hm1 (by norm_num) hbd)
  have hAB := hblock RH.A11.Elem.eA RH.A11.Elem.eB
    (by unfold RH.A11.Elem.eA; norm_num) (by unfold RH.A11.Elem.eA RH.A11.Elem.eB; norm_num)
  have hBC := hblock RH.A11.Elem.eB RH.A11.Elem.eC
    (by unfold RH.A11.Elem.eB; norm_num) (by unfold RH.A11.Elem.eB RH.A11.Elem.eC; norm_num)
  have hlog : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform bound on `vaughanBilinear H Y` for `H ≥ 1` and `Y > 0`. -/
theorem abs_vaughanBilinear_le {H : ℕ} (hH : 1 ≤ H) {Y : ℝ} (hY : 0 < Y) :
    |vaughanBilinear H Y| ≤ (1 + Real.log (25 / 16 : ℝ)) * (1 + Real.log (H : ℝ)) ^ 2 := by
  have hharm : ∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (H : ℝ) := by
    have heq : Finset.Icc 1 H = Finset.Ico 1 (H + 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq]
    refine sum_inv_Ico_le_one_add_log le_rfl (by exact_mod_cast hH) ?_
    simp
  have hharm_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hK_nn : 0 ≤ 1 + Real.log (25 / 16 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  unfold vaughanBilinear
  calc |∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
            elemKStar ((x.1 : ℝ) * (x.2 : ℝ) / Y)|
      ≤ ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
          |((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
            elemKStar ((x.1 : ℝ) * (x.2 : ℝ) / Y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
          (1 + Real.log (25 / 16 : ℝ)) * ((1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ))) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Finset.mem_product.mp hx
        have h1 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx'.1).1
        have h2 : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx'.2).1
        have hmu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2)]
        have hK := abs_elemKStar_le_uniform (div_pos (mul_pos h1 h2) hY)
        have hc : |(μ x.1 : ℝ)| * |(μ x.2 : ℝ)| / ((x.1 : ℝ) * (x.2 : ℝ)) ≤
            (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) := by
          rw [show (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) = 1 / ((x.1 : ℝ) * (x.2 : ℝ)) by ring]
          exact div_le_div_of_nonneg_right
            (by nlinarith [hmu x.1, hmu x.2, abs_nonneg (μ x.1 : ℝ), abs_nonneg (μ x.2 : ℝ)])
            (mul_pos h1 h2).le
        rw [mul_comm (1 + Real.log (25 / 16 : ℝ))]
        exact mul_le_mul hc hK (abs_nonneg _) (by positivity)
    _ = (1 + Real.log (25 / 16 : ℝ)) * (∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product, pow_two, Finset.sum_mul_sum]
    _ ≤ (1 + Real.log (25 / 16 : ℝ)) * (1 + Real.log (H : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hharm_nn hharm 2) hK_nn

private lemma vaughanBilinear_scale_measurable (H : ℕ) {X : ℝ} (hX : 0 < X) :
    Measurable (fun u : ℝ => vaughanBilinear H (X * Real.exp (-u))) := by
  have heq : (fun u : ℝ => vaughanBilinear H (X * Real.exp (-u))) =
      fun u : ℝ => ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
          logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u) := by
    funext u; unfold vaughanBilinear logKernel
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_product.mp hx
    have hde_pos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) :=
      mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hx'.1).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hx'.2).1)
    congr 2
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hde_pos, Real.exp_log hX,
        show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
    field_simp [hX.ne', (Real.exp_pos (-u)).ne']
  rw [heq]
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (logKernel_measurable.comp (measurable_const.add measurable_id))

/-- Exact finite Vaughan identity for `elemT Y` with general cutoff `H`. -/
private lemma elemT_eq_neg_vaughanBilinear_of_bounds {Y : ℝ} {H : ℕ}
    (hY_pos : 0 < Y)
    (hH_lt : (H : ℝ) < RH.A11.Elem.eA * Y)
    (hH_sq : PTATGKernelAndHybridBridge.eC * Y < ((H + 1 : ℕ) : ℝ) ^ 2) :
    elemT Y = -vaughanBilinear H Y := by
  rw [elemT_eq_finset_two_intervals hY_pos]
  let S_n : Finset ℕ := Finset.Ico ⌈RH.A11.Elem.eA * Y⌉₊ ⌈RH.A11.Elem.eC * Y⌉₊
  have hLHS :
      (∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eA * Y⌉₊ ⌈RH.A11.Elem.eB * Y⌉₊,
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) -
      (∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eB * Y⌉₊ ⌈RH.A11.Elem.eC * Y⌉₊,
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) =
      ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    have hAB := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hY_pos.le)
    have hBC := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hY_pos.le)
    have hsplit_S : S_n = Finset.Ico ⌈RH.A11.Elem.eA * Y⌉₊ ⌈RH.A11.Elem.eB * Y⌉₊ ∪
        Finset.Ico ⌈RH.A11.Elem.eB * Y⌉₊ ⌈RH.A11.Elem.eC * Y⌉₊ :=
      (Finset.Ico_union_Ico_eq_Ico hAB hBC).symm
    rw [hsplit_S, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h1 : ∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eA * Y⌉₊ ⌈RH.A11.Elem.eB * Y⌉₊,
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
        ∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eA * Y⌉₊ ⌈RH.A11.Elem.eB * Y⌉₊,
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_n := (ceil_mul_le_iff_le_div hY_pos n).mp (Finset.mem_Ico.mp hn).1
      have hhi_n := (lt_ceil_mul_iff_div_lt hY_pos n).mp (Finset.mem_Ico.mp hn).2
      have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eA at hlo_n; linarith
      rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
      unfold elemWStar RH.A11.Elem.eA RH.A11.Elem.eB at *; simp [hlo_n, hhi_n]
    have h2 : ∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eB * Y⌉₊ ⌈RH.A11.Elem.eC * Y⌉₊,
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
        -∑ n ∈ Finset.Ico ⌈RH.A11.Elem.eB * Y⌉₊ ⌈RH.A11.Elem.eC * Y⌉₊,
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_n := (ceil_mul_le_iff_le_div hY_pos n).mp (Finset.mem_Ico.mp hn).1
      have hhi_n := (lt_ceil_mul_iff_div_lt hY_pos n).mp (Finset.mem_Ico.mp hn).2
      have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eB at hlo_n; linarith
      rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
      have hnot_lo : ¬ (n : ℝ) / Y < (3 / 2 : ℝ) := by unfold RH.A11.Elem.eB at hlo_n; linarith
      unfold elemWStar RH.A11.Elem.eB RH.A11.Elem.eC at *; simp [hlo_n, hhi_n, hnot_lo]
    rw [h1, h2]; ring
  rw [hLHS]
  let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  have hsub : ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
      -∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n hn => ?_
    have hlo_r : RH.A11.Elem.eA * Y ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    have hhi_r : (n : ℝ) < RH.A11.Elem.eC * Y := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
    have hlo_n : H < n := by exact_mod_cast lt_of_lt_of_le hH_lt hlo_r
    have hhi_n : n < (H + 1) ^ 2 := by
      have : (n : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 :=
        lt_trans hhi_r (by simpa [PTATGKernelAndHybridBridge.eC, RH.A11.Elem.eC] using hH_sq)
      exact_mod_cast this
    rw [moebius_eq_neg_vaughan_sum hlo_n hhi_n, neg_div, neg_mul]
    rw [show (∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y)) =
        (∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemW ((n : ℝ) / Y) by rw [Finset.sum_div, Finset.sum_mul]]
  rw [hsub]; congr 1
  have hswap : ∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
      ∑ x ∈ sq, ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    calc _ = ∑ n ∈ S_n, ∑ x ∈ sq, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ x ∈ sq, ∑ n ∈ S_n, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
  rw [hswap]; unfold vaughanBilinear
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_product.mp hx
  have hde_pos : 0 < x.1 * x.2 := Nat.mul_pos (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1
  have hde_rpos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hde_pos
  set y : ℝ := ((x.1 : ℝ) * (x.2 : ℝ)) / Y
  have hy_pos : 0 < y := div_pos hde_rpos hY_pos
  unfold elemKStar; rw [Finset.mul_sum]
  have hmem_iff : ∀ m : ℕ, 1 ≤ m →
      (x.1 * x.2 * m ∈ S_n ↔ (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC) := by
    intro m _
    have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / Y = (m : ℝ) * y := by dsimp [y]; push_cast; ring
    simp only [S_n, Finset.mem_Ico, Set.mem_Ico, ceil_mul_le_iff_le_div hY_pos, lt_ceil_mul_iff_div_lt hY_pos, heq_r]
  let Mset : Finset ℕ := (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
    (fun m : ℕ => (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC)
  calc ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n), ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y)
      = ∑ m ∈ Mset, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
          refine Finset.sum_nbij' (fun n => n / (x.1 * x.2)) (fun m => x.1 * x.2 * m) ?_ ?_ ?_ ?_ ?_
          · intro n hn; have hn' := Finset.mem_filter.mp hn; obtain ⟨m, hm⟩ := hn'.2
            rw [hm, Nat.mul_div_cancel_left m hde_pos]
            have hm1 : 1 ≤ m := by
              by_contra h0; have : m = 0 := by omega
              rw [this, mul_zero] at hm
              have hlo_r : RH.A11.Elem.eA * Y ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn'.1).1)
              rw [hm] at hlo_r; simp at hlo_r; unfold RH.A11.Elem.eA at hlo_r; linarith
            have hmem := (hmem_iff m hm1).mp (by rw [← hm]; exact hn'.1)
            have hm_le : m ≤ ⌊((15 : ℝ) / 8) / y⌋₊ :=
              Nat.le_floor ((le_div_iff₀ hy_pos).mpr (by unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]))
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hmem⟩
          · intro m hm; have hm' := Finset.mem_filter.mp hm
            exact Finset.mem_filter.mpr ⟨(hmem_iff m (Finset.mem_Icc.mp hm'.1).1).mpr hm'.2, ⟨m, rfl⟩⟩
          · intro n hn; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2; rw [hm, Nat.mul_div_cancel_left m hde_pos]
          · intro m _; exact Nat.mul_div_cancel_left m hde_pos
          · intro n hn; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2
            rw [hm, Nat.mul_div_cancel_left m hde_pos, elemWStar_eq_elemW]
            have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / Y = (m : ℝ) * y := by dsimp [y]; push_cast; ring
            rw [heq_r]; push_cast; ring
    _ = ∑ m ∈ Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊,
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
          dsimp only [Mset]; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
          have hnot_ico : (m : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := fun h => hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
          rw [elemWStar_eq_elemW, elemW_eq_zero_of_not_mem hnot_ico]; simp

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hgt; push Not at hgt
  have : (2 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma exp_three_quarter_lt : Real.exp (3 / 4 : ℝ) < 2.12 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hcube : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 3 < (2.12 : ℝ) ^ 4 := by norm_num
  by_contra hge; push Not at hge
  have : (2.12 : ℝ) ^ 4 ≤ (Real.exp (3 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
  linarith

private lemma vaughan_cutoff_bounds {X : ℝ} (hX : 4 ≤ X) :
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    1 ≤ H ∧ (H : ℝ) ≤ 2 * X ∧
      ∀ u : ℝ, |u| ≤ 1 / 4 → vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u)) = 0 := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hrad_ge1 : 1 ≤ PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4) := by
    have he1 : 1 ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
    unfold PTATGKernelAndHybridBridge.eC; nlinarith
  have hH_ge1 : 1 ≤ H := by
    refine Nat.one_le_iff_ne_zero.mpr ?_
    have : (1 : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)) := by
      simpa using Real.sqrt_le_sqrt hrad_ge1
    exact (Nat.floor_pos.mpr this).ne'
  have hH_le : (H : ℝ) ≤ 2 * X := by
    have hfl : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hrad_le : PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4) ≤ (2 * X) ^ 2 := by
      have he2 := exp_quarter_le_two
      unfold PTATGKernelAndHybridBridge.eC; nlinarith
    exact hfl.trans ((Real.sqrt_le_iff).mpr ⟨by linarith, hrad_le⟩)
  refine ⟨hH_ge1, hH_le, fun u hu => ?_⟩
  have hu' := abs_le.mp hu
  have hY_pos : 0 < X * Real.exp (-u) := mul_pos hX_pos (Real.exp_pos _)
  have hH_lt : (H : ℝ) < RH.A11.Elem.eA * (X * Real.exp (-u)) := by
    have hH_fl : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hexp_3 : Real.exp (1 / 4 + 2 * u) < 2.12 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_three_quarter_lt
    have hsq : PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4) <
        (RH.A11.Elem.eA * (X * Real.exp (-u))) ^ 2 := by
      have hrhs : (RH.A11.Elem.eA * (X * Real.exp (-u))) ^ 2 =
          RH.A11.Elem.eA ^ 2 * X ^ 2 * Real.exp (-(2 * u)) := by
        have h2 : (Real.exp (-u)) ^ 2 = Real.exp (-(2 * u)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [mul_pow, mul_pow, h2]; ring
      rw [hrhs]
      have hmul : Real.exp (1 / 4) = Real.exp (1 / 4 + 2 * u) * Real.exp (-(2 * u)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hmul]
      have hcoeff : PTATGKernelAndHybridBridge.eC * Real.exp (1 / 4 + 2 * u) <
          RH.A11.Elem.eA ^ 2 * X := by
        unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA; nlinarith
      calc PTATGKernelAndHybridBridge.eC * X * (Real.exp (1 / 4 + 2 * u) * Real.exp (-(2 * u)))
          = (PTATGKernelAndHybridBridge.eC * Real.exp (1 / 4 + 2 * u)) * (X * Real.exp (-(2 * u))) := by ring
        _ < (RH.A11.Elem.eA ^ 2 * X) * (X * Real.exp (-(2 * u))) :=
            mul_lt_mul_of_pos_right hcoeff (mul_pos hX_pos (Real.exp_pos _))
        _ = RH.A11.Elem.eA ^ 2 * X ^ 2 * Real.exp (-(2 * u)) := by ring
    exact lt_of_le_of_lt hH_fl ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; positivity)).mpr hsq)
  have hH_sq : PTATGKernelAndHybridBridge.eC * (X * Real.exp (-u)) < ((H + 1 : ℕ) : ℝ) ^ 2 := by
    have hle : PTATGKernelAndHybridBridge.eC * (X * Real.exp (-u)) ≤
        PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4) := by
      have he : Real.exp (-u) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
      unfold PTATGKernelAndHybridBridge.eC; nlinarith
    have hlt : Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)) < ((H + 1 : ℕ) : ℝ) := by
      dsimp only [H]
      simpa [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by unfold PTATGKernelAndHybridBridge.eC; positivity)] at hsq
    exact lt_of_le_of_lt hle hsq
  have hv := elemT_eq_neg_vaughanBilinear_of_bounds hY_pos hH_lt hH_sq
  linarith

/-! ## B18.3 Nonlocal Vaughan Error and B18.4 Smoothing Error -/

private lemma abs_vaughanBilinear_le_2X {X : ℝ} (hX : 4 ≤ X) {Y : ℝ} (hY : 0 < Y) :
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    |vaughanBilinear H Y| ≤ 2 * (1 + Real.log (2 * X)) ^ 2 := by
  intro H
  have ⟨hH1, hH2, _⟩ := vaughan_cutoff_bounds hX
  have hlog_H : 1 + Real.log (H : ℝ) ≤ 1 + Real.log (2 * X) := by
    linarith [Real.log_le_log (by exact_mod_cast hH1) hH2]
  have hlog_H_nn : 0 ≤ 1 + Real.log (H : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1)]
  have hK_le : 1 + Real.log (25 / 16 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 16)]
  calc |vaughanBilinear H Y|
      ≤ (1 + Real.log (25 / 16 : ℝ)) * (1 + Real.log (H : ℝ)) ^ 2 := abs_vaughanBilinear_le hH1 hY
    _ ≤ 2 * (1 + Real.log (2 * X)) ^ 2 :=
        mul_le_mul hK_le (pow_le_pow_left₀ hlog_H_nn hlog_H 2) (by positivity) (by norm_num)

private lemma log_two_mul_sq_le {X : ℝ} (hX : 1 ≤ X) :
    (1 + Real.log (2 * X)) ^ 2 ≤ 16 * X := by
  have hX_pos : 0 < X := by linarith
  set s : ℝ := X ^ ((1 : ℝ) / 4)
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow hX (by norm_num)
  have hs4 : s ^ 4 = X := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hs2_le : s ^ 2 ≤ X := by
    rw [← hs4]; nlinarith [sq_nonneg (s - 1), mul_nonneg (sub_nonneg.mpr hs_ge1) (sq_nonneg s)]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2X : 1 + Real.log (2 * X) ≤ 4 * s := by
    rw [Real.log_mul (by norm_num) hX_pos.ne', ← hs4, Real.log_pow]
    push_cast; linarith
  have hnn : 0 ≤ 1 + Real.log (2 * X) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)]
  calc (1 + Real.log (2 * X)) ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hnn hlog2X 2
    _ = 16 * s ^ 2 := by ring
    _ ≤ 16 * X := by linarith

/-- B18.3: Nonlocal tail contribution of `vaughanBilinear + elemT` on `{|u| > 1/4}`. -/
theorem nonlocal_vaughan_error :
    ∃ C_nl : ℝ, 0 < C_nl ∧ ∀ X : ℝ, 4 ≤ X →
      let δ := X ^ (-(1 : ℝ) / 2)
      let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
      |∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
        etaScaled δ u * (vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u)))| ≤
        C_nl * X ^ (-(3 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 2 := by
  refine ⟨3072 / Real.pi, by positivity, fun X hX => ?_⟩
  intro δ H
  have hX_pos : 0 < X := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX_pos _
  set M : ℝ := 6 * (1 + Real.log (2 * X)) ^ 2
  have hlog_ge1 : 1 ≤ 1 + Real.log (2 * X) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)]
  have hbd : ∀ u : ℝ,
      |vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u))| ≤ M := by
    intro u
    have hY_pos : 0 < X * Real.exp (-u) := mul_pos hX_pos (Real.exp_pos _)
    have h1 := abs_vaughanBilinear_le_2X hX hY_pos
    have h2 := abs_elemT_le_four hY_pos
    have hsq_ge1 : 1 ≤ (1 + Real.log (2 * X)) ^ 2 := by nlinarith
    exact (abs_add_le _ _).trans (by dsimp only [M]; linarith)
  have hint : Integrable (fun u : ℝ =>
      etaScaled δ u * (vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u)))) volume := by
    refine Integrable.mono' ((etaScaled_integrable hδ_pos).mul_const M)
      (((etaScaled_continuous δ).measurable.mul
        ((vaughanBilinear_scale_measurable H hX_pos).add (elemT_scale_measurable hX_pos))).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
    exact mul_le_mul_of_nonneg_left (hbd u) (etaScaled_nonneg hδ_pos u)
  have htail := etaScaled_tail_bound hδ_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hδ3 : δ ^ 3 = X ^ (-(3 : ℝ) / 2) := by
    dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  calc |∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
          etaScaled δ u * (vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u)))|
      ≤ ∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
          ‖etaScaled δ u * (vaughanBilinear H (X * Real.exp (-u)) + elemT (X * Real.exp (-u)))‖ := by
          rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|}, etaScaled δ u * M := by
          refine MeasureTheory.setIntegral_mono_on hint.norm.integrableOn
            ((etaScaled_integrable hδ_pos).mul_const M).integrableOn
            (measurableSet_lt measurable_const continuous_abs.measurable) fun u _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
          exact mul_le_mul_of_nonneg_left (hbd u) (etaScaled_nonneg hδ_pos u)
    _ = (∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|}, etaScaled δ u) * M :=
          MeasureTheory.integral_mul_const _ _
    _ ≤ (8 * δ ^ 3 / (Real.pi * ((1 : ℝ) / 4) ^ 3)) * M :=
          mul_le_mul_of_nonneg_right htail (by positivity)
    _ = (3072 / Real.pi) * X ^ (-(3 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 2 := by
          rw [hδ3]; dsimp only [M]; field_simp [Real.pi_ne_zero]; ring

/-- B18.4: `O(X^(-1/2))` smoothing error between `-elemT X` and the `etaScaled`-smoothed
bilinear Vaughan sum (with zero `+ ε` loss). -/
theorem bandlimited_smoothing_error :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ X : ℝ, 4 ≤ X →
      let δ := X ^ (-(1 : ℝ) / 2)
      let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
      |-elemT X - ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))| ≤
        C_sm * X ^ (-(1 : ℝ) / 2) := by
  set M1 : ℝ := ∫ v : ℝ, |v| * etaKernel v
  have hM1_nn : 0 ≤ M1 := MeasureTheory.integral_nonneg fun v =>
    mul_nonneg (abs_nonneg v) (etaKernel_nonneg v)
  refine ⟨12 * (M1 + 1) + 49152 / Real.pi, by positivity, fun X hX => ?_⟩
  intro δ H
  have hX_pos : 0 < X := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX_pos _
  have hlog_ge1 : 1 ≤ 1 + Real.log (2 * X) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)]
  have hsq_ge1 : 1 ≤ (1 + Real.log (2 * X)) ^ 2 := by nlinarith
  set M : ℝ := 6 * (1 + Real.log (2 * X)) ^ 2
  have hbd_V : ∀ u : ℝ, |vaughanBilinear H (X * Real.exp (-u))| ≤ 2 * (1 + Real.log (2 * X)) ^ 2 :=
    fun u => abs_vaughanBilinear_le_2X hX (mul_pos hX_pos (Real.exp_pos _))
  have hint_V : Integrable (fun u : ℝ => etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))) volume := by
    refine Integrable.mono' ((etaScaled_integrable hδ_pos).mul_const (2 * (1 + Real.log (2 * X)) ^ 2))
      ((etaScaled_continuous δ).measurable.mul (vaughanBilinear_scale_measurable H hX_pos)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
    exact mul_le_mul_of_nonneg_left (hbd_V u) (etaScaled_nonneg hδ_pos u)
  have hint_T : Integrable (fun u : ℝ => etaScaled δ u * elemT (X * Real.exp (-u))) volume := by
    refine Integrable.mono' ((etaScaled_integrable hδ_pos).mul_const 4)
      ((etaScaled_continuous δ).measurable.mul (elemT_scale_measurable hX_pos)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
    exact mul_le_mul_of_nonneg_left (abs_elemT_le_four (mul_pos hX_pos (Real.exp_pos _)))
      (etaScaled_nonneg hδ_pos u)
  have hint_diff : Integrable (fun u : ℝ =>
      etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))) volume :=
    (((etaScaled_integrable hδ_pos).mul_const (-elemT X)).sub hint_V).congr
      (Filter.Eventually.of_forall fun u => by simp only [Pi.sub_apply]; ring)
  have hsub_eq : -elemT X - ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) =
      ∫ u : ℝ, etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u))) := by
    calc -elemT X - ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))
        = (∫ u : ℝ, etaScaled δ u) * (-elemT X) -
            ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) := by
            rw [etaScaled_integral_eq_one hδ_pos, one_mul]
      _ = (∫ u : ℝ, etaScaled δ u * (-elemT X)) -
            ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) := by
            rw [MeasureTheory.integral_mul_const]
      _ = ∫ u : ℝ, (etaScaled δ u * (-elemT X) - etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))) :=
            (MeasureTheory.integral_sub ((etaScaled_integrable hδ_pos).mul_const _) hint_V).symm
      _ = _ := by congr 1; funext u; ring
  have hmeas_loc : MeasurableSet {u : ℝ | |u| ≤ (1 : ℝ) / 4} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hmeas_tail : MeasurableSet {u : ℝ | (1 : ℝ) / 4 < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hcompl : ({u : ℝ | |u| ≤ (1 : ℝ) / 4})ᶜ = {u : ℝ | (1 : ℝ) / 4 < |u|} := by
    ext u; simp [not_le]
  have hsplit : (∫ u : ℝ, etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))) =
      (∫ u in {u : ℝ | |u| ≤ (1 : ℝ) / 4},
        etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))) +
      (∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
        etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))) := by
    rw [← hcompl]
    exact (MeasureTheory.integral_add_compl hmeas_loc hint_diff).symm
  have ⟨_, _, hv_loc⟩ := vaughan_cutoff_bounds hX
  have hloc_le : |∫ u in {u : ℝ | |u| ≤ (1 : ℝ) / 4},
        etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))| ≤
      12 * (M1 + 1) * δ := by
    have hdom_loc : Integrable (fun u : ℝ => 12 * (|u| * etaScaled δ u) + (12 / X) * etaScaled δ u) volume :=
      ((mul_abs_etaScaled_integrable hδ_pos).const_mul 12).add
        ((etaScaled_integrable hδ_pos).const_mul (12 / X))
    have hinv_le : 1 / X ≤ δ := by
      have hsq : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
      have hδ_eq : δ = 1 / Real.sqrt X := by
        dsimp only [δ]
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX_pos.le,
            ← Real.sqrt_eq_rpow X, one_div]
      rw [hδ_eq]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hX_pos) hsq
    calc |∫ u in {u : ℝ | |u| ≤ (1 : ℝ) / 4},
            etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))|
        ≤ ∫ u in {u : ℝ | |u| ≤ (1 : ℝ) / 4},
            ‖etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))‖ := by
            rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in {u : ℝ | |u| ≤ (1 : ℝ) / 4},
            (12 * (|u| * etaScaled δ u) + (12 / X) * etaScaled δ u) := by
            refine MeasureTheory.setIntegral_mono_on hint_diff.norm.integrableOn hdom_loc.integrableOn
              hmeas_loc fun u hu => ?_
            have hveq := hv_loc u (Set.mem_ofPred_eq.mp hu)
            have hrew : -elemT X - vaughanBilinear H (X * Real.exp (-u)) =
                elemT (X * Real.exp (-u)) - elemT X := by linarith
            rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
            have hlip := abs_elemT_sub_scale_le (by linarith : 1 ≤ X) (Set.mem_ofPred_eq.mp hu)
            calc etaScaled δ u * |elemT (X * Real.exp (-u)) - elemT X|
                ≤ etaScaled δ u * (12 * (|u| + 1 / X)) :=
                  mul_le_mul_of_nonneg_left hlip (etaScaled_nonneg hδ_pos u)
              _ = 12 * (|u| * etaScaled δ u) + (12 / X) * etaScaled δ u := by ring
      _ ≤ ∫ u : ℝ, (12 * (|u| * etaScaled δ u) + (12 / X) * etaScaled δ u) :=
            MeasureTheory.setIntegral_le_integral hdom_loc
              (Filter.Eventually.of_forall fun u => by
                have := etaScaled_nonneg hδ_pos u; positivity)
      _ = 12 * (δ * M1) + (12 / X) * 1 := by
            rw [MeasureTheory.integral_add
                  ((mul_abs_etaScaled_integrable hδ_pos).const_mul 12)
                  ((etaScaled_integrable hδ_pos).const_mul (12 / X)),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                integral_mul_abs_etaScaled hδ_pos, etaScaled_integral_eq_one hδ_pos]
      _ ≤ 12 * (M1 + 1) * δ := by
            have : (12 / X) * 1 = 12 * (1 / X) := by ring
            rw [this]; nlinarith
  have htail_le : |∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
        etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))| ≤
      (49152 / Real.pi) * δ := by
    have hbd_M : ∀ u : ℝ, |-elemT X - vaughanBilinear H (X * Real.exp (-u))| ≤ M := fun u => by
      have h1 := abs_elemT_le_four hX_pos
      have h2 := hbd_V u
      have htri := abs_sub (-elemT X) (vaughanBilinear H (X * Real.exp (-u)))
      rw [abs_neg] at htri
      dsimp only [M]; linarith
    have htail := etaScaled_tail_bound hδ_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have hδ3 : δ ^ 3 = X ^ (-(3 : ℝ) / 2) := by
      dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hlog_bd := log_two_mul_sq_le (by linarith : 1 ≤ X)
    have hx_pow : X ^ (-(3 : ℝ) / 2) * X = δ := by
      dsimp only [δ]
      rw [show X ^ (-(3 : ℝ) / 2) * X = X ^ (-(3 : ℝ) / 2) * X ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]; norm_num
    calc |∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
            etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))|
        ≤ ∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|},
            ‖etaScaled δ u * (-elemT X - vaughanBilinear H (X * Real.exp (-u)))‖ := by
            rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|}, etaScaled δ u * M := by
            refine MeasureTheory.setIntegral_mono_on hint_diff.norm.integrableOn
              ((etaScaled_integrable hδ_pos).mul_const M).integrableOn hmeas_tail fun u _ => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
            exact mul_le_mul_of_nonneg_left (hbd_M u) (etaScaled_nonneg hδ_pos u)
      _ = (∫ u in {u : ℝ | (1 : ℝ) / 4 < |u|}, etaScaled δ u) * M :=
            MeasureTheory.integral_mul_const _ _
      _ ≤ (8 * δ ^ 3 / (Real.pi * ((1 : ℝ) / 4) ^ 3)) * M :=
            mul_le_mul_of_nonneg_right htail (by positivity)
      _ = (3072 / Real.pi) * X ^ (-(3 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 2 := by
            rw [hδ3]; dsimp only [M]; field_simp [Real.pi_ne_zero]; ring
      _ ≤ (3072 / Real.pi) * X ^ (-(3 : ℝ) / 2) * (16 * X) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (49152 / Real.pi) * (X ^ (-(3 : ℝ) / 2) * X) := by ring
      _ = (49152 / Real.pi) * δ := by rw [hx_pow]
  rw [hsub_eq, hsplit]
  have hadd : (12 * (M1 + 1) + 49152 / Real.pi) * X ^ (-(1 : ℝ) / 2) =
      12 * (M1 + 1) * δ + (49152 / Real.pi) * δ := by dsimp only [δ]; ring
  exact (abs_add_le _ _).trans (by rw [hadd]; linarith)

/-! ## Exact Compactly Supported Fourier Representation (B18.5) -/

private noncomputable def logKernelEtaSmooth (δ t : ℝ) : ℝ :=
  ∫ u : ℝ, etaScaled δ u * logKernel (t - u)

private lemma etaScaled_mul_logKernel_prod_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p : ℝ × ℝ => etaScaled δ p.2 * logKernel (p.1 - p.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => etaScaled δ p.2 * logKernel (p.1 - p.2))
      (volume.prod volume) :=
    (((etaScaled_continuous δ).measurable.comp measurable_snd).mul
      (logKernel_measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun u =>
    (logKernel_integrable.comp_sub_right u).const_mul (etaScaled δ u), ?_⟩
  have hconst : (fun u : ℝ => ∫ t : ℝ, ‖etaScaled δ u * logKernel (t - u)‖) =
      fun u : ℝ => etaScaled δ u * ∫ v : ℝ, ‖logKernel v‖ := by
    funext u
    simp_rw [norm_mul, Real.norm_of_nonneg (etaScaled_nonneg hδ u)]
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun v : ℝ => ‖logKernel v‖) u]
  rw [hconst]
  exact (etaScaled_integrable hδ).mul_const _

private lemma logKernelEtaSmooth_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (logKernelEtaSmooth δ) volume :=
  (etaScaled_mul_logKernel_prod_integrable hδ).integral_prod_left

private lemma logKernelEtaSmooth_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (logKernelEtaSmooth δ) := by
  have hsub : logKernelEtaSmooth δ = fun t : ℝ => ∫ v : ℝ, etaScaled δ (t - v) * logKernel v := by
    funext t; unfold logKernelEtaSmooth
    have := MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ => etaScaled δ (t - v) * logKernel v) volume t
    simpa [sub_sub_cancel] using this
  rw [hsub]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun v : ℝ => (δ⁻¹ * (3 / (4 * Real.pi))) * ‖logKernel v‖)
    ?_ ?_ (logKernel_integrable.norm.const_mul _) ?_
  · intro t
    exact (((etaScaled_continuous δ).measurable.comp (measurable_const.sub measurable_id)).mul
      logKernel_measurable).aestronglyMeasurable
  · intro t
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (etaScaled_nonneg hδ (t - v))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold etaScaled
    exact mul_le_mul_of_nonneg_left (etaKernel_le_const _) (inv_nonneg.mpr hδ.le)
  · filter_upwards with v
    exact ((etaScaled_continuous δ).comp (continuous_id.sub continuous_const)).mul continuous_const

private lemma logKernelEtaSmooth_fourier_eq {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ∫ t : ℝ, (logKernelEtaSmooth δ t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) =
      kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) := by
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (etaScaled δ p.2 : ℂ) * (logKernel (p.1 - p.2) : ℂ) *
        Complex.exp (-(ω : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (etaScaled δ p.2 : ℂ) * (logKernel (p.1 - p.2) : ℂ) *
          Complex.exp (-(ω : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) :=
      (((Complex.continuous_ofReal.measurable.comp ((etaScaled_continuous δ).measurable.comp measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp (logKernel_measurable.comp (measurable_fst.sub measurable_snd)))).mul
        (Complex.continuous_exp.measurable.comp ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul measurable_const)))
        |>.aestronglyMeasurable
    refine Integrable.mono' (etaScaled_mul_logKernel_prod_integrable hδ).norm hm ?_
    filter_upwards with p
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        show (-(ω : ℂ) * (p.1 : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one, ← norm_mul]
  have hcast : ∀ t : ℝ, (logKernelEtaSmooth δ t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) =
      ∫ u : ℝ, (etaScaled δ u : ℂ) * (logKernel (t - u) : ℂ) *
        Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) := by
    intro t
    have hint_t : Integrable (fun u : ℝ => etaScaled δ u * logKernel (t - u)) volume := by
      refine Integrable.mono' ((etaScaled_integrable hδ).const_mul (45 / 16 : ℝ))
        (((etaScaled_continuous δ).measurable.mul
          (logKernel_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ u)]
      have hk : |logKernel (t - u)| ≤ 45 / 16 := by
        have h := logKernel_abs_le (t - u)
        by_cases hlt : t - u < Real.log (15 / 8)
        · rw [ite_eq_left hlt] at h
          have he : Real.exp (t - u) ≤ 15 / 8 := by
            calc Real.exp (t - u) ≤ Real.exp (Real.log (15 / 8)) := Real.exp_le_exp.mpr hlt.le
              _ = 15 / 8 := Real.exp_log (by norm_num)
          linarith
        · rw [ite_eq_right hlt] at h; linarith
      rw [mul_comm (45 / 16 : ℝ)]
      exact mul_le_mul_of_nonneg_left hk (etaScaled_nonneg hδ u)
    unfold logKernelEtaSmooth
    rw [show ((∫ u : ℝ, etaScaled δ u * logKernel (t - u) : ℝ) : ℂ) =
          ∫ u : ℝ, ((etaScaled δ u * logKernel (t - u) : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hint_t).symm,
        ← MeasureTheory.integral_mul_const]
    congr 1; funext u; push_cast; rfl
  simp_rw [hcast]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ u : ℝ,
      (∫ t : ℝ, (etaScaled δ u : ℂ) * (logKernel (t - u) : ℂ) *
        Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I)) =
      kernelFourier ω * ((etaScaled δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) := by
    intro u
    have hrew : (fun t : ℝ => (etaScaled δ u : ℂ) * (logKernel (t - u) : ℂ) *
          Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ => ((etaScaled δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) *
          ((logKernel (t - u) : ℂ) * Complex.exp (-(ω : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I)) := by
      funext t
      have hexp : Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp (-(ω : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self
          (fun v : ℝ => (logKernel v : ℂ) * Complex.exp (-(ω : ℂ) * (v : ℂ) * Complex.I)) u,
        logKernel_fourier ω, mul_comm]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have heven : (∫ u : ℝ, (etaScaled δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) =
      ∫ u : ℝ, (etaScaled δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) := by
    have := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (etaScaled δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) volume
    rw [← this]; congr 1; funext u; rw [etaScaled_even]; push_cast; ring_nf
  rw [heven, etaScaled_fourier hδ ω]

private lemma logKernelEtaSmooth_inversion_interval {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (logKernelEtaSmooth δ t : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ω in (-2 / δ)..(2 / δ),
          kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
            Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) := by
  let f : ℝ → ℂ := fun v => (logKernelEtaSmooth δ v : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (logKernelEtaSmooth_continuous hδ)
  have hf_int : Integrable f volume := (logKernelEtaSmooth_integrable hδ).ofReal
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ =
      kernelFourier (2 * Real.pi * ξ) * ((3 / 2 * bSpline4 (δ * (2 * Real.pi * ξ)) : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v
        = ∫ v : ℝ, (logKernelEtaSmooth δ v : ℂ) *
            Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (v : ℂ) * Complex.I) := by
            congr 1; funext v; dsimp only [f]; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = _ := logKernelEtaSmooth_fourier_eq hδ (2 * Real.pi * ξ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_cont : Continuous (fun ω : ℝ =>
      kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ)) :=
    kernelFourier_continuous.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (bSpline4_continuous.comp (continuous_const.mul continuous_id))))
  have hg_int : Integrable (fun ω : ℝ =>
      kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ)) volume := by
    have hsupp : Function.support (fun ω : ℝ =>
        kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ)) ⊆ Set.Icc (-2 / δ) (2 / δ) := by
      intro ω hω
      by_contra hnot
      apply hω
      have habs : 2 ≤ |δ * ω| := by
        rw [abs_mul, abs_of_pos hδ]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · have : ω * δ < -2 := (lt_div_iff₀ hδ).mp h1
          rw [abs_of_neg (by nlinarith)]; nlinarith
        · have : 2 < ω * δ := (div_lt_iff₀ hδ).mp h2
          rw [abs_of_pos (by nlinarith)]; nlinarith
      simp [bSpline4_support habs]
    exact hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hF_int : Integrable (𝓕 f) volume := by
    rw [show 𝓕 f = fun ξ : ℝ =>
        kernelFourier (2 * Real.pi * ξ) * ((3 / 2 * bSpline4 (δ * (2 * Real.pi * ξ)) : ℝ) : ℂ) from
        funext hF_eq]
    exact hg_int.comp_mul_left' h2pi_pos.ne'
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) t
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hF_eq] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun ω : ℝ => kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
      Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  have hfull : (logKernelEtaSmooth δ t : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ω : ℝ, kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
          Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) := by
    symm
    calc (1 / (2 * Real.pi : ℂ)) *
            ∫ ω : ℝ, kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
              Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)
        = ((2 * Real.pi)⁻¹ : ℝ) •
            ∫ ω : ℝ, kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
              Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) := by
            rw [Complex.real_smul]; push_cast; ring
      _ = ∫ ξ : ℝ, kernelFourier (2 * Real.pi * ξ) *
            ((3 / 2 * bSpline4 (δ * (2 * Real.pi * ξ)) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := hsub.symm
      _ = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) •
            (kernelFourier (2 * Real.pi * ξ) * ((3 / 2 * bSpline4 (δ * (2 * Real.pi * ξ)) : ℝ) : ℂ)) := by
            congr 1; funext ξ; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = f t := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinv
  rw [hfull]; congr 1
  refine integral_eq_interval_of_outside_ae (by rw [neg_div]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ]) fun ω hω => ?_
  have habs : 2 ≤ |δ * ω| := by
    rw [abs_mul, abs_of_pos hδ]
    rcases hω with h1 | h2
    · have : ω * δ < -2 := (lt_div_iff₀ hδ).mp h1
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · have : 2 < ω * δ := (div_lt_iff₀ hδ).mp h2
      rw [abs_of_pos (by nlinarith)]; nlinarith
  simp [bSpline4_support habs]

/-- Exact conjugate symmetry of `kernelFourier`: `kernelFourier (-t) = conj (kernelFourier t)`. -/
theorem kernelFourier_neg_eq_conj (t : ℝ) :
    kernelFourier (-t) = starRingEnd ℂ (kernelFourier t) := by
  rw [← logKernel_fourier (-t), ← logKernel_fourier t]
  rw [← integral_conj]
  congr 1; funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]

/-- Exact equality between the real `etaScaled`-smoothed bilinear Vaughan sum and the
unprojected compactly supported complex spectral integral (for all `X > 0`). -/
theorem bandlimitedProducer_eq_complex_integral {X : ℝ} (hX : 0 < X) :
    let δ := X ^ (-(1 : ℝ) / 2)
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    ((∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in (-2 * Real.sqrt X)..(2 * Real.sqrt X),
          kernelFourier t * ((3 / 2 * bSpline4 (δ * t) : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
            moebiusPoly H t ^ 2 := by
  intro δ H
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX _
  have h2divδ : 2 / δ = 2 * Real.sqrt X := by
    dsimp only [δ]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow X,
        div_inv_eq_mul]
  have hm2divδ : -2 / δ = -2 * Real.sqrt X := by
    rw [show (-2 : ℝ) / δ = -(2 / δ) by ring, h2divδ]; ring
  let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  have hint_x : ∀ x ∈ sq,
      Integrable (fun u : ℝ => etaScaled δ u *
        (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
          logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u))) volume := by
    intro x _
    set c : ℝ := (μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
    refine Integrable.mono' ((etaScaled_integrable hδ_pos).const_mul (|c| * (45 / 16)))
      (((etaScaled_continuous δ).measurable.mul
        (measurable_const.mul (logKernel_measurable.comp (measurable_const.add measurable_id))))
        |>.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (etaScaled_nonneg hδ_pos u)]
    have hk : |logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u)| ≤ 45 / 16 := by
      have h := logKernel_abs_le (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u)
      by_cases hlt : Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u < Real.log (15 / 8)
      · rw [ite_eq_left hlt] at h
        have he : Real.exp (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u) ≤ 15 / 8 := by
          calc Real.exp _ ≤ Real.exp (Real.log (15 / 8)) := Real.exp_le_exp.mpr hlt.le
            _ = 15 / 8 := Real.exp_log (by norm_num)
        linarith
      · rw [ite_eq_right hlt] at h; linarith
    rw [mul_comm (|c| * (45 / 16))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (abs_nonneg c))
      (etaScaled_nonneg hδ_pos u)
  have hreal_eq : (∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))) =
      ∑ x ∈ sq, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
        logKernelEtaSmooth δ (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X) := by
    have hpt : (fun u : ℝ => etaScaled δ u * vaughanBilinear H (X * Real.exp (-u))) =
        fun u : ℝ => ∑ x ∈ sq, etaScaled δ u *
          (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
            logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u)) := by
      funext u; unfold vaughanBilinear; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_product.mp hx
      have hde_pos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) :=
        mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hx'.1).1)
                (by exact_mod_cast (Finset.mem_Icc.mp hx'.2).1)
      unfold logKernel; congr 3
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hde_pos, Real.exp_log hX,
          show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
      field_simp [hX.ne', (Real.exp_pos (-u)).ne']
    rw [hpt, MeasureTheory.integral_finsetSum sq hint_x]
    refine Finset.sum_congr rfl fun x _ => ?_
    set t : ℝ := Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X
    set c : ℝ := (μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
    have hpull : (∫ u : ℝ, etaScaled δ u * (c * logKernel (t + u))) =
        c * ∫ u : ℝ, etaScaled δ u * logKernel (t + u) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; funext u; ring
    rw [hpull]; congr 1
    have heven := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => etaScaled δ u * logKernel (t - u)) volume
    unfold logKernelEtaSmooth
    rw [← heven]; congr 1; funext u; rw [etaScaled_even, sub_neg_eq_add]
  have hC : ((∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) : ℝ) : ℂ) =
      ∑ x ∈ sq, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        (logKernelEtaSmooth δ (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X) : ℂ) := by
    have := congrArg Complex.ofReal hreal_eq
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using this
  rw [hC]
  simp_rw [logKernelEtaSmooth_inversion_interval hδ_pos, hm2divδ, h2divδ]
  have hcont_x : ∀ x ∈ sq, Continuous (fun ω : ℝ =>
      (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
          Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I)))) := by
    intro x _
    exact continuous_const.mul (continuous_const.mul
      ((kernelFourier_continuous.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (bSpline4_continuous.comp (continuous_const.mul continuous_id))))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))))
  have hpull_each : ∀ x ∈ sq,
      (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-2 * Real.sqrt X)..(2 * Real.sqrt X),
            kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
              Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I)) =
      ∫ ω in (-2 * Real.sqrt X)..(2 * Real.sqrt X),
        (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
            Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I))) := by
    intro x _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl hpull_each,
      ← intervalIntegral.integral_finsetSum fun x hx => (hcont_x x hx).intervalIntegrable _ _,
      ← intervalIntegral.integral_const_mul]
  congr 1; funext ω
  have hexp_split : ∀ x ∈ sq,
      Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I) *
        (Complex.exp ((ω : ℂ) * (Real.log (x.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((ω : ℂ) * (Real.log (x.2 : ℝ) : ℂ) * Complex.I)) := by
    intro x hx
    have hx' := Finset.mem_product.mp hx
    have h1 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx'.1).1
    have h2 : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx'.2).1
    rw [Real.log_mul h1.ne' h2.ne', ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpoly_sq :
      ∑ x ∈ sq, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp ((ω : ℂ) * (Real.log (x.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((ω : ℂ) * (Real.log (x.2 : ℝ) : ℂ) * Complex.I)) =
      moebiusPoly H ω ^ 2 := by
    unfold moebiusPoly; rw [pow_two, Finset.sum_mul_sum]; dsimp only [sq]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
  calc ∑ x ∈ sq, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
            Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I)))
      = ∑ x ∈ sq, ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
            Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I))) *
          ((((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp ((ω : ℂ) * (Real.log (x.1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((ω : ℂ) * (Real.log (x.2 : ℝ) : ℂ) * Complex.I))) :=
          Finset.sum_congr rfl fun x hx => by rw [hexp_split x hx]; ring
    _ = ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * ((3 / 2 * bSpline4 (δ * ω) : ℝ) : ℂ) *
            Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I))) * moebiusPoly H ω ^ 2 := by
          rw [← Finset.mul_sum, hpoly_sq]
    _ = _ := by ring

/-- Exact real identity: `bandlimitedProducer X` equals the `etaScaled`-smoothed bilinear Vaughan sum. -/
theorem bandlimitedProducer_eq_eta_conv {X : ℝ} (hX : 0 < X) :
    let δ := X ^ (-(1 : ℝ) / 2)
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    bandlimitedProducer X = ∫ u : ℝ, etaScaled δ u * vaughanBilinear H (X * Real.exp (-u)) := by
  intro δ H
  unfold bandlimitedProducer
  have h := congrArg Complex.re (bandlimitedProducer_eq_complex_integral hX)
  dsimp only [δ, H] at h ⊢
  simpa using h.symm

/-- The unprojected complex spectral integral defining `bandlimitedProducer X` is strictly real. -/
theorem bandlimitedProducer_im_eq_zero {X : ℝ} (hX : 0 < X) :
    let δ := X ^ (-(1 : ℝ) / 2)
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp (1 / 4)))
    ((1 / (2 * Real.pi : ℂ)) *
      ∫ t in (-2 * Real.sqrt X)..(2 * Real.sqrt X),
        kernelFourier t * ((3 / 2 * bSpline4 (δ * t) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
          moebiusPoly H t ^ 2).im = 0 := by
  intro δ H
  have h := congrArg Complex.im (bandlimitedProducer_eq_complex_integral hX)
  dsimp only [δ, H] at h ⊢
  simpa using h.symm

/-- B18.5: Exact bandlimited B-spline producer approximation with `O(X^(-1/2))` error
(no `+ ε` loss) for all `X ≥ 4`. -/
theorem elemT_eq_bandlimited_producer :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      |-elemT X - bandlimitedProducer X| ≤ C * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_sm, hC_pos, hC⟩ := bandlimited_smoothing_error
  refine ⟨C_sm, hC_pos, fun X hX => ?_⟩
  rw [bandlimitedProducer_eq_eta_conv (by linarith : 0 < X)]
  exact hC X hX

end CasuCasu.B18ExactBandlimitedProducer
