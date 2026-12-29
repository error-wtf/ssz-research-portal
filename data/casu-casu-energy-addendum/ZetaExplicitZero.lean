import Mathlib
import FareyCriticalEnergyDivergence
import FareyLogarithmicEnergy
import FareyContinuousScaleEnergy

/-!
# ZetaExplicitZero — Unconditional Critical-Line Zeta Zero & Parameter-Free Farey Divergence

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585` + companion modules
`FareyCriticalEnergyDivergence`, `FareyLogarithmicEnergy`, `FareyContinuousScaleEnergy`).

Proves unconditionally (0 `sorry`, 0 extra axioms, 0 `native_decide`, 0 branch cuts, 0 Binet/Stirling):
1. `exists_critical_zero_lt_17`:
   `∃ ρ : ℂ, ρ.re = (1 : ℝ) / 2 ∧ 0 < ρ.im ∧ ρ.im < 17 ∧ riemannZeta ρ = 0`
   via a sign change of Mathlib's `hardyZ` on `[0, 17]`:
   - Order-2 Euler–Maclaurin formula for `riemannZeta s` on `Re s > -1, s ≠ 1`
     (proved by 2-step IBP on `[0, 1]` with `B₁(u) = u - 1/2`, `B₂(u) = u² - u + 1/6`,
     continued analytically via `Complex.differentiableOn_tsum_of_summable_norm` and
     `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).
   - At `s = 1/2, N = 1`: `Re(ζ(1/2)) ≤ -35/24 + 1/24 = -17/12 < 0`, so `hardyZ 0 < 0`.
   - At `s = 1/2 + 17 i, N = 8`: remainder `‖R₂‖ ≤ 291 / (18 * 16 * √2) < 0.72`.
   - Gauss product phase bound (`Complex.GammaSeq_tendsto_Gamma` + convexity & antitonicity
     of `u ↦ arctan(y / (x + u))` at `K = 8`, midpoint-centered):
     `‖Gammaℝ s / ‖Gammaℝ s‖ - exp(i θ_mid)‖ ≤ (1/4) arctan(34/33) < 0.201`.
   - Elementary rational-interval bounds on `arctan`, `log`, `cos`, `sin`, and `√n` yield
     `hardyZ 17 > 2.10 - 0.201 * 2.2 - 0.72 > 0.9 > 0`.
   - Intermediate value theorem on `hardyZ` over `[0, 17]` gives `t ∈ (0, 17)` with `ζ(1/2 + i t) = 0`.
2. Parameter-free unconditional Farey divergence theorems eliminating `hzero` from
   `FareyCriticalEnergyDivergence`, `FareyLogarithmicEnergy`, and `FareyContinuousScaleEnergy`:
   - `not_summable_scaleC_sq_uncond`
   - `not_integrableOn_scaleCReal_sq_uncond`
   - `farey_energy_div_h_tendsto_top_uncond`
   - `farey_log_limsup_pos_uncond`
-/

open scoped BigOperators Nat
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.ZetaExplicitZero

open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyCriticalEnergyDivergence
open CasuCasu.FareyDyadicSampling
open CasuCasu.FareyLogarithmicEnergy
open CasuCasu.FareyContinuousScaleEnergy

/-! ## Section 1: Elementary Real Helpers (Arctan, Log, Cos/Sin) -/

private lemma ofReal_cpow_eq_exp_aux {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

/-- Degree-5 Taylor bounds for `arctan` on `[0, ∞)`. -/
private lemma arctan_poly5_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 ≤ Real.arctan t ∧
      Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  let p : ℝ → ℝ := fun u => u - u ^ 3 / 3 + u ^ 5 / 5
  have hp : ∀ u : ℝ, HasDerivAt p (1 - u ^ 2 + u ^ 4) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (u ^ 4) u := by
      convert (hasDerivAt_pow 5 u).div_const 5 using 1; ring
    exact (h1.sub h3).add h5
  have hhi : MonotoneOn (fun u => p u - Real.arctan u) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 3)).add
        ((continuous_pow 5).div_const 5)).sub Real.continuous_arctan).continuousOn
    · intro u _
      exact ((hp u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v => p v - Real.arctan v) (1 - u ^ 2 + u ^ 4 - 1 / (1 + u ^ 2)) u :=
        (hp u).sub (Real.hasDerivAt_arctan u)
      rw [hd.deriv]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [show 1 - u ^ 2 + u ^ 4 - 1 / (1 + u ^ 2) = u ^ 6 / (1 + u ^ 2) by
        field_simp [hpos.ne']; ring]
      positivity
  have hlo : MonotoneOn (fun u => Real.arctan u - (p u - u ^ 7 / 7)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_arctan.sub
        (((continuous_id.sub ((continuous_pow 3).div_const 3)).add
          ((continuous_pow 5).div_const 5)).sub ((continuous_pow 7).div_const 7))).continuousOn
    · intro u _
      have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (u ^ 6) u := by
        convert (hasDerivAt_pow 7 u).div_const 7 using 1; ring
      exact ((Real.hasDerivAt_arctan u).sub ((hp u).sub h7)).differentiableAt.differentiableWithinAt
    · intro u _
      have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (u ^ 6) u := by
        convert (hasDerivAt_pow 7 u).div_const 7 using 1; ring
      have hd : HasDerivAt (fun v => Real.arctan v - (p v - v ^ 7 / 7))
          (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6)) u :=
        (Real.hasDerivAt_arctan u).sub ((hp u).sub h7)
      rw [hd.deriv]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [show 1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6) = u ^ 8 / (1 + u ^ 2) by
        field_simp [hpos.ne']; ring]
      positivity
  have h01 := hhi (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h02 := hlo (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [p, Real.arctan_zero] at h01 h02
  constructor <;> linarith

private lemma arctan_poly5_nonpos {t : ℝ} (ht : t ≤ 0) :
    t - t ^ 3 / 3 + t ^ 5 / 5 ≤ Real.arctan t ∧
      Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 := by
  have h := arctan_poly5_nonneg (neg_nonneg.mpr ht)
  rw [Real.arctan_neg] at h
  have h3 : (-t) ^ 3 = -t ^ 3 := by ring
  have h5 : (-t) ^ 5 = -t ^ 5 := by ring
  have h7 : (-t) ^ 7 = -t ^ 7 := by ring
  constructor <;> linarith [h.1, h.2, h3, h5, h7]

private lemma arctan_poly3_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  have h1 : MonotoneOn (fun u => u - Real.arctan u) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun u _ => ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt)
      fun u _ => by
        have hd : HasDerivAt (fun v => v - Real.arctan v) (1 - 1 / (1 + u ^ 2)) u :=
          (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
        rw [hd.deriv]
        have hpos : 0 < 1 + u ^ 2 := by positivity
        rw [show 1 - 1 / (1 + u ^ 2) = u ^ 2 / (1 + u ^ 2) by field_simp [hpos.ne']; ring]
        positivity
  have h2 : MonotoneOn (fun u => Real.arctan u - (u - u ^ 3 / 3)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_arctan.sub (continuous_id.sub ((continuous_pow 3).div_const 3))).continuousOn
      (fun u _ => by
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
        exact ((Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).sub h3)).differentiableAt.differentiableWithinAt)
      fun u _ => by
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
        have hd : HasDerivAt (fun v => Real.arctan v - (v - v ^ 3 / 3))
            (1 / (1 + u ^ 2) - (1 - u ^ 2)) u :=
          (Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).sub h3)
        rw [hd.deriv]
        have hpos : 0 < 1 + u ^ 2 := by positivity
        rw [show 1 / (1 + u ^ 2) - (1 - u ^ 2) = u ^ 4 / (1 + u ^ 2) by field_simp [hpos.ne']; ring]
        positivity
  have a := h1 (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have b := h2 (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [Real.arctan_zero] at a b
  constructor <;> linarith

/-- Shift identity `arctan v = π/4 + arctan ((v - 1)/(v + 1))` for all `v > 0`. -/
private lemma arctan_shift_one {v : ℝ} (hv : 0 < v) :
    Real.arctan v = Real.pi / 4 + Real.arctan ((v - 1) / (v + 1)) := by
  have hmul : (1 : ℝ) * ((v - 1) / (v + 1)) < 1 := by
    rw [one_mul, div_lt_one (by linarith)]; linarith
  have h := Real.arctan_add hmul
  rw [Real.arctan_one] at h
  rw [h]; congr 1
  have hne : v + 1 ≠ 0 := by linarith
  field_simp [hne]; ring

/-- Elementary `artanh` bound for `log`: for `0 ≤ y < 1`,
`2(y + y³/3 + y⁵/5) ≤ log((1+y)/(1-y)) ≤ 2(y + y³/3 + y⁵/5 + y⁷/(7(1-y²)))`. -/
private lemma log_artanh_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * (y + y ^ 3 / 3 + y ^ 5 / 5) ≤ Real.log ((1 + y) / (1 - y)) ∧
      Real.log ((1 + y) / (1 - y)) ≤
        2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u)
  let p : ℝ → ℝ := fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hg_eq : ∀ u ∈ Set.Icc (0 : ℝ) y, g u = Real.log ((1 + u) / (1 - u)) := fun u hu => by
    dsimp only [g]; rw [Real.log_div (by linarith [hu.1]) (by linarith [hu.2])]
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) y, HasDerivAt g (2 / (1 - u ^ 2)) u := fun u hu => by
    have hp1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hm1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
      have h := (Real.hasDerivAt_log hp1).comp u ((hasDerivAt_id u).const_add 1)
      rw [mul_one, ← one_div] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u := by
      have h := (Real.hasDerivAt_log hm1).comp u ((hasDerivAt_id u).const_sub 1)
      rw [show (1 - u)⁻¹ * -1 = -1 / (1 - u) by ring] at h
      exact h
    have hsub : HasDerivAt g (1 / (1 + u) - -1 / (1 - u)) u := h1.sub h2
    have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
      field_simp [hp1, hm1, hd1]; ring
    rwa [hval] at hsub
  have hp_deriv : ∀ u : ℝ, HasDerivAt p (2 * (1 + u ^ 2 + u ^ 4)) u := fun u => by
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (u ^ 4) u := by
      convert (hasDerivAt_pow 5 u).div_const 5 using 1; ring
    exact (((hasDerivAt_id u).add h3).add h5).const_mul 2
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
  have hg_cont : ContinuousOn g (Set.Icc 0 y) := fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
  have hlo : MonotoneOn (fun u => g u - p u) (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (hg_cont.sub (by fun_prop)) ?_ ?_
    · intro u hu
      exact ((hg_deriv u (interior_subset hu)).sub (hp_deriv u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hum := interior_subset hu
      have hd : HasDerivAt (fun t => g t - p t) (2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4)) u :=
        (hg_deriv u hum).sub (hp_deriv u)
      rw [hd.deriv]
      have hpos : 0 < 1 - u ^ 2 := by nlinarith [hum.1, hum.2]
      rw [show 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4) = 2 * u ^ 6 / (1 - u ^ 2) by
        field_simp [hpos.ne']; ring]
      positivity
  have hhi : MonotoneOn (fun u => p u + 2 * u ^ 7 / (7 * (1 - y ^ 2)) - g u) (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      ((ContinuousOn.add (by fun_prop) (by fun_prop)).sub hg_cont) ?_ ?_
    · intro u hu
      have h7 : HasDerivAt (fun t : ℝ => 2 * t ^ 7 / (7 * (1 - y ^ 2))) (2 * u ^ 6 / (1 - y ^ 2)) u := by
        have h := ((hasDerivAt_pow 7 u).const_mul 2).div_const (7 * (1 - y ^ 2))
        have hv : 2 * ((7 : ℕ) * u ^ (7 - 1)) / (7 * (1 - y ^ 2)) = 2 * u ^ 6 / (1 - y ^ 2) := by
          push_cast; field_simp [h1y2.ne']
        rwa [hv] at h
      exact (((hp_deriv u).add h7).sub (hg_deriv u (interior_subset hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hum := interior_subset hu
      have h7 : HasDerivAt (fun t : ℝ => 2 * t ^ 7 / (7 * (1 - y ^ 2))) (2 * u ^ 6 / (1 - y ^ 2)) u := by
        have h := ((hasDerivAt_pow 7 u).const_mul 2).div_const (7 * (1 - y ^ 2))
        have hv : 2 * ((7 : ℕ) * u ^ (7 - 1)) / (7 * (1 - y ^ 2)) = 2 * u ^ 6 / (1 - y ^ 2) := by
          push_cast; field_simp [h1y2.ne']
        rwa [hv] at h
      have hd : HasDerivAt (fun t => p t + 2 * t ^ 7 / (7 * (1 - y ^ 2)) - g t)
          (2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - y ^ 2) - 2 / (1 - u ^ 2)) u :=
        ((hp_deriv u).add h7).sub (hg_deriv u hum)
      rw [hd.deriv]
      have hpos : 0 < 1 - u ^ 2 := by nlinarith [hum.1, hum.2]
      rw [show 2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - y ^ 2) - 2 / (1 - u ^ 2) =
          2 * u ^ 6 / (1 - y ^ 2) - 2 * u ^ 6 / (1 - u ^ 2) by field_simp [hpos.ne']; ring]
      have hle : 1 - y ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hum.1, hum.2]
      linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 6) h1y2 hle]
  have a : g 0 - p 0 ≤ g y - p y := hlo ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  have b : p 0 + 2 * (0 : ℝ) ^ 7 / (7 * (1 - y ^ 2)) - g 0 ≤
      p y + 2 * y ^ 7 / (7 * (1 - y ^ 2)) - g y := hhi ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [hg_eq y ⟨hy0, le_rfl⟩] at a b
  dsimp only [p, g] at a b ⊢
  simp only [add_zero, sub_zero, Real.log_one, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 7 ≠ 0), zero_div, mul_zero] at a b
  constructor
  · linarith
  · have : 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) =
        2 * (y + y ^ 3 / 3 + y ^ 5 / 5) + 2 * y ^ 7 / (7 * (1 - y ^ 2)) := by ring
    linarith

/-- Half-angle reduction bound for `cos r` and `sin r` when `|r| ≤ 1`. -/
private lemma cos_sin_half_angle_bound {r : ℝ} (hr : |r| ≤ 1) :
    let u := r / 2
    let c := 1 - u ^ 2 / 2
    let s := u - u ^ 3 / 6
    let e := 2 * (|u| ^ 4 * (5 / 96)) + 2 * (|u| ^ 5 / 100)
    |Real.cos r - (c ^ 2 - s ^ 2)| ≤ e ∧ |Real.sin r - 2 * s * c| ≤ e := by
  intro u c s e
  have hu : |u| ≤ 1 := by dsimp only [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcb : |Real.cos u - c| ≤ |u| ^ 4 * (5 / 96) := Real.cos_bound hu
  have hsb : |Real.sin u - s| ≤ |u| ^ 5 / 100 := Real.sin_bound hu
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨by dsimp only [c]; nlinarith, by dsimp only [c]; nlinarith [sq_nonneg u]⟩
  have hs_abs : |s| ≤ 1 := by
    dsimp only [s]
    have hfac : |u - u ^ 3 / 6| = |u| * |1 - u ^ 2 / 6| := by
      rw [← abs_mul]; congr 1; ring
    rw [hfac]
    have h1 : |1 - u ^ 2 / 6| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg u]⟩
    calc |u| * |1 - u ^ 2 / 6| ≤ 1 * 1 := mul_le_mul hu h1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcu : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
  have hsu : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
  have hcos_eq : Real.cos r = Real.cos u ^ 2 - Real.sin u ^ 2 := by
    have := Real.cos_two_mul' u
    rwa [show 2 * u = r by dsimp only [u]; ring] at this
  have hsin_eq : Real.sin r = 2 * Real.sin u * Real.cos u := by
    have := Real.sin_two_mul u
    rwa [show 2 * u = r by dsimp only [u]; ring] at this
  constructor
  · rw [hcos_eq]
    have hdiff : (Real.cos u ^ 2 - Real.sin u ^ 2) - (c ^ 2 - s ^ 2) =
        (Real.cos u - c) * (Real.cos u + c) - (Real.sin u - s) * (Real.sin u + s) := by ring
    rw [hdiff]
    have h1 : |(Real.cos u - c) * (Real.cos u + c)| ≤ 2 * (|u| ^ 4 * (5 / 96)) := by
      rw [abs_mul]
      have hadd : |Real.cos u + c| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (Real.cos u - c), show 0 ≤ |u| ^ 4 * (5 / 96) by positivity]
    have h2 : |(Real.sin u - s) * (Real.sin u + s)| ≤ 2 * (|u| ^ 5 / 100) := by
      rw [abs_mul]
      have hadd : |Real.sin u + s| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (Real.sin u - s), show 0 ≤ |u| ^ 5 / 100 by positivity]
    exact (abs_sub _ _).trans (by dsimp only [e]; linarith)
  · rw [hsin_eq]
    have hdiff : 2 * Real.sin u * Real.cos u - 2 * s * c =
        2 * (Real.sin u * (Real.cos u - c)) + 2 * (c * (Real.sin u - s)) := by ring
    rw [hdiff]
    have h1 : |2 * (Real.sin u * (Real.cos u - c))| ≤ 2 * (|u| ^ 4 * (5 / 96)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have : |Real.sin u| * |Real.cos u - c| ≤ 1 * (|u| ^ 4 * (5 / 96)) :=
        mul_le_mul hsu hcb (abs_nonneg _) zero_le_one
      linarith
    have h2 : |2 * (c * (Real.sin u - s))| ≤ 2 * (|u| ^ 5 / 100) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have : |c| * |Real.sin u - s| ≤ 1 * (|u| ^ 5 / 100) :=
        mul_le_mul hc_abs hsb (abs_nonneg _) zero_le_one
      linarith
    exact (abs_add_le _ _).trans (by dsimp only [e]; linarith)

/-- Lipschitz bounds `|cos x - cos y| ≤ |x - y|` and `|sin x - sin y| ≤ |x - y|`. -/
private lemma abs_cos_sin_sub_le (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x - y| ∧ |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hnorm : ‖Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1‖ ≤ |x - y| := by
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  have hmul : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
    have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
        Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hnorm
  have hre : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).re =
      Real.cos x - Real.cos y := by
    simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).im =
      Real.sin x - Real.sin y := by
    simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  exact ⟨by rw [← hre]; exact (Complex.abs_re_le_norm _).trans hmul,
         by rw [← him]; exact (Complex.abs_im_le_norm _).trans hmul⟩

/-! ## Section 2: Order-2 Euler–Maclaurin Formula for `riemannZeta` (`Re s > -1, s ≠ 1`) -/

private noncomputable def bernB1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def bernB2 (u : ℝ) : ℝ := u ^ 2 - u + 1 / 6

private lemma abs_bernB2_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |bernB2 u| ≤ 1 / 6 := by
  dsimp only [bernB2]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma hasDerivAt_ofReal_add_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => ((a + t : ℝ) : ℂ) ^ w) (w * ((a + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : 0 < a + u := by linarith
  have hne : ((a + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : HasDerivAt (fun t : ℝ => w * (Real.log (a + t) : ℂ)) (w * (((a + u)⁻¹ : ℝ) : ℂ)) u := by
    have hl : HasDerivAt (fun t : ℝ => Real.log (a + t)) ((a + u)⁻¹) u := by
      have h := (Real.hasDerivAt_log hpos.ne').comp u ((hasDerivAt_id u).const_add a)
      rw [mul_one] at h; exact h
    exact hl.ofReal_comp.const_mul w
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (w * (Real.log (a + t) : ℂ)))
      (Complex.exp (w * (Real.log (a + u) : ℂ)) * (w * (((a + u)⁻¹ : ℝ) : ℂ))) u :=
    (Complex.hasDerivAt_exp _).comp u hlog
  have hev : (fun t : ℝ => Complex.exp (w * (Real.log (a + t) : ℂ))) =ᶠ[𝓝 u]
      (fun t : ℝ => ((a + t : ℝ) : ℂ) ^ w) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -a < u)] with t ht
    exact (ofReal_cpow_eq_exp_aux (by linarith [Set.mem_Ioi.mp ht]) w).symm
  have hval : Complex.exp (w * (Real.log (a + u) : ℂ)) * (w * (((a + u)⁻¹ : ℝ) : ℂ)) =
      w * ((a + u : ℝ) : ℂ) ^ (w - 1) := by
    rw [← ofReal_cpow_eq_exp_aux hpos w, Complex.ofReal_inv, sub_eq_add_neg,
        Complex.cpow_add _ _ hne, Complex.cpow_neg_one]; ring
  rw [hval] at hexp
  exact hexp.congr_of_eventuallyEq hev.symm

private lemma continuousOn_add_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ContinuousOn (fun t : ℝ => ((a + t : ℝ) : ℂ) ^ w) (Set.Icc 0 1) := by
  refine ContinuousOn.congr (f := fun t : ℝ => Complex.exp (w * (Real.log (a + t) : ℂ))) ?_ ?_
  · intro t ht
    have hpos : 0 < a + t := by linarith [ht.1]
    have hlog : ContinuousAt (fun u : ℝ => (Real.log (a + u) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log hpos.ne').comp (continuousAt_const.add continuousAt_id))
    exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)).continuousWithinAt
  · intro t ht; exact ofReal_cpow_eq_exp_aux (by linarith [ht.1]) w

/-- Order-2 Euler–Maclaurin remainder term on `[N + k, N + k + 1]`. -/
private noncomputable def emTerm (N : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bernB2 u : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)

/-- Order-2 Euler–Maclaurin main approximation at cutoff `N`. -/
private noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) / (s - 1) +
    (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
    (s / 12) * (N : ℂ) ^ (-s - 1)

/-- Exact 2-step IBP identity on `[a, a+1]` for `a > 0`, `s ≠ 1`. -/
private lemma em_step_ibp {a : ℝ} (ha : 0 < a) {s : ℂ} (hs1 : s ≠ 1) :
    (1 / 2 : ℂ) * ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) -
      ((a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) =
    -(s / 12) * (((a + 1 : ℝ) : ℂ) ^ (-s - 1) - (a : ℂ) ^ (-s - 1)) -
      (s * (s + 1) / 2) * ∫ u in (0 : ℝ)..1, (bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hint0 : (∫ u in (0 : ℝ)..1, ((a + u : ℝ) : ℂ) ^ (-s)) =
      ((a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => ((a + t : ℝ) : ℂ) ^ (1 - s) / (1 - s))
          (((a + u : ℝ) : ℂ) ^ (-s)) u := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h := (hasDerivAt_ofReal_add_cpow ha (1 - s) u hu.1).div_const (1 - s)
      convert h using 1
      rw [show (1 - s) - 1 = -s by ring]
      field_simp [hs1']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_add_cpow ha (-s)).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable]
    simp only [add_zero]
    rw [show (1 - s) = -(s - 1) by ring]; field_simp [sub_ne_zero.mpr hs1]; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => (bernB1 t : ℂ)) (u' := fun _ => (1 : ℂ))
    (v := fun t : ℝ => ((a + t : ℝ) : ℂ) ^ (-s))
    (v' := fun t : ℝ => (-s) * ((a + t : ℝ) : ℂ) ^ (-s - 1))
    (a := 0) (b := 1)
    (fun t _ => by
      have h : HasDerivAt bernB1 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
      exact h.ofReal_comp)
    (fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_ofReal_add_cpow ha (-s) t ht.1)
    intervalIntegrable_const
    ((continuousOn_const.mul (continuousOn_add_cpow ha (-s - 1))).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => ((bernB2 t / 2 : ℝ) : ℂ)) (u' := fun t : ℝ => (bernB1 t : ℂ))
    (v := fun t : ℝ => ((a + t : ℝ) : ℂ) ^ (-s - 1))
    (v' := fun t : ℝ => (-s - 1) * ((a + t : ℝ) : ℂ) ^ (-s - 2))
    (a := 0) (b := 1)
    (fun t _ => by
      have h : HasDerivAt (fun x : ℝ => bernB2 x / 2) (bernB1 t) t := by
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 - x + 1 / 6) (2 * t - 1) t := by
          have h := ((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).add_const (1 / 6 : ℝ)
          have hv : (2 : ℕ) * t ^ (2 - 1) - 1 = 2 * t - 1 := by norm_num
          rw [hv] at h; exact h
        have hd := hp2.div_const 2
        have hv : (2 * t - 1) / 2 = bernB1 t := by unfold bernB1; ring
        rw [hv] at hd; exact hd
      exact h.ofReal_comp)
    (fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h := hasDerivAt_ofReal_add_cpow ha (-s - 1) t ht.1
      rwa [show (-s - 1) - 1 = -s - 2 by ring] at h)
    ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.intervalIntegrable)
    ((continuousOn_const.mul (continuousOn_add_cpow ha (-s - 2))).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [one_mul, add_zero, bernB1, bernB2] at hibp1 hibp2
  have hb1 : (((0 : ℝ) - 1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
  have hb1' : (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hb2 : ((((0 : ℝ) ^ 2 - 0 + 1 / 6) / 2 : ℝ) : ℂ) = (1 / 12 : ℂ) := by push_cast; norm_num
  have hb2' : ((((1 : ℝ) ^ 2 - 1 + 1 / 6) / 2 : ℝ) : ℂ) = (1 / 12 : ℂ) := by push_cast; norm_num
  rw [hb1, hb1'] at hibp1
  rw [hb2, hb2'] at hibp2
  have h1 : (∫ u in (0 : ℝ)..1, ((a + u : ℝ) : ℂ) ^ (-s)) =
      (1 / 2 : ℂ) * ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) +
      s * ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) := by
    have hpull : (∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * ((-s) * ((a + u : ℝ) : ℂ) ^ (-s - 1))) =
        (-s) * ∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hpull] at hibp1
    linear_combination hibp1
  have h2 : (∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1)) =
      (1 / 12 : ℂ) * (((a + 1 : ℝ) : ℂ) ^ (-s - 1) - (a : ℂ) ^ (-s - 1)) +
      ((s + 1) / 2) * ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
    have hpull : (∫ u in (0 : ℝ)..1, (((u ^ 2 - u + 1 / 6) / 2 : ℝ) : ℂ) *
          ((-s - 1) * ((a + u : ℝ) : ℂ) ^ (-s - 2))) =
        (-(s + 1) / 2) * ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by push_cast; ring
    rw [hpull] at hibp2
    linear_combination hibp2
  change (1 / 2 : ℂ) * ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) - _ =
    -(s / 12) * (((a + 1 : ℝ) : ℂ) ^ (-s - 1) - (a : ℂ) ^ (-s - 1)) -
      (s * (s + 1) / 2) * ∫ u in (0 : ℝ)..1, ((u ^ 2 - u + 1 / 6 : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)
  rw [← hint0, h1, h2]
  ring

/-- Norm bound on each `emTerm` by telescoping integral. -/
private lemma norm_emTerm_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    ‖emTerm N s k‖ ≤
      (1 / 6 : ℝ) * ((((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) /
        (s.re + 1)) := by
  set a : ℝ := ((N + k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < N + k)
  have hσ : 0 < s.re + 1 := by linarith
  have hnorm_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ (1 / 6 : ℝ) * (a + u) ^ (-s.re - 2) :=
    fun u hu => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1]),
          show (-s - 2).re = -s.re - 2 by simp]
      exact mul_le_mul_of_nonneg_right (abs_bernB2_le hu.1 hu.2) (Real.rpow_nonneg (by linarith [hu.1]) _)
  have hint_r : (∫ u in (0 : ℝ)..1, (1 / 6 : ℝ) * (a + u) ^ (-s.re - 2)) =
      (1 / 6 : ℝ) * ((a ^ (-s.re - 1) - (a + 1) ^ (-s.re - 1)) / (s.re + 1)) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -((a + t) ^ (-s.re - 1)) / (s.re + 1)) ((a + u) ^ (-s.re - 2)) u :=
      fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hau_ne : a + u ≠ 0 := by linarith [hu.1]
        have h1 := ((hasDerivAt_id u).const_add a).rpow_const (p := -s.re - 1) (Or.inl hau_ne)
        have h2 : HasDerivAt (fun t : ℝ => -((a + t) ^ (-s.re - 1)) / (s.re + 1))
            (-(1 * (-s.re - 1) * (a + u) ^ (-s.re - 1 - 1)) / (s.re + 1)) u :=
          h1.neg.div_const (s.re + 1)
        have hv : -(1 * (-s.re - 1) * (a + u) ^ (-s.re - 1 - 1)) / (s.re + 1) = (a + u) ^ (-s.re - 2) := by
          rw [show -s.re - 1 - 1 = -s.re - 2 by ring]; field_simp [hσ.ne']; ring
        exact h2.congr_deriv hv
    have hcont : ContinuousOn (fun u : ℝ => (a + u) ^ (-s.re - 2)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun u hu => ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (show a + u ≠ 0 by linarith [hu.1]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp only [add_zero]; ring
  calc ‖emTerm N s k‖
      ≤ ∫ u in (0 : ℝ)..1, ‖(bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, (1 / 6 : ℝ) * (a + u) ^ (-s.re - 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hnorm_pt
        · exact ((Continuous.continuousOn (by unfold bernB2; fun_prop)).mul
            (continuousOn_add_cpow ha (-s - 2))).norm.mono
            (by rw [Set.uIcc_of_le zero_le_one]) |>.intervalIntegrable
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul fun u hu =>
            ((continuousAt_const.add continuousAt_id).rpow_const
              (Or.inl (show a + u ≠ 0 by linarith [hu.1]))).continuousWithinAt
    _ = (1 / 6 : ℝ) * ((a ^ (-s.re - 1) - (a + 1) ^ (-s.re - 1)) / (s.re + 1)) := hint_r
    _ = _ := by dsimp only [a]; congr 3; push_cast; ring

/-- Uniform pointwise majorant `‖emTerm N s k‖ ≤ (1/6) * (N+k)^(-σ₀-2)` when `σ₀ < s.re`. -/
private lemma norm_emTerm_le_simple {N : ℕ} (hN : 1 ≤ N) {σ₀ : ℝ} (hσ₀ : -1 < σ₀)
    {s : ℂ} (hs : σ₀ < s.re) (k : ℕ) :
    ‖emTerm N s k‖ ≤ (1 / 6 : ℝ) * ((N + k : ℕ) : ℝ) ^ (-σ₀ - 2) := by
  set a : ℝ := ((N + k : ℕ) : ℝ)
  have ha1 : (1 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 1 ≤ N + k)
  have hnorm_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ (1 / 6 : ℝ) * a ^ (-σ₀ - 2) :=
    fun u hu => by
      have hau1 : 1 ≤ a + u := by linarith [hu.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
          show (-s - 2).re = -s.re - 2 by simp]
      have hp : (a + u) ^ (-s.re - 2) ≤ a ^ (-σ₀ - 2) :=
        (Real.rpow_le_rpow_of_exponent_le hau1 (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by linarith))
      exact mul_le_mul (abs_bernB2_le hu.1 hu.2) hp (Real.rpow_nonneg (by linarith) _) (by norm_num)
  calc ‖emTerm N s k‖
      ≤ ∫ u in (0 : ℝ)..1, ‖(bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _u in (0 : ℝ)..1, (1 / 6 : ℝ) * a ^ (-σ₀ - 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const hnorm_pt
        exact ((Continuous.continuousOn (by unfold bernB2; fun_prop)).mul
          (continuousOn_add_cpow (by linarith) (-s - 2))).norm.mono
          (by rw [Set.uIcc_of_le zero_le_one]) |>.intervalIntegrable
    _ = (1 / 6 : ℝ) * a ^ (-σ₀ - 2) := by simp

/-- Summability and sharp remainder bound for `emTerm` on `Re s > -1`. -/
private lemma summable_and_tsum_norm_emTerm_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -1 < s.re) :
    Summable (fun k : ℕ => ‖emTerm N s k‖) ∧
      ∑' k : ℕ, ‖emTerm N s k‖ ≤ (1 / 6 : ℝ) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
  let b : ℕ → ℝ := fun k =>
    (1 / 6 : ℝ) * ((((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) /
      (s.re + 1))
  have hb_nn : ∀ k, 0 ≤ b k := fun k => by
    dsimp only [b]
    have h1 : ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((N + k : ℕ) : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < N + k))
        (by exact_mod_cast Nat.le_succ (N + k)) (by linarith)
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  have hsum_b : ∀ M : ℕ, ∑ k ∈ Finset.range M, b k =
      (1 / 6 : ℝ) * (((N : ℝ) ^ (-s.re - 1) - ((N + M : ℕ) : ℝ) ^ (-s.re - 1)) / (s.re + 1)) :=
    fun M => by
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp only [b]; ring
  have hbd_b : ∀ M : ℕ, ∑ k ∈ Finset.range M, b k ≤
      (1 / 6 : ℝ) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := fun M => by
    rw [hsum_b M]
    have hnn : 0 ≤ ((N + M : ℕ) : ℝ) ^ (-s.re - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpos : 0 < s.re + 1 := by linarith
    have : ((N : ℝ) ^ (-s.re - 1) - ((N + M : ℕ) : ℝ) ^ (-s.re - 1)) / (s.re + 1) ≤
        (N : ℝ) ^ (-s.re - 1) / (s.re + 1) := div_le_div_of_nonneg_right (by linarith) hpos.le
    linarith
  have hs_b : Summable b := summable_of_sum_range_le hb_nn hbd_b
  have hs_n : Summable (fun k => ‖emTerm N s k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_emTerm_le hN hs) hs_b
  refine ⟨hs_n, (hs_n.tsum_le_tsum (norm_emTerm_le hN hs) hs_b).trans (hs_b.tsum_le_of_sum_range_le hbd_b)⟩

/-- Holomorphicity of each `s ↦ emTerm N s k` on `ℂ`. -/
private lemma differentiable_emTerm (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Differentiable ℂ (fun s : ℂ => emTerm N s k) := by
  intro s₀
  set a : ℝ := ((N + k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < N + k)
  let Φ : ℂ → ℝ → ℂ := fun s u => (bernB2 u : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2)
  let Φ' : ℂ → ℝ → ℂ := fun s u => -((Real.log (a + u) : ℂ) * Φ s u)
  let B : ℝ := (1 / 6 : ℝ) * Real.log (a + 1) * max (a ^ (-s₀.re - 1)) ((a + 1) ^ (-s₀.re - 1))
  have hderiv : HasDerivAt (fun s : ℂ => ∫ u in (0 : ℝ)..1, Φ s u)
      (∫ u in (0 : ℝ)..1, Φ' s₀ u) s₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Φ) (F' := Φ') (bound := fun _ => B)
      (Metric.ball_mem_nhds s₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · refine Filter.Eventually.of_forall fun s => ?_
      have hc : ContinuousOn (Φ s) (Set.Icc 0 1) :=
        (Complex.continuous_ofReal.comp (by unfold bernB2; fun_prop)).continuousOn.mul
          (continuousOn_add_cpow ha (-s - 2))
      exact (hc.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · have hc : ContinuousOn (Φ s₀) (Set.Icc 0 1) :=
        (Complex.continuous_ofReal.comp (by unfold bernB2; fun_prop)).continuousOn.mul
          (continuousOn_add_cpow ha (-s₀ - 2))
      exact (hc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    · have hlog_c : ContinuousOn (fun u : ℝ => (Real.log (a + u) : ℂ)) (Set.Icc 0 1) :=
        fun u hu => (Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log (show a + u ≠ 0 by linarith [hu.1])).comp
            (continuousAt_const.add continuousAt_id))).continuousWithinAt
      have hc : ContinuousOn (Φ' s₀) (Set.Icc 0 1) :=
        (hlog_c.mul ((Complex.continuous_ofReal.comp (by unfold bernB2; fun_prop)).continuousOn.mul
          (continuousOn_add_cpow ha (-s₀ - 2)))).neg
      exact (hc.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun u hu s hs_ball => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
      have hau_pos : 0 < a + u := by linarith [hu.1]
      have ha1 : (1 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 1 ≤ N + k)
      have hau_ge1 : 1 ≤ a + u := by linarith [hu.1]
      have hlog_nn : 0 ≤ Real.log (a + u) := Real.log_nonneg hau_ge1
      have hlog_le : Real.log (a + u) ≤ Real.log (a + 1) :=
        Real.log_le_log hau_pos (by linarith [hu.2])
      have hs_diff : |s.re - s₀.re| < 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
      have hpow_le : (a + u) ^ (-s.re - 2) ≤ max (a ^ (-s₀.re - 1)) ((a + 1) ^ (-s₀.re - 1)) := by
        have h1 : (a + u) ^ (-s.re - 2) ≤ (a + u) ^ (-s₀.re - 1) :=
          Real.rpow_le_rpow_of_exponent_le hau_ge1 (by linarith [(abs_lt.mp hs_diff).1])
        by_cases hexp : -s₀.re - 1 ≤ 0
        · exact (h1.trans (Real.rpow_le_rpow_of_nonpos ha (by linarith [hu.1]) hexp)).trans
            (le_max_left _ _)
        · exact (h1.trans (Real.rpow_le_rpow (by linarith) (by linarith [hu.2]) (by linarith))).trans
            (le_max_right _ _)
      dsimp only [Φ', Φ, B]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hau_pos,
          show (-s - 2).re = -s.re - 2 by simp]
      calc Real.log (a + u) * (|bernB2 u| * (a + u) ^ (-s.re - 2))
          ≤ Real.log (a + 1) * ((1 / 6) * max (a ^ (-s₀.re - 1)) ((a + 1) ^ (-s₀.re - 1))) :=
            mul_le_mul hlog_le (mul_le_mul (abs_bernB2_le hu_cc.1 hu_cc.2) hpow_le
              (Real.rpow_nonneg hau_pos.le _) (by norm_num))
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hau_pos.le _))
              (Real.log_nonneg (by linarith))
        _ = _ := by ring
    · refine Filter.Eventually.of_forall fun u hu s _ => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hau_pos : 0 < a + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun w : ℂ => -w - 2) (-1) s := (hasDerivAt_id s).neg.sub_const 2
      have hau_c : ((a + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hau_pos.ne'
      have h2 := h1.const_cpow (Or.inl hau_c)
      have h3 := h2.const_mul (bernB2 u : ℂ)
      rw [← Complex.ofReal_log hau_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hderiv.differentiableAt

/-- **Order-2 Euler–Maclaurin formula for `riemannZeta`** on `{s : ℂ | -1 < s.re ∧ s ≠ 1}`. -/
private theorem riemannZeta_eq_em2 {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = emMain N s - (s * (s + 1) / 2) * ∑' k : ℕ, emTerm N s k := by
  let U : Set ℂ := {w : ℂ | -1 < w.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    have hmem_path : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := fun z ⟨hz_re, hz_ne⟩ => by
      have hz_re' : -1 < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 1 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U z w :=
          (((convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩).joinedIn z
            (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun p hp => by
              rcases hp with ⟨a, b, _, _, hab, rfl⟩
              have hp_re : (a • z + b • w).re = z.re := by
                simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, w]
                linear_combination z.re * hab
              exact ⟨by change -1 < (a • z + b • w).re; linarith, fun h => by
                have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
                rw [hp_re, Complex.one_re] at this; exact hre_ne this⟩
        have h2 : JoinedIn U w (2 : ℂ) :=
          (((convex_segment w (2 : ℂ)).isPathConnected ⟨w, left_mem_segment ℝ w 2⟩).joinedIn w
            (left_mem_segment ℝ w 2) 2 (right_mem_segment ℝ w 2)).mono fun p hp => by
              rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
              have hp_re : (a • w + b • (2 : ℂ)).re = a * z.re + b * 2 := by
                simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, w]; norm_num
              have hp_im : (a • w + b • (2 : ℂ)).im = a := by
                simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, w]; norm_num
              refine ⟨by
                change -1 < (a • w + b • (2 : ℂ)).re; rw [hp_re]
                rcases eq_or_lt_of_le hb with rfl | hb_pos
                · have : a = 1 := by linarith
                  subst this; linarith
                · nlinarith, fun h => by
                have hm := Set.mem_singleton_iff.mp h
                have hre1 : a * z.re + b * 2 = 1 := by
                  have := congrArg Complex.re hm; rwa [hp_re, Complex.one_re] at this
                have him0 : a = 0 := by
                  have := congrArg Complex.im hm; rwa [hp_im, Complex.one_im] at this
                rw [him0, show b = 1 by linarith] at hre1; norm_num at hre1⟩
        exact h1.trans h2
      · exact (((convex_segment z (2 : ℂ)).isPathConnected ⟨z, left_mem_segment ℝ z 2⟩).joinedIn z
          (left_mem_segment ℝ z 2) 2 (right_mem_segment ℝ z 2)).mono fun p hp => by
            rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
            have hp_re : (a • z + b • (2 : ℂ)).re = a * z.re + b * 2 := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]; norm_num
            have hp_im : (a • z + b • (2 : ℂ)).im = a * z.im := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero]; norm_num
            refine ⟨by
              change -1 < (a • z + b • (2 : ℂ)).re; rw [hp_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · nlinarith, fun h => by
              have hm := Set.mem_singleton_iff.mp h
              have hre1 : a * z.re + b * 2 = 1 := by
                have := congrArg Complex.re hm; rwa [hp_re, Complex.one_re] at this
              have him0 : a * z.im = 0 := by
                have := congrArg Complex.im hm; rwa [hp_im, Complex.one_im] at this
              have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
              rw [ha0, show b = 1 by linarith] at hre1; norm_num at hre1⟩
    have h2in : (2 : ℂ) ∈ U := ⟨by show (-1 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
    exact (show IsPathConnected U from ⟨2, h2in, fun {y} hy => (hmem_path y hy).symm⟩).isConnected.isPreconnected
  let R : ℂ → ℂ := fun w => emMain N w - (w * (w + 1) / 2) * ∑' k : ℕ, emTerm N w k
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, emTerm N w k) U := by
    intro w₀ hw₀
    set σ₀ : ℝ := (w₀.re - 1) / 2
    have hw₀_re : -1 < w₀.re := hw₀.1
    have hσ₀ : -1 < σ₀ := by dsimp only [σ₀]; linarith
    have hσ₀_lt : σ₀ < w₀.re := by dsimp only [σ₀]; linarith
    let V : Set ℂ := {w : ℂ | σ₀ < w.re}
    have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    let u : ℕ → ℝ := fun k => (1 / 6 : ℝ) * ((N + k : ℕ) : ℝ) ^ (-σ₀ - 2)
    have hu_sum : Summable u := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (σ₀ + 2)) :=
        Real.summable_one_div_nat_rpow.mpr (by linarith)
      have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ (σ₀ + 2)) :=
        (summable_nat_add_iff N).mpr h1
      exact (h2.mul_left (1 / 6 : ℝ)).congr fun k => by
        dsimp only [u]
        rw [add_comm k N, one_div ((_ : ℝ) ^ _), ← Real.rpow_neg (Nat.cast_nonneg _),
            show -(σ₀ + 2) = -σ₀ - 2 by ring]
    have hV_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, emTerm N w k) V :=
      Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun k => (differentiable_emTerm N hN k).differentiableOn) hV_open
        (fun k w hw => norm_emTerm_le_simple hN hσ₀ hw k)
    exact (hV_diff.differentiableAt (hV_open.mem_nhds hσ₀_lt)).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hsum_d : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z)) w :=
      DifferentiableAt.fun_sum fun n hn =>
        (differentiableAt_id.neg).const_cpow (Or.inl (by
          have h1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          exact_mod_cast (by omega : n ≠ 0)))
    have hmain_d : DifferentiableAt ℂ (emMain N) w := by
      unfold emMain
      exact (((hsum_d.add
        ((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hN_ne)).div
          (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hw.2))).add
        ((differentiableAt_id.neg.const_cpow (Or.inl hN_ne)).const_mul (1 / 2 : ℂ))).add
        ((differentiableAt_id.div_const 12).mul
          ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hN_ne))))
    have ht_d : DifferentiableAt ℂ (fun z : ℂ => ∑' k : ℕ, emTerm N z k) w :=
      htsum_diff.differentiableAt (hU_open.mem_nhds hw)
    exact (hmain_d.sub (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).div_const 2).mul ht_d)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_riemannZeta hw.2).differentiableWithinAt) hU_open
  have h2_mem : (2 : ℂ) ∈ U := ⟨by show (-1 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re : 1 < w.re := by
      have hd : ‖w - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - 2)).trans_lt hd
      simp only [Complex.sub_re] at this; norm_num at this; linarith [(abs_lt.mp this).1]
    have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw_re; norm_num at hw_re
    have hpart : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, ((N + k : ℕ) : ℂ) ^ (-w)) =
          ((N : ℂ) ^ (1 - w) - ((N + M : ℕ) : ℂ) ^ (1 - w)) / (w - 1) +
          (1 / 2 : ℂ) * ((N : ℂ) ^ (-w) - ((N + M : ℕ) : ℂ) ^ (-w)) +
          (w / 12) * ((N : ℂ) ^ (-w - 1) - ((N + M : ℕ) : ℂ) ^ (-w - 1)) -
          (w * (w + 1) / 2) * ∑ k ∈ Finset.range M, emTerm N w k := fun M => by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hstep := em_step_ibp (a := ((N + m : ℕ) : ℝ))
          (by exact_mod_cast (by omega : 0 < N + m)) hw1
        have hadd1 : (((N + m : ℕ) : ℝ) + 1 : ℝ) = ((N + (m + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hadd1] at hstep
        simp only [Complex.ofReal_natCast] at hstep
        change _ = _ - (w * (w + 1) / 2) *
          (_ + ∫ u in (0 : ℝ)..1, (bernB2 u : ℂ) * ((((N + m : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-w - 2))
        linear_combination hstep
    have hpow_zero : ∀ z : ℂ, z.re < 0 → Tendsto (fun M : ℕ => ((N + M : ℕ) : ℂ) ^ z) atTop (𝓝 0) := by
      intro z hz
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun M : ℕ => ((N + M : ℕ) : ℝ) ^ z.re) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -z.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))).congr fun M => by
            simp only [Function.comp_apply, neg_neg, add_comm M N]
      exact h1.congr fun M => by
        rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : 0 < N + M))]
    have hRHS_lim : Tendsto (fun M : ℕ =>
        ((N : ℂ) ^ (1 - w) - ((N + M : ℕ) : ℂ) ^ (1 - w)) / (w - 1) +
        (1 / 2 : ℂ) * ((N : ℂ) ^ (-w) - ((N + M : ℕ) : ℂ) ^ (-w)) +
        (w / 12) * ((N : ℂ) ^ (-w - 1) - ((N + M : ℕ) : ℂ) ^ (-w - 1)) -
        (w * (w + 1) / 2) * ∑ k ∈ Finset.range M, emTerm N w k) atTop
      (𝓝 ((N : ℂ) ^ (1 - w) / (w - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-w) +
        (w / 12) * (N : ℂ) ^ (-w - 1) - (w * (w + 1) / 2) * ∑' k : ℕ, emTerm N w k)) := by
      have t1 : Tendsto (fun M : ℕ => ((N : ℂ) ^ (1 - w) - ((N + M : ℕ) : ℂ) ^ (1 - w)) / (w - 1))
          atTop (𝓝 (((N : ℂ) ^ (1 - w) - 0) / (w - 1))) :=
        (tendsto_const_nhds.sub (hpow_zero (1 - w) (by simp; linarith))).div_const (w - 1)
      have t2 : Tendsto (fun M : ℕ => (1 / 2 : ℂ) * ((N : ℂ) ^ (-w) - ((N + M : ℕ) : ℂ) ^ (-w)))
          atTop (𝓝 ((1 / 2 : ℂ) * ((N : ℂ) ^ (-w) - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpow_zero (-w) (by simp; linarith)))
      have t3 : Tendsto (fun M : ℕ => (w / 12) * ((N : ℂ) ^ (-w - 1) - ((N + M : ℕ) : ℂ) ^ (-w - 1)))
          atTop (𝓝 ((w / 12) * ((N : ℂ) ^ (-w - 1) - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpow_zero (-w - 1) (by simp; linarith)))
      have t4 : Tendsto (fun M : ℕ => (w * (w + 1) / 2) * ∑ k ∈ Finset.range M, emTerm N w k)
          atTop (𝓝 ((w * (w + 1) / 2) * ∑' k : ℕ, emTerm N w k)) :=
        tendsto_const_nhds.mul
          (summable_and_tsum_norm_emTerm_le hN (by linarith)).1.of_norm.hasSum.tendsto_sum_nat
      simpa using ((t1.add t2).add t3).sub t4
    have hsum_tail : HasSum (fun k : ℕ => ((N + k : ℕ) : ℂ) ^ (-w))
        (riemannZeta w - ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w)) := by
      have hζ := zeta_eq_tsum_one_div_nat_cpow hw_re
      have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ w) :=
        Complex.summable_one_div_nat_cpow.mpr hw_re
      have hshift := (hasSum_nat_add_iff' N).mpr hsumm.hasSum
      rw [← hζ] at hshift
      have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; norm_num at hw_re
      have hf1 : ∑ n ∈ Finset.range N, (1 : ℂ) / (n : ℂ) ^ w = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w) := by
        have hsp : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hw0, div_zero, zero_add]
        exact Finset.sum_congr rfl fun n _ => by rw [Complex.cpow_neg, one_div]
      rw [hf1] at hshift
      exact hshift.congr_fun fun k => by rw [Complex.cpow_neg, one_div, add_comm]
    have hLHS_lim := hsum_tail.tendsto_sum_nat.congr hpart
    have heq_tail := tendsto_nhds_unique hLHS_lim hRHS_lim
    dsimp only [R, emMain]
    linear_combination heq_tail
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h2_mem hev ⟨hs, hs1⟩

/-- Remainder norm bound in Euler–Maclaurin order 2. -/
private lemma norm_riemannZeta_sub_emMain_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - emMain N s‖ ≤
      (‖s * (s + 1)‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
  rw [riemannZeta_eq_em2 hN hs hs1, show emMain N s - _ - emMain N s =
    -((s * (s + 1) / 2) * ∑' k : ℕ, emTerm N s k) by ring, norm_neg, norm_mul, norm_div, Complex.norm_ofNat]
  obtain ⟨hs_n, hts⟩ := summable_and_tsum_norm_emTerm_le hN hs
  calc (‖s * (s + 1)‖ / 2) * ‖∑' k : ℕ, emTerm N s k‖
      ≤ (‖s * (s + 1)‖ / 2) * ∑' k : ℕ, ‖emTerm N s k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs_n) (by positivity)
    _ ≤ (‖s * (s + 1)‖ / 2) * ((1 / 6 : ℝ) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1))) :=
        mul_le_mul_of_nonneg_left hts (by positivity)
    _ = (‖s * (s + 1)‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
        field_simp [show s.re + 1 ≠ 0 by linarith]; ring

/-- Sign at `t = 0`: `hardyZ 0 < 0` directly from order-2 Euler–Maclaurin at `s = 1/2, N = 1`! -/
private theorem hardyZ_zero_neg : hardyZ 0 < 0 := by
  have hs : -1 < ((1 / 2 : ℂ)).re := by norm_num
  have hs1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have hrem := norm_riemannZeta_sub_emMain_le (N := 1) le_rfl hs hs1
  have hmain : emMain 1 (1 / 2 : ℂ) = ((-35 / 24 : ℝ) : ℂ) := by
    unfold emMain; norm_num
  have hrem_bd : (‖(1 / 2 : ℂ) * ((1 / 2 : ℂ) + 1)‖ / (12 * (((1 / 2 : ℂ)).re + 1))) *
      ((1 : ℕ) : ℝ) ^ (-((1 / 2 : ℂ)).re - 1) = 1 / 24 := by
    norm_num [show (1 / 2 : ℂ) * ((1 / 2 : ℂ) + 1) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_real]
  rw [hmain, hrem_bd] at hrem
  have hre_diff : (riemannZeta (1 / 2 : ℂ)).re - (-35 / 24 : ℝ) ≤ 1 / 24 := by
    have := (Complex.abs_re_le_norm (riemannZeta (1 / 2 : ℂ) - ((-35 / 24 : ℝ) : ℂ))).trans hrem
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    exact (abs_le.mp this).2
  have hζ_neg : (riemannZeta (1 / 2 : ℂ)).re < 0 := by linarith
  have hG_eq : Complex.Gammaℝ (1 / 2 : ℂ) =
      ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.Gammaℝ_def]
    have h1 : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ) / 2) = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
      rw [show -(1 / 2 : ℂ) / 2 = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by norm_num,
          Complex.ofReal_cpow Real.pi_pos.le]
    have h2 : Complex.Gamma ((1 / 2 : ℂ) / 2) = ((Real.Gamma (1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) / 2 = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal]
    rw [h1, h2]; push_cast; rfl
  have hG_pos : 0 < Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  have hL : completedRiemannZeta (1 / 2 : ℂ) =
      riemannZeta (1 / 2 : ℂ) * Complex.Gammaℝ (1 / 2 : ℂ) := by
    have hz := riemannZeta_def_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)
    have hGne : Complex.Gammaℝ (1 / 2 : ℂ) ≠ 0 := by
      rw [hG_eq]; exact_mod_cast hG_pos.ne'
    rw [hz, div_mul_cancel₀ _ hGne]
  unfold hardyZ
  rw [show (1 : ℂ) / 2 + ((0 : ℝ) : ℂ) * Complex.I = (1 / 2 : ℂ) by simp, hL, hG_eq]
  have hre_mul : (riemannZeta (1 / 2 : ℂ) *
      ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) : ℝ) : ℂ)).re =
      (riemannZeta (1 / 2 : ℂ)).re * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ)) := by
    simp [Complex.mul_re]
  rw [hre_mul]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hζ_neg hG_pos)
    (norm_pos_iff.mpr (by exact_mod_cast hG_pos.ne'))

/-! ## Section 3: Gauss Product Phase Bound for `Gamma` & `Gammaℝ` -/

/-- Antiderivative `F(u) = u * arctan(y/u) + (y/2) * log(u² + y²)` of `u ↦ arctan(y/u)`. -/
private noncomputable def argAntideriv (y u : ℝ) : ℝ :=
  u * Real.arctan (y / u) + (y / 2) * Real.log (u ^ 2 + y ^ 2)

private lemma hasDerivAt_argAntideriv {y u : ℝ} (hu : 0 < u) :
    HasDerivAt (argAntideriv y) (Real.arctan (y / u)) u := by
  unfold argAntideriv
  have hd_div : HasDerivAt (fun t : ℝ => y / t) (-y / u ^ 2) u := by
    have h := (hasDerivAt_inv hu.ne').const_mul y
    have heq : y * -(u ^ 2)⁻¹ = -y / u ^ 2 := by ring
    simpa [div_eq_mul_inv, heq] using h
  have hd_at : HasDerivAt (fun t : ℝ => Real.arctan (y / t))
      (1 / (1 + (y / u) ^ 2) * (-y / u ^ 2)) u :=
    (Real.hasDerivAt_arctan (y / u)).comp u hd_div
  have hd_term1 := (hasDerivAt_id u).mul hd_at
  have hden_pos : 0 < u ^ 2 + y ^ 2 := by positivity
  have hd_log : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2)) (2 * u / (u ^ 2 + y ^ 2)) u := by
    have h := (Real.hasDerivAt_log hden_pos.ne').comp u
      ((hasDerivAt_pow 2 u).add_const (y ^ 2))
    have hv : (u ^ 2 + y ^ 2)⁻¹ * ((2 : ℕ) * u ^ (2 - 1)) = 2 * u / (u ^ 2 + y ^ 2) := by
      norm_num; ring
    rw [hv] at h; exact h
  have hd_term2 := hd_log.const_mul (y / 2)
  have hsum : HasDerivAt (argAntideriv y)
      (1 * Real.arctan (y / u) + u * (1 / (1 + (y / u) ^ 2) * (-y / u ^ 2)) +
        y / 2 * (2 * u / (u ^ 2 + y ^ 2))) u := hd_term1.add hd_term2
  have hv : 1 * Real.arctan (y / u) + u * (1 / (1 + (y / u) ^ 2) * (-y / u ^ 2)) +
      y / 2 * (2 * u / (u ^ 2 + y ^ 2)) = Real.arctan (y / u) := by
    field_simp [hu.ne', hden_pos.ne']; ring
  exact hsum.congr_deriv hv

/-- Midpoint-centered trapezoid phase bound for `Complex.Gamma (x + y * I)` (`x > 0, y > 0`). -/
private theorem gamma_phase_approx {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (K : ℕ) :
    let f : ℕ → ℝ := fun k => Real.arctan (y / (x + (k : ℝ)))
    let θ_mid : ℝ := -(∑ k ∈ Finset.range K, f k) - (3 / 4 : ℝ) * f K + argAntideriv y (x + (K : ℝ)) - y
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    ‖Complex.Gamma z / (‖Complex.Gamma z‖ : ℂ) - Complex.exp (Complex.I * (θ_mid : ℂ))‖ ≤
      (1 / 4 : ℝ) * f K := by
  intro f θ_mid z
  let g : ℝ → ℝ := fun u => Real.arctan (y / (x + u))
  have hg_deriv_pos : ∀ u : ℝ, 0 < x + u → HasDerivAt g (-y / ((x + u) ^ 2 + y ^ 2)) u :=
    fun u hpos => by
      have hden : 0 < (x + u) ^ 2 + y ^ 2 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => y / (x + t)) (-y / (x + u) ^ 2) u := by
        have h := (((hasDerivAt_id u).const_add x).inv hpos.ne').const_mul y
        have heq : y * (-(1 : ℝ) / (x + u) ^ 2) = -y / (x + u) ^ 2 := by ring
        simpa [div_eq_mul_inv, heq] using h
      have h2 := (Real.hasDerivAt_arctan (y / (x + u))).comp u h1
      have hval : 1 / (1 + (y / (x + u)) ^ 2) * (-y / (x + u) ^ 2) = -y / ((x + u) ^ 2 + y ^ 2) := by
        field_simp [hpos.ne', hden.ne']
      rwa [hval] at h2
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (-y / ((x + u) ^ 2 + y ^ 2)) u :=
    fun u hu => hg_deriv_pos u (by linarith [Set.mem_Ici.mp hu])
  have hg_deriv2_pos : ∀ u : ℝ, 0 < x + u →
      HasDerivAt (deriv g) (2 * y * (x + u) / ((x + u) ^ 2 + y ^ 2) ^ 2) u := fun u hpos => by
    have hev : deriv g =ᶠ[𝓝 u] fun t => -y / ((x + t) ^ 2 + y ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -x < u)] with t ht
      exact (hg_deriv_pos t (by linarith [Set.mem_Ioi.mp ht])).deriv
    have hden : ((x + u) ^ 2 + y ^ 2) ≠ 0 := by positivity
    have hp2 : HasDerivAt (fun t : ℝ => (x + t) ^ 2 + y ^ 2) (2 * (x + u)) u := by
      have h : HasDerivAt (fun t : ℝ => (x + t) ^ 2 + y ^ 2) ((2 : ℕ) * (x + u) ^ (2 - 1) * 1) u :=
        (((hasDerivAt_id u).const_add x).pow 2).add_const (y ^ 2)
      exact h.congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ => -y / ((x + t) ^ 2 + y ^ 2))
        (2 * y * (x + u) / ((x + u) ^ 2 + y ^ 2) ^ 2) u := by
      have h : HasDerivAt (fun t : ℝ => (-y) * ((x + t) ^ 2 + y ^ 2)⁻¹)
          (-y * (-(2 * (x + u)) / ((x + u) ^ 2 + y ^ 2) ^ 2)) u :=
        (hp2.inv hden).const_mul (-y)
      exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by dsimp only; ring)
    exact hd2.congr_of_eventuallyEq hev
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hg_deriv u (interior_subset hu)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      exact (hg_deriv2_pos u (by linarith [Set.mem_Ici.mp (interior_subset hu)])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hpos : 0 < x + u := by linarith [Set.mem_Ici.mp (interior_subset hu)]
      change 0 ≤ deriv (deriv g) u
      rw [(hg_deriv2_pos u hpos).deriv]
      positivity
  -- Trapezoid error on [k, k+1]
  let E : ℕ → ℝ := fun k =>
    (1 / 2 : ℝ) * (f k + f (k + 1)) - (argAntideriv y (x + ((k + 1 : ℕ) : ℝ)) - argAntideriv y (x + (k : ℝ)))
  have hE_int : ∀ k : ℕ, (∫ t in (0 : ℝ)..1, g ((k : ℝ) + t)) =
      argAntideriv y (x + ((k + 1 : ℕ) : ℝ)) - argAntideriv y (x + (k : ℝ)) := fun k => by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => argAntideriv y (x + (k : ℝ) + r)) (g ((k : ℝ) + t)) t :=
      fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 0 < x + (k : ℝ) + t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
        have h := (hasDerivAt_argAntideriv (y := y) hpos).comp t ((hasDerivAt_id t).const_add (x + (k : ℝ)))
        rw [mul_one, show x + (k : ℝ) + t = x + ((k : ℝ) + t) by ring] at h
        exact h
    have hcont : ContinuousOn (fun t : ℝ => g ((k : ℝ) + t)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht => ((hg_deriv ((k : ℝ) + t) (show 0 ≤ (k : ℝ) + t by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])).continuousAt.comp
        (continuousAt_const.add continuousAt_id)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    push_cast; simp only [add_zero, add_assoc]
  have hE_bd : ∀ k : ℕ, 0 ≤ E k ∧ E k ≤ (1 / 2 : ℝ) * (f k - f (k + 1)) := fun k => by
    have hcg : IntervalIntegrable (fun t : ℝ => g ((k : ℝ) + t)) volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ => g ((k : ℝ) + t)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact fun t ht => ((hg_deriv ((k : ℝ) + t) (show 0 ≤ (k : ℝ) + t by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).continuousWithinAt
      exact hcont.intervalIntegrable
    constructor
    · dsimp only [E]; rw [← hE_int k]
      have hlin : (∫ t in (0 : ℝ)..1, (1 - t) * f k + t * f (k + 1)) = (1 / 2 : ℝ) * (f k + f (k + 1)) := by
        have h1 : (∫ t in (0 : ℝ)..1, (1 - t) * f k) = (1 / 2 : ℝ) * f k := by
          rw [intervalIntegral.integral_mul_const]
          have hsub : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
            rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun t => t)
              intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
              intervalIntegral.integral_const, integral_id]
            norm_num
          rw [hsub]
        have h2 : (∫ t in (0 : ℝ)..1, t * f (k + 1)) = (1 / 2 : ℝ) * f (k + 1) := by
          rw [intervalIntegral.integral_mul_const]; norm_num
        have hi1 : IntervalIntegrable (fun t : ℝ => (1 - t) * f k) volume 0 1 :=
          ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ => t * f (k + 1)) volume 0 1 :=
          (continuous_id.mul continuous_const).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hi1 hi2, h1, h2]; ring
      rw [← hlin, sub_nonneg]
      refine intervalIntegral.integral_mono_on zero_le_one hcg
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
      obtain ⟨_, hconv⟩ := hg_conv
      have hk0 : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg k)
      have hk1 : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg (k + 1))
      have hc := hconv hk0 hk1
        (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      change g ((1 - t) * (k : ℝ) + t * ((k + 1 : ℕ) : ℝ)) ≤ (1 - t) * f k + t * f (k + 1) at hc
      have heq : (1 - t) * (k : ℝ) + t * ((k + 1 : ℕ) : ℝ) = (k : ℝ) + t := by push_cast; ring
      rwa [heq] at hc
    · dsimp only [E]; rw [← hE_int k]
      have hlo : f (k + 1) ≤ ∫ t in (0 : ℝ)..1, g ((k : ℝ) + t) := by
        calc f (k + 1) = ∫ _t in (0 : ℝ)..1, f (k + 1) := by simp
          _ ≤ ∫ t in (0 : ℝ)..1, g ((k : ℝ) + t) :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hcg fun t ht => by
              exact hg_anti (show 0 ≤ (k : ℝ) + t by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])
                (show 0 ≤ ((k + 1 : ℕ) : ℝ) by exact Nat.cast_nonneg (k + 1))
                (by push_cast; linarith [ht.2])
      linarith
  -- Telescoping sum for n ≥ K + 1
  let α : ℕ → ℝ := fun n => y * Real.log (n : ℝ) - ∑ k ∈ Finset.range (n + 1), f k
  let δ : ℕ → ℝ := fun n => y + y * Real.log (n : ℝ) - argAntideriv y (x + (n : ℝ)) - (1 / 2 : ℝ) * f n
  have hα_bd : ∀ n : ℕ, K + 1 ≤ n → |α n - θ_mid| ≤ (1 / 4 : ℝ) * f K + |δ n| := fun n hn => by
    have htel : ∀ m : ℕ, K + 1 ≤ m →
        (∑ k ∈ Finset.Ico K m, E k) =
          (1 / 2 : ℝ) * f K + (∑ k ∈ Finset.Ico (K + 1) m, f k) + (1 / 2 : ℝ) * f m -
            (argAntideriv y (x + (m : ℝ)) - argAntideriv y (x + (K : ℝ))) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base =>
        have hI : Finset.Ico K (K + 1) = {K} := by ext j; simp
        rw [hI, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
        dsimp only [E]; ring
      | succ j hj ih =>
        rw [Finset.sum_Ico_succ_top (by omega : K ≤ j), ih, Finset.sum_Ico_succ_top hj]
        dsimp only [E]; ring
    have hE_sum_lo : 0 ≤ ∑ k ∈ Finset.Ico K n, E k :=
      Finset.sum_nonneg fun k _ => (hE_bd k).1
    have hE_sum_hi : ∑ k ∈ Finset.Ico K n, E k ≤ (1 / 2 : ℝ) * f K := by
      have htel_f : ∀ m : ℕ, K ≤ m →
          (∑ k ∈ Finset.Ico K m, (1 / 2 : ℝ) * (f k - f (k + 1))) = (1 / 2 : ℝ) * (f K - f m) :=
        fun m hm => by
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; ring
      have h1 := (Finset.sum_le_sum fun k _ => (hE_bd k).2).trans_eq (htel_f n (by omega))
      have hf_nn : 0 ≤ f n := Real.arctan_nonneg.mpr (by positivity)
      linarith
    have hsplit_sum : (∑ k ∈ Finset.range (n + 1), f k) =
        (∑ k ∈ Finset.range K, f k) + f K + (∑ k ∈ Finset.Ico (K + 1) n, f k) + f n := by
      have h1 : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range K) (Finset.Ico K (n + 1)) := by
        rw [Finset.disjoint_left]; intro j a b
        have := Finset.mem_range.mp a; have := (Finset.mem_Ico.mp b).1; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_Ico_succ_top (by omega : K ≤ n)]
      have hIco : Finset.Ico K n = insert K (Finset.Ico (K + 1) n) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; ring
    have heq_α : α n - θ_mid = δ n + ((1 / 4 : ℝ) * f K - ∑ k ∈ Finset.Ico K n, E k) := by
      dsimp only [α, θ_mid, δ]; rw [hsplit_sum, htel n (by omega)]; ring
    rw [heq_α]
    have hmid : |(1 / 4 : ℝ) * f K - ∑ k ∈ Finset.Ico K n, E k| ≤ (1 / 4 : ℝ) * f K :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (abs_add_le _ _).trans (by linarith)
  -- Show δ n → 0
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hxn_top : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => y - (x + (n : ℝ)) * Real.arctan (y / (x + (n : ℝ)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        have ht : Tendsto (fun n : ℕ => (y ^ 3 / 3) / (x + (n : ℝ)) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hxn_top)
        exact ht)
      refine Filter.Eventually.of_forall fun n => ?_
      have hu : 0 < x + (n : ℝ) := by positivity
      have hb := arctan_poly3_nonneg (div_nonneg hy.le hu.le)
      have hlo : y - y ^ 3 / (3 * (x + (n : ℝ)) ^ 2) ≤ (x + (n : ℝ)) * Real.arctan (y / (x + (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hb.1 hu.le
        have heq : (x + (n : ℝ)) * (y / (x + (n : ℝ)) - (y / (x + (n : ℝ))) ^ 3 / 3) =
            y - y ^ 3 / (3 * (x + (n : ℝ)) ^ 2) := by field_simp [hu.ne']
        linarith
      have hhi : (x + (n : ℝ)) * Real.arctan (y / (x + (n : ℝ))) ≤ y := by
        have := mul_le_mul_of_nonneg_left hb.2 hu.le
        rwa [mul_div_cancel₀ _ hu.ne'] at this
      rw [Real.norm_of_nonneg (by linarith)]
      have hsub : y - (x + (n : ℝ)) * Real.arctan (y / (x + (n : ℝ))) ≤
          y ^ 3 / (3 * (x + (n : ℝ)) ^ 2) := by linarith
      exact hsub.trans_eq (by field_simp [hu.ne'])
    have h2 : Tendsto (fun n : ℕ => y * Real.log (n : ℝ) - (y / 2) * Real.log ((x + (n : ℝ)) ^ 2 + y ^ 2))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ => (1 + x / (n : ℝ)) ^ 2 + (y / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
        have hx0 : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hy0 : Tendsto (fun n : ℕ => y / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hx0).pow 2).add (hy0.pow 2)
      have hlog : Tendsto (fun n : ℕ => -(y / 2) * Real.log ((1 + x / (n : ℝ)) ^ 2 + (y / (n : ℝ)) ^ 2))
          atTop (𝓝 0) := by
        simpa [Real.log_one] using (tendsto_const_nhds (x := -(y / 2))).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp harg)
      refine hlog.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have heq : (x + (n : ℝ)) ^ 2 + y ^ 2 = (n : ℝ) ^ 2 * ((1 + x / (n : ℝ)) ^ 2 + (y / (n : ℝ)) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * f n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => y / (x + (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hxn_top
      simpa [f, Real.arctan_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (Real.continuous_arctan.continuousAt.tendsto.comp h0)
    have htot := (h1.add h2).sub h3
    rw [add_zero, sub_zero] at htot
    exact htot.congr fun n => by dsimp only [δ, argAntideriv, f]; ring
  -- Phase of GammaSeq z n
  have hphase_seq : ∀ n : ℕ, 1 ≤ n →
      Complex.GammaSeq z n / (‖Complex.GammaSeq z n‖ : ℂ) = Complex.exp (Complex.I * (α n : ℂ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hunit_add : ∀ k : ℕ,
        (z + (k : ℂ)) / (‖z + (k : ℂ)‖ : ℂ) = Complex.exp (Complex.I * (f k : ℂ)) := fun k => by
      have ha_pos : 0 < x + (k : ℝ) := by positivity
      have hnorm : ‖z + (k : ℂ)‖ = Real.sqrt ((x + (k : ℝ)) ^ 2 + y ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        congr 1; simp [z]; ring
      have hsq : Real.sqrt (1 + (y / (x + (k : ℝ))) ^ 2) =
          Real.sqrt ((x + (k : ℝ)) ^ 2 + y ^ 2) / (x + (k : ℝ)) := by
        rw [show 1 + (y / (x + (k : ℝ))) ^ 2 = ((x + (k : ℝ)) ^ 2 + y ^ 2) / (x + (k : ℝ)) ^ 2 by
          field_simp [ha_pos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq ha_pos.le]
      have hce : Real.cos (f k) = (x + (k : ℝ)) / Real.sqrt ((x + (k : ℝ)) ^ 2 + y ^ 2) := by
        dsimp only [f]; rw [Real.cos_arctan, hsq]; field_simp [ha_pos.ne']
      have hse : Real.sin (f k) = y / Real.sqrt ((x + (k : ℝ)) ^ 2 + y ^ 2) := by
        dsimp only [f]; rw [Real.sin_arctan, hsq]; field_simp [ha_pos.ne']
      rw [hnorm, mul_comm Complex.I, Complex.exp_ofReal_mul_I, hce, hse]
      apply Complex.ext <;> simp [z, Complex.div_ofReal_re, Complex.div_ofReal_im]
    have hunit_pow : (n : ℂ) ^ z / (‖(n : ℂ) ^ z‖ : ℂ) =
        Complex.exp (Complex.I * ((y * Real.log (n : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          ofReal_cpow_eq_exp_aux hn_pos z,
          show z.re = x by simp [z],
          Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1; simp [z]; ring
    have hunit_fac : ((n ! : ℕ) : ℂ) / (‖((n ! : ℕ) : ℂ)‖ : ℂ) = 1 := by
      have hne : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      rw [Complex.norm_natCast, Complex.ofReal_natCast, div_self hne]
    have hunit_prod : (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) /
        (‖∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))‖ : ℂ) =
        Complex.exp (Complex.I * ((∑ k ∈ Finset.range (n + 1), f k : ℝ) : ℂ)) := by
      rw [norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]
      simp_rw [hunit_add, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
    unfold Complex.GammaSeq
    rw [norm_div, norm_mul, Complex.ofReal_div, Complex.ofReal_mul,
        div_div_div_comm, mul_div_mul_comm, hunit_pow, hunit_fac, hunit_prod, mul_one,
        ← Complex.exp_sub]
    congr 1; dsimp only [α]; push_cast; ring
  -- Take limit as n → ∞
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [z, hx])
  have hlim_L : Tendsto (fun n : ℕ =>
      ‖Complex.GammaSeq z n / (‖Complex.GammaSeq z n‖ : ℂ) - Complex.exp (Complex.I * (θ_mid : ℂ))‖)
      atTop (𝓝 ‖Complex.Gamma z / (‖Complex.Gamma z‖ : ℂ) - Complex.exp (Complex.I * (θ_mid : ℂ))‖) := by
    have h1 := Complex.GammaSeq_tendsto_Gamma z
    have h2 : Tendsto (fun n : ℕ => (‖Complex.GammaSeq z n‖ : ℂ)) atTop (𝓝 (‖Complex.Gamma z‖ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp h1.norm
    have hne : (‖Complex.Gamma z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hG_ne
    exact ((h1.div h2 hne).sub tendsto_const_nhds).norm
  have hlim_R : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * f K + |δ n|) atTop (𝓝 ((1 / 4 : ℝ) * f K)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ) * f K)).add hδ_zero.abs
  refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
  filter_upwards [Filter.eventually_ge_atTop (K + 1)] with n hn
  rw [hphase_seq n (by omega)]
  have hdiff : ‖Complex.exp (Complex.I * (α n : ℂ)) - Complex.exp (Complex.I * (θ_mid : ℂ))‖ ≤
      |α n - θ_mid| := by
    have heq : Complex.exp (Complex.I * (α n : ℂ)) - Complex.exp (Complex.I * (θ_mid : ℂ)) =
        Complex.exp (Complex.I * (θ_mid : ℂ)) *
          (Complex.exp (Complex.I * ((α n - θ_mid : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α n - θ_mid)
  exact hdiff.trans (hα_bd n hn)

/-- Combined lower bound on `hardyZ t` (`t > 0`) from Euler–Maclaurin + Gauss product phase bound. -/
private theorem hardyZ_ge_of_approx {t : ℝ} (ht : 0 < t) {N K : ℕ} (hN : 1 ≤ N) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let θ : ℝ := -(t / 2) * Real.log Real.pi -
      (∑ k ∈ Finset.range K, Real.arctan ((t / 2) / (1 / 4 + (k : ℝ)))) -
      (3 / 4 : ℝ) * Real.arctan ((t / 2) / (1 / 4 + (K : ℝ))) +
      argAntideriv (t / 2) (1 / 4 + (K : ℝ)) - t / 2
    let u₀ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    (emMain N s * u₀).re -
      ‖emMain N s‖ * ((1 / 4 : ℝ) * Real.arctan ((t / 2) / (1 / 4 + (K : ℝ)))) -
      (‖s * (s + 1)‖ / (18 : ℝ)) * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ hardyZ t := by
  intro s θ u₀
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this
  let u : ℂ := Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hG_ne)]
  have hZ_eq : hardyZ t = (riemannZeta s * u).re := by
    unfold hardyZ
    have hL : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
      rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hG_ne]
    change (completedRiemannZeta s).re / ‖Complex.Gammaℝ s‖ = _
    rw [hL, show riemannZeta s * u = (riemannZeta s * Complex.Gammaℝ s) / (‖Complex.Gammaℝ s‖ : ℂ) by
      dsimp only [u]; ring, Complex.div_ofReal_re]
  have hphase : ‖u - u₀‖ ≤ (1 / 4 : ℝ) * Real.arctan ((t / 2) / (1 / 4 + (K : ℝ))) := by
    let z : ℂ := ((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
    have hz_eq : s / 2 = z := by dsimp only [s, z]; push_cast; ring
    have hpi_unit : (Real.pi : ℂ) ^ (-s / 2) / (‖(Real.pi : ℂ) ^ (-s / 2)‖ : ℂ) =
        Complex.exp (Complex.I * ((-(t / 2) * Real.log Real.pi : ℝ) : ℂ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
          ofReal_cpow_eq_exp_aux Real.pi_pos (-s / 2),
          show (-s / 2).re = -(1 / 4 : ℝ) by simp [s]; norm_num,
          Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1; dsimp only [s]; push_cast; ring
    have hu_fac : u = Complex.exp (Complex.I * ((-(t / 2) * Real.log Real.pi : ℝ) : ℂ)) *
        (Complex.Gamma z / (‖Complex.Gamma z‖ : ℂ)) := by
      dsimp only [u]; rw [Complex.Gammaℝ_def, hz_eq, norm_mul, Complex.ofReal_mul,
        mul_div_mul_comm, hpi_unit]
    let θG : ℝ := -(∑ k ∈ Finset.range K, Real.arctan ((t / 2) / (1 / 4 + (k : ℝ)))) -
      (3 / 4 : ℝ) * Real.arctan ((t / 2) / (1 / 4 + (K : ℝ))) +
      argAntideriv (t / 2) (1 / 4 + (K : ℝ)) - t / 2
    have hu0_fac : u₀ = Complex.exp (Complex.I * ((-(t / 2) * Real.log Real.pi : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θG : ℂ)) := by
      dsimp only [u₀]; rw [← Complex.exp_add]; congr 1; dsimp only [θ, θG]; push_cast; ring
    rw [hu_fac, hu0_fac, ← mul_sub, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    exact gamma_phase_approx (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 0 < t / 2) K
  have hrem := norm_riemannZeta_sub_emMain_le hN (show -1 < s.re by simp [s]; norm_num) hs1
  have hs_re : 12 * (s.re + 1) = (18 : ℝ) := by simp [s]; norm_num
  have hs_exp : -s.re - 1 = -(3 / 2 : ℝ) := by simp [s]; norm_num
  rw [hs_re, hs_exp] at hrem
  rw [hZ_eq]
  have hsplit : (riemannZeta s * u).re =
      (emMain N s * u₀).re + (emMain N s * (u - u₀)).re + ((riemannZeta s - emMain N s) * u).re := by
    have : riemannZeta s * u = emMain N s * u₀ + emMain N s * (u - u₀) + (riemannZeta s - emMain N s) * u := by
      ring
    rw [this]; simp
  rw [hsplit]
  have hb1 : |(emMain N s * (u - u₀)).re| ≤
      ‖emMain N s‖ * ((1 / 4 : ℝ) * Real.arctan ((t / 2) / (1 / 4 + (K : ℝ)))) :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hphase (norm_nonneg _))
  have hb2 : |((riemannZeta s - emMain N s) * u).re| ≤
      (‖s * (s + 1)‖ / (18 : ℝ)) * (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu_norm, mul_one]; exact hrem)
  linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).1]

/-! ## Section 4: Certified Evaluation at `t = 17, N = 8, K = 8` -/

private lemma arctan_small_iv {t lo hi : ℝ} (ht : 0 ≤ t)
    (hlo : lo ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
    (hhi : t - t ^ 3 / 3 + t ^ 5 / 5 ≤ hi) :
    lo ≤ Real.arctan t ∧ Real.arctan t ≤ hi :=
  ⟨hlo.trans (arctan_poly5_nonneg ht).1, (arctan_poly5_nonneg ht).2.trans hhi⟩

private lemma arctan_shift_pos_iv {v lo hi : ℝ} (hv : 1 ≤ v)
    (hlo : lo ≤ Real.pi / 4 + ((v - 1) / (v + 1) - ((v - 1) / (v + 1)) ^ 3 / 3 +
      ((v - 1) / (v + 1)) ^ 5 / 5 - ((v - 1) / (v + 1)) ^ 7 / 7))
    (hhi : Real.pi / 4 + ((v - 1) / (v + 1) - ((v - 1) / (v + 1)) ^ 3 / 3 +
      ((v - 1) / (v + 1)) ^ 5 / 5) ≤ hi) :
    lo ≤ Real.arctan v ∧ Real.arctan v ≤ hi := by
  rw [arctan_shift_one (by linarith)]
  have hb := arctan_poly5_nonneg (show 0 ≤ (v - 1) / (v + 1) by exact div_nonneg (by linarith) (by linarith))
  constructor <;> linarith

private lemma arctan_inv_small_iv {u lo hi : ℝ} (hu : 0 < u)
    (hlo : lo ≤ Real.pi / 2 - (u⁻¹ - u⁻¹ ^ 3 / 3 + u⁻¹ ^ 5 / 5))
    (hhi : Real.pi / 2 - (u⁻¹ - u⁻¹ ^ 3 / 3 + u⁻¹ ^ 5 / 5 - u⁻¹ ^ 7 / 7) ≤ hi) :
    lo ≤ Real.arctan u ∧ Real.arctan u ≤ hi := by
  have h := Real.arctan_inv_of_pos hu
  have hb := arctan_poly5_nonneg (inv_nonneg.mpr hu.le)
  constructor <;> linarith

private lemma arctan_inv_shift_iv {u lo hi : ℝ} (hu : 0 < u) (hv : u ≤ 1)
    (hlo : lo ≤ Real.pi / 4 - ((u⁻¹ - 1) / (u⁻¹ + 1) - ((u⁻¹ - 1) / (u⁻¹ + 1)) ^ 3 / 3 +
      ((u⁻¹ - 1) / (u⁻¹ + 1)) ^ 5 / 5))
    (hhi : Real.pi / 4 - ((u⁻¹ - 1) / (u⁻¹ + 1) - ((u⁻¹ - 1) / (u⁻¹ + 1)) ^ 3 / 3 +
      ((u⁻¹ - 1) / (u⁻¹ + 1)) ^ 5 / 5 - ((u⁻¹ - 1) / (u⁻¹ + 1)) ^ 7 / 7) ≤ hi) :
    lo ≤ Real.arctan u ∧ Real.arctan u ≤ hi := by
  have h1 : Real.arctan u = Real.pi / 2 - Real.arctan u⁻¹ := by
    have := Real.arctan_inv_of_pos hu; linarith
  rw [h1, arctan_shift_one (inv_pos.mpr hu)]
  have hge1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hv
  have hb := arctan_poly5_nonneg (show 0 ≤ (u⁻¹ - 1) / (u⁻¹ + 1) by exact div_nonneg (by linarith) (by linarith))
  constructor <;> linarith

private lemma log_ratio_iv {u y lo hi : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (heq : u = (1 + y) / (1 - y))
    (hlo : lo ≤ 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
    (hhi : 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) ≤ hi) :
    lo ≤ Real.log u ∧ Real.log u ≤ hi := by
  rw [heq]; have hb := log_artanh_bound hy0 hy1; constructor <;> linarith

private lemma cos_sin_poly_iv {q clo chi slo shi : ℝ} (hq : |q| ≤ 1)
    (hc1 : clo ≤ (1 - (q / 2) ^ 2 / 2) ^ 2 - (q / 2 - (q / 2) ^ 3 / 6) ^ 2 -
      (2 * (|q / 2| ^ 4 * (5 / 96)) + 2 * (|q / 2| ^ 5 / 100)))
    (hc2 : (1 - (q / 2) ^ 2 / 2) ^ 2 - (q / 2 - (q / 2) ^ 3 / 6) ^ 2 +
      (2 * (|q / 2| ^ 4 * (5 / 96)) + 2 * (|q / 2| ^ 5 / 100)) ≤ chi)
    (hs1 : slo ≤ 2 * (q / 2 - (q / 2) ^ 3 / 6) * (1 - (q / 2) ^ 2 / 2) -
      (2 * (|q / 2| ^ 4 * (5 / 96)) + 2 * (|q / 2| ^ 5 / 100)))
    (hs2 : 2 * (q / 2 - (q / 2) ^ 3 / 6) * (1 - (q / 2) ^ 2 / 2) +
      (2 * (|q / 2| ^ 4 * (5 / 96)) + 2 * (|q / 2| ^ 5 / 100)) ≤ shi) :
    (clo ≤ Real.cos q ∧ Real.cos q ≤ chi) ∧ (slo ≤ Real.sin q ∧ Real.sin q ≤ shi) := by
  have hb := cos_sin_half_angle_bound hq
  exact ⟨⟨by linarith [(abs_le.mp hb.1).1], by linarith [(abs_le.mp hb.1).2]⟩,
         ⟨by linarith [(abs_le.mp hb.2).1], by linarith [(abs_le.mp hb.2).2]⟩⟩

private lemma cos_sin_shift_0 {α q δ clo chi slo shi : ℝ} {k : ℤ}
    (_hq : |q| ≤ 1) (hd : |α - (q + k * (2 * Real.pi))| ≤ δ)
    (h : (clo + δ ≤ Real.cos q ∧ Real.cos q ≤ chi - δ) ∧ (slo + δ ≤ Real.sin q ∧ Real.sin q ≤ shi - δ)) :
    (clo ≤ Real.cos α ∧ Real.cos α ≤ chi) ∧ (slo ≤ Real.sin α ∧ Real.sin α ≤ shi) := by
  have hlip := abs_cos_sin_sub_le α (q + k * (2 * Real.pi))
  have hc_per : Real.cos (q + k * (2 * Real.pi)) = Real.cos q := by
    simp
  have hs_per : Real.sin (q + k * (2 * Real.pi)) = Real.sin q := by
    simp
  rw [hc_per] at hlip; rw [hs_per] at hlip
  exact ⟨⟨by linarith [(abs_le.mp hlip.1).1], by linarith [(abs_le.mp hlip.1).2]⟩,
         ⟨by linarith [(abs_le.mp hlip.2).1], by linarith [(abs_le.mp hlip.2).2]⟩⟩

private lemma cos_sin_shift_pi2 {α q δ clo chi slo shi : ℝ} {k : ℤ}
    (hd : |α - (q + Real.pi / 2 + k * (2 * Real.pi))| ≤ δ)
    (h : (slo + δ ≤ Real.cos q ∧ Real.cos q ≤ shi - δ) ∧ (-chi + δ ≤ Real.sin q ∧ Real.sin q ≤ -clo - δ)) :
    (clo ≤ Real.cos α ∧ Real.cos α ≤ chi) ∧ (slo ≤ Real.sin α ∧ Real.sin α ≤ shi) := by
  have hlip := abs_cos_sin_sub_le α (q + Real.pi / 2 + k * (2 * Real.pi))
  have hc_per : Real.cos (q + Real.pi / 2 + k * (2 * Real.pi)) = -Real.sin q := by
    rw [show q + Real.pi / 2 + k * (2 * Real.pi) = (q + Real.pi / 2) + k * (2 * Real.pi) by ring]
    have := Real.cos_add_int_mul_two_pi (q + Real.pi / 2) k
    rw [show k * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) from rfl] at *
    simp [Real.cos_add_pi_div_two]
  have hs_per : Real.sin (q + Real.pi / 2 + k * (2 * Real.pi)) = Real.cos q := by
    rw [show q + Real.pi / 2 + k * (2 * Real.pi) = (q + Real.pi / 2) + k * (2 * Real.pi) by ring]
    have := Real.sin_add_int_mul_two_pi (q + Real.pi / 2) k
    simp [Real.sin_add_pi_div_two]
  rw [hc_per] at hlip; rw [hs_per] at hlip
  exact ⟨⟨by linarith [(abs_le.mp hlip.1).1], by linarith [(abs_le.mp hlip.1).2]⟩,
         ⟨by linarith [(abs_le.mp hlip.2).1], by linarith [(abs_le.mp hlip.2).2]⟩⟩

private lemma cos_sin_shift_pi {α q δ clo chi slo shi : ℝ} {k : ℤ}
    (hd : |α - (q + Real.pi + k * (2 * Real.pi))| ≤ δ)
    (h : (-chi + δ ≤ Real.cos q ∧ Real.cos q ≤ -clo - δ) ∧ (-shi + δ ≤ Real.sin q ∧ Real.sin q ≤ -slo - δ)) :
    (clo ≤ Real.cos α ∧ Real.cos α ≤ chi) ∧ (slo ≤ Real.sin α ∧ Real.sin α ≤ shi) := by
  have hlip := abs_cos_sin_sub_le α (q + Real.pi + k * (2 * Real.pi))
  have hc_per : Real.cos (q + Real.pi + k * (2 * Real.pi)) = -Real.cos q := by
    have := Real.cos_add_int_mul_two_pi (q + Real.pi) k
    simp [Real.cos_add_pi]
  have hs_per : Real.sin (q + Real.pi + k * (2 * Real.pi)) = -Real.sin q := by
    have := Real.sin_add_int_mul_two_pi (q + Real.pi) k
    simp [Real.sin_add_pi]
  rw [hc_per] at hlip; rw [hs_per] at hlip
  exact ⟨⟨by linarith [(abs_le.mp hlip.1).1], by linarith [(abs_le.mp hlip.1).2]⟩,
         ⟨by linarith [(abs_le.mp hlip.2).1], by linarith [(abs_le.mp hlip.2).2]⟩⟩

private lemma cos_sin_shift_neg_pi2 {α q δ clo chi slo shi : ℝ} {k : ℤ}
    (hd : |α - (q - Real.pi / 2 + k * (2 * Real.pi))| ≤ δ)
    (h : (-shi + δ ≤ Real.cos q ∧ Real.cos q ≤ -slo - δ) ∧ (clo + δ ≤ Real.sin q ∧ Real.sin q ≤ chi - δ)) :
    (clo ≤ Real.cos α ∧ Real.cos α ≤ chi) ∧ (slo ≤ Real.sin α ∧ Real.sin α ≤ shi) := by
  have hlip := abs_cos_sin_sub_le α (q - Real.pi / 2 + k * (2 * Real.pi))
  have hc_per : Real.cos (q - Real.pi / 2 + k * (2 * Real.pi)) = Real.sin q := by
    have := Real.cos_add_int_mul_two_pi (q - Real.pi / 2) k
    simp [Real.cos_sub_pi_div_two]
  have hs_per : Real.sin (q - Real.pi / 2 + k * (2 * Real.pi)) = -Real.cos q := by
    have := Real.sin_add_int_mul_two_pi (q - Real.pi / 2) k
    simp [Real.sin_sub_pi_div_two]
  rw [hc_per] at hlip; rw [hs_per] at hlip
  exact ⟨⟨by linarith [(abs_le.mp hlip.1).1], by linarith [(abs_le.mp hlip.1).2]⟩,
         ⟨by linarith [(abs_le.mp hlip.2).1], by linarith [(abs_le.mp hlip.2).2]⟩⟩

private lemma hq1_bd : ((0.8084 : ℝ) ≤ Real.cos (-6261 / 10000) ∧ Real.cos (-6261 / 10000) ≤ (0.8108 : ℝ)) ∧
    ((-0.5869 : ℝ) ≤ Real.sin (-6261 / 10000) ∧ Real.sin (-6261 / 10000) ≤ (-0.5845 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq2_bd : ((0.9876 : ℝ) ≤ Real.cos (1568 / 10000) ∧ Real.cos (1568 / 10000) ≤ (0.9879 : ℝ)) ∧
    ((0.1560 : ℝ) ≤ Real.sin (1568 / 10000) ∧ Real.sin (1568 / 10000) ≤ (0.1563 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq3_bd : ((0.8986 : ℝ) ≤ Real.cos (-4529 / 10000) ∧ Real.cos (-4529 / 10000) ≤ (0.8993 : ℝ)) ∧
    ((-0.4379 : ℝ) ≤ Real.sin (-4529 / 10000) ∧ Real.sin (-4529 / 10000) ≤ (-0.4372 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq4_bd : ((0.8053 : ℝ) ≤ Real.cos (-6311 / 10000) ∧ Real.cos (-6311 / 10000) ≤ (0.8082 : ℝ)) ∧
    ((-0.5912 : ℝ) ≤ Real.sin (-6311 / 10000) ∧ Real.sin (-6311 / 10000) ≤ (-0.5883 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq5_bd : ((0.9587 : ℝ) ≤ Real.cos (2878 / 10000) ∧ Real.cos (2878 / 10000) ≤ (0.9589 : ℝ)) ∧
    ((0.2837 : ℝ) ≤ Real.sin (2878 / 10000) ∧ Real.sin (2878 / 10000) ≤ (0.2839 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq6_bd : ((0.9458 : ℝ) ≤ Real.cos (3300 / 10000) ∧ Real.cos (3300 / 10000) ≤ (0.9461 : ℝ)) ∧
    ((0.3239 : ℝ) ≤ Real.sin (3300 / 10000) ∧ Real.sin (3300 / 10000) ≤ (0.3242 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq7_bd : ((0.7487 : ℝ) ≤ Real.cos (-7198 / 10000) ∧ Real.cos (-7198 / 10000) ≤ (0.7527 : ℝ)) ∧
    ((-0.6607 : ℝ) ≤ Real.sin (-7198 / 10000) ∧ Real.sin (-7198 / 10000) ≤ (-0.6566 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hq8_bd : ((0.9884 : ℝ) ≤ Real.cos (1517 / 10000) ∧ Real.cos (1517 / 10000) ≤ (0.9886 : ℝ)) ∧
    ((0.1510 : ℝ) ≤ Real.sin (1517 / 10000) ∧ Real.sin (1517 / 10000) ≤ (0.1512 : ℝ)) :=
  cos_sin_poly_iv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def θ17 : ℝ :=
  -((17 : ℝ) / 2) * Real.log Real.pi -
    (∑ k ∈ Finset.range 8, Real.arctan (((17 : ℝ) / 2) / (1 / 4 + (k : ℝ)))) -
    (3 / 4 : ℝ) * Real.arctan (((17 : ℝ) / 2) / (1 / 4 + ((8 : ℕ) : ℝ))) +
    argAntideriv ((17 : ℝ) / 2) (1 / 4 + ((8 : ℕ) : ℝ)) - (17 : ℝ) / 2

private lemma log_bounds_17 :
    ((0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931471808 : ℝ)) ∧
    ((1.0986084 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.0986125 : ℝ)) ∧
    ((1.6094377 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.6094380 : ℝ)) ∧
    ((1.9459100 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.9459103 : ℝ)) ∧
    ((1.1447257 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ (1.1447303 : ℝ)) ∧
    ((4.9438720 : ℝ) ≤ Real.log ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) ∧
      Real.log ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) ≤ (4.9438723 : ℝ)) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hln2 : (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931471808 : ℝ) :=
    ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩
  have hln32 : (0.4054613 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (0.4054652 : ℝ) :=
    log_ratio_iv (y := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hln3 : (1.0986084 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.0986125 : ℝ) := by
    have heq : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    constructor <;> linarith
  have hln54 : (0.2231434 : ℝ) ≤ Real.log (5 / 4 : ℝ) ∧ Real.log (5 / 4 : ℝ) ≤ (0.2231436 : ℝ) :=
    log_ratio_iv (y := 1 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hln5 : (1.6094377 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.6094380 : ℝ) := by
    have heq : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log (4 : ℝ) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num]
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    constructor <;> linarith
  have hln87 : (0.1335313 : ℝ) ≤ Real.log (8 / 7 : ℝ) ∧ Real.log (8 / 7 : ℝ) ≤ (0.1335315 : ℝ) :=
    log_ratio_iv (y := 1 / 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hln7 : (1.9459100 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.9459103 : ℝ) := by
    have heq : Real.log (7 : ℝ) = 3 * Real.log 2 - Real.log (8 / 7 : ℝ) := by
      rw [show (3 : ℝ) * Real.log 2 = Real.log (8 : ℝ) by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num]
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    constructor <;> linarith
  have hlnpi_lo_r : (0.0461173 : ℝ) ≤ Real.log (3.141592 / 3 : ℝ) :=
    (log_ratio_iv (u := 3.141592 / 3) (y := (3.141592 - 3) / (3.141592 + 3))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num : _ ≤ (1 : ℝ))).1
  have hlnpi_hi_r : Real.log (3.141593 / 3 : ℝ) ≤ (0.0461178 : ℝ) :=
    (log_ratio_iv (u := 3.141593 / 3) (y := (3.141593 - 3) / (3.141593 + 3))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ _) (by norm_num)).2
  have hlnpi : (1.1447257 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ (1.1447303 : ℝ) := by
    have h1 : Real.log (3.141592 / 3 : ℝ) ≤ Real.log (Real.pi / 3) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (Real.pi / 3) ≤ Real.log (3.141593 / 3 : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div Real.pi_ne_zero (by norm_num)] at h1 h2
    constructor <;> linarith
  have hlnrad_r : (0.0918418 : ℝ) ≤ Real.log (2245 / 2048 : ℝ) ∧
      Real.log (2245 / 2048 : ℝ) ≤ (0.0918420 : ℝ) :=
    log_ratio_iv (y := 197 / 4293) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlnrad : (4.9438720 : ℝ) ≤ Real.log ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) ∧
      Real.log ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) ≤ (4.9438723 : ℝ) := by
    have heq : ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) = (2 : ℝ) ^ 7 * (2245 / 2048 : ℝ) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast
    constructor <;> linarith
  exact ⟨hln2, hln3, hln5, hln7, hlnpi, hlnrad⟩

private lemma theta17_and_atan8_bounds :
    ((-0.62625 : ℝ) ≤ θ17 ∧ θ17 ≤ (-0.62592 : ℝ)) ∧
    ((0.8003221 : ℝ) ≤ Real.arctan (34 / 33 : ℝ) ∧ Real.arctan (34 / 33 : ℝ) ≤ (0.8003227 : ℝ)) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨_, _, _, _, hlnpi, hlnrad⟩ := log_bounds_17
  have ha0 : (1.5413926 : ℝ) ≤ Real.arctan (34 / 1 : ℝ) ∧ Real.arctan (34 / 1 : ℝ) ≤ (1.5413934 : ℝ) :=
    arctan_inv_small_iv (by norm_num) (by linarith) (by linarith)
  have ha1 : (1.4247834 : ℝ) ≤ Real.arctan (34 / 5 : ℝ) ∧ Real.arctan (34 / 5 : ℝ) ≤ (1.4247844 : ℝ) :=
    arctan_inv_small_iv (by norm_num) (by linarith) (by linarith)
  have ha2 : (1.3120126 : ℝ) ≤ Real.arctan (34 / 9 : ℝ) ∧ Real.arctan (34 / 9 : ℝ) ≤ (1.3120264 : ℝ) :=
    arctan_inv_small_iv (by norm_num) (by linarith) (by linarith)
  have ha3 : (1.2054411 : ℝ) ≤ Real.arctan (34 / 13 : ℝ) ∧ Real.arctan (34 / 13 : ℝ) ≤ (1.2056125 : ℝ) :=
    arctan_inv_small_iv (by norm_num) (by linarith) (by linarith)
  have ha4 : (1.1071432 : ℝ) ≤ Real.arctan (34 / 17 : ℝ) ∧ Real.arctan (34 / 17 : ℝ) ≤ (1.1072091 : ℝ) :=
    arctan_shift_pos_iv (by norm_num) (by linarith) (by linarith)
  have ha5 : (1.0175014 : ℝ) ≤ Real.arctan (34 / 21 : ℝ) ∧ Real.arctan (34 / 21 : ℝ) ≤ (1.0175079 : ℝ) :=
    arctan_shift_pos_iv (by norm_num) (by linarith) (by linarith)
  have ha6 : (0.9367733 : ℝ) ≤ Real.arctan (34 / 25 : ℝ) ∧ Real.arctan (34 / 25 : ℝ) ≤ (0.9367741 : ℝ) :=
    arctan_shift_pos_iv (by norm_num) (by linarith) (by linarith)
  have ha7 : (0.8645969 : ℝ) ≤ Real.arctan (34 / 29 : ℝ) ∧ Real.arctan (34 / 29 : ℝ) ≤ (0.8645975 : ℝ) :=
    arctan_shift_pos_iv (by norm_num) (by linarith) (by linarith)
  have ha8 : (0.8003221 : ℝ) ≤ Real.arctan (34 / 33 : ℝ) ∧ Real.arctan (34 / 33 : ℝ) ≤ (0.8003227 : ℝ) :=
    arctan_shift_pos_iv (by norm_num) (by linarith) (by linarith)
  have hθ_eq : θ17 = -((17 : ℝ) / 2) * Real.log Real.pi -
      (Real.arctan (34 / 1) + Real.arctan (34 / 5) + Real.arctan (34 / 9) +
        Real.arctan (34 / 13) + Real.arctan (34 / 17) + Real.arctan (34 / 21) +
        Real.arctan (34 / 25) + Real.arctan (34 / 29)) +
      (15 / 2 : ℝ) * Real.arctan (34 / 33) +
      (17 / 4 : ℝ) * Real.log ((1 / 4 + (8 : ℝ)) ^ 2 + (17 / 2 : ℝ) ^ 2) - 17 / 2 := by
    unfold θ17 argAntideriv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num; ring
  refine ⟨?_, ha8⟩
  rw [hθ_eq]
  constructor <;> linarith only [hlnpi.1, hlnpi.2, hlnrad.1, hlnrad.2,
    ha0.1, ha0.2, ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2,
    ha4.1, ha4.2, ha5.1, ha5.2, ha6.1, ha6.2, ha7.1, ha7.2, ha8.1, ha8.2]

private lemma hcs1_4_bd :
    (((0.8082 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 1) ∧ Real.cos (θ17 - 17 * Real.log 1) ≤ (0.8110 : ℝ)) ∧
     ((-0.5871 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 1) ∧ Real.sin (θ17 - 17 * Real.log 1) ≤ (-0.5843 : ℝ))) ∧
    (((0.9874 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 2) ∧ Real.cos (θ17 - 17 * Real.log 2) ≤ (0.9881 : ℝ)) ∧
     ((0.1558 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 2) ∧ Real.sin (θ17 - 17 * Real.log 2) ≤ (0.1565 : ℝ))) ∧
    (((0.8983 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 3) ∧ Real.cos (θ17 - 17 * Real.log 3) ≤ (0.8996 : ℝ)) ∧
     ((-0.4382 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 3) ∧ Real.sin (θ17 - 17 * Real.log 3) ≤ (-0.4369 : ℝ))) ∧
    (((0.5880 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 4) ∧ Real.cos (θ17 - 17 * Real.log 4) ≤ (0.5915 : ℝ)) ∧
     ((0.8050 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 4) ∧ Real.sin (θ17 - 17 * Real.log 4) ≤ (0.8085 : ℝ))) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hln2, hln3, _, _, _, _⟩ := log_bounds_17
  have hθ := theta17_and_atan8_bounds.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : |(θ17 - 17 * Real.log 1) - ((-6261 / 10000 : ℝ) + (0 : ℤ) * (2 * Real.pi))| ≤ 0.00018 := by
      simp only [Real.log_one, mul_zero, sub_zero, Int.cast_zero, zero_mul, add_zero]
      exact abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
    exact cos_sin_shift_0 (by norm_num) hd ⟨⟨by linarith only [hq1_bd.1.1], by linarith only [hq1_bd.1.2]⟩,
      ⟨by linarith only [hq1_bd.2.1], by linarith only [hq1_bd.2.2]⟩⟩
  · have hd : |(θ17 - 17 * Real.log 2) - ((1568 / 10000 : ℝ) + (-2 : ℤ) * (2 * Real.pi))| ≤ 0.00020 := by
      push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln2.2, hpi_lo], by linarith only [hθ.2, hln2.1, hpi_hi]⟩
    exact cos_sin_shift_0 (by norm_num) hd ⟨⟨by linarith only [hq2_bd.1.1], by linarith only [hq2_bd.1.2]⟩,
      ⟨by linarith only [hq2_bd.2.1], by linarith only [hq2_bd.2.2]⟩⟩
  · have hd : |(θ17 - 17 * Real.log 3) - ((-4529 / 10000 : ℝ) + (-3 : ℤ) * (2 * Real.pi))| ≤ 0.00025 := by
      push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln3.2, hpi_lo], by linarith only [hθ.2, hln3.1, hpi_hi]⟩
    exact cos_sin_shift_0 (by norm_num) hd ⟨⟨by linarith only [hq3_bd.1.1], by linarith only [hq3_bd.1.2]⟩,
      ⟨by linarith only [hq3_bd.2.1], by linarith only [hq3_bd.2.2]⟩⟩
  · have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hd : |(θ17 - 17 * Real.log 4) - ((-6311 / 10000 : ℝ) + Real.pi / 2 + (-4 : ℤ) * (2 * Real.pi))| ≤ 0.00025 := by
      rw [hlog4]; push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln2.2, hpi_lo], by linarith only [hθ.2, hln2.1, hpi_hi]⟩
    exact cos_sin_shift_pi2 hd ⟨⟨by linarith only [hq4_bd.1.1], by linarith only [hq4_bd.1.2]⟩,
      ⟨by linarith only [hq4_bd.2.1], by linarith only [hq4_bd.2.2]⟩⟩

private lemma hcs5_8_bd :
    (((-0.9592 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 5) ∧ Real.cos (θ17 - 17 * Real.log 5) ≤ (-0.9584 : ℝ)) ∧
     ((-0.2842 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 5) ∧ Real.sin (θ17 - 17 * Real.log 5) ≤ (-0.2834 : ℝ))) ∧
    (((0.9455 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 6) ∧ Real.cos (θ17 - 17 * Real.log 6) ≤ (0.9464 : ℝ)) ∧
     ((0.3236 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 6) ∧ Real.sin (θ17 - 17 * Real.log 6) ≤ (0.3245 : ℝ))) ∧
    (((-0.6610 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 7) ∧ Real.cos (θ17 - 17 * Real.log 7) ≤ (-0.6563 : ℝ)) ∧
     ((-0.7530 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 7) ∧ Real.sin (θ17 - 17 * Real.log 7) ≤ (-0.7484 : ℝ))) ∧
    (((-0.1515 : ℝ) ≤ Real.cos (θ17 - 17 * Real.log 8) ∧ Real.cos (θ17 - 17 * Real.log 8) ≤ (-0.1507 : ℝ)) ∧
     ((0.9881 : ℝ) ≤ Real.sin (θ17 - 17 * Real.log 8) ∧ Real.sin (θ17 - 17 * Real.log 8) ≤ (0.9889 : ℝ))) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hln2, hln3, hln5, hln7, _, _⟩ := log_bounds_17
  have hθ := theta17_and_atan8_bounds.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : |(θ17 - 17 * Real.log 5) - ((2878 / 10000 : ℝ) + Real.pi + (-5 : ℤ) * (2 * Real.pi))| ≤ 0.00025 := by
      push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln5.2, hpi_lo], by linarith only [hθ.2, hln5.1, hpi_hi]⟩
    exact cos_sin_shift_pi hd ⟨⟨by linarith only [hq5_bd.1.1], by linarith only [hq5_bd.1.2]⟩,
      ⟨by linarith only [hq5_bd.2.1], by linarith only [hq5_bd.2.2]⟩⟩
  · have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hd : |(θ17 - 17 * Real.log 6) - ((3300 / 10000 : ℝ) + (-5 : ℤ) * (2 * Real.pi))| ≤ 0.00030 := by
      rw [hlog6]; push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln2.2, hln3.2, hpi_lo], by linarith only [hθ.2, hln2.1, hln3.1, hpi_hi]⟩
    exact cos_sin_shift_0 (by norm_num) hd ⟨⟨by linarith only [hq6_bd.1.1], by linarith only [hq6_bd.1.2]⟩,
      ⟨by linarith only [hq6_bd.2.1], by linarith only [hq6_bd.2.2]⟩⟩
  · have hd : |(θ17 - 17 * Real.log 7) - ((-7198 / 10000 : ℝ) - Real.pi / 2 + (-5 : ℤ) * (2 * Real.pi))| ≤ 0.00025 := by
      push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln7.2, hpi_lo], by linarith only [hθ.2, hln7.1, hpi_hi]⟩
    exact cos_sin_shift_neg_pi2 hd ⟨⟨by linarith only [hq7_bd.1.1], by linarith only [hq7_bd.1.2]⟩,
      ⟨by linarith only [hq7_bd.2.1], by linarith only [hq7_bd.2.2]⟩⟩
  · have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    have hd : |(θ17 - 17 * Real.log 8) - ((1517 / 10000 : ℝ) + Real.pi / 2 + (-6 : ℤ) * (2 * Real.pi))| ≤ 0.00025 := by
      rw [hlog8]; push_cast; exact abs_le.mpr ⟨by linarith only [hθ.1, hln2.2, hpi_lo], by linarith only [hθ.2, hln2.1, hpi_hi]⟩
    exact cos_sin_shift_pi2 hd ⟨⟨by linarith only [hq8_bd.1.1], by linarith only [hq8_bd.1.2]⟩,
      ⟨by linarith only [hq8_bd.2.1], by linarith only [hq8_bd.2.2]⟩⟩

/-- Certified positivity `hardyZ 17 > 0`! -/
private theorem hardyZ_17_pos : 0 < hardyZ 17 := by
  let θ : ℝ := θ17
  have ha8 := theta17_and_atan8_bounds.2
  obtain ⟨hcs1, hcs2, hcs3, hcs4⟩ := hcs1_4_bd
  obtain ⟨hcs5, hcs6, hcs7, hcs8⟩ := hcs5_8_bd
  -- Step 5: Certified square roots
  have hsq2 : (1.4142 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143 : ℝ) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsq3 : (1.7320 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (1.7321 : ℝ) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsq5 : (2.2360 : ℝ) ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ (2.2361 : ℝ) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsq6 : (2.4494 : ℝ) ≤ Real.sqrt 6 ∧ Real.sqrt 6 ≤ (2.4495 : ℝ) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsq7 : (2.6457 : ℝ) ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ (2.6458 : ℝ) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  -- Step 6: Expand (emMain 8 s) * exp(I * θ) in Cartesian form
  let s : ℂ := (1 / 2 : ℂ) + (17 : ℂ) * Complex.I
  let u₀ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (n : ℂ) ^ (-s) * u₀ = ((Real.sqrt (n : ℝ))⁻¹ : ℝ) *
        ((Real.cos (θ - 17 * Real.log (n : ℝ)) : ℝ) +
          (Real.sin (θ - 17 * Real.log (n : ℝ)) : ℝ) * Complex.I) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← Complex.ofReal_natCast, ofReal_cpow_eq_exp_aux hn_pos (-s)]
    dsimp only [u₀]
    rw [← Complex.exp_add]
    have hexp : (-s) * (Real.log (n : ℝ) : ℂ) + Complex.I * (θ : ℂ) =
        ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + ((θ - 17 * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    have hinv : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 2; ring
    rw [hinv]
  let W : ℂ := (8 : ℂ) / (s - 1) + (1 / 2 : ℂ) + s / 96
  have hW_re : W.re = (-16 : ℝ) / 1157 + 97 / 192 := by
    dsimp only [W, s]; norm_num [Complex.div_re, Complex.normSq_apply]
  have hW_im : W.im = (-544 : ℝ) / 1157 + 17 / 96 := by
    dsimp only [W, s]; norm_num [Complex.div_im, Complex.normSq_apply]
  have hmain_eq : emMain 8 s * u₀ =
      (∑ n ∈ Finset.Ico (1 : ℕ) 8, (n : ℂ) ^ (-s) * u₀) + ((8 : ℂ) ^ (-s) * u₀) * W := by
    unfold emMain
    have h8_ne : (8 : ℂ) ≠ 0 := by norm_num
    have h81 : (8 : ℂ) ^ (1 - s) = (8 : ℂ) ^ (-s) * (8 : ℂ) := by
      rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ h8_ne, Complex.cpow_one]
    have h8m1 : (8 : ℂ) ^ (-s - 1) = (8 : ℂ) ^ (-s) * (8 : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ h8_ne, Complex.cpow_neg_one]
    push_cast
    rw [add_mul, add_mul, add_mul, Finset.sum_mul, h81, h8m1]; dsimp only [W]; ring
  have hsqrt8_inv : (Real.sqrt (8 : ℝ))⁻¹ = Real.sqrt 2 / 4 := by
    have h1 : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hre_expr : (emMain 8 s * u₀).re =
      Real.cos (θ - 17 * Real.log 1) +
      (Real.sqrt 2)⁻¹ * Real.cos (θ - 17 * Real.log 2) +
      (Real.sqrt 3)⁻¹ * Real.cos (θ - 17 * Real.log 3) +
      (1 / 2 : ℝ) * Real.cos (θ - 17 * Real.log 4) +
      (Real.sqrt 5)⁻¹ * Real.cos (θ - 17 * Real.log 5) +
      (Real.sqrt 6)⁻¹ * Real.cos (θ - 17 * Real.log 6) +
      (Real.sqrt 7)⁻¹ * Real.cos (θ - 17 * Real.log 7) +
      (Real.sqrt 2 / 4) * (W.re * Real.cos (θ - 17 * Real.log 8) - W.im * Real.sin (θ - 17 * Real.log 8)) := by
    rw [hmain_eq]
    have hico : Finset.Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hico]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hterm 1 (by norm_num), hterm 2 (by norm_num), hterm 3 (by norm_num),
      hterm 4 (by norm_num), hterm 5 (by norm_num), hterm 6 (by norm_num),
      hterm 7 (by norm_num), show (8 : ℂ) ^ (-s) * u₀ = (((8 : ℕ) : ℂ) ^ (-s) * u₀) by norm_num,
      hterm 8 (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.sqrt (1 : ℝ) = 1 by norm_num, show Real.sqrt (4 : ℝ) = 2 by norm_num, hsqrt8_inv]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
    ring
  have him_expr : (emMain 8 s * u₀).im =
      Real.sin (θ - 17 * Real.log 1) +
      (Real.sqrt 2)⁻¹ * Real.sin (θ - 17 * Real.log 2) +
      (Real.sqrt 3)⁻¹ * Real.sin (θ - 17 * Real.log 3) +
      (1 / 2 : ℝ) * Real.sin (θ - 17 * Real.log 4) +
      (Real.sqrt 5)⁻¹ * Real.sin (θ - 17 * Real.log 5) +
      (Real.sqrt 6)⁻¹ * Real.sin (θ - 17 * Real.log 6) +
      (Real.sqrt 7)⁻¹ * Real.sin (θ - 17 * Real.log 7) +
      (Real.sqrt 2 / 4) * (W.re * Real.sin (θ - 17 * Real.log 8) + W.im * Real.cos (θ - 17 * Real.log 8)) := by
    rw [hmain_eq]
    have hico : Finset.Ico 1 8 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hico]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hterm 1 (by norm_num), hterm 2 (by norm_num), hterm 3 (by norm_num),
      hterm 4 (by norm_num), hterm 5 (by norm_num), hterm 6 (by norm_num),
      hterm 7 (by norm_num), show (8 : ℂ) ^ (-s) * u₀ = (((8 : ℕ) : ℂ) ^ (-s) * u₀) by norm_num,
      hterm 8 (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show Real.sqrt (1 : ℝ) = 1 by norm_num, show Real.sqrt (4 : ℝ) = 2 by norm_num, hsqrt8_inv]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
    ring
  -- Step 7: Bounds on each term's inverse sqrt
  have hi2 : (0.7070 : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ ≤ (0.7072 : ℝ) := by
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by linarith only [hsq2.2]), (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [hsq2.1])⟩
  have hi3 : (0.5773 : ℝ) ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ (0.5774 : ℝ) := by
    have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by linarith only [hsq3.2]), (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [hsq3.1])⟩
  have hi5 : (0.4472 : ℝ) ≤ (Real.sqrt 5)⁻¹ ∧ (Real.sqrt 5)⁻¹ ≤ (0.4473 : ℝ) := by
    have hp : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by linarith only [hsq5.2]), (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [hsq5.1])⟩
  have hi6 : (0.4082 : ℝ) ≤ (Real.sqrt 6)⁻¹ ∧ (Real.sqrt 6)⁻¹ ≤ (0.4083 : ℝ) := by
    have hp : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by linarith only [hsq6.2]), (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [hsq6.1])⟩
  have hi7 : (0.3779 : ℝ) ≤ (Real.sqrt 7)⁻¹ ∧ (Real.sqrt 7)⁻¹ ≤ (0.3780 : ℝ) := by
    have hp : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨(le_inv_comm₀ (by norm_num) hp).mpr (by linarith only [hsq7.2]), (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [hsq7.1])⟩
  have hre_bd : (2.10 : ℝ) ≤ (emMain 8 s * u₀).re ∧ (emMain 8 s * u₀).re ≤ (2.12 : ℝ) := by
    rw [hre_expr, hW_re, hW_im]
    have t2 : (0.7070 : ℝ) * 0.9874 ≤ (Real.sqrt 2)⁻¹ * Real.cos (θ - 17 * Real.log 2) ∧
        (Real.sqrt 2)⁻¹ * Real.cos (θ - 17 * Real.log 2) ≤ 0.7072 * 0.9881 := by
      constructor <;> nlinarith only [hi2.1, hi2.2, hcs2.1.1, hcs2.1.2]
    have t3 : (0.5773 : ℝ) * 0.8983 ≤ (Real.sqrt 3)⁻¹ * Real.cos (θ - 17 * Real.log 3) ∧
        (Real.sqrt 3)⁻¹ * Real.cos (θ - 17 * Real.log 3) ≤ 0.5774 * 0.8996 := by
      constructor <;> nlinarith only [hi3.1, hi3.2, hcs3.1.1, hcs3.1.2]
    have t5 : (0.4473 : ℝ) * (-0.9592) ≤ (Real.sqrt 5)⁻¹ * Real.cos (θ - 17 * Real.log 5) ∧
        (Real.sqrt 5)⁻¹ * Real.cos (θ - 17 * Real.log 5) ≤ 0.4472 * (-0.9584) := by
      constructor <;> nlinarith only [hi5.1, hi5.2, hcs5.1.1, hcs5.1.2]
    have t6 : (0.4082 : ℝ) * 0.9455 ≤ (Real.sqrt 6)⁻¹ * Real.cos (θ - 17 * Real.log 6) ∧
        (Real.sqrt 6)⁻¹ * Real.cos (θ - 17 * Real.log 6) ≤ 0.4083 * 0.9464 := by
      constructor <;> nlinarith only [hi6.1, hi6.2, hcs6.1.1, hcs6.1.2]
    have t7 : (0.3780 : ℝ) * (-0.6610) ≤ (Real.sqrt 7)⁻¹ * Real.cos (θ - 17 * Real.log 7) ∧
        (Real.sqrt 7)⁻¹ * Real.cos (θ - 17 * Real.log 7) ≤ 0.3779 * (-0.6563) := by
      constructor <;> nlinarith only [hi7.1, hi7.2, hcs7.1.1, hcs7.1.2]
    have t8_in : (0.214 : ℝ) ≤ ((-16 : ℝ) / 1157 + 97 / 192) * Real.cos (θ - 17 * Real.log 8) -
        ((-544 : ℝ) / 1157 + 17 / 96) * Real.sin (θ - 17 * Real.log 8) ∧
        ((-16 : ℝ) / 1157 + 97 / 192) * Real.cos (θ - 17 * Real.log 8) -
        ((-544 : ℝ) / 1157 + 17 / 96) * Real.sin (θ - 17 * Real.log 8) ≤ 0.218 := by
      constructor <;> linarith only [hcs8.1.1, hcs8.1.2, hcs8.2.1, hcs8.2.2]
    have t8 : (0.075 : ℝ) ≤ (Real.sqrt 2 / 4) * (((-16 : ℝ) / 1157 + 97 / 192) * Real.cos (θ - 17 * Real.log 8) -
          ((-544 : ℝ) / 1157 + 17 / 96) * Real.sin (θ - 17 * Real.log 8)) ∧
        (Real.sqrt 2 / 4) * (((-16 : ℝ) / 1157 + 97 / 192) * Real.cos (θ - 17 * Real.log 8) -
          ((-544 : ℝ) / 1157 + 17 / 96) * Real.sin (θ - 17 * Real.log 8)) ≤ 0.078 := by
      constructor <;> nlinarith only [hsq2.1, hsq2.2, t8_in.1, t8_in.2]
    constructor <;> linarith only [hcs1.1.1, hcs1.1.2, t2.1, t2.2, t3.1, t3.2,
      hcs4.1.1, hcs4.1.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2]
  have him_bd : (-0.43 : ℝ) ≤ (emMain 8 s * u₀).im ∧ (emMain 8 s * u₀).im ≤ (-0.40 : ℝ) := by
    rw [him_expr, hW_re, hW_im]
    have t2 : (0.7070 : ℝ) * 0.1558 ≤ (Real.sqrt 2)⁻¹ * Real.sin (θ - 17 * Real.log 2) ∧
        (Real.sqrt 2)⁻¹ * Real.sin (θ - 17 * Real.log 2) ≤ 0.7072 * 0.1565 := by
      constructor <;> nlinarith only [hi2.1, hi2.2, hcs2.2.1, hcs2.2.2]
    have t3 : (0.5774 : ℝ) * (-0.4382) ≤ (Real.sqrt 3)⁻¹ * Real.sin (θ - 17 * Real.log 3) ∧
        (Real.sqrt 3)⁻¹ * Real.sin (θ - 17 * Real.log 3) ≤ 0.5773 * (-0.4369) := by
      constructor <;> nlinarith only [hi3.1, hi3.2, hcs3.2.1, hcs3.2.2]
    have t5 : (0.4473 : ℝ) * (-0.2842) ≤ (Real.sqrt 5)⁻¹ * Real.sin (θ - 17 * Real.log 5) ∧
        (Real.sqrt 5)⁻¹ * Real.sin (θ - 17 * Real.log 5) ≤ 0.4472 * (-0.2834) := by
      constructor <;> nlinarith only [hi5.1, hi5.2, hcs5.2.1, hcs5.2.2]
    have t6 : (0.4082 : ℝ) * 0.3236 ≤ (Real.sqrt 6)⁻¹ * Real.sin (θ - 17 * Real.log 6) ∧
        (Real.sqrt 6)⁻¹ * Real.sin (θ - 17 * Real.log 6) ≤ 0.4083 * 0.3245 := by
      constructor <;> nlinarith only [hi6.1, hi6.2, hcs6.2.1, hcs6.2.2]
    have t7 : (0.3780 : ℝ) * (-0.7530) ≤ (Real.sqrt 7)⁻¹ * Real.sin (θ - 17 * Real.log 7) ∧
        (Real.sqrt 7)⁻¹ * Real.sin (θ - 17 * Real.log 7) ≤ 0.3779 * (-0.7484) := by
      constructor <;> nlinarith only [hi7.1, hi7.2, hcs7.2.1, hcs7.2.2]
    have t8_in : (0.525 : ℝ) ≤ ((-16 : ℝ) / 1157 + 97 / 192) * Real.sin (θ - 17 * Real.log 8) +
        ((-544 : ℝ) / 1157 + 17 / 96) * Real.cos (θ - 17 * Real.log 8) ∧
        ((-16 : ℝ) / 1157 + 97 / 192) * Real.sin (θ - 17 * Real.log 8) +
        ((-544 : ℝ) / 1157 + 17 / 96) * Real.cos (θ - 17 * Real.log 8) ≤ 0.535 := by
      constructor <;> linarith only [hcs8.1.1, hcs8.1.2, hcs8.2.1, hcs8.2.2]
    have t8 : (0.185 : ℝ) ≤ (Real.sqrt 2 / 4) * (((-16 : ℝ) / 1157 + 97 / 192) * Real.sin (θ - 17 * Real.log 8) +
          ((-544 : ℝ) / 1157 + 17 / 96) * Real.cos (θ - 17 * Real.log 8)) ∧
        (Real.sqrt 2 / 4) * (((-16 : ℝ) / 1157 + 97 / 192) * Real.sin (θ - 17 * Real.log 8) +
          ((-544 : ℝ) / 1157 + 17 / 96) * Real.cos (θ - 17 * Real.log 8)) ≤ 0.190 := by
      constructor <;> nlinarith only [hsq2.1, hsq2.2, t8_in.1, t8_in.2]
    constructor <;> linarith only [hcs1.2.1, hcs1.2.2, t2.1, t2.2, t3.1, t3.2,
      hcs4.2.1, hcs4.2.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2]
  have hnorm_em : ‖emMain 8 s‖ ≤ 2.2 := by
    have hu0_norm : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖emMain 8 s‖ = ‖emMain 8 s * u₀‖ := by rw [norm_mul, hu0_norm, mul_one]
    rw [h1, Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith only [hre_bd.1, hre_bd.2, him_bd.1, him_bd.2]
  have hrem_bd : (‖s * (s + 1)‖ / 18) * ((8 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.72 := by
    have hs1_bd : ‖s * (s + 1)‖ ≤ 291 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      dsimp only [s]; norm_num [Complex.mul_re, Complex.mul_im]
    have h8_bd : ((8 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (16 * 1.414) := by
      have heq : ((8 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = (16 * Real.sqrt 2)⁻¹ := by
        rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
            show -(3 / 2 : ℝ) = -1 - (1 / 2 : ℝ) by norm_num,
            Real.rpow_sub (by norm_num : (0 : ℝ) < 8), Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
        have h1 : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [h1]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
      rw [heq, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [hsq2.1])
    calc (‖s * (s + 1)‖ / 18) * ((8 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (291 / 18) * (1 / (16 * 1.414)) :=
          mul_le_mul (div_le_div_of_nonneg_right hs1_bd (by norm_num)) h8_bd
            (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      _ ≤ 0.72 := by norm_num
  have hphase_err : (1 / 4 : ℝ) * Real.arctan (((17 : ℝ) / 2) / (1 / 4 + ((8 : ℕ) : ℝ))) ≤ 0.201 := by
    have : ((17 : ℝ) / 2) / (1 / 4 + ((8 : ℕ) : ℝ)) = (34 / 33 : ℝ) := by norm_num
    rw [this]; linarith only [ha8.2]
  have hlow : (emMain 8 s * u₀).re -
      ‖emMain 8 s‖ * ((1 / 4 : ℝ) * Real.arctan (((17 : ℝ) / 2) / (1 / 4 + ((8 : ℕ) : ℝ)))) -
      (‖s * (s + 1)‖ / (18 : ℝ)) * ((8 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ hardyZ 17 :=
    hardyZ_ge_of_approx (t := 17) (by norm_num) (N := 8) (K := 8) (by norm_num)
  have hprod : ‖emMain 8 s‖ * ((1 / 4 : ℝ) * Real.arctan (((17 : ℝ) / 2) / (1 / 4 + ((8 : ℕ) : ℝ)))) ≤
      2.2 * 0.201 :=
    mul_le_mul hnorm_em hphase_err (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by norm_num))) (by norm_num)
  linarith only [hlow, hre_bd.1, hprod, hrem_bd]

/-! ## Section 5: Unconditional Critical-Line Zero & Parameter-Free Farey Divergence -/

/-- **Unconditional explicit critical-line zero of `riemannZeta` in `(0, 17)`.** -/
theorem exists_critical_zero_lt_17 :
    ∃ ρ : ℂ, ρ.re = (1 : ℝ) / 2 ∧ 0 < ρ.im ∧ ρ.im < 17 ∧ riemannZeta ρ = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (hardyZ 0) (hardyZ 17) := ⟨hardyZ_zero_neg.le, hardyZ_17_pos.le⟩
  obtain ⟨t, ht, hZt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 17)
    continuous_hardyZ.continuousOn hmem
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
    subst h0; linarith [hardyZ_zero_neg]
  have ht_lt : t < 17 := lt_of_le_of_ne ht.2 fun h17 => by
    subst h17; linarith [hardyZ_17_pos]
  refine ⟨(1 : ℂ) / 2 + (t : ℂ) * Complex.I, by simp, by simp [ht_pos], by simp [ht_lt], ?_⟩
  exact (hardyZ_eq_zero_iff t).mp hZt

/-- Unconditional divergence of `∑_{j≥1} C_j² / (j(j+1))` (no `hzero` hypothesis). -/
theorem not_summable_scaleC_sq_uncond :
    ¬ Summable (fun j : ℕ => scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
  obtain ⟨ρ, hre, _, _, hζ⟩ := exists_critical_zero_lt_17
  exact not_summable_scaleC_sq_of_nontrivial_zero ⟨ρ, by linarith, by linarith, hζ⟩

/-- Unconditional divergence of `∫₁^∞ C(x)² / x² dx` (no `hzero` hypothesis). -/
theorem not_integrableOn_scaleCReal_sq_uncond :
    ¬ IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume := by
  obtain ⟨ρ, hre, _, _, hζ⟩ := exists_critical_zero_lt_17
  exact not_integrableOn_scaleCReal_sq_of_nontrivial_zero ⟨ρ, by linarith, by linarith, hζ⟩

/-- Unconditional divergence `lim_{h → ∞} E(h) / h = +∞` (no `hzero` hypothesis). -/
theorem farey_energy_div_h_tendsto_top_uncond :
    Tendsto (fun h : ℕ => (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) / (h : ℝ))
      atTop atTop := by
  obtain ⟨ρ, hre, _, _, hζ⟩ := exists_critical_zero_lt_17
  exact farey_energy_div_h_tendsto_top_of_nontrivial_zero ⟨ρ, by linarith, by linarith, hζ⟩

/-- Unconditional positive `limsup` of `E(h) / (h ln h)` (no `hzero` hypothesis;
splits on `deriv riemannZeta ρ = 0` vs `≠ 0`, requiring no simplicity proof). -/
theorem farey_log_limsup_pos_uncond :
    ∃ c : ℝ, 0 < c ∧ ∀ h0 : ℕ, ∃ h : ℕ, h0 ≤ h ∧ 2 ≤ h ∧
      c ≤ (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) /
        ((h : ℝ) * Real.log (h : ℝ)) := by
  obtain ⟨ρ, hre, hpos, _, hζ⟩ := exists_critical_zero_lt_17
  have hρ_eq : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ :=
    Complex.ext (by simp [hre]) (by simp)
  by_cases hζ' : deriv riemannZeta ρ = 0
  · -- Multiple zero case: `cumScaleI J / ln J` is unbounded above, so `limsup E(h)/(h ln h) ≥ 1`.
    refine ⟨1, one_pos, fun h0 => ?_⟩
    set M : ℝ := 2 * (108 * Real.pi ^ 2)
    have hpi2 : 0 < 108 * Real.pi ^ 2 := by positivity
    have hratio : (1 : ℝ) < 2 := by norm_num
    obtain ⟨H1, hH1⟩ := Filter.eventually_atTop.mp (by
      have ht1 : Tendsto (fun H : ℕ => (1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ)))
          atTop (𝓝 1) := by
        have ha : Tendsto (fun H : ℕ => (1 : ℝ) + 1 / (H : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hb : Tendsto (fun H : ℕ => (1 : ℝ) + Real.log 2 / Real.log (H : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := Real.log 2)).div_atTop
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
        simpa using ha.mul hb
      exact ht1.eventually (gt_mem_nhds hratio))
    set Hbase : ℕ := max (max h0 H1) 2
    set Mbig : ℝ := max M (1 + ∑ k ∈ Finset.Icc 2 (2 * Hbase), cumScaleI k / Real.log (k : ℝ))
    obtain ⟨J, hJ2, hI_gt⟩ := off_critical_or_multiple_zero_unbounded
      (ρ := ρ) hre.ge (by linarith) hζ (Or.inr hζ') Mbig
    have hJ_ge : 2 * Hbase ≤ J := by
      by_contra hlt; push Not at hlt
      have hmem : J ∈ Finset.Icc 2 (2 * Hbase) := Finset.mem_Icc.mpr ⟨hJ2, hlt.le⟩
      have hle_sum : cumScaleI J / Real.log (J : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 (2 * Hbase), cumScaleI k / Real.log (k : ℝ) :=
        Finset.single_le_sum (fun k hk =>
          div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
            (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 ≤ k)))) hmem
      have : 1 + ∑ k ∈ Finset.Icc 2 (2 * Hbase), cumScaleI k / Real.log (k : ℝ) ≤ Mbig :=
        le_max_right _ _
      linarith
    have hI_ge : M ≤ cumScaleI J / Real.log (J : ℝ) := (le_max_left _ _).trans hI_gt.le
    set H : ℕ := (J + 1) / 2
    have hH_ge : Hbase ≤ H := by omega
    have hH_ge_h0 : h0 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
    have hH_ge_H1 : H1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
    have hH2 : 2 ≤ H := le_trans (le_max_right _ _) hH_ge
    have hI_2H : M * Real.log (H : ℝ) ≤ cumScaleI (2 * H) := by
      have hlogJ_pos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
      have h1 : M * Real.log (J : ℝ) ≤ cumScaleI J := (le_div_iff₀ hlogJ_pos).mp hI_ge
      have h2 : Real.log (H : ℝ) ≤ Real.log (J : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : H ≤ J))
      have h3 : cumScaleI J ≤ cumScaleI (2 * H) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity
      have hM_nn : 0 ≤ M := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 hM_nn]
    have hdy := (farey_dyadic_sampling_bounds (H := H) (by omega)).1
    by_contra hnone; push Not at hnone
    have hsum_lt : (∑ h ∈ Finset.Icc H (2 * H),
        ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) <
        ∑ h ∈ Finset.Icc H (2 * H), (h : ℝ) * Real.log (h : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨H, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun h hh => ?_
      rcases Finset.mem_Icc.mp hh with ⟨hh1, _⟩
      have hlog_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have := (div_lt_iff₀ (mul_pos hh_pos hlog_pos)).mp (hnone h (le_trans hH_ge_h0 hh1) (le_trans hH2 hh1))
      linarith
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
    have hsum_bd : (∑ h ∈ Finset.Icc H (2 * H), (h : ℝ) * Real.log (h : ℝ)) ≤
        (3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ) := by
      calc _ ≤ ∑ h ∈ Finset.Icc H (2 * H), (h : ℝ) * Real.log ((2 * H : ℕ) : ℝ) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 0 < h))
                (by exact_mod_cast (Finset.mem_Icc.mp hh).2)) (Nat.cast_nonneg _)
        _ = Real.log ((2 * H : ℕ) : ℝ) * ∑ h ∈ Finset.Icc H (2 * H), (h : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hsum_h]; ring
    have hlog2H : Real.log ((2 * H : ℕ) : ℝ) = Real.log (H : ℝ) * (1 + Real.log 2 / Real.log (H : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      field_simp [hlogH_pos.ne']; ring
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
    have hup_H : (3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ) <
        (M / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hfac : (3 / 2 : ℝ) * (H : ℝ) * ((H : ℝ) + 1) * Real.log ((2 * H : ℕ) : ℝ) =
          (3 / 2 : ℝ) * ((H : ℝ) ^ 2 * Real.log (H : ℝ)) *
            ((1 + 1 / (H : ℝ)) * (1 + Real.log 2 / Real.log (H : ℝ))) := by
        rw [hlog2H]; field_simp [hH_pos.ne']
      have hM_eq : (M / (72 * Real.pi ^ 2)) * (H : ℝ) ^ 2 * Real.log (H : ℝ) =
          3 * ((H : ℝ) ^ 2 * Real.log (H : ℝ)) := by
        dsimp only [M]; field_simp [Real.pi_ne_zero]; ring
      rw [hfac, hM_eq]
      have hscale : 0 < (H : ℝ) ^ 2 * Real.log (H : ℝ) := by positivity
      have hlt2 := hH1 H hH_ge_H1
      nlinarith
    linarith
  · -- Simple zero case: invoke `FareyContinuousScaleEnergy.farey_multi_zero_log_lower_bound`!
    have hz3_pos : 0 < (riemannZeta 3).re := by
      have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
        have h1 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective Nat.succ_injective
        simpa only [Function.comp_def, Nat.succ_eq_add_one, inv_pow] using h1
      have hsc : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) := by
        refine Summable.of_norm (hs.congr fun n => ?_)
        rw [one_div, norm_inv, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
            norm_pow, Complex.norm_natCast, inv_pow]
      have hz : riemannZeta 3 = ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
      have hre := Complex.reCLM.hasSum hsc.hasSum
      rw [← hz] at hre
      have hfun : (fun n : ℕ => Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ))) =
          fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
        ext n; change ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)).re = _
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div,
            show ((n + 1 : ℕ) : ℂ) ^ 3 = ((((n + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_inv, Complex.ofReal_re, inv_pow]
      rw [hfun] at hre
      have h0 : ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 ≤ (riemannZeta 3).re :=
        le_hasSum hre 0 fun _ _ => by positivity
      linarith [show (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 by norm_num]
    have hres_ne : resRho ρ ≠ 0 := by
      unfold resRho
      have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; norm_num at hre
      exact div_ne_zero (numerator_ne_zero hre.ge) (mul_ne_zero hρ0 hζ')
    have hres_pos : 0 < ‖resRho ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres_ne)
    let c : ℝ := ‖resRho ρ‖ ^ 2 / (12 * (riemannZeta 3).re)
    refine ⟨c, by positivity, ?_⟩
    exact farey_multi_zero_log_lower_bound (m := 1) (fun _ => ρ.im)
      (fun i j _ => Subsingleton.elim i j)
      (fun _ => by rwa [hρ_eq])
      (fun _ => by rwa [hρ_eq])
      (by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hρ_eq]
          dsimp only [c]
          have hpos_d : 0 < (riemannZeta 3).re := hz3_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith)

end CasuCasu.ZetaExplicitZero
