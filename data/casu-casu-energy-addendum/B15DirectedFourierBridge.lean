import Mathlib
import B15SignedSmoothing
import FareyA11MellinObstruction
import ClassicalMertensDVP

/-!
# B15DirectedFourierBridge — Directed Fourier Inversion & Exact Formula (B15.20)

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15SignedSmoothing` + `FareyA11MellinObstruction`
+ `ClassicalMertensDVP`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 `HybridB4` / `PTATGHybrid` / `grh-compact` imports,
0 `RiemannHypothesis`, 0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 custom axioms).

Formalizes:
1. `logKernel t = elemKStar (exp t)`, `logKernelSmooth δ t = ∫ u, triKernel δ u * logKernel (t - u)`,
   `fejerFactor δ ω`, `kernelFourier ω` (with the exact continuous removable value
   `kernelFourier 0 = -(log (5 / 4)) ^ 2 = lim_{s → 0} ζ(1 + s) * mellinElemW s`), and
   `moebiusPoly H ω = ∑_{d ∈ [1, H]} (μ(d) / d) * exp(i ω log d)`.
2. `logKernel_integrable`, `logKernel_fourier` (via `σ ↓ 0` dominated convergence from
   `∫ logKernel(t) e^{(σ - iω)t} dt = ζ(1 + σ - iω) * mellinElemW (σ - iω)`).
3. `kernelFourier_continuous` and `norm_kernelFourier_le` (uniformly `≤ 16` via
   `ClassicalMertensDVP.riemannZeta_EM_bound`).
4. `logKernelSmooth_integrable`, `logKernelSmooth_continuous`, `logKernelSmooth_fourier_eq`,
   `kernelFourier_mul_fejer_integrable`.
5. `logKernelSmooth_inversion` (via Mathlib `Continuous.fourierInv_fourier_eq`).
6. `neg_elemTSmooth_eq_directed_fourier` (exact formula B15.20 for `0 < δ ≤ 1/4`, `X ≥ 3`).
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology FourierTransform
open Finset Real MeasureTheory Set Filter Complex

set_option autoImplicit false

namespace CasuCasu.B15DirectedFourierBridge

open CasuCasu.B15SignedSmoothing
open CasuCasu.EnergyToA11
open CasuCasu.FareyA11MellinObstruction
open CasuCasu.ClassicalMertensDVP
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge
open RH.A11.Elem RH.A11.Dirichlet RH.A11.Arith

/-! ## Definitions -/

/-- Logarithmic-variable A11 bilinear kernel `k(t) = K_*(e^t)`. -/
noncomputable def logKernel (t : ℝ) : ℝ :=
  elemKStar (Real.exp t)

/-- Fejér-smoothed logarithmic kernel `k_δ(t) = (triKernel δ * logKernel)(t)`. -/
noncomputable def logKernelSmooth (δ t : ℝ) : ℝ :=
  ∫ u : ℝ, triKernel δ u * logKernel (t - u)

/-- Exact Fejér spectral factor `Φ_δ(ω) = (sin(δω/2) / (δω/2))^2` (with value `1` at `ω = 0`). -/
noncomputable def fejerFactor (δ ω : ℝ) : ℂ :=
  if ω = 0 then 1 else ((Real.sin (δ * ω / 2) / (δ * ω / 2) : ℝ) : ℂ) ^ 2

/-- Fourier transform of `logKernel`: `k̂(ω) = ζ(1 - iω) * M_{W_*}(-iω)` for `ω ≠ 0`,
with exact continuous removable value `-(log (5 / 4))^2` at `ω = 0`. -/
noncomputable def kernelFourier (ω : ℝ) : ℂ :=
  if ω = 0 then -(Real.log (5 / 4) : ℂ) ^ 2
  else riemannZeta (1 - (ω : ℂ) * Complex.I) * mellinElemW (-(ω : ℂ) * Complex.I)

/-- Directed Möbius Dirichlet polynomial `P_H(ω) = ∑_{d=1}^H (μ(d)/d) e^{iω log d}`. -/
noncomputable def moebiusPoly (H : ℕ) (ω : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H,
    (((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((ω : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I)

/-! ## Basic properties and integrability of `logKernel` -/

/-- Support cutoff: `logKernel t = 0` for all `t ≥ log (15 / 8)`. -/
theorem logKernel_eq_zero_of_ge {t : ℝ} (ht : Real.log (15 / 8) ≤ t) :
    logKernel t = 0 := by
  unfold logKernel elemKStar
  apply Finset.sum_eq_zero
  intro m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have het : (15 : ℝ) / 8 ≤ Real.exp t := by
    calc (15 : ℝ) / 8 = Real.exp (Real.log (15 / 8)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have hge : (15 : ℝ) / 8 ≤ (m : ℝ) * Real.exp t := by nlinarith
  unfold elemWStar
  rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2]), zero_div]

/-- Pointwise bound `|logKernel t| ≤ (3/2) * exp t` for `t < log (15/8)` and `0` otherwise. -/
theorem logKernel_abs_le (t : ℝ) :
    |logKernel t| ≤ if t < Real.log (15 / 8) then (3 / 2) * Real.exp t else 0 := by
  by_cases ht : t < Real.log (15 / 8)
  · rw [ite_eq_left ht]
    exact elemKStar_abs_le_three_halves_mul (Real.exp_pos t)
  · rw [ite_eq_right ht, logKernel_eq_zero_of_ge (not_lt.mp ht), abs_zero]

/-- Series representation `logKernel t = ∑' n, elemW ((n + 1) * exp t) / (n + 1)`. -/
private lemma logKernel_eq_tsum (t : ℝ) :
    logKernel t = ∑' n : ℕ, elemW (((n + 1 : ℕ) : ℝ) * Real.exp t) / ((n + 1 : ℕ) : ℝ) := by
  set y : ℝ := Real.exp t
  have hy : 0 < y := Real.exp_pos t
  let g : ℕ → ℝ := fun n => elemW (((n + 1 : ℕ) : ℝ) * y) / ((n + 1 : ℕ) : ℝ)
  have hfin : (∑' n : ℕ, g n) = ∑ n ∈ Finset.range ⌊((15 : ℝ) / 8) / y⌋₊, g n := by
    refine tsum_eq_sum fun n hn => ?_
    have hge : ⌊((15 : ℝ) / 8) / y⌋₊ ≤ n := by simpa [Finset.mem_range] using hn
    have hgt : ((15 : ℝ) / 8) / y < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (by omega : ⌊((15 : ℝ) / 8) / y⌋₊ + 1 ≤ n + 1))
    have hnot : ((n + 1 : ℕ) : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := by
      intro hmem
      have h1 : (15 : ℝ) / 8 < ((n + 1 : ℕ) : ℝ) * y := (div_lt_iff₀ hy).mp hgt
      unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]
    dsimp only [g]; rw [elemW_eq_zero_of_not_mem hnot, zero_div]
  change elemKStar y = ∑' n : ℕ, g n
  rw [hfin]
  unfold elemKStar
  refine Finset.sum_nbij' (fun k => k - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
  · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
  · intro _ _; omega
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [g]; rw [show k - 1 + 1 = k by omega, elemWStar_eq_elemW]

/-- Borel measurability of `logKernel`. -/
theorem logKernel_measurable : Measurable logKernel := by
  let S : ℕ → ℝ → ℝ := fun N t =>
    ∑ n ∈ Finset.range N, elemW (((n + 1 : ℕ) : ℝ) * Real.exp t) / ((n + 1 : ℕ) : ℝ)
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N =>
    Finset.measurable_sum _ fun n _ =>
      (elemW_measurable.comp (measurable_const.mul Real.continuous_exp.measurable)).div_const _
  have htend : ∀ t : ℝ, Tendsto (fun N : ℕ => S N t) atTop (𝓝 (logKernel t)) := by
    intro t
    refine tendsto_atTop_of_eventually_const (i₀ := ⌊((15 : ℝ) / 8) / Real.exp t⌋₊) fun N hN => ?_
    rw [logKernel_eq_tsum]
    symm
    refine tsum_eq_sum fun n hn => ?_
    have hge : ⌊((15 : ℝ) / 8) / Real.exp t⌋₊ ≤ n :=
      le_trans hN (by simpa [Finset.mem_range] using hn)
    have hgt : ((15 : ℝ) / 8) / Real.exp t < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (by omega : ⌊((15 : ℝ) / 8) / Real.exp t⌋₊ + 1 ≤ n + 1))
    have hnot : ((n + 1 : ℕ) : ℝ) * Real.exp t ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := by
      intro hmem
      have h1 : (15 : ℝ) / 8 < ((n + 1 : ℕ) : ℝ) * Real.exp t := (div_lt_iff₀ (Real.exp_pos t)).mp hgt
      unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]
    rw [elemW_eq_zero_of_not_mem hnot, zero_div]
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

/-- Helper: `t ↦ (Set.Iio (log (15 / 8))).indicator (fun t => c * exp t) t` is integrable. -/
private lemma integrable_Iio_mul_exp (c : ℝ) :
    Integrable ((Set.Iio (Real.log (15 / 8))).indicator (fun t : ℝ => c * Real.exp t)) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp t) (Set.Iic (Real.log (15 / 8))) volume := by
    simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) (Real.log (15 / 8))
  have h2 : IntegrableOn (fun t : ℝ => c * Real.exp t) (Set.Iio (Real.log (15 / 8))) volume :=
    (h1.mono_set Set.Iio_subset_Iic_self).const_mul c
  exact h2.integrable_indicator measurableSet_Iio

/-- `L¹(ℝ)` integrability of `logKernel`. -/
theorem logKernel_integrable : Integrable logKernel volume := by
  refine Integrable.mono' (integrable_Iio_mul_exp (3 / 2)) logKernel_measurable.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  simpa [Set.indicator_apply, Set.mem_Iio] using logKernel_abs_le t

/-! ## Exact Fourier transform of `logKernel` -/

/-- Helper: `∫_a^b exp(s * t) dt = (exp(s * b) - exp(s * a)) / s` for `a ≤ b`, `s ≠ 0`. -/
private lemma integral_Ico_exp_mul {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hs : s ≠ 0) :
    (∫ t in Set.Ico a b, Complex.exp (s * (t : ℂ))) =
      (Complex.exp (s * (b : ℂ)) - Complex.exp (s * (a : ℂ))) / s := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (s * (x : ℂ)) / s)
      (Complex.exp (s * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul s
    have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const s
    refine h2.congr_deriv ?_
    field_simp [hs]
  have hcont : Continuous (fun t : ℝ => Complex.exp (s * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  ring

/-- Helper: exact Fourier-Laplace transform of a single term `elemW (m * exp t) * exp(s * t)`. -/
private lemma integral_elemW_exp_mul_exp {m : ℝ} (hm : 0 < m) {s : ℂ} (hs : s ≠ 0) :
    ∫ t : ℝ, (elemW (m * Real.exp t) : ℂ) * Complex.exp (s * (t : ℂ)) =
      (m : ℂ) ^ (-s) * mellinElemW s := by
  set a : ℝ := Real.log (RH.A11.Elem.eA / m)
  set b : ℝ := Real.log (RH.A11.Elem.eB / m)
  set c : ℝ := Real.log (RH.A11.Elem.eC / m)
  have hab : a ≤ b := Real.log_le_log (div_pos eA_pos hm)
    (div_le_div_of_nonneg_right elem_order.2.1.le hm.le)
  have hbc : b ≤ c := Real.log_le_log (div_pos eB_pos hm)
    (div_le_div_of_nonneg_right elem_order.2.2.1.le hm.le)
  have hiff : ∀ p q : ℝ, 0 < p → 0 < q → ∀ t : ℝ,
      m * Real.exp t ∈ Set.Ico p q ↔ t ∈ Set.Ico (Real.log (p / m)) (Real.log (q / m)) := by
    intro p q hp hq t
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.log_le_iff_le_exp (div_pos hp hm)).mpr ((div_le_iff₀ hm).mpr (by linarith)),
             (Real.lt_log_iff_exp_lt (div_pos hq hm)).mpr ((lt_div_iff₀ hm).mpr (by linarith))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [(div_le_iff₀ hm).mp ((Real.log_le_iff_le_exp (div_pos hp hm)).mp h1)],
             by linarith [(lt_div_iff₀ hm).mp ((Real.lt_log_iff_exp_lt (div_pos hq hm)).mp h2)]⟩
  have hrew : (fun t : ℝ => (elemW (m * Real.exp t) : ℂ) * Complex.exp (s * (t : ℂ))) =
      fun t : ℝ =>
        (Set.Ico a b).indicator (fun x => Complex.exp (s * (x : ℂ))) t -
        (Set.Ico b c).indicator (fun x => Complex.exp (s * (x : ℂ))) t := by
    funext t
    unfold elemW
    have hm1 := hiff RH.A11.Elem.eA RH.A11.Elem.eB eA_pos eB_pos t
    have hm2 := hiff RH.A11.Elem.eB RH.A11.Elem.eC eB_pos eC_pos t
    by_cases h1 : m * Real.exp t ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eB
    · have h2 : m * Real.exp t ∉ Set.Ico RH.A11.Elem.eB RH.A11.Elem.eC := fun h => not_lt_of_ge h.1 h1.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (hm1.mp h1 : t ∈ Set.Ico a b),
          Set.indicator_of_notMem (mt hm2.mpr h2 : t ∉ Set.Ico b c)]; simp
    · by_cases h2 : m * Real.exp t ∈ Set.Ico RH.A11.Elem.eB RH.A11.Elem.eC
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem (mt hm1.mpr h1 : t ∉ Set.Ico a b),
            Set.indicator_of_mem (hm2.mp h2 : t ∈ Set.Ico b c)]; simp
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (mt hm1.mpr h1 : t ∉ Set.Ico a b),
            Set.indicator_of_notMem (mt hm2.mpr h2 : t ∉ Set.Ico b c)]; simp
  have hint_seg : ∀ {p q : ℝ},
      Integrable ((Set.Ico p q).indicator (fun x : ℝ => Complex.exp (s * (x : ℂ)))) volume := by
    intro p q
    have hcont : Continuous (fun x : ℝ => Complex.exp (s * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hIco : IntegrableOn (fun x : ℝ => Complex.exp (s * (x : ℂ))) (Set.Ico p q) volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
    exact hIco.integrable_indicator measurableSet_Ico
  rw [hrew, MeasureTheory.integral_sub hint_seg hint_seg,
      MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.integral_indicator measurableSet_Ico,
      integral_Ico_exp_mul hab hs, integral_Ico_exp_mul hbc hs]
  have hexp_log : ∀ {r : ℝ}, 0 < r →
      Complex.exp (s * (Real.log (r / m) : ℂ)) = (m : ℂ) ^ (-s) * (r : ℂ) ^ s := by
    intro r hr
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Real.log_div hr.ne' hm.ne', Complex.ofReal_sub, mul_sub, Complex.exp_sub,
        Complex.ofReal_log hr.le, Complex.ofReal_log hm.le,
        div_eq_mul_inv, ← Complex.exp_neg,
        show s * Complex.log (r : ℂ) = Complex.log (r : ℂ) * s by ring,
        show -(s * Complex.log (m : ℂ)) = Complex.log (m : ℂ) * (-s) by ring,
        ← Complex.cpow_def_of_ne_zero hr_ne,
        ← Complex.cpow_def_of_ne_zero hm_ne, mul_comm]
  rw [hexp_log eA_pos, hexp_log eB_pos, hexp_log eC_pos]
  unfold mellinElemW
  field_simp [hs]; ring

/-- Shifted Laplace-Fourier identity for `σ > 0` where the Dirichlet series converges absolutely. -/
private lemma logKernel_fourier_shift {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    ∫ t : ℝ, (logKernel t : ℂ) * Complex.exp (((σ : ℂ) - (ω : ℂ) * Complex.I) * (t : ℂ)) =
      riemannZeta (1 + ((σ : ℂ) - (ω : ℂ) * Complex.I)) *
        mellinElemW ((σ : ℂ) - (ω : ℂ) * Complex.I) := by
  set s : ℂ := (σ : ℂ) - (ω : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; linarith
  let g : ℕ → ℝ → ℂ := fun n t =>
    (1 / ((n + 1 : ℕ) : ℂ)) * (elemW (((n + 1 : ℕ) : ℝ) * Real.exp t) : ℂ) *
      Complex.exp (s * (t : ℂ))
  have hpt : ∀ t : ℝ, (logKernel t : ℂ) * Complex.exp (s * (t : ℂ)) = ∑' n : ℕ, g n t := by
    intro t
    have hsum_real : Summable (fun n : ℕ => elemW (((n + 1 : ℕ) : ℝ) * Real.exp t) / ((n + 1 : ℕ) : ℝ)) := by
      refine summable_of_ne_finset_zero (s := Finset.range ⌊((15 : ℝ) / 8) / Real.exp t⌋₊) fun n hn => ?_
      have hge : ⌊((15 : ℝ) / 8) / Real.exp t⌋₊ ≤ n := by simpa [Finset.mem_range] using hn
      have hgt : ((15 : ℝ) / 8) / Real.exp t < ((n + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (by omega : ⌊((15 : ℝ) / 8) / Real.exp t⌋₊ + 1 ≤ n + 1))
      have hnot : ((n + 1 : ℕ) : ℝ) * Real.exp t ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := by
        intro hmem
        have h1 : (15 : ℝ) / 8 < ((n + 1 : ℕ) : ℝ) * Real.exp t := (div_lt_iff₀ (Real.exp_pos t)).mp hgt
        unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]
      rw [elemW_eq_zero_of_not_mem hnot, zero_div]
    rw [logKernel_eq_tsum, Complex.ofReal_tsum, ← tsum_mul_right]
    congr 1; funext n; dsimp only [g]; push_cast; ring
  have hmeas_g : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := fun n =>
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (elemW_measurable.comp (measurable_const.mul Real.continuous_exp.measurable)))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))
      |>.aestronglyMeasurable
  let K : ℝ := RH.A11.Elem.eC ^ σ * Real.log (25 / 16)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg eC_pos.le _) (Real.log_nonneg (by norm_num))
  have hint_norm : ∀ n : ℕ,
      (∫⁻ t : ℝ, ‖g n t‖ₑ) ≤ ENNReal.ofReal (K * ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ))) := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
    set a : ℝ := Real.log (RH.A11.Elem.eA / m)
    set c : ℝ := Real.log (RH.A11.Elem.eC / m)
    set B : ℝ := (1 / m) * (RH.A11.Elem.eC / m) ^ σ
    have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg zero_le_one hm_pos.le)
      (Real.rpow_nonneg (div_pos eC_pos hm_pos).le _)
    have hbd : ∀ t : ℝ, ‖g n t‖ ≤ (Set.Ico a c).indicator (fun _ => B) t := by
      intro t
      dsimp only [g]
      by_cases hm : t ∈ Set.Ico a c
      · rw [Set.indicator_of_mem hm]
        have hmt_lt : m * Real.exp t < RH.A11.Elem.eC := by
          have := (Real.lt_log_iff_exp_lt (div_pos eC_pos hm_pos)).mp hm.2
          linarith [(lt_div_iff₀ hm_pos).mp this]
        have het_le : Real.exp t ≤ RH.A11.Elem.eC / m := (le_div_iff₀ hm_pos).mpr (by linarith)
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (s * (t : ℂ)).re = t * σ by simp [s]; ring, Real.exp_mul]
        have hpow : (Real.exp t) ^ σ ≤ (RH.A11.Elem.eC / m) ^ σ :=
          Real.rpow_le_rpow (Real.exp_pos t).le het_le hσ.le
        have hw : |elemW (m * Real.exp t)| ≤ 1 := elemW_abs_le_one _
        calc (1 / m) * |elemW (m * Real.exp t)| * (Real.exp t) ^ σ
            ≤ (1 / m) * 1 * (RH.A11.Elem.eC / m) ^ σ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hpow
                (Real.rpow_nonneg (Real.exp_pos t).le _) (by positivity)
          _ = B := by dsimp only [B]; ring
      · rw [Set.indicator_of_notMem hm]
        have hnot : m * Real.exp t ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := by
          intro hmem
          apply hm
          exact ⟨(Real.log_le_iff_le_exp (div_pos eA_pos hm_pos)).mpr ((div_le_iff₀ hm_pos).mpr (by linarith [hmem.1])),
                 (Real.lt_log_iff_exp_lt (div_pos eC_pos hm_pos)).mpr ((lt_div_iff₀ hm_pos).mpr (by linarith [hmem.2]))⟩
        rw [elemW_eq_zero_of_not_mem hnot]; simp
    calc ∫⁻ t : ℝ, ‖g n t‖ₑ
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((Set.Ico a c).indicator (fun _ => B) t) :=
          lintegral_mono fun t => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd t)
      _ = ENNReal.ofReal B * volume (Set.Ico a c) := by
          have : (fun t => ENNReal.ofReal ((Set.Ico a c).indicator (fun _ => B) t)) =
              (Set.Ico a c).indicator (fun _ => ENNReal.ofReal B) := by
            ext t; by_cases hm : t ∈ Set.Ico a c <;> simp [hm]
          rw [this, lintegral_indicator measurableSet_Ico, setLIntegral_const]
      _ = ENNReal.ofReal (K * m ^ (-(1 + σ))) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul hB_nn]
          congr 1
          have hlen : c - a = Real.log (25 / 16) := by
            dsimp only [a, c]
            rw [← Real.log_div (div_pos eC_pos hm_pos).ne' (div_pos eA_pos hm_pos).ne']
            congr 1; unfold RH.A11.Elem.eA RH.A11.Elem.eC; field_simp [hm_pos.ne']; norm_num
          have hdiv : (RH.A11.Elem.eC / m) ^ σ = RH.A11.Elem.eC ^ σ * m ^ (-σ) := by
            rw [Real.div_rpow eC_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
          have hmp : (1 / m) * m ^ (-σ) = m ^ (-(1 + σ)) := by
            rw [one_div, ← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]; congr 1; ring
          rw [hlen]; dsimp only [B, K]; rw [hdiv]
          calc (1 / m) * (RH.A11.Elem.eC ^ σ * m ^ (-σ)) * Real.log (25 / 16)
              = RH.A11.Elem.eC ^ σ * Real.log (25 / 16) * ((1 / m) * m ^ (-σ)) := by ring
            _ = _ := by rw [hmp]
  have hsum_fin : (∑' n : ℕ, ∫⁻ t : ℝ, ‖g n t‖ₑ) ≠ ⊤ := by
    have hsumR : Summable (fun n : ℕ => K * ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ))) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + σ)) :=
        Real.summable_one_div_nat_rpow.mpr (by linarith)
      refine ((h1.comp_injective Nat.succ_injective).congr fun n => ?_).mul_left K
      simp only [Function.comp_apply, Nat.succ_eq_add_one, one_div,
        Real.rpow_neg (Nat.cast_nonneg _)]
    have hle := ENNReal.tsum_le_tsum hint_norm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumR] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  simp_rw [hpt]
  rw [MeasureTheory.integral_tsum hmeas_g hsum_fin]
  have hterm : ∀ n : ℕ, (∫ t : ℝ, g n t) =
      (1 / ((n + 1 : ℕ) : ℂ) ^ (1 + s)) * mellinElemW s := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hpull : (∫ t : ℝ, g n t) =
        (1 / (m : ℂ)) * ∫ t : ℝ, (elemW (m * Real.exp t) : ℂ) * Complex.exp (s * (t : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext t; dsimp only [g, m]; push_cast; ring
    rw [hpull, integral_elemW_exp_mul_exp hm_pos hs_ne]
    have hpow : (1 / (m : ℂ)) * (m : ℂ) ^ (-s) = 1 / (m : ℂ) ^ (1 + s) := by
      rw [Complex.cpow_add _ _ hm_ne, Complex.cpow_one, Complex.cpow_neg]
      field_simp [hm_ne]
    rw [← mul_assoc, hpow]; simp [m]
  simp_rw [hterm, tsum_mul_right]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [hs_re]; linarith)]
  congr 1; refine tsum_congr fun n => ?_; push_cast; rfl

/-- Exact removable limit at `s = 0`:
`ζ(1 + s) * mellinElemW s → -(log (5 / 4))^2` as `s → 0`, `s ≠ 0`. -/
private lemma tendsto_zeta_mul_mellinElemW_zero :
    Tendsto (fun s : ℂ => riemannZeta (1 + s) * mellinElemW s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(Real.log (5 / 4) : ℂ) ^ 2)) := by
  have h1 : Tendsto (fun s : ℂ => s * riemannZeta (1 + s)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hshift : Tendsto (fun s : ℂ => 1 + s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h : Tendsto (fun s : ℂ => 1 + s) (𝓝 (0 : ℂ)) (𝓝 (1 + 0)) :=
            continuousAt_const.add continuousAt_id
          simpa using h.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_compl_singleton_iff] at hs ⊢
      intro h; apply hs; linear_combination h
    have hres := riemannZeta_residue_one.comp hshift
    refine hres.congr fun s => ?_
    simp [Function.comp_apply]
  have h2 : Tendsto (fun s : ℂ => -((RH.A11.Elem.eA : ℂ) ^ s)) (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun s : ℂ => -((RH.A11.Elem.eA : ℂ) ^ s)) 0 :=
      (continuousAt_const_cpow (by exact_mod_cast eA_pos.ne')).neg
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℂ => (1 - ((5 / 4 : ℂ)) ^ s) / s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(Real.log (5 / 4) : ℂ))) := by
    have hd : HasDerivAt (fun s : ℂ => 1 - ((5 / 4 : ℂ)) ^ s) (-(Real.log (5 / 4) : ℂ)) 0 := by
      have hcp := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (by norm_num : (5 / 4 : ℂ) ≠ 0))
      have hlog : Complex.log (5 / 4 : ℂ) = (Real.log (5 / 4) : ℂ) := by
        rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num,
            ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      simpa [hlog] using hcp.const_sub 1
    simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, inv_mul_eq_div] using
      hd.tendsto_slope_zero
  have hprod : Tendsto
      (fun s : ℂ => (s * riemannZeta (1 + s)) * (-((RH.A11.Elem.eA : ℂ) ^ s)) *
        ((1 - ((5 / 4 : ℂ)) ^ s) / s) ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 * (-1) * (-(Real.log (5 / 4) : ℂ)) ^ 2)) :=
    (h1.mul h2).mul (h3.pow 2)
  have hlim : (1 : ℂ) * (-1) * (-(Real.log (5 / 4) : ℂ)) ^ 2 = -(Real.log (5 / 4) : ℂ) ^ 2 := by
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mellinElemW_factor hs]
  field_simp [hs]

/-- Exact Fourier transform of `logKernel` on all of `ℝ` (including `ω = 0`). -/
theorem logKernel_fourier (ω : ℝ) :
    ∫ t : ℝ, (logKernel t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) =
      kernelFourier ω := by
  let F : ℝ → ℝ → ℂ := fun σ t =>
    (logKernel t : ℂ) * Complex.exp (((σ : ℂ) - (ω : ℂ) * Complex.I) * (t : ℂ))
  have hlhs : Tendsto (fun σ : ℝ => ∫ t : ℝ, F σ t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t : ℝ, (logKernel t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := (Set.Iio (Real.log (15 / 8))).indicator (fun t : ℝ => (45 / 16 : ℝ) * Real.exp t))
      ?_ ?_ (integrable_Iio_mul_exp (45 / 16)) ?_
    · refine Filter.Eventually.of_forall fun σ => ?_
      exact (Complex.continuous_ofReal.measurable.comp logKernel_measurable).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))
        |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with σ hσ
      filter_upwards with t
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (((σ : ℂ) - (ω : ℂ) * Complex.I) * (t : ℂ)).re = σ * t by simp]
      by_cases ht : t < Real.log (15 / 8)
      · rw [Set.indicator_apply, ite_eq_left (Set.mem_Iio.mpr ht)]
        have hk : |logKernel t| ≤ (3 / 2) * Real.exp t := by
          simpa [ht] using logKernel_abs_le t
        have heσ : Real.exp (σ * t) ≤ 15 / 8 := by
          by_cases ht0 : t ≤ 0
          · calc Real.exp (σ * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [hσ.1])
              _ = 1 := Real.exp_zero
              _ ≤ 15 / 8 := by norm_num
          · push Not at ht0
            calc Real.exp (σ * t) ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith [hσ.2])
              _ ≤ Real.exp (Real.log (15 / 8)) := Real.exp_le_exp.mpr ht.le
              _ = 15 / 8 := Real.exp_log (by norm_num)
        calc |logKernel t| * Real.exp (σ * t)
            ≤ ((3 / 2) * Real.exp t) * (15 / 8) :=
              mul_le_mul hk heσ (Real.exp_pos _).le (by positivity)
          _ = (45 / 16) * Real.exp t := by ring
      · rw [Set.indicator_apply, ite_eq_right (show t ∉ Set.Iio (Real.log (15 / 8)) from ht),
            logKernel_eq_zero_of_ge (not_lt.mp ht), abs_zero, zero_mul]
    · filter_upwards with t
      have hcont : Continuous (fun σ : ℝ => F σ t) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.sub continuous_const).mul continuous_const)))
      have heq : F 0 t = (logKernel t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) := by
        dsimp only [F]; congr 2; push_cast; ring
      rw [← heq]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto
      (fun σ : ℝ => riemannZeta (1 + ((σ : ℂ) - (ω : ℂ) * Complex.I)) *
        mellinElemW ((σ : ℂ) - (ω : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (kernelFourier ω)) := by
    by_cases hω : ω = 0
    · subst hω
      simp only [kernelFourier, ite_true, Complex.ofReal_zero, zero_mul, sub_zero]
      have hcast : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [Set.mem_compl_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hσ).ne'
      exact tendsto_zeta_mul_mellinElemW_zero.comp hcast
    · simp only [kernelFourier, ite_eq_right hω]
      set s₀ : ℂ := -(ω : ℂ) * Complex.I
      have hs₀_ne : s₀ ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hω)) Complex.I_ne_zero
      have h1s₀_ne : 1 + s₀ ≠ 1 := fun h => hs₀_ne (by linear_combination h)
      have hζ_cont : ContinuousAt (fun s : ℂ => riemannZeta (1 + s)) s₀ :=
        (differentiableAt_riemannZeta h1s₀_ne).continuousAt.comp (continuousAt_const.add continuousAt_id)
      have hM_cont : ContinuousAt mellinElemW s₀ := by
        unfold mellinElemW
        have hcp : ∀ {r : ℝ}, 0 < r → ContinuousAt (fun s : ℂ => (r : ℂ) ^ s) s₀ := fun hr =>
          continuousAt_const_cpow (by exact_mod_cast hr.ne')
        exact (((continuousAt_const.mul (hcp eB_pos)).sub (hcp eA_pos)).sub (hcp eC_pos)).div
          continuousAt_id hs₀_ne
      have hmap : Tendsto (fun σ : ℝ => (σ : ℂ) - (ω : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 s₀) := by
        have hc : Continuous (fun σ : ℝ => (σ : ℂ) - (ω : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.sub continuous_const
        have h0 : ((0 : ℝ) : ℂ) - (ω : ℂ) * Complex.I = s₀ := by dsimp only [s₀]; push_cast; ring
        rw [← h0]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have heq1 : 1 - (ω : ℂ) * Complex.I = 1 + s₀ := by dsimp only [s₀]; ring
      rw [heq1]
      exact (hζ_cont.mul hM_cont).tendsto.comp hmap
  have hev : (fun σ : ℝ => ∫ t : ℝ, F σ t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ => riemannZeta (1 + ((σ : ℂ) - (ω : ℂ) * Complex.I)) *
        mellinElemW ((σ : ℂ) - (ω : ℂ) * Complex.I)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact logKernel_fourier_shift hσ ω
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)

/-! ## Continuity and uniform bound of `kernelFourier` -/

/-- Continuity of `kernelFourier` on all of `ℝ` (including at `ω = 0`). -/
theorem kernelFourier_continuous : Continuous kernelFourier := by
  rw [continuous_iff_continuousAt]
  intro ω₀
  by_cases hω₀ : ω₀ = 0
  · subst hω₀
    rw [ContinuousAt, show kernelFourier 0 = -(Real.log (5 / 4) : ℂ) ^ 2 by simp [kernelFourier]]
    rw [tendsto_iff_eventually]
    intro p hp
    have hmap : Tendsto (fun ω : ℝ => -(ω : ℂ) * Complex.I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : Continuous (fun ω : ℝ => -(ω : ℂ) * Complex.I) :=
            (Complex.continuous_ofReal.neg).mul continuous_const
          simpa using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [Set.mem_compl_singleton_iff] at hω ⊢
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hω)) Complex.I_ne_zero
    have hlim := tendsto_zeta_mul_mellinElemW_zero.comp hmap
    have hev_ne : ∀ᶠ ω : ℝ in 𝓝[≠] (0 : ℝ), p (kernelFourier ω) := by
      filter_upwards [hlim.eventually hp, self_mem_nhdsWithin] with ω hωp hωne
      have hne : ω ≠ 0 := Set.mem_compl_singleton_iff.mp hωne
      simpa [kernelFourier, ite_eq_right hne, sub_eq_add_neg, neg_mul] using hωp
    have h0 : p (-(Real.log (5 / 4) : ℂ) ^ 2) := mem_of_mem_nhds hp
    rw [eventually_nhdsWithin_iff] at hev_ne
    filter_upwards [hev_ne] with ω hω
    by_cases h : ω = 0
    · subst h; simpa [kernelFourier] using h0
    · exact hω h
  · have hcont_expr : ContinuousAt
        (fun ω : ℝ => riemannZeta (1 - (ω : ℂ) * Complex.I) * mellinElemW (-(ω : ℂ) * Complex.I)) ω₀ := by
      set s₀ : ℂ := -(ω₀ : ℂ) * Complex.I
      have hs₀_ne : s₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hω₀)) Complex.I_ne_zero
      have h1_ne : 1 - (ω₀ : ℂ) * Complex.I ≠ 1 := by
        intro h; apply hs₀_ne; dsimp only [s₀]; linear_combination h
      have hζ : ContinuousAt (fun ω : ℝ => riemannZeta (1 - (ω : ℂ) * Complex.I)) ω₀ :=
        ContinuousAt.comp (g := riemannZeta) (f := fun ω : ℝ => 1 - (ω : ℂ) * Complex.I)
          (differentiableAt_riemannZeta h1_ne).continuousAt
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hM : ContinuousAt (fun ω : ℝ => mellinElemW (-(ω : ℂ) * Complex.I)) ω₀ := by
        have hMc : ContinuousAt mellinElemW s₀ := by
          unfold mellinElemW
          have hcp : ∀ {r : ℝ}, 0 < r → ContinuousAt (fun s : ℂ => (r : ℂ) ^ s) s₀ := fun hr =>
            continuousAt_const_cpow (by exact_mod_cast hr.ne')
          exact (((continuousAt_const.mul (hcp eB_pos)).sub (hcp eA_pos)).sub (hcp eC_pos)).div
            continuousAt_id hs₀_ne
        exact ContinuousAt.comp (g := mellinElemW) (f := fun ω : ℝ => -(ω : ℂ) * Complex.I)
          hMc (Complex.continuous_ofReal.neg.mul continuous_const).continuousAt
      exact hζ.mul hM
    refine hcont_expr.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hω₀] with ω hω
    simp [kernelFourier, ite_eq_right hω]

/-- Helper: `‖1 - exp(i * θ)‖ ≤ |θ|` for all `θ : ℝ`. -/
private lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hfac : (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) =
      -Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hneg : -(((θ / 2 : ℝ) : ℂ) * Complex.I) = -((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [hneg] at h2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsin_eq : 2 * Complex.I * ((Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      have hcalc : ∀ w : ℂ, 2 * Complex.I * (w * Complex.I / 2) = -w := fun w => by
        linear_combination w * Complex.I_sq
      rw [hcalc]; ring
    rw [hsin_eq]
    calc (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)
        = (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)) -
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by rw [h1, h2]
      _ = -Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hfac, norm_mul, norm_neg, Complex.norm_exp, show (((θ / 2 : ℝ) : ℂ) * Complex.I).re = 0 by simp,
      Real.exp_zero, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

/-- Uniform global bound `‖kernelFourier ω‖ ≤ 16` via `ClassicalMertensDVP.riemannZeta_EM_bound`. -/
theorem norm_kernelFourier_le (ω : ℝ) : ‖kernelFourier ω‖ ≤ 16 := by
  by_cases hω : ω = 0
  · subst hω
    simp only [kernelFourier, ite_true, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hlog_nn : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
    have hlog_le : Real.log (5 / 4) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    rw [abs_of_nonneg hlog_nn]; nlinarith
  · simp only [kernelFourier, ite_eq_right hω]
    rw [norm_mul]
    set s : ℂ := -(ω : ℂ) * Complex.I
    have h1s_re : (1 + s).re = 1 := by simp [s]
    have h1s_ne : 1 + s ≠ 1 := fun h => by
      have : s = 0 := by linear_combination h
      have := congrArg Complex.im this; simp [s] at this; exact hω this
    have hζ_eq : 1 - (ω : ℂ) * Complex.I = 1 + s := by dsimp only [s]; ring
    rw [hζ_eq]
    have hζ_bd : ‖riemannZeta (1 + s)‖ ≤ 1 / |ω| + 2 + |ω| := by
      have hem := riemannZeta_EM_bound (s := 1 + s) (by rw [h1s_re]; norm_num) h1s_ne
      rw [h1s_re, div_one] at hem
      have hnorm_s : ‖(1 + s) - 1‖ = |ω| := by simp [s]
      have hnorm_1s : ‖1 + s‖ ≤ 1 + |ω| :=
        (norm_add_le 1 s).trans (by simp [s])
      rw [hnorm_s] at hem
      calc ‖riemannZeta (1 + s)‖ ≤ ‖1 + s‖ / |ω| + ‖1 + s‖ := hem
        _ ≤ (1 + |ω|) / |ω| + (1 + |ω|) :=
            add_le_add (div_le_div_of_nonneg_right hnorm_1s (abs_nonneg ω)) hnorm_1s
        _ = 1 / |ω| + 2 + |ω| := by field_simp [abs_ne_zero.mpr hω]; ring
    have hs_ne : s ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp [s] at this; exact hω this
    have hM_eq : ‖mellinElemW s‖ = ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω| := by
      rw [mellinElemW_factor hs_ne, norm_mul, norm_neg, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos eA_pos, show s.re = 0 by simp [s],
          Real.rpow_zero, show ‖s‖ = |ω| by simp [s], norm_pow]
      ring
    rw [hM_eq]
    by_cases hbig : 1 ≤ |ω|
    · have h2 : ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ≤ 2 := by
        have hcp : ‖((5 / 4 : ℂ)) ^ s‖ = 1 := by
          rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num,
              Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), show s.re = 0 by simp [s],
              Real.rpow_zero]
        have htri := norm_sub_le (1 : ℂ) (((5 / 4 : ℂ)) ^ s)
        rw [norm_one, hcp] at htri; linarith
      have hM_le : ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω| ≤ 4 / |ω| :=
        div_le_div_of_nonneg_right (by nlinarith [norm_nonneg ((1 : ℂ) - ((5 / 4 : ℂ)) ^ s)]) (abs_nonneg ω)
      have hpos : 0 < |ω| := abs_pos.mpr hω
      calc ‖riemannZeta (1 + s)‖ * (‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω|)
          ≤ (1 / |ω| + 2 + |ω|) * (4 / |ω|) :=
            mul_le_mul hζ_bd hM_le (by positivity) (by positivity)
        _ = 4 * (1 / |ω| ^ 2 + 2 / |ω| + 1) := by field_simp [hpos.ne']
        _ ≤ 4 * (1 + 2 + 1) := by
            have h1 : 1 / |ω| ≤ 1 := (div_le_one hpos).mpr hbig
            have h2' : 1 / |ω| ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hpos)).mpr (by nlinarith)
            have h2'' : 2 / |ω| ≤ 2 := by rw [show (2 : ℝ) / |ω| = 2 * (1 / |ω|) by ring]; linarith
            linarith
        _ = 16 := by norm_num
    · push Not at hbig
      have hpos : 0 < |ω| := abs_pos.mpr hω
      have hpow_exp : ((5 / 4 : ℂ)) ^ s = Complex.exp (((-ω * Real.log (5 / 4) : ℝ) : ℂ) * Complex.I) := by
        have hne : ((5 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
        rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num,
            Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5 / 4)]
        congr 1; dsimp only [s]; push_cast; ring
      have hsub_le : ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ≤ |ω| := by
        rw [hpow_exp]
        refine (norm_one_sub_exp_mul_I_le (-ω * Real.log (5 / 4))).trans ?_
        rw [abs_mul, abs_neg]
        have hlog_nn : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
        have hlog_le : Real.log (5 / 4) ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
        rw [abs_of_nonneg hlog_nn]; nlinarith
      have hM_le : ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω| ≤ |ω| := by
        calc ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω|
            ≤ |ω| ^ 2 / |ω| := div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) hsub_le 2) hpos.le
          _ = |ω| := by field_simp [hpos.ne']
      calc ‖riemannZeta (1 + s)‖ * (‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ s‖ ^ 2 / |ω|)
          ≤ (1 / |ω| + 2 + |ω|) * |ω| :=
            mul_le_mul hζ_bd hM_le (by positivity) (by positivity)
        _ = 1 + 2 * |ω| + |ω| ^ 2 := by field_simp [hpos.ne']
        _ ≤ 16 := by nlinarith

/-! ## Smoothed kernel: integrability, continuity, Fourier transform, inversion -/

/-- Helper: product integrability of `(t, u) ↦ triKernel δ u * logKernel (t - u)` on `ℝ × ℝ`. -/
private lemma triKernel_mul_logKernel_prod_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p : ℝ × ℝ => triKernel δ p.2 * logKernel (p.1 - p.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => triKernel δ p.2 * logKernel (p.1 - p.2))
      (volume.prod volume) :=
    (((triKernel_continuous δ).measurable.comp measurable_snd).mul
      (logKernel_measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_⟩
  · exact (logKernel_integrable.comp_sub_right u).const_mul (triKernel δ u)
  · have hconst : (fun u : ℝ => ∫ t : ℝ, ‖triKernel δ u * logKernel (t - u)‖) =
        fun u : ℝ => triKernel δ u * ∫ v : ℝ, ‖logKernel v‖ := by
      funext u
      simp_rw [norm_mul, Real.norm_of_nonneg (triKernel_nonneg hδ u)]
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self (fun v : ℝ => ‖logKernel v‖) u]
    rw [hconst]
    exact (triKernel_integrable hδ).mul_const _

/-- `L¹(ℝ)` integrability of `logKernelSmooth δ` for `δ > 0`. -/
theorem logKernelSmooth_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (logKernelSmooth δ) volume :=
  (triKernel_mul_logKernel_prod_integrable hδ).integral_prod_left

/-- Continuity of `logKernelSmooth δ` on `ℝ` for `δ > 0`. -/
theorem logKernelSmooth_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (logKernelSmooth δ) := by
  have hsub : logKernelSmooth δ = fun t : ℝ => ∫ v : ℝ, triKernel δ (t - v) * logKernel v := by
    funext t
    unfold logKernelSmooth
    have := MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ => triKernel δ (t - v) * logKernel v) volume t
    simpa [sub_sub_cancel] using this
  rw [hsub]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun v : ℝ => (1 / δ) * ‖logKernel v‖) ?_ ?_ (logKernel_integrable.norm.const_mul _) ?_
  · intro t
    exact (((triKernel_continuous δ).measurable.comp (measurable_const.sub measurable_id)).mul
      logKernel_measurable).aestronglyMeasurable
  · intro t
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (triKernel_nonneg hδ (t - v))]
    exact mul_le_mul_of_nonneg_right (triKernel_le_inv hδ (t - v)) (norm_nonneg _)
  · filter_upwards with v
    exact ((triKernel_continuous δ).comp (continuous_id.sub continuous_const)).mul continuous_const

/-- Exact Fourier transform of `logKernelSmooth δ`:
`∫ t, logKernelSmooth δ t * e^{-iωt} dt = kernelFourier ω * fejerFactor δ ω`. -/
theorem logKernelSmooth_fourier_eq {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ∫ t : ℝ, (logKernelSmooth δ t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) =
      kernelFourier ω * fejerFactor δ ω := by
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (triKernel δ p.2 : ℂ) * (logKernel (p.1 - p.2) : ℂ) *
        Complex.exp (-(ω : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (triKernel δ p.2 : ℂ) * (logKernel (p.1 - p.2) : ℂ) *
          Complex.exp (-(ω : ℂ) * (p.1 : ℂ) * Complex.I)) (volume.prod volume) :=
      (((Complex.continuous_ofReal.measurable.comp ((triKernel_continuous δ).measurable.comp measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp (logKernel_measurable.comp (measurable_fst.sub measurable_snd)))).mul
        (Complex.continuous_exp.measurable.comp ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul measurable_const)))
        |>.aestronglyMeasurable
    refine Integrable.mono' (triKernel_mul_logKernel_prod_integrable hδ).norm hm ?_
    filter_upwards with p
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        show (-(ω : ℂ) * (p.1 : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one,
        ← norm_mul]
  have hcast : ∀ t : ℝ, (logKernelSmooth δ t : ℂ) * Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) =
      ∫ u : ℝ, (triKernel δ u : ℂ) * (logKernel (t - u) : ℂ) *
        Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) := by
    intro t
    have hint_t : Integrable (fun u : ℝ => triKernel δ u * logKernel (t - u)) volume := by
      refine Integrable.mono' ((triKernel_integrable hδ).const_mul (45 / 16 : ℝ))
        (((triKernel_continuous δ).measurable.mul
          (logKernel_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg hδ u)]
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
      exact mul_le_mul_of_nonneg_left hk (triKernel_nonneg hδ u)
    unfold logKernelSmooth
    rw [show ((∫ u : ℝ, triKernel δ u * logKernel (t - u) : ℝ) : ℂ) =
          ∫ u : ℝ, ((triKernel δ u * logKernel (t - u) : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hint_t).symm,
        ← MeasureTheory.integral_mul_const]
    congr 1; funext u; push_cast; rfl
  simp_rw [hcast]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ u : ℝ,
      (∫ t : ℝ, (triKernel δ u : ℂ) * (logKernel (t - u) : ℂ) *
        Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I)) =
      kernelFourier ω * ((triKernel δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) := by
    intro u
    have hrew : (fun t : ℝ => (triKernel δ u : ℂ) * (logKernel (t - u) : ℂ) *
          Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ => ((triKernel δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) *
          ((logKernel (t - u) : ℂ) * Complex.exp (-(ω : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I)) := by
      funext t
      have hexp : Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp (-(ω : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (triKernel δ u : ℂ) * (logKernel (t - u) : ℂ) *
              Complex.exp (-(ω : ℂ) * (t : ℂ) * Complex.I)
          = (triKernel δ u : ℂ) * (logKernel (t - u) : ℂ) *
              (Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I) *
                Complex.exp (-(ω : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I)) := by rw [hexp]
        _ = _ := by ring
    rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self
          (fun v : ℝ => (logKernel v : ℂ) * Complex.exp (-(ω : ℂ) * (v : ℂ) * Complex.I)) u,
        logKernel_fourier ω, mul_comm]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have heven : (∫ u : ℝ, (triKernel δ u : ℂ) * Complex.exp (-(ω : ℂ) * (u : ℂ) * Complex.I)) =
      ∫ u : ℝ, (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I) := by
    have := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (triKernel δ u : ℂ) * Complex.exp ((ω : ℂ) * (u : ℂ) * Complex.I)) volume
    rw [← this]
    congr 1; funext u
    rw [triKernel_even]; push_cast; ring_nf
  rw [heven, triKernel_fourier hδ ω]
  rfl

/-- Sharp algebraic decay bound `‖fejerFactor δ ω‖ ≤ 2 / (1 + (δ * ω / 2)^2)`. -/
theorem norm_fejerFactor_le {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ‖fejerFactor δ ω‖ ≤ 2 / (1 + (δ * ω / 2) ^ 2) := by
  by_cases hω : ω = 0
  · subst hω; simp [fejerFactor]
  · simp only [fejerFactor, ite_eq_right hω, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    set x : ℝ := δ * ω / 2
    have hx_ne : x ≠ 0 := div_ne_zero (mul_ne_zero hδ.ne' hω) two_ne_zero
    have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
    rw [abs_div]
    by_cases hx1 : |x| ≤ 1
    · have h1 : |Real.sin x| / |x| ≤ 1 := (div_le_one hx_pos).mpr (Real.abs_sin_le_abs)
      have hsq : (|Real.sin x| / |x|) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg (abs_nonneg (Real.sin x)) hx_pos.le]
      have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
      exact hsq.trans (by rw [le_div_iff₀ (by positivity)]; linarith)
    · push Not at hx1
      have h1 : |Real.sin x| / |x| ≤ 1 / |x| :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx_pos.le
      have hsq : (|Real.sin x| / |x|) ^ 2 ≤ 1 / x ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        simpa [one_div, inv_pow, sq_abs] using this
      refine hsq.trans ?_
      have hx2 : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

/-- `L¹(ℝ)` integrability of `ω ↦ kernelFourier ω * fejerFactor δ ω` for `δ > 0`. -/
theorem kernelFourier_mul_fejer_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ω : ℝ => kernelFourier ω * fejerFactor δ ω) volume := by
  have hfejer_meas : Measurable (fejerFactor δ) := by
    unfold fejerFactor
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).measurable.div
        (((continuous_const.mul continuous_id).div_const 2).measurable))).pow_const 2
  have hdom : Integrable (fun ω : ℝ => (32 : ℝ) * (1 + (δ / 2 * ω) ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    exact (h1.comp_mul_left' (by positivity : (δ / 2 : ℝ) ≠ 0)).const_mul 32
  refine Integrable.mono' hdom
    (kernelFourier_continuous.measurable.mul hfejer_meas).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [norm_mul]
  calc ‖kernelFourier ω‖ * ‖fejerFactor δ ω‖
      ≤ 16 * (2 / (1 + (δ * ω / 2) ^ 2)) :=
        mul_le_mul (norm_kernelFourier_le ω) (norm_fejerFactor_le hδ ω) (norm_nonneg _) (by norm_num)
    _ = 32 * (1 + (δ / 2 * ω) ^ 2)⁻¹ := by
        rw [show δ * ω / 2 = δ / 2 * ω by ring]; ring

/-- Exact Fourier inversion identity for `logKernelSmooth δ` (via Mathlib Fourier inversion). -/
theorem logKernelSmooth_inversion {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (logKernelSmooth δ t : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω *
          Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) := by
  let f : ℝ → ℂ := fun v => (logKernelSmooth δ v : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (logKernelSmooth_continuous hδ)
  have hf_int : Integrable f volume := (logKernelSmooth_integrable hδ).ofReal
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ = kernelFourier (2 * Real.pi * ξ) * fejerFactor δ (2 * Real.pi * ξ) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v
        = ∫ v : ℝ, (logKernelSmooth δ v : ℂ) *
            Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * (v : ℂ) * Complex.I) := by
            congr 1; funext v; dsimp only [f]; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = kernelFourier (2 * Real.pi * ξ) * fejerFactor δ (2 * Real.pi * ξ) :=
            logKernelSmooth_fourier_eq hδ (2 * Real.pi * ξ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_int : Integrable (𝓕 f) volume := by
    have hfun : 𝓕 f = fun ξ : ℝ => kernelFourier (2 * Real.pi * ξ) * fejerFactor δ (2 * Real.pi * ξ) :=
      funext hF_eq
    rw [hfun]
    exact (kernelFourier_mul_fejer_integrable hδ).comp_mul_left' h2pi_pos.ne'
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) t
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hF_eq] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun ω : ℝ => kernelFourier ω * fejerFactor δ ω * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  symm
  calc (1 / (2 * Real.pi : ℂ)) *
          ∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)
      = ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) := by
          rw [Complex.real_smul]; push_cast; ring
    _ = ∫ ξ : ℝ, kernelFourier (2 * Real.pi * ξ) * fejerFactor δ (2 * Real.pi * ξ) *
          Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := hsub.symm
    _ = ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) •
          (kernelFourier (2 * Real.pi * ξ) * fejerFactor δ (2 * Real.pi * ξ)) := by
          congr 1; funext ξ; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
    _ = f t := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinv

/-! ## Exact Directed Fourier Formula (B15.20) -/

/-- General finite Vaughan representation of `elemT Y` for any cutoff `H` satisfying
`H < eA * Y` and `eC * Y < (H + 1)^2`. -/
private lemma elemT_eq_neg_vaughan_sum_of_bounds {Y : ℝ} {H : ℕ}
    (hY_pos : 0 < Y)
    (hH_lt : (H : ℝ) < RH.A11.Elem.eA * Y)
    (hH_sq : PTATGKernelAndHybridBridge.eC * Y < ((H + 1 : ℕ) : ℝ) ^ 2) :
    elemT Y = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm Y x := by
  rw [elemT_eq_finset_two_intervals hY_pos]
  let S_n : Finset ℕ := Finset.Ico (Nat.ceil (RH.A11.Elem.eA * Y)) (Nat.ceil (RH.A11.Elem.eC * Y))
  have hLHS :
      (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * Y)) (Nat.ceil (RH.A11.Elem.eB * Y)),
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) -
      (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * Y)) (Nat.ceil (RH.A11.Elem.eC * Y)),
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) =
      ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    have hAB := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hY_pos.le)
    have hBC := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hY_pos.le)
    have hsplit_S : S_n = Finset.Ico (Nat.ceil (RH.A11.Elem.eA * Y)) (Nat.ceil (RH.A11.Elem.eB * Y)) ∪
        Finset.Ico (Nat.ceil (RH.A11.Elem.eB * Y)) (Nat.ceil (RH.A11.Elem.eC * Y)) :=
      (Finset.Ico_union_Ico_eq_Ico hAB hBC).symm
    rw [hsplit_S, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h1 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * Y)) (Nat.ceil (RH.A11.Elem.eB * Y)),
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
        ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * Y)) (Nat.ceil (RH.A11.Elem.eB * Y)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_n := (ceil_mul_le_iff_le_div hY_pos n).mp (Finset.mem_Ico.mp hn).1
      have hhi_n := (lt_ceil_mul_iff_div_lt hY_pos n).mp (Finset.mem_Ico.mp hn).2
      have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eA at hlo_n; linarith
      rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
      unfold elemWStar RH.A11.Elem.eA RH.A11.Elem.eB at *; simp [hlo_n, hhi_n]
    have h2 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * Y)) (Nat.ceil (RH.A11.Elem.eC * Y)),
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
        -∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * Y)) (Nat.ceil (RH.A11.Elem.eC * Y)),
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
  have hsub : ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
      -∑ n ∈ S_n, ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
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
    rw [show (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y)) =
        (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemW ((n : ℝ) / Y) by rw [Finset.sum_div, Finset.sum_mul]]
  rw [hsub]; congr 1
  let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  have hswap : ∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) =
      ∑ x ∈ sq, ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) := by
    calc _ = ∑ n ∈ S_n, ∑ x ∈ sq, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) else 0 :=
          Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
      _ = ∑ x ∈ sq, ∑ n ∈ S_n, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / Y) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
  rw [hswap]; refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_product.mp hx
  have hde_pos : 0 < x.1 * x.2 := Nat.mul_pos (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1
  have hde_rpos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hde_pos
  set y : ℝ := ((x.1 : ℝ) * (x.2 : ℝ)) / Y
  have hy_pos : 0 < y := div_pos hde_rpos hY_pos
  unfold vaughanTerm elemKStar; rw [Finset.mul_sum]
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

/-- Exact directed Fourier identity (B15.20): for `0 < δ ≤ 1/4`, `X ≥ 3`, and
`Hδ = ⌊√(eC * X * exp δ)⌋₊`,
`-(elemTSmooth δ X : ℂ) = (1/(2π)) ∫ ω, kernelFourier ω * fejerFactor δ ω * exp(-iω log X) * moebiusPoly Hδ ω ^ 2`. -/
theorem neg_elemTSmooth_eq_directed_fourier {δ X : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hX : 3 ≤ X) :
    let Hδ : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ));
    -(elemTSmooth δ X : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω *
          Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I) * moebiusPoly Hδ ω ^ 2 := by
  intro Hδ
  have hX_pos : 0 < X := by linarith
  have hH_lt_all : ∀ u : ℝ, |u| ≤ δ → (Hδ : ℝ) < RH.A11.Elem.eA * (X * Real.exp (-u)) := by
    intro u hu
    have hH_le : (Hδ : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hexp_34 : Real.exp (3 / 4 : ℝ) < 2.12 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hcube : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      have hnum : (2.72 : ℝ) ^ 3 < (2.12 : ℝ) ^ 4 := by norm_num
      have hpos : 0 < Real.exp (3 / 4 : ℝ) := Real.exp_pos _
      by_contra hge; push Not at hge
      have : (2.12 : ℝ) ^ 4 ≤ (Real.exp (3 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hu' := abs_le.mp hu
    have hexp_3δ : Real.exp (δ + 2 * u) < 2.12 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hexp_34
    have hsq : PTATGKernelAndHybridBridge.eC * X * Real.exp δ <
        (RH.A11.Elem.eA * (X * Real.exp (-u))) ^ 2 := by
      have hrhs : (RH.A11.Elem.eA * (X * Real.exp (-u))) ^ 2 =
          RH.A11.Elem.eA ^ 2 * X ^ 2 * Real.exp (-(2 * u)) := by
        have h2 : (Real.exp (-u)) ^ 2 = Real.exp (-(2 * u)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [mul_pow, mul_pow, h2]; ring
      rw [hrhs]
      have hmul : Real.exp δ = Real.exp (δ + 2 * u) * Real.exp (-(2 * u)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hmul]
      have hcoeff : PTATGKernelAndHybridBridge.eC * Real.exp (δ + 2 * u) < RH.A11.Elem.eA ^ 2 * X := by
        unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA; nlinarith
      calc PTATGKernelAndHybridBridge.eC * X * (Real.exp (δ + 2 * u) * Real.exp (-(2 * u)))
          = (PTATGKernelAndHybridBridge.eC * Real.exp (δ + 2 * u)) * (X * Real.exp (-(2 * u))) := by ring
        _ < (RH.A11.Elem.eA ^ 2 * X) * (X * Real.exp (-(2 * u))) :=
            mul_lt_mul_of_pos_right hcoeff (mul_pos hX_pos (Real.exp_pos _))
        _ = RH.A11.Elem.eA ^ 2 * X ^ 2 * Real.exp (-(2 * u)) := by ring
    exact lt_of_le_of_lt hH_le ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; positivity)).mpr hsq)
  have hH_sq_all : ∀ u : ℝ, |u| ≤ δ →
      PTATGKernelAndHybridBridge.eC * (X * Real.exp (-u)) < ((Hδ + 1 : ℕ) : ℝ) ^ 2 := by
    intro u hu
    have hu' := abs_le.mp hu
    have hle : PTATGKernelAndHybridBridge.eC * (X * Real.exp (-u)) ≤
        PTATGKernelAndHybridBridge.eC * X * Real.exp δ := by
      have he : Real.exp (-u) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      unfold PTATGKernelAndHybridBridge.eC; nlinarith
    have hlt : Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ) < ((Hδ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by unfold PTATGKernelAndHybridBridge.eC; positivity)] at hsq
    exact lt_of_le_of_lt hle hsq
  let sq := (Finset.Icc 1 Hδ) ×ˢ (Finset.Icc 1 Hδ)
  have hpt : ∀ u : ℝ,
      -(triKernel δ u * elemT (X * Real.exp (-u))) =
      ∑ x ∈ sq, triKernel δ u *
        (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
          logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u)) := by
    intro u
    by_cases hu : |u| < δ
    · have hY_pos : 0 < X * Real.exp (-u) := mul_pos hX_pos (Real.exp_pos _)
      have hv := elemT_eq_neg_vaughan_sum_of_bounds hY_pos (hH_lt_all u hu.le) (hH_sq_all u hu.le)
      rw [hv, mul_neg, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_product.mp hx
      have hde_pos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) :=
        mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hx'.1).1)
                (by exact_mod_cast (Finset.mem_Icc.mp hx'.2).1)
      have harg : Real.exp (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u) =
          ((x.1 : ℝ) * (x.2 : ℝ)) / (X * Real.exp (-u)) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_log hde_pos, Real.exp_log hX_pos,
            show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
        field_simp [hX_pos.ne', (Real.exp_pos (-u)).ne']
      unfold vaughanTerm logKernel
      rw [harg]
    · push Not at hu
      rw [triKernel_eq_zero_of_abs_ge hδ hu]; simp
  have hint_x : ∀ x ∈ sq,
      Integrable (fun u : ℝ => triKernel δ u *
        (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
          logKernel (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X + u))) volume := by
    intro x _
    set c : ℝ := (μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
    refine Integrable.mono' ((triKernel_integrable hδ).const_mul (|c| * (45 / 16)))
      (((triKernel_continuous δ).measurable.mul
        (measurable_const.mul (logKernel_measurable.comp (measurable_const.add measurable_id))))
        |>.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (triKernel_nonneg hδ u)]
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
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (abs_nonneg c)) (triKernel_nonneg hδ u)
  have hreal_eq : -elemTSmooth δ X =
      ∑ x ∈ sq, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
        logKernelSmooth δ (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X) := by
    unfold elemTSmooth
    rw [← MeasureTheory.integral_neg]
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum sq hint_x]
    refine Finset.sum_congr rfl fun x _ => ?_
    set t : ℝ := Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X
    set c : ℝ := (μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
    have hpull : (∫ u : ℝ, triKernel δ u * (c * logKernel (t + u))) =
        c * ∫ u : ℝ, triKernel δ u * logKernel (t + u) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; funext u; ring
    rw [hpull]; congr 1
    have heven := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => triKernel δ u * logKernel (t - u)) volume
    unfold logKernelSmooth
    rw [← heven]
    congr 1; funext u; rw [triKernel_even, sub_neg_eq_add]
  have hC : -(elemTSmooth δ X : ℂ) =
      ∑ x ∈ sq, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        (logKernelSmooth δ (Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X) : ℂ) := by
    have := congrArg (Complex.ofReal) hreal_eq
    simpa [Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul] using this
  rw [hC]
  simp_rw [logKernelSmooth_inversion hδ]
  have hint_fourier : ∀ x ∈ sq,
      Integrable (fun ω : ℝ =>
        (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
            Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I))))
        volume := by
    intro x _
    set c : ℂ := (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))
    set t : ℝ := Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X
    refine Integrable.mono' ((kernelFourier_mul_fejer_integrable hδ).norm.const_mul ‖c‖) ?_ ?_
    · have hfejer_m : Measurable (fejerFactor δ) := by
        unfold fejerFactor
        exact Measurable.ite (measurableSet_singleton 0) measurable_const
          ((Complex.continuous_ofReal.measurable.comp
            ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).measurable.div
              (((continuous_const.mul continuous_id).div_const 2).measurable))).pow_const 2)
      have hm : Measurable (fun ω : ℝ =>
          c * (kernelFourier ω * fejerFactor δ ω * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I))) :=
        measurable_const.mul ((kernelFourier_continuous.measurable.mul hfejer_m).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.mul measurable_const).mul measurable_const)))
      exact hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun ω => by dsimp only [c, t]; ring)
    · filter_upwards with ω
      have heq : (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
            ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
              Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I))) =
          c * (kernelFourier ω * fejerFactor δ ω * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) := by
        dsimp only [c]; ring
      rw [heq, norm_mul, norm_mul (kernelFourier ω * fejerFactor δ ω), Complex.norm_exp,
          show ((ω : ℂ) * (t : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
  have hpull_each : ∀ x ∈ sq,
      (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω *
            Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I)) =
      ∫ ω : ℝ, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
          Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I))) := by
    intro x _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [Finset.sum_congr rfl hpull_each, ← MeasureTheory.integral_finsetSum sq hint_fourier,
      ← MeasureTheory.integral_const_mul]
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
      moebiusPoly Hδ ω ^ 2 := by
    unfold moebiusPoly
    rw [pow_two, Finset.sum_mul_sum]
    dsimp only [sq]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  calc ∑ x ∈ sq, (((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
            Complex.exp ((ω : ℂ) * ((Real.log ((x.1 : ℝ) * (x.2 : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I)))
      = ∑ x ∈ sq, ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
            Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I))) *
          ((((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp ((ω : ℂ) * (Real.log (x.1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((ω : ℂ) * (Real.log (x.2 : ℝ) : ℂ) * Complex.I))) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hexp_split x hx]; ring
    _ = ((1 / (2 * Real.pi : ℂ)) * (kernelFourier ω * fejerFactor δ ω *
            Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I))) *
          moebiusPoly Hδ ω ^ 2 := by
          rw [← Finset.mul_sum, hpoly_sq]
    _ = _ := by ring

end CasuCasu.B15DirectedFourierBridge
