import Mathlib
import FareyLogarithmicEnergy

/-!
# FareySpectralResidueEnergy — Multi-Zero Asymptotic Gram Orthogonality & Residue Sum Bound

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyLogarithmicEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms;
note: finite sets of simple critical zeros are passed explicitly as theorem parameters).

Proves:
- Exponentially weighted inner product `expInner δ f g = δ ∫₀^∞ conj(f(t)) g(t) e^{-δt} dt`.
- Exact Fourier–Laplace Gram matrix entry for oscillatory modes `v_γ(t) = exp(i γ t)`:
  `expInner δ (mode γ₁) (mode γ₂) = δ / (δ - i (γ₂ - γ₁))`.
- Asymptotic Gram orthogonality as `δ → 0⁺`: `G_δ(i, j) → δ_{ij}` for distinct `γ : Fin m → ℝ`.
- Exact Bessel / Gram projection inequality: for any `c : Fin m → ℂ` and `U(T) ≤ M₀ + M T`,
  `0 ≤ (M₀ δ + M · δ / (1 - e^{-δ})) - 2 Re ∑_j conj(c_j) · δ F(ρ_j + δ) + ∑_{i,j} conj(c_i) c_j G_δ(i, j)`.
- Multi-zero linear growth lower bound: for any finite distinct family of simple critical zeros
  `ρ_j = 1/2 + i γ_j`, `U(T) ≤ M₀ + M T ⇒ ∑_{j=1}^m ‖R_{ρ_j}‖² ≤ M`.
- Corollary for `cumScaleI`: `limsup_{J → ∞} I(J) / ln J ≥ ∑_{j=1}^m ‖R_{ρ_j}‖²`.

**Honesty note:** Does not refute `E(h) = O_ε(h^{1+ε})`, does not resolve
`CollectiveEnergyBudget`, and does not resolve standalone Casu–Casu RH.
-/

open scoped BigOperators ComplexConjugate
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.FareySpectralResidueEnergy

open CasuCasu.FareyDyadicSampling
open CasuCasu.FareyLogarithmicEnergy

/-- Oscillatory critical-line mode `v_γ(t) = exp(i γ t)`. -/
noncomputable def critMode (γ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ))

/-- Damped exponential inner product `⟨f, g⟩_δ = δ ∫₀^∞ conj(f(t)) g(t) e^{-δt} dt`. -/
noncomputable def expInner (δ : ℝ) (f g : ℝ → ℂ) : ℂ :=
  (δ : ℂ) * ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (f t) * g t * (Real.exp (-δ * t) : ℂ)

lemma norm_critMode (γ t : ℝ) : ‖critMode γ t‖ = 1 := by
  unfold critMode
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

lemma conj_critMode_mul (γ₁ γ₂ t : ℝ) :
    starRingEnd ℂ (critMode γ₁ t) * critMode γ₂ t =
      Complex.exp (Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ) * (t : ℂ)) := by
  unfold critMode
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Exact damped integral `∫₀^∞ exp(a t) dt = -a⁻¹` for `Re a < 0`. -/
lemma integral_cexp_mul_Ioi {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun t : ℝ => Complex.exp (a * (t : ℂ))) (Set.Ioi 0) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (a * (t : ℂ))) = -a⁻¹ := by
  have ha_ne : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; linarith
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (a * (t : ℂ))) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi ha 0).mono'
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]
    have : (a * (t : ℂ)).re = a.re * t := by simp
    rw [this]
  refine ⟨hint, ?_⟩
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => a⁻¹ * Complex.exp (a * (x : ℂ))) (Complex.exp (a * (t : ℂ))) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
    have h2 := h1.cexp.const_mul a⁻¹
    convert h2 using 1
    field_simp [ha_ne]
  have htend : Tendsto (fun x : ℝ => a⁻¹ * Complex.exp (a * (x : ℂ))) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ => ‖a⁻¹ * Complex.exp (a * (x : ℂ))‖) atTop (𝓝 0) := by
      have hrew : (fun x : ℝ => ‖a⁻¹ * Complex.exp (a * (x : ℂ))‖) =
          fun x : ℝ => ‖a⁻¹‖ * Real.exp (a.re * x) := by
        ext x; rw [norm_mul, Complex.norm_exp]; congr 2; simp
      rw [hrew]
      have hmul : Tendsto (fun x : ℝ => a.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg ha tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at hftc
  exact hftc

/-- Exact Gram matrix entry: `⟨v_{γ₁}, v_{γ₂}⟩_δ = δ / (δ - i (γ₂ - γ₁))`. -/
theorem mode_gram_entry {δ : ℝ} (hδ : 0 < δ) (γ₁ γ₂ : ℝ) :
    expInner δ (critMode γ₁) (critMode γ₂) =
      (δ : ℂ) / ((δ : ℂ) - Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ)) := by
  unfold expInner
  let a : ℂ := -(δ : ℂ) + Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ)
  have ha_re : a.re < 0 := by simp [a, hδ]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      starRingEnd ℂ (critMode γ₁ t) * critMode γ₂ t * (Real.exp (-δ * t) : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (a * (t : ℂ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [conj_critMode_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [a]; push_cast; ring
  rw [hcongr, (integral_cexp_mul_Ioi ha_re).2]
  have hneg : -a = (δ : ℂ) - Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ) := by dsimp only [a]; ring
  rw [← inv_neg, hneg, div_eq_mul_inv]

/-- Asymptotic Gram orthogonality: `⟨v_{γ₁}, v_{γ₂}⟩_δ → δ_{γ₁, γ₂}` as `δ → 0⁺`. -/
theorem mode_gram_tendsto_kronecker (γ₁ γ₂ : ℝ) :
    Tendsto (fun δ : ℝ => expInner δ (critMode γ₁) (critMode γ₂))
      (𝓝[>] (0 : ℝ)) (𝓝 (if γ₁ = γ₂ then (1 : ℂ) else 0)) := by
  by_cases heq : γ₁ = γ₂
  · subst heq
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [mode_gram_entry (Set.mem_Ioi.mp hδ)]
    simp [(Set.mem_Ioi.mp hδ).ne']
  · rw [ite_eq_right heq]
    have hdiff_ne : γ₂ - γ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hlim : Tendsto (fun δ : ℝ => δ / |γ₂ - γ₁|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const |γ₂ - γ₁|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδp : 0 < δ := Set.mem_Ioi.mp hδ
    rw [mode_gram_entry hδp, norm_div, Complex.norm_real, Real.norm_of_nonneg hδp.le]
    have him : |γ₂ - γ₁| ≤ ‖(δ : ℂ) - Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ)‖ := by
      have h := Complex.abs_im_le_norm ((δ : ℂ) - Complex.I * ((γ₂ - γ₁ : ℝ) : ℂ))
      rw [abs_sub_comm]; simpa using h
    exact div_le_div_of_nonneg_left hδp.le (abs_pos.mpr hdiff_ne) him

/-- Mode inner product with `u` equals the damped Laplace transform at `1/2 + i γ + δ`. -/
lemma expInner_critMode_logStateU (δ γ : ℝ) :
    expInner δ (critMode γ) (fun t => (logStateU t : ℂ)) =
      (δ : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
        (logStateU t : ℂ) * Complex.exp (-((((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + (δ : ℂ)) - 1 / 2) * (t : ℂ)) := by
  unfold expInner critMode
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← Complex.exp_conj, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  calc Complex.exp (-Complex.I * (γ : ℂ) * (t : ℂ)) * (logStateU t : ℂ) * Complex.exp (-(δ : ℂ) * (t : ℂ))
      = (logStateU t : ℂ) * (Complex.exp (-Complex.I * (γ : ℂ) * (t : ℂ)) * Complex.exp (-(δ : ℂ) * (t : ℂ))) := by ring
    _ = (logStateU t : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (t : ℂ) + -(δ : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
    _ = _ := by congr 2; ring

/-- **Exact finite-dimensional Gram projection inequality** (Bessel positivity):
for any `c : Fin m → ℂ`, `γ : Fin m → ℝ`, `δ > 0`, and `U(T) ≤ M₀ + M T`,
`0 ≤ (M₀ δ + M · δ / (1 - e^{-δ})) - 2 Re ∑_j conj(c_j) ⟨v_j, u⟩_δ + ∑_{i,j} conj(c_i) c_j G_δ(i, j)`. -/
theorem gram_projection_ineq {m : ℕ} {M₀ M δ : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T)
    (γ : Fin m → ℝ) (c : Fin m → ℂ) :
    0 ≤ (M₀ * δ + M * (δ / (1 - Real.exp (-δ)))) -
      2 * (∑ j : Fin m, starRingEnd ℂ (c j) *
        expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ))).re +
      (∑ i : Fin m, ∑ j : Fin m,
        starRingEnd ℂ (c i) * c j * expInner δ (critMode (γ i)) (critMode (γ j))).re := by
  let w : ℝ → ℂ := fun t => ∑ j : Fin m, c j * critMode (γ j) t
  let E : ℝ → ℝ := fun t => Real.exp (-δ * t)
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun _ => (Real.exp_pos _).le
  have hL2 := damped_L2_le_of_linear_growth hM₀ hM hδ hU
  have hE_int : IntegrableOn E (Set.Ioi 0) volume := integrableOn_exp_mul_Ioi (by linarith) 0
  have hmode_int : ∀ i j : Fin m,
      IntegrableOn (fun t : ℝ => starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ))
        (Set.Ioi 0) volume := fun i j => by
    refine hE_int.mono' (((Complex.continuous_conj.comp
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, norm_critMode, norm_critMode,
        Complex.norm_real, Real.norm_of_nonneg (hE_nn t)]
    simp [E]
  have hcross_int : ∀ j : Fin m,
      IntegrableOn (fun t : ℝ => starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ))
        (Set.Ioi 0) volume := fun j => by
    have hre : 1 / 2 < (((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) + (δ : ℂ)).re := by simp [hδ]
    have hF := (laplace_integrable_and_bound_sharp hM₀ hM hU hre).1
    refine hF.congr_fun (fun t _ => ?_) measurableSet_Ioi
    unfold critMode E
    rw [← Complex.exp_conj, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc (logStateU t : ℂ) * Complex.exp (-((((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) + (δ : ℂ)) - 1 / 2) * (t : ℂ))
        = (logStateU t : ℂ) * (Complex.exp (-Complex.I * (γ j : ℂ) * (t : ℂ)) * Complex.exp (-(δ : ℂ) * (t : ℂ))) := by
            rw [← Complex.exp_add]; congr 2; ring
      _ = Complex.exp (-Complex.I * (γ j : ℂ) * (t : ℂ)) * (logStateU t : ℂ) * Complex.exp (-(δ : ℂ) * (t : ℂ)) := by ring
  have hrew : ∀ t : ℝ,
      ‖(logStateU t : ℂ) - w t‖ ^ 2 * E t =
      logStateU t ^ 2 * E t -
        2 * (∑ j : Fin m, starRingEnd ℂ (c j) *
          (starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ))).re +
        (∑ i : Fin m, ∑ j : Fin m,
          starRingEnd ℂ (c i) * c j *
            (starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ))).re := fun t => by
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq ((logStateU t : ℂ) - w t)]
    have hmul : starRingEnd ℂ ((logStateU t : ℂ) - w t) * ((logStateU t : ℂ) - w t) * (E t : ℂ) =
        ((logStateU t ^ 2 * E t : ℝ) : ℂ) -
          starRingEnd ℂ (w t) * (logStateU t : ℂ) * (E t : ℂ) -
          starRingEnd ℂ (starRingEnd ℂ (w t) * (logStateU t : ℂ) * (E t : ℂ)) +
          starRingEnd ℂ (w t) * w t * (E t : ℂ) := by
      simp only [map_sub, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
      push_cast; ring
    have hre1 : (starRingEnd ℂ ((logStateU t : ℂ) - w t) * ((logStateU t : ℂ) - w t)).re * E t =
        (starRingEnd ℂ ((logStateU t : ℂ) - w t) * ((logStateU t : ℂ) - w t) * (E t : ℂ)).re := by
      simp [Complex.mul_re]
    rw [hre1, hmul]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.conj_re]
    have hcross : starRingEnd ℂ (w t) * (logStateU t : ℂ) * (E t : ℂ) =
        ∑ j : Fin m, starRingEnd ℂ (c j) *
          (starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ)) := by
      dsimp only [w]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hquad : starRingEnd ℂ (w t) * w t * (E t : ℂ) =
        ∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
          (starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ)) := by
      dsimp only [w]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    rw [hcross, hquad]; ring
  have hsum_cross_int : IntegrableOn (fun t : ℝ =>
      ∑ j : Fin m, starRingEnd ℂ (c j) *
        (starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ))) (Set.Ioi 0) volume :=
    integrable_finsetSum _ fun j _ => (hcross_int j).const_mul _
  have hsum_quad_int : IntegrableOn (fun t : ℝ =>
      ∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
        (starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ))) (Set.Ioi 0) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hmode_int i j).const_mul _
  have hint_nn : 0 ≤ δ * ∫ t in Set.Ioi (0 : ℝ), ‖(logStateU t : ℂ) - w t‖ ^ 2 * E t :=
    mul_nonneg hδ.le (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (sq_nonneg _) (hE_nn t))
  have hre_int : ∀ (f : ℝ → ℂ), IntegrableOn f (Set.Ioi 0) volume →
      (∫ t in Set.Ioi (0 : ℝ), (f t).re) = (∫ t in Set.Ioi (0 : ℝ), f t).re := fun f hf =>
    Complex.reCLM.integral_comp_comm hf
  have hcalc : (∫ t in Set.Ioi (0 : ℝ), ‖(logStateU t : ℂ) - w t‖ ^ 2 * E t) =
      (∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * E t) -
        2 * (∑ j : Fin m, starRingEnd ℂ (c j) *
          ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ)).re +
        (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
          ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ)).re := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => hrew t]
    have hci_re : IntegrableOn (fun t : ℝ => (∑ j : Fin m, starRingEnd ℂ (c j) *
        (starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ))).re) (Set.Ioi 0) volume :=
      Complex.reCLM.integrable_comp hsum_cross_int
    have hqi_re : IntegrableOn (fun t : ℝ => (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
        (starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ))).re) (Set.Ioi 0) volume :=
      Complex.reCLM.integrable_comp hsum_quad_int
    have hsub_int : IntegrableOn (fun t : ℝ => logStateU t ^ 2 * E t - 2 *
        (∑ j : Fin m, starRingEnd ℂ (c j) *
          (starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ))).re) (Set.Ioi 0) volume :=
      hL2.1.sub (hci_re.const_mul 2)
    rw [MeasureTheory.integral_add hsub_int hqi_re,
        MeasureTheory.integral_sub hL2.1 (hci_re.const_mul 2),
        MeasureTheory.integral_const_mul,
        hre_int _ hsum_cross_int, hre_int _ hsum_quad_int,
        MeasureTheory.integral_finsetSum _ fun j _ => (hcross_int j).const_mul _,
        MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hmode_int i j).const_mul _]
    congr 2
    · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hmode_int i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
  have hmul_re : ∀ (z : ℂ), δ * z.re = ((δ : ℂ) * z).re := fun z => by simp [Complex.mul_re]
  rw [hcalc] at hint_nn
  have hscaled : 0 ≤ δ * (∫ t in Set.Ioi (0 : ℝ), logStateU t ^ 2 * E t) -
      2 * (∑ j : Fin m, starRingEnd ℂ (c j) * expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ))).re +
      (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
        expInner δ (critMode (γ i)) (critMode (γ j))).re := by
    have h1 : δ * (∑ j : Fin m, starRingEnd ℂ (c j) *
        ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (critMode (γ j) t) * (logStateU t : ℂ) * (E t : ℂ)).re =
        (∑ j : Fin m, starRingEnd ℂ (c j) * expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ))).re := by
      rw [hmul_re, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by unfold expInner; ring
    have h2 : δ * (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
        ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (critMode (γ i) t) * critMode (γ j) t * (E t : ℂ)).re =
        (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ (c i) * c j *
          expInner δ (critMode (γ i)) (critMode (γ j))).re := by
      rw [hmul_re, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by unfold expInner; ring
    linarith
  linarith [hL2.2]

/-- **Multi-zero linear-growth lower bound:** for any finite family of distinct simple
critical zeros `ρ_j = 1/2 + i γ_j`, if `U(T) ≤ M₀ + M T` for all `T ≥ 0`, then
`∑_{j=1}^m ‖R_{ρ_j}‖² ≤ M`. -/
theorem multi_zero_linear_coeff_ge {m : ℕ} {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M * T)
    (γ : Fin m → ℝ) (hγ_inj : Function.Injective γ)
    (hζ : ∀ j : Fin m, riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0)
    (hζ' : ∀ j : Fin m, deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) ≠ 0) :
    (∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2) ≤ M := by
  let ρ : Fin m → ℂ := fun j => (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)
  let c : Fin m → ℂ := fun j => resRho (ρ j)
  have hρ_re : ∀ j : Fin m, (ρ j).re = 1 / 2 := fun j => by simp [ρ]
  let Φ : ℝ → ℝ := fun δ =>
    (M₀ * δ + M * (δ / (1 - Real.exp (-δ)))) -
      2 * (∑ j : Fin m, starRingEnd ℂ (c j) *
        expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ))).re +
      (∑ i : Fin m, ∑ j : Fin m,
        starRingEnd ℂ (c i) * c j * expInner δ (critMode (γ i)) (critMode (γ j))).re
  have hΦ_nn : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ Φ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact gram_projection_ineq hM₀ hM (Set.mem_Ioi.mp hδ) hU γ c
  have h1_t : Tendsto (fun δ : ℝ => M₀ * δ + M * (δ / (1 - Real.exp (-δ)))) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    have ha : Tendsto (fun δ : ℝ => M₀ * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M₀)).mul ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    have hb : Tendsto (fun δ : ℝ => M * (δ / (1 - Real.exp (-δ)))) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).mul tendsto_div_one_sub_exp_neg
    simpa using ha.add hb
  have h2_t : Tendsto (fun δ : ℝ =>
      (∑ j : Fin m, starRingEnd ℂ (c j) *
        expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j : Fin m, ‖c j‖ ^ 2)) := by
    have hsum : Tendsto (fun δ : ℝ => ∑ j : Fin m, starRingEnd ℂ (c j) *
        expInner δ (critMode (γ j)) (fun t => (logStateU t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ j : Fin m, starRingEnd ℂ (c j) * c j)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have hres := tendsto_mul_laplace_resRho hM₀ hM hU (hρ_re j) (hζ j) (hζ' j)
      have hcongr := hres.congr fun δ => (expInner_critMode_logStateU δ (γ j)).symm
      exact tendsto_const_nhds.mul hcongr
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
    have heq : (∑ j : Fin m, starRingEnd ℂ (c j) * c j).re = ∑ j : Fin m, ‖c j‖ ^ 2 := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [← heq]
  have h3_t : Tendsto (fun δ : ℝ =>
      (∑ i : Fin m, ∑ j : Fin m,
        starRingEnd ℂ (c i) * c j * expInner δ (critMode (γ i)) (critMode (γ j))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j : Fin m, ‖c j‖ ^ 2)) := by
    have hsum : Tendsto (fun δ : ℝ => ∑ i : Fin m, ∑ j : Fin m,
        starRingEnd ℂ (c i) * c j * expInner δ (critMode (γ i)) (critMode (γ j)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ i : Fin m, ∑ j : Fin m,
          starRingEnd ℂ (c i) * c j * (if γ i = γ j then (1 : ℂ) else 0))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact tendsto_const_nhds.mul (mode_gram_tendsto_kronecker (γ i) (γ j))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
    have heq : (∑ i : Fin m, ∑ j : Fin m,
        starRingEnd ℂ (c i) * c j * (if γ i = γ j then (1 : ℂ) else 0)).re = ∑ j : Fin m, ‖c j‖ ^ 2 := by
      have hdiag : (∑ i : Fin m, ∑ j : Fin m,
          starRingEnd ℂ (c i) * c j * (if γ i = γ j then (1 : ℂ) else 0)) =
          ∑ i : Fin m, starRingEnd ℂ (c i) * c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [ite_eq_right (fun h => hji (hγ_inj h).symm), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [← heq]
  have hΦ_t : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 (M - 2 * ∑ j : Fin m, ‖c j‖ ^ 2 + ∑ j : Fin m, ‖c j‖ ^ 2)) :=
    (h1_t.sub (tendsto_const_nhds.mul h2_t)).add h3_t
  have hlim_nn : 0 ≤ M - 2 * ∑ j : Fin m, ‖c j‖ ^ 2 + ∑ j : Fin m, ‖c j‖ ^ 2 :=
    ge_of_tendsto hΦ_t hΦ_nn
  linarith

/-- **Multi-zero `limsup` lower bound on `cumScaleI J / ln J`:**
for any finite distinct family of simple critical zeros, every `M < ∑_j ‖R_{ρ_j}‖²`
is exceeded by `I(J) / ln J` for arbitrarily large `J`. -/
theorem multi_zero_cumScaleI_limsup_ge {m : ℕ}
    (γ : Fin m → ℝ) (hγ_inj : Function.Injective γ)
    (hζ : ∀ j : Fin m, riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0)
    (hζ' : ∀ j : Fin m, deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) ≠ 0)
    {M : ℝ} (hM_lt : M < ∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2) :
    ∀ J0 : ℕ, ∃ J : ℕ, J0 ≤ J ∧ 2 ≤ J ∧ M ≤ cumScaleI J / Real.log (J : ℝ) := by
  by_contra h
  push Not at h
  rcases h with ⟨J0, hJ0⟩
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hsum_nn : 0 ≤ ∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hM'_lt : M' < ∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2
  · set M₀ : ℝ := cumScaleI (max J0 2)
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => by positivity
    have hU : ∀ T : ℝ, 0 ≤ T → cumLogU T ≤ M₀ + M' * T := fun T hT => by
      have hle1 := cumLogU_le_cumScaleI hT
      set J := ⌊Real.exp T⌋₊
      by_cases hJ : max J0 2 ≤ J
      · have hlog_pos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
        have hlt := hJ0 J (le_trans (le_max_left _ _) hJ) (le_trans (le_max_right _ _) hJ)
        have hlog_le_T : Real.log (J : ℝ) ≤ T :=
          (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < J) : (0 : ℝ) < (J : ℝ))).mpr (Nat.floor_le (Real.exp_pos T).le)
        have h1 : cumScaleI J ≤ M * Real.log (J : ℝ) := ((div_lt_iff₀ hlog_pos).mp hlt).le
        have h2 : M * Real.log (J : ℝ) ≤ M' * Real.log (J : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
        linarith [mul_le_mul_of_nonneg_left hlog_le_T hM'_nn]
      · have hmono : cumScaleI J ≤ M₀ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ => by positivity
        linarith [mul_nonneg hM'_nn hT]
    linarith [multi_zero_linear_coeff_ge hM₀_nn hM'_nn hU γ hγ_inj hζ hζ']
  · -- Only possible if M < 0 and sum = 0; directly contradict hJ0 with nonnegativity of I(J)/ln J!
    have hneg : M < 0 := by
      rcases max_choice M 0 with hm | hm
      · dsimp only [M'] at hM'_lt; rw [hm] at hM'_lt; exact absurd hM_lt hM'_lt
      · dsimp only [M'] at hM'_lt; rw [hm] at hM'_lt; linarith
    have hlog : 0 < Real.log ((max J0 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < max J0 2))
    have hnn : 0 ≤ cumScaleI (max J0 2) / Real.log ((max J0 2 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hlog.le
    linarith [hJ0 (max J0 2) (le_max_left _ _) (le_max_right _ _)]

end CasuCasu.FareySpectralResidueEnergy
