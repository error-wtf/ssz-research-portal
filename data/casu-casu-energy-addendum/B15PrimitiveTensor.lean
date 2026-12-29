import Mathlib
import B15CommonFactorTransfer
import B15CriticalThirdScale

/-!
# B15PrimitiveTensor — Universal Kernel Rescaling & Primitive Prime-Tensor Decomposition

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15CommonFactorTransfer` + `B15CriticalThirdScale`.

Formalizes the universal rescaled integral kernel (B15.15), the primitive prime-tensor
sum `𝒫_G(X)` (B15.16), and the critical-scale decomposition at `G = X^(1/3)`:
1. `univIntKernel u v = ∫ s in u..v, elemKStar (s²) / s²`.
2. `abs_univIntKernel_le`: `|univIntKernel u v| ≤ (3 / 2) * |v - u|` for `u, v > 0`.
3. `integral_rescale_eq_univIntKernel` (B15.15).
4. `primTensorSum X G` & `largeGcdMain_eq_primTensorSum`.
5. `largeGcdSum_eq_primTensor_add_err` (B15.16).
6. `largeGcdSum_third_scale_decomp`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory Set

set_option autoImplicit false

namespace CasuCasu.B15PrimitiveTensor

open CasuCasu.B15SquarefreeCoprimeDensity
open CasuCasu.B15KernelVariation
open CasuCasu.B15CommonFactorTransfer
open CasuCasu.B15CriticalThirdScale
open PTATGKernelAndHybridBridge PTATGCoupledPairAndPlateaus

/-- Universal rescaled integral kernel `ℐ(u, v) = ∫_u^v K_*(s²) / s² ds`. -/
noncomputable def univIntKernel (u v : ℝ) : ℝ :=
  ∫ s in u..v, elemKStar (s ^ 2) / s ^ 2

/-- Sharp Lipschitz bound `|ℐ(u, v)| ≤ (3 / 2) * |v - u|` for all `u, v > 0`. -/
theorem abs_univIntKernel_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |univIntKernel u v| ≤ (3 / 2) * |v - u| := by
  unfold univIntKernel
  have hpt : ∀ s ∈ uIoc u v, ‖elemKStar (s ^ 2) / s ^ 2‖ ≤ (3 / 2 : ℝ) := by
    intro s hs
    have hmin_lt : min u v < s := hs.1
    have hs_pos : 0 < s := lt_trans (lt_min hu hv) hmin_lt
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs2_pos]
    calc |elemKStar (s ^ 2)| / s ^ 2
        ≤ ((3 / 2) * s ^ 2) / s ^ 2 :=
          div_le_div_of_nonneg_right (elemKStar_abs_le_three_halves_mul hs2_pos) hs2_pos.le
      _ = 3 / 2 := by field_simp [hs2_pos.ne']
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa only [Real.norm_eq_abs] using hle

/-- **B15.15 Exact integral rescaling identity:**
`(1 / (a * b)) * ∫_u^v K_*(t² a b / X) / t² dt = (1 / √(X a b)) * ℐ(u √(ab/X), v √(ab/X))`. -/
theorem integral_rescale_eq_univIntKernel {X : ℝ} (hX : 0 < X)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {u v : ℝ} (_hu : 0 < u) (_hv : 0 < v) :
    (1 / ((a : ℝ) * (b : ℝ))) *
      (∫ t in u..v, elemKStar (t ^ 2 * ((a : ℝ) * (b : ℝ)) / X) / t ^ 2) =
    (1 / Real.sqrt (X * (a : ℝ) * (b : ℝ))) *
      univIntKernel (u * Real.sqrt ((a : ℝ) * (b : ℝ) / X))
                    (v * Real.sqrt ((a : ℝ) * (b : ℝ) / X)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha_pos hb_pos
  set c : ℝ := Real.sqrt ((a : ℝ) * (b : ℝ) / X)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hab_pos hX)
  have hc_sq : c ^ 2 = (a : ℝ) * (b : ℝ) / X := Real.sq_sqrt (div_pos hab_pos hX).le
  have hfun : (fun t : ℝ => elemKStar (t ^ 2 * ((a : ℝ) * (b : ℝ)) / X) / t ^ 2) =
      fun t : ℝ => c ^ 2 * (elemKStar ((c * t) ^ 2) / (c * t) ^ 2) := by
    ext t
    have harg : (c * t) ^ 2 = t ^ 2 * ((a : ℝ) * (b : ℝ)) / X := by
      rw [mul_pow, hc_sq]; ring
    rw [harg]
    by_cases ht : t = 0
    · subst ht; simp
    · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have hden : t ^ 2 * ((a : ℝ) * (b : ℝ)) / X = c ^ 2 * t ^ 2 := by
        rw [hc_sq]; ring
      rw [hden]
      field_simp [hc_pos.ne', ht2]
  rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun s : ℝ => elemKStar (s ^ 2) / s ^ 2) hc_pos.ne']
  simp only [smul_eq_mul]
  rw [mul_comm c u, mul_comm c v]
  have hcoef : (1 / ((a : ℝ) * (b : ℝ))) * (c ^ 2 * c⁻¹) = 1 / Real.sqrt (X * (a : ℝ) * (b : ℝ)) := by
    have hsimp : c ^ 2 * c⁻¹ = c := by field_simp [hc_pos.ne']
    rw [hsimp]
    have hL_pos : 0 < (1 / ((a : ℝ) * (b : ℝ))) * c := by positivity
    have hR_pos : 0 < 1 / Real.sqrt (X * (a : ℝ) * (b : ℝ)) := by positivity
    have hsq_eq : ((1 / ((a : ℝ) * (b : ℝ))) * c) ^ 2 =
        (1 / Real.sqrt (X * (a : ℝ) * (b : ℝ))) ^ 2 := by
      rw [mul_pow, hc_sq, one_div_pow, one_div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hab_pos.ne', hX.ne']
    nlinarith
  calc (1 / ((a : ℝ) * (b : ℝ))) * (c ^ 2 * (c⁻¹ * ∫ s in (u * c)..(v * c), elemKStar (s ^ 2) / s ^ 2))
      = ((1 / ((a : ℝ) * (b : ℝ))) * (c ^ 2 * c⁻¹)) * univIntKernel (u * c) (v * c) := by
        unfold univIntKernel; ring
    _ = (1 / Real.sqrt (X * (a : ℝ) * (b : ℝ))) * univIntKernel (u * c) (v * c) := by
        rw [hcoef]

/-- Primitive prime-tensor sum `𝒫_G(X)` with explicit local factors `θ_p = -p / (p + 1)`. -/
noncomputable def primTensorSum (X G : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  (6 / Real.pi ^ 2) *
    ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
        (fun p => Nat.Coprime p.1 p.2 ∧ Squarefree p.1 ∧ Squarefree p.2),
      ((∏ q ∈ p.1.primeFactors, localTensorFactor q) *
        (∏ q ∈ p.2.primeFactors, localTensorFactor q) /
        Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) *
        univIntKernel
          (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
          (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))

/-- Equivalence of `primTensorSum` with the `sfDensity (a * b)` form. -/
theorem primTensorSum_eq_sfDensity (X G : ℝ) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    primTensorSum X G =
      ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
          (fun p => Nat.Coprime p.1 p.2),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) /
          Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) *
          univIntKernel
            (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
            (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X)) := by
  intro H
  unfold primTensorSum
  rw [Finset.mul_sum]
  symm
  have hsub :
      ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
          (fun p => Nat.Coprime p.1 p.2),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) /
          Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) *
          univIntKernel
            (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
            (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X)) =
      ∑ p ∈ ((Finset.Icc 1 ⌊(H : ℝ) / G⌋₊) ×ˢ (Finset.Icc 1 ⌊(H : ℝ) / G⌋₊)).filter
          (fun p => Nat.Coprime p.1 p.2 ∧ Squarefree p.1 ∧ Squarefree p.2),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) /
          Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) *
          univIntKernel
            (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
            (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hcop, _, _⟩
      exact Finset.mem_filter.mpr ⟨hmem, hcop⟩
    · intro p hp hnot
      rcases Finset.mem_filter.mp hp with ⟨hmem, hcop⟩
      have hns : ¬ (Squarefree p.1 ∧ Squarefree p.2) := fun hsf =>
        hnot (Finset.mem_filter.mpr ⟨hmem, hcop, hsf⟩)
      by_cases h1 : Squarefree p.1
      · have h2 : ¬ Squarefree p.2 := fun hs => hns ⟨h1, hs⟩
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h2]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1]; simp
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hmem, hcop, hsf1, hsf2⟩
  rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
  have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
  have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
  have hsf_ab : Squarefree (p.1 * p.2) := (Nat.squarefree_mul hcop).mpr ⟨hsf1, hsf2⟩
  have hmu_mul : (μ p.1 : ℝ) * (μ p.2 : ℝ) = (μ (p.1 * p.2) : ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]; push_cast; rfl
  have hpf_union : (p.1 * p.2).primeFactors = p.1.primeFactors ∪ p.2.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hpf_disj : Disjoint p.1.primeFactors p.2.primeFactors := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq1
    exact hq_p.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) (Nat.dvd_of_mem_primeFactors hq2))))
  rw [hmu_mul, moebius_mul_sfDensity_eq (Nat.mul_pos ha1 hb1) hsf_ab, hpf_union,
      Finset.prod_union hpf_disj]
  ring

/-- Exact scaling identity `largeGcdMain X G = X^(-1/2) * primTensorSum X G`. -/
theorem largeGcdMain_eq_primTensorSum {X G : ℝ} (hX : 0 < X) (hG : 0 < G) :
    largeGcdMain X G = X ^ (-(1 : ℝ) / 2) * primTensorSum X G := by
  rw [primTensorSum_eq_sfDensity]
  unfold largeGcdMain
  dsimp only
  rw [Finset.mul_sum]
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
  have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
  have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
  have hab_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hb1
  have hmax_pos : (0 : ℝ) < max (p.1 : ℝ) (p.2 : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast ha1) (le_max_left _ _)
  have hv_pos : 0 < (H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ) := by
    have hM_le : max (p.1 : ℝ) (p.2 : ℝ) ≤ (⌊(H : ℝ) / G⌋₊ : ℝ) :=
      max_le (by exact_mod_cast (Finset.mem_Icc.mp hp1).2) (by exact_mod_cast (Finset.mem_Icc.mp hp2).2)
    have hG_le : G ≤ (H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ) := by
      rw [le_div_iff₀ hmax_pos]
      have := (le_div_iff₀ hG).mp (hM_le.trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg H) hG.le)))
      linarith
    exact lt_of_lt_of_le hG hG_le
  have hresc := integral_rescale_eq_univIntKernel hX ha1 hb1 hG hv_pos
  have hsqrt_split : 1 / Real.sqrt (X * (p.1 : ℝ) * (p.2 : ℝ)) =
      X ^ (-(1 : ℝ) / 2) * (1 / Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) := by
    rw [show X * (p.1 : ℝ) * (p.2 : ℝ) = X * ((p.1 : ℝ) * (p.2 : ℝ)) by ring,
        Real.sqrt_mul hX.le, Real.sqrt_eq_rpow X,
        show X ^ (-(1 : ℝ) / 2) = (X ^ (1 / 2 : ℝ))⁻¹ by
          rw [← Real.rpow_neg hX.le]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hX _).ne', (Real.sqrt_pos.mpr hab_pos).ne']
  have hcast : ∀ t : ℝ, t ^ 2 * ((p.1 * p.2 : ℕ) : ℝ) / X =
      t ^ 2 * ((p.1 : ℝ) * (p.2 : ℝ)) / X := fun t => by push_cast; rfl
  simp_rw [hcast]
  calc ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          ∫ t in G..((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)),
            elemKStar (t ^ 2 * ((p.1 : ℝ) * (p.2 : ℝ)) / X) / t ^ 2
      = ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2)) *
          ((1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
            ∫ t in G..((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)),
              elemKStar (t ^ 2 * ((p.1 : ℝ) * (p.2 : ℝ)) / X) / t ^ 2) := by ring
    _ = ((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2)) *
          ((1 / Real.sqrt (X * (p.1 : ℝ) * (p.2 : ℝ))) *
            univIntKernel (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
              (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))) := by
        rw [hresc]
    _ = X ^ (-(1 : ℝ) / 2) *
          (((μ p.1 : ℝ) * (μ p.2 : ℝ) * sfDensity (p.1 * p.2) / Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ))) *
            univIntKernel (G * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))
              (((H : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) * Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) / X))) := by
        rw [hsqrt_split]; ring

/-- **B15.16 Exact large-gcd decomposition into primitive tensor main term + error.** -/
theorem largeGcdSum_eq_primTensor_add_err {X G : ℝ} (hX : 0 < X) (hG : 0 < G) :
    largeGcdSum X G = X ^ (-(1 : ℝ) / 2) * primTensorSum X G + largeGcdErr X G := by
  unfold largeGcdErr
  rw [← largeGcdMain_eq_primTensorSum hX hG]
  ring

/-- Critical-scale decomposition at `G = X^(1/3)` with cutoff `H / G ≤ √eC * X^(1/6)`
and error `≤ C_ε * X^(-1/2 + ε)`. -/
theorem largeGcdSum_third_scale_decomp :
    ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 2 ≤ X →
      let G : ℝ := X ^ (1 / 3 : ℝ)
      let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
      (H : ℝ) / G ≤ Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (1 / 6 : ℝ) ∧
      largeGcdSum X G = X ^ (-(1 : ℝ) / 2) * primTensorSum X G + largeGcdErr X G ∧
      |largeGcdErr X G| ≤ C_ε * X ^ (-1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C_ε, hC_pos, hC⟩ := largeGcdErr_third_scale_eps ε hε
  refine ⟨C_ε, hC_pos, fun X hX => ?_⟩
  intro G H
  have hX_pos : 0 < X := by linarith
  have hG_pos : 0 < G := Real.rpow_pos_of_pos hX_pos _
  refine ⟨?_, largeGcdSum_eq_primTensor_add_err hX_pos hG_pos, hC X hX⟩
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hpow : X ^ (1 / 2 : ℝ) / X ^ (1 / 3 : ℝ) = X ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_sub hX_pos]; norm_num
  calc (H : ℝ) / G
      ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) / G :=
        div_le_div_of_nonneg_right hH_le hG_pos.le
    _ = Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ (1 / 2 : ℝ) / X ^ (1 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num),
            Real.sqrt_eq_rpow X]
        dsimp only [G]; ring
    _ = Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (1 / 6 : ℝ) := by rw [hpow]

end CasuCasu.B15PrimitiveTensor
