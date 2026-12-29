import Mathlib
import FareyA11WindowEnergy
import A11FiniteEnergyConservation

/-!
# FareyCollectiveEnergyFlux — Collective Weighted Farey Energy Conservation & Flux Law

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11WindowEnergy`
+ `A11FiniteEnergyConservation`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 extra axioms).

Formalizes:
- Jordan-weighted collective energy components:
  `fareyWindowEnergyP X`, `fareyWindowEnergyQ X`, `fareyWindowEnergyT X`
  summed over `k ∈ Finset.Icc 1 ⌊eC * X⌋₊` with weight `J₂(k) / (12 k⁴)`.
- Bridge to `FareyA11WindowEnergy.fareyWindowEnergy`:
  `fareyWindowEnergyT_eq_fareyWindowEnergy` for all `1 ≤ X`.
- Exact collective energy conservation law:
  `∫ X in 0..L, fareyWindowEnergyT X = (∫ X in 0..L, fareyWindowEnergyP X) + L * fareyWindowEnergyQ L`
  for all `0 < L`.
- Exact differential flux law:
  `HasDerivAt (fun X => X * fareyWindowEnergyQ X) (fareyWindowEnergyT L - fareyWindowEnergyP L) L`
  at every `0 < L` where `fareyWindowEnergyT` and `fareyWindowEnergyP` are continuous,
  together with the explicit non-breakpoint corollary
  `farey_collective_flux_hasDerivAt_of_non_breakpoint`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.FareyCollectiveEnergyFlux

open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11WindowEnergy
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.A11FiniteEnergyConservation
open RH.A11.Elem

/-- Jordan-weighted boundary energy `E_P(X) = (1/12) ∑_{k ≤ ⌊eC X⌋₊} (J₂(k)/k⁴) P_f(X/k)²`. -/
noncomputable def fareyWindowEnergyP (X : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
    ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemPf (X / (k : ℝ)) ^ 2

/-- Jordan-weighted smoothed-average energy `E_Q(X) = (1/12) ∑_{k ≤ ⌊eC X⌋₊} (J₂(k)/k⁴) Q_f(X/k)²`. -/
noncomputable def fareyWindowEnergyQ (X : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
    ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemQf (X / (k : ℝ)) ^ 2

/-- Jordan-weighted total energy `E_T(X) = (1/12) ∑_{k ≤ ⌊eC X⌋₊} (J₂(k)/k⁴) T_f(X/k)²`. -/
noncomputable def fareyWindowEnergyT (X : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
    ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2

/-- Exact identification with `FareyA11WindowEnergy.fareyWindowEnergy` for all `1 ≤ X`. -/
theorem fareyWindowEnergyT_eq_fareyWindowEnergy {X : ℝ} (hX : 1 ≤ X) :
    fareyWindowEnergyT X = fareyWindowEnergy X :=
  (fareyWindowEnergy_eq_sum_elemTf hX).symm

/-- `elemQf Y = 0` for all `Y ≤ 1 / eC`. -/
theorem elemQf_eq_zero_of_le {Y : ℝ} (hY : Y ≤ 1 / eC) : elemQf Y = 0 := by
  unfold elemQf
  by_cases hle : Y ≤ 0
  · simp [hle]
  · rw [ite_eq_right hle]
    push Not at hle
    have hc : (∫ t in (0 : ℝ)..Y, elemTf t) = ∫ _t in (0 : ℝ)..Y, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hle.le] at ht
        exact elemTf_eq_zero_of_le (le_trans ht.2 hY)
    rw [hc, intervalIntegral.integral_zero, mul_zero]

/-- `elemPf Y = 0` for all `Y ≤ 1 / eC`. -/
theorem elemPf_eq_zero_of_le {Y : ℝ} (hY : Y ≤ 1 / eC) : elemPf Y = 0 := by
  by_cases hle : Y ≤ 0
  · unfold elemPf; simp [hle]
  · push Not at hle
    have h1 := elemTf_eq_elemPf_add_elemQf hle
    rw [elemTf_eq_zero_of_le hY, elemQf_eq_zero_of_le hY] at h1
    linarith

/-- For `X ≤ L`, `fareyWindowEnergyT X` may be summed up to the fixed upper limit `⌊eC * L⌋₊`. -/
private lemma fareyWindowEnergyT_eq_sum_upper {X L : ℝ} (hXL : X ≤ L) :
    fareyWindowEnergyT X = (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
      ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
  unfold fareyWindowEnergyT
  congr 1
  have hsub : Finset.Icc 1 ⌊eC * X⌋₊ ⊆ Finset.Icc 1 ⌊eC * L⌋₊ := fun k hk =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      le_trans (Finset.mem_Icc.mp hk).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left hXL eC_pos.le))⟩
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_gt : ⌊eC * X⌋₊ < k := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
  have hXk : X / (k : ℝ) ≤ 1 / eC := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h1 : eC * X < (k : ℝ) := Nat.lt_of_floor_lt hk_gt
    rw [div_le_div_iff₀ hk_pos eC_pos]; linarith
  rw [elemTf_eq_zero_of_le hXk]; simp

/-- For `X ≤ L`, `fareyWindowEnergyP X` may be summed up to the fixed upper limit `⌊eC * L⌋₊`. -/
private lemma fareyWindowEnergyP_eq_sum_upper {X L : ℝ} (hXL : X ≤ L) :
    fareyWindowEnergyP X = (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
      ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemPf (X / (k : ℝ)) ^ 2 := by
  unfold fareyWindowEnergyP
  congr 1
  have hsub : Finset.Icc 1 ⌊eC * X⌋₊ ⊆ Finset.Icc 1 ⌊eC * L⌋₊ := fun k hk =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      le_trans (Finset.mem_Icc.mp hk).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left hXL eC_pos.le))⟩
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_gt : ⌊eC * X⌋₊ < k := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
  have hXk : X / (k : ℝ) ≤ 1 / eC := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h1 : eC * X < (k : ℝ) := Nat.lt_of_floor_lt hk_gt
    rw [div_le_div_iff₀ hk_pos eC_pos]; linarith
  rw [elemPf_eq_zero_of_le hXk]; simp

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

private lemma intervalIntegrable_comp_div {f : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hf : IntervalIntegrable f volume 0 (L / c)) :
    IntervalIntegrable (fun X : ℝ => f (X / c)) volume 0 L := by
  have hi : IntervalIntegrable f volume (0 * c⁻¹) (L * c⁻¹) := by
    rw [zero_mul, ← div_eq_mul_inv]; exact hf
  have hcomp := hi.comp_mul_right (c := c⁻¹)
  rw [zero_mul, zero_div, mul_div_cancel_right₀ L (inv_ne_zero hc.ne')] at hcomp
  simpa [div_eq_mul_inv] using hcomp

/-- Interval integrability of `fareyWindowEnergyT` on `0..L` for every `0 ≤ L`. -/
theorem intervalIntegrable_fareyWindowEnergyT {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable fareyWindowEnergyT volume 0 L := by
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
      IntervalIntegrable (fun X : ℝ =>
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2) volume 0 L := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact (intervalIntegrable_comp_div hk_pos
      (intervalIntegrable_elemTf_sq (div_nonneg hL hk_pos.le))).const_mul _
  exact ((intervalIntegrable_finset_sum' _ hterm).const_mul (1 / 12 : ℝ)).congr fun X hX => by
    rw [Set.uIoc_of_le hL] at hX
    exact (fareyWindowEnergyT_eq_sum_upper hX.2).symm

/-- Interval integrability of `fareyWindowEnergyP` on `0..L` for every `0 ≤ L`. -/
theorem intervalIntegrable_fareyWindowEnergyP {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable fareyWindowEnergyP volume 0 L := by
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
      IntervalIntegrable (fun X : ℝ =>
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemPf (X / (k : ℝ)) ^ 2) volume 0 L := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact (intervalIntegrable_comp_div hk_pos
      (intervalIntegrable_elemPf_sq (div_nonneg hL hk_pos.le))).const_mul _
  exact ((intervalIntegrable_finset_sum' _ hterm).const_mul (1 / 12 : ℝ)).congr fun X hX => by
    rw [Set.uIoc_of_le hL] at hX
    exact (fareyWindowEnergyP_eq_sum_upper hX.2).symm

/-- **Collective Weighted Farey Energy Conservation Law**:
for every `L > 0`,
`∫ X in 0..L, fareyWindowEnergyT X = (∫ X in 0..L, fareyWindowEnergyP X) + L * fareyWindowEnergyQ L`. -/
theorem farey_collective_energy_conservation {L : ℝ} (hL : 0 < L) :
    (∫ X in (0 : ℝ)..L, fareyWindowEnergyT X) =
      (∫ X in (0 : ℝ)..L, fareyWindowEnergyP X) + L * fareyWindowEnergyQ L := by
  set N : ℕ := ⌊eC * L⌋₊
  have hT_int : (∫ X in (0 : ℝ)..L, fareyWindowEnergyT X) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * (∫ X in (0 : ℝ)..L, elemTf (X / (k : ℝ)) ^ 2) := by
    have hc : (∫ X in (0 : ℝ)..L, fareyWindowEnergyT X) =
        ∫ X in (0 : ℝ)..L, (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 :=
      intervalIntegral.integral_congr fun X hX => by
        rw [Set.uIcc_of_le hL.le] at hX; exact fareyWindowEnergyT_eq_sum_upper hX.2
    rw [hc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k hk => by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact (intervalIntegrable_comp_div hk_pos
            (intervalIntegrable_elemTf_sq (div_nonneg hL.le hk_pos.le))).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  have hP_int : (∫ X in (0 : ℝ)..L, fareyWindowEnergyP X) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * (∫ X in (0 : ℝ)..L, elemPf (X / (k : ℝ)) ^ 2) := by
    have hc : (∫ X in (0 : ℝ)..L, fareyWindowEnergyP X) =
        ∫ X in (0 : ℝ)..L, (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemPf (X / (k : ℝ)) ^ 2 :=
      intervalIntegral.integral_congr fun X hX => by
        rw [Set.uIcc_of_le hL.le] at hX; exact fareyWindowEnergyP_eq_sum_upper hX.2
    rw [hc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k hk => by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact (intervalIntegrable_comp_div hk_pos
            (intervalIntegrable_elemPf_sq (div_nonneg hL.le hk_pos.le))).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  rw [hT_int, hP_int]
  unfold fareyWindowEnergyQ
  rw [show L * ((1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemQf (L / (k : ℝ)) ^ 2) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * (L * elemQf (L / (k : ℝ)) ^ 2) by
      rw [← mul_assoc, mul_comm L, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [← mul_add]
  congr 1
  have hsubT : (∫ X in (0 : ℝ)..L, elemTf (X / (k : ℝ)) ^ 2) =
      (k : ℝ) * ∫ t in (0 : ℝ)..(L / (k : ℝ)), elemTf t ^ 2 := by
    have := intervalIntegral.integral_comp_div (f := fun t => elemTf t ^ 2)
      (a := (0 : ℝ)) (b := L) hk_pos.ne'
    simpa [smul_eq_mul] using this
  have hsubP : (∫ X in (0 : ℝ)..L, elemPf (X / (k : ℝ)) ^ 2) =
      (k : ℝ) * ∫ t in (0 : ℝ)..(L / (k : ℝ)), elemPf t ^ 2 := by
    have := intervalIntegral.integral_comp_div (f := fun t => elemPf t ^ 2)
      (a := (0 : ℝ)) (b := L) hk_pos.ne'
    simpa [smul_eq_mul] using this
  rw [hsubT, hsubP, elemTf_energy_conservation (div_pos hL hk_pos)]
  field_simp [hk_pos.ne']

/-- **Collective Differential Flux Law**:
at any `L > 0` where `fareyWindowEnergyT` and `fareyWindowEnergyP` are continuous,
`d/dX (X * fareyWindowEnergyQ X)|_{X=L} = fareyWindowEnergyT L - fareyWindowEnergyP L`. -/
theorem farey_collective_flux_hasDerivAt {L : ℝ} (hL : 0 < L)
    (hcontT : ContinuousAt fareyWindowEnergyT L)
    (hcontP : ContinuousAt fareyWindowEnergyP L) :
    HasDerivAt (fun X : ℝ => X * fareyWindowEnergyQ X)
      (fareyWindowEnergyT L - fareyWindowEnergyP L) L := by
  let g : ℝ → ℝ := fun t => fareyWindowEnergyT t - fareyWindowEnergyP t
  have h_eq : (fun X : ℝ => X * fareyWindowEnergyQ X) =ᶠ[nhds L]
      fun X : ℝ => ∫ t in (0 : ℝ)..X, g t := by
    filter_upwards [Ioi_mem_nhds hL] with X hX
    have hcons := farey_collective_energy_conservation hX
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_fareyWindowEnergyT hX.le)
      (intervalIntegrable_fareyWindowEnergyP hX.le)
    dsimp only [g]; linarith
  have h_int : IntervalIntegrable g volume 0 L :=
    (intervalIntegrable_fareyWindowEnergyT hL.le).sub (intervalIntegrable_fareyWindowEnergyP hL.le)
  have h_meas : StronglyMeasurableAtFilter g (nhds L) volume := by
    have hi : IntervalIntegrable g volume 0 (L + 1) :=
      (intervalIntegrable_fareyWindowEnergyT (by linarith)).sub
        (intervalIntegrable_fareyWindowEnergyP (by linarith))
    have hIoo : Set.Ioo (0 : ℝ) (L + 1) ∈ nhds L := Ioo_mem_nhds hL (by linarith)
    exact ⟨Set.Ioo (0 : ℝ) (L + 1), hIoo,
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : (0 : ℝ) ≤ L + 1)).mp hi
        |>.aestronglyMeasurable⟩
  have hderiv := intervalIntegral.integral_hasDerivAt_right h_int h_meas (hcontT.sub hcontP)
  exact hderiv.congr_of_eventuallyEq h_eq

/-- Helper: `fareyFLt` is locally constant near any non-integer real `x > 0`. -/
private lemma fareyFLt_eventuallyEq_const {x : ℝ} (hx : 0 < x)
    (hnot_int : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≠ x) :
    fareyFLt =ᶠ[nhds x] fun _ => fareyFLt x := by
  let m : ℕ := ⌈x⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.ceil_eq_zero.mp h0; linarith
  have hlt_lo : (m : ℝ) < x := Nat.lt_ceil.mp (by omega : m < ⌈x⌉₊)
  have hle_hi : x ≤ ((m + 1 : ℕ) : ℝ) := by
    have heq : m + 1 = ⌈x⌉₊ := by omega
    rw [heq]; exact Nat.le_ceil x
  have hlt_hi : x < ((m + 1 : ℕ) : ℝ) :=
    lt_of_le_of_ne hle_hi (Ne.symm (hnot_int (m + 1) (by omega)))
  have hconst : ∀ y ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      fareyFLt y = ∑ n ∈ Finset.Icc 1 m, fareyF n := by
    intro y hy
    unfold fareyFLt
    congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hlt⟩
      refine ⟨h1, ?_⟩
      have : n < m + 1 := by exact_mod_cast (lt_trans hlt hy.2)
      omega
    · rintro ⟨h1, h2⟩
      have hceil_y : ⌈y⌉₊ = m + 1 := by
        apply le_antisymm
        · exact Nat.ceil_le.mpr hy.2.le
        · have : m < ⌈y⌉₊ := Nat.lt_ceil.mpr hy.1; omega
      refine ⟨⟨h1, by omega⟩, ?_⟩
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
      linarith [hy.1]
  filter_upwards [Ioo_mem_nhds hlt_lo hlt_hi] with y hy
  rw [hconst y hy, hconst x ⟨hlt_lo, hlt_hi⟩]

private lemma continuousAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Explicit non-breakpoint corollary of the collective flux law:
if `L > 0` avoids the finite set of jump locations `r * (L / k) = n`
(`r ∈ {eA, eB, eC}`, `k, n ≥ 1`), then
`HasDerivAt (fun X => X * fareyWindowEnergyQ X) (fareyWindowEnergyT L - fareyWindowEnergyP L) L`. -/
theorem farey_collective_flux_hasDerivAt_of_non_breakpoint {L : ℝ} (hL : 0 < L)
    (hnb : ∀ (k n : ℕ), 1 ≤ k → 1 ≤ n →
      eA * (L / (k : ℝ)) ≠ (n : ℝ) ∧ eB * (L / (k : ℝ)) ≠ (n : ℝ) ∧ eC * (L / (k : ℝ)) ≠ (n : ℝ)) :
    HasDerivAt (fun X : ℝ => X * fareyWindowEnergyQ X)
      (fareyWindowEnergyT L - fareyWindowEnergyP L) L := by
  have hfloor_ev : (fun X : ℝ => ⌊eC * X⌋₊) =ᶠ[nhds L] fun _ => ⌊eC * L⌋₊ := by
    let m : ℕ := ⌊eC * L⌋₊
    have hle : (m : ℝ) ≤ eC * L := Nat.floor_le (by positivity [eC_pos])
    have hne : (m : ℝ) ≠ eC * L := by
      by_cases hm : m = 0
      · rw [hm]; norm_num; exact ⟨eC_pos.ne', hL.ne'⟩
      · have h1 := (hnb 1 m le_rfl (Nat.pos_of_ne_zero hm)).2.2
        simpa using h1.symm
    have hlo : (m : ℝ) < eC * L := lt_of_le_of_ne hle hne
    have hhi : eC * L < ((m + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (eC * L)
    have hmem : Set.Ioo ((m : ℝ) / eC) (((m + 1 : ℕ) : ℝ) / eC) ∈ nhds L :=
      Ioo_mem_nhds ((div_lt_iff₀ eC_pos).mpr (by linarith)) ((lt_div_iff₀ eC_pos).mpr (by linarith))
    filter_upwards [hmem] with X hX
    have hloX : (m : ℝ) < eC * X := by have := (div_lt_iff₀ eC_pos).mp hX.1; linarith
    have hhiX : eC * X < ((m + 1 : ℕ) : ℝ) := by have := (lt_div_iff₀ eC_pos).mp hX.2; linarith
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.floor_lt (le_trans (Nat.cast_nonneg m) hloX.le)).mpr hhiX)
    · exact Nat.le_floor hloX.le
  have hcont_P_k : ∀ k : ℕ, 1 ≤ k → ContinuousAt (fun X : ℝ => elemPf (X / (k : ℝ))) L := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hterm_cont : ∀ {r : ℝ}, 0 < r → (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≠ r * (L / (k : ℝ))) →
        ContinuousAt (fun X : ℝ => fareyFLt (r * (X / (k : ℝ))) / (r * (X / (k : ℝ)))) L := by
      intro r hr hnr
      have harg_cont : ContinuousAt (fun X : ℝ => r * (X / (k : ℝ))) L :=
        continuousAt_const.mul (continuousAt_id.div_const _)
      have harg_pos : 0 < r * (L / (k : ℝ)) := mul_pos hr (div_pos hL hk_pos)
      have hev_F : (fun X : ℝ => fareyFLt (r * (X / (k : ℝ)))) =ᶠ[nhds L]
          fun _ => fareyFLt (r * (L / (k : ℝ))) :=
        harg_cont.eventually (fareyFLt_eventuallyEq_const harg_pos hnr)
      exact (continuousAt_const.congr hev_F.symm).div harg_cont harg_pos.ne'
    have hcA := hterm_cont eA_pos (fun n hn => (hnb k n hk hn).1.symm)
    have hcB := hterm_cont eB_pos (fun n hn => (hnb k n hk hn).2.1.symm)
    have hcC := hterm_cont eC_pos (fun n hn => (hnb k n hk hn).2.2.symm)
    have hev_P : (fun X : ℝ => elemPf (X / (k : ℝ))) =ᶠ[nhds L]
        fun X : ℝ =>
          2 * fareyFLt (eB * (X / (k : ℝ))) / (eB * (X / (k : ℝ))) -
          fareyFLt (eA * (X / (k : ℝ))) / (eA * (X / (k : ℝ))) -
          fareyFLt (eC * (X / (k : ℝ))) / (eC * (X / (k : ℝ))) := by
      filter_upwards [Ioi_mem_nhds hL] with X hX
      unfold elemPf; exact ite_eq_right (not_le_of_gt (div_pos hX hk_pos))
    have hcB' : ContinuousAt (fun X : ℝ =>
        2 * fareyFLt (eB * (X / (k : ℝ))) / (eB * (X / (k : ℝ)))) L := by
      simpa [mul_div_assoc] using hcB.const_mul (2 : ℝ)
    exact ((hcB'.sub hcA).sub hcC).congr hev_P.symm
  have hcont_Q_k : ∀ k : ℕ, 1 ≤ k → ContinuousAt (fun X : ℝ => elemQf (X / (k : ℝ))) L := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hLk_pos : 0 < L / (k : ℝ) := div_pos hL hk_pos
    have hprim_Icc : IntegrableOn elemTf (Set.uIcc (0 : ℝ) (L / (k : ℝ) + 1)) volume := by
      rw [Set.uIcc_of_le (by linarith)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (intervalIntegrable_elemTf (by linarith))
    have hprim_cont : ContinuousAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, elemTf t) (L / (k : ℝ)) :=
      (intervalIntegral.continuousOn_primitive_interval hprim_Icc).continuousAt (by
        rw [Set.uIcc_of_le (by linarith)]
        exact Icc_mem_nhds hLk_pos (by linarith))
    have harg_cont : ContinuousAt (fun X : ℝ => X / (k : ℝ)) L := continuousAt_id.div_const _
    have hQ_cont : ContinuousAt (fun y : ℝ => (1 / y) * ∫ t in (0 : ℝ)..y, elemTf t) (L / (k : ℝ)) :=
      (continuousAt_const.div continuousAt_id hLk_pos.ne').mul hprim_cont
    have hev_Q : (fun X : ℝ => elemQf (X / (k : ℝ))) =ᶠ[nhds L]
        fun X : ℝ => (1 / (X / (k : ℝ))) * ∫ t in (0 : ℝ)..(X / (k : ℝ)), elemTf t := by
      filter_upwards [Ioi_mem_nhds hL] with X hX
      unfold elemQf; exact ite_eq_right (not_le_of_gt (div_pos hX hk_pos))
    exact (hQ_cont.comp_of_eq harg_cont rfl).congr hev_Q.symm
  have hcont_T_k : ∀ k : ℕ, 1 ≤ k → ContinuousAt (fun X : ℝ => elemTf (X / (k : ℝ))) L := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hev_T : (fun X : ℝ => elemTf (X / (k : ℝ))) =ᶠ[nhds L]
        fun X : ℝ => elemPf (X / (k : ℝ)) + elemQf (X / (k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hL] with X hX
      exact elemTf_eq_elemPf_add_elemQf (div_pos hX hk_pos)
    exact ((hcont_P_k k hk).add (hcont_Q_k k hk)).congr hev_T.symm
  have hcontT : ContinuousAt fareyWindowEnergyT L := by
    have hev : fareyWindowEnergyT =ᶠ[nhds L] fun X : ℝ =>
        (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
      filter_upwards [hfloor_ev] with X hX; unfold fareyWindowEnergyT; rw [hX]
    refine (continuousAt_const.mul (continuousAt_finset_sum' _ fun k hk => ?_)).congr hev.symm
    exact continuousAt_const.mul ((hcont_T_k k (Finset.mem_Icc.mp hk).1).pow 2)
  have hcontP : ContinuousAt fareyWindowEnergyP L := by
    have hev : fareyWindowEnergyP =ᶠ[nhds L] fun X : ℝ =>
        (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * L⌋₊,
          ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemPf (X / (k : ℝ)) ^ 2 := by
      filter_upwards [hfloor_ev] with X hX; unfold fareyWindowEnergyP; rw [hX]
    refine (continuousAt_const.mul (continuousAt_finset_sum' _ fun k hk => ?_)).congr hev.symm
    exact continuousAt_const.mul ((hcont_P_k k (Finset.mem_Icc.mp hk).1).pow 2)
  exact farey_collective_flux_hasDerivAt hL hcontT hcontP

end CasuCasu.FareyCollectiveEnergyFlux
