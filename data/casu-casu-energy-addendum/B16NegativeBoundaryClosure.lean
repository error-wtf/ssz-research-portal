import Mathlib
import A11DirectClosure
import B14SharpReducedCutoff
import FareyA11MellinObstruction

/-!
# B16NegativeBoundaryClosure — Negative-Part Boundary Transfer & Conditional RH Closure

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11DirectClosure` + `B14SharpReducedCutoff`
+ `FareyA11MellinObstruction` (zero `HybridB4` / `PTATGHybrid` / `grh-compact` imports,
zero `riemannZeta_two` / `hasSum_zeta_two`, zero `sorry`, zero extra axioms).
Status label: `CONDITIONAL_TRANSFER` (`casu_casu_negative_boundary_budget` and standalone
`RiemannHypothesis` remain `STRICTLY OPEN`).

Defines and proves:
1. `hardyOp`, `boundaryOp`, `moebiusBoundary`, `shortBoundarySum`, and the open hypothesis
   `NegativeBoundaryBudget κ`.
2. `hardy_dilation_commutes` and `boundary_dilation_commutes`: exact commutation with dilations.
3. `moebius_boundary_transfer` (B16.1), `moebiusBoundary_eq_zero_of_le`, and the uniform bound
   `abs_moebiusBoundary_le`: `|moebiusBoundary X| ≤ 2 * (1 + Real.log (25 / 16))` for `X > 0`.
4. `moebius_boundary_eq_short_add_O_inv_sqrt` (B16.2): unconditional sharp reduced-cutoff bound
   `|moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2)` for `X ≥ 1`
   via `B14SharpReducedCutoff.singular_tail_sharp_cutoff_uncond`.
5. `boundary_mellin_eq_ratio` and `boundary_mellin_exact` (B16.4): exact Mellin transform of
   `moebiusBoundary` on `0 < s.re`.
6. `boundary_no_zero_cancellation`: no zero `ρ` of `riemannZeta` with `1 / 2 < ρ.re < 1` is
   cancelled by the elementary window factor at `s₀ = ρ - 1`.
7. `negative_dyadic_mellin_integrable`, `negative_boundary_mellin_integrableOn`, and
   `negative_boundary_mellin_differentiableOn`: dyadic negative-part control implies absolute
   integrability and holomorphy of `F_-(s)` on `{s : ℂ | -1 / 2 < s.re}`.
8. `rh_of_negative_boundary_budget` and `rh_of_sharp_negative_boundary_budget`: conditional
   transfer from `NegativeBoundaryBudget κ` to Mathlib's `RiemannHypothesis` via Landau's
   finite Taylor continuation (`A11DirectClosure` / `LandauTaylorDirect` /
   `FiniteTaylorContinuation`), unconditional real nonvanishing (`EtaHolomorphicExtension`),
   and the functional equation (`riemannZeta_one_sub`).

**Honesty note:** Every theorem yielding `RiemannHypothesis` takes the open arithmetic
hypothesis `NegativeBoundaryBudget` explicitly. `casu_casu_negative_boundary_budget` and
standalone `RiemannHypothesis` remain `STRICTLY OPEN`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal Topology Nat ArithmeticFunction.Moebius
open Finset Real Complex MeasureTheory Filter Set Metric intervalIntegral

namespace CasuCasu.B16NegativeBoundaryClosure

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.A11BoundaryDecomposition
open CasuCasu.B14SharpReducedCutoff
open CasuCasu.FareyA11MellinObstruction
open RH.A11 RH.A11.Elem RH.A11.Dirichlet RH.A11.Zeta
open RH.A11.EtaExt RH.A11.Swap RH.A11.Continuation RH.A11.Closure

noncomputable section

/-! ### 1. Core Definitions -/

/-- Hardy averaging operator `(H T)(X) = (1 / X) * ∫₀ˣ T(t) dt`. -/
def hardyOp (T : ℝ → ℝ) (X : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..X, T t) / X

/-- Boundary fluctuation operator `(B T)(X) = T(X) - (H T)(X)`. -/
def boundaryOp (T : ℝ → ℝ) (X : ℝ) : ℝ :=
  T X - hardyOp T X

/-- Boundary fluctuation of the elementary two-window Möbius sum `RH.A11.Dirichlet.elemT`. -/
def moebiusBoundary (X : ℝ) : ℝ :=
  boundaryOp RH.A11.Dirichlet.elemT X

/-- Short signed boundary sum up to `⌊√X * exp(-κ * √(log X))⌋₊`. -/
def shortBoundarySum (κ X : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊,
    ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))

/-- **Open arithmetic hypothesis:** dyadic `L¹` budget for the negative part of
`shortBoundarySum κ` at exponent `1 / 2 + ε`. -/
def NegativeBoundaryBudget (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
    (∫ X in Y..(2 * Y), max 0 (-shortBoundarySum κ X)) ≤ C * Y ^ ((1 : ℝ) / 2 + ε)

/-! ### 2. Dilation Commutation -/

/-- The Hardy averaging operator commutes with positive dilations. -/
theorem hardy_dilation_commutes (T : ℝ → ℝ) {k X : ℝ} (hk : 0 < k) (hX : 0 < X) :
    hardyOp (fun t => T (t / k)) X = hardyOp T (X / k) := by
  unfold hardyOp
  have hsub : (∫ t in (0 : ℝ)..X, T (t / k)) = k * ∫ s in (0 : ℝ)..(X / k), T s := by
    have h := intervalIntegral.integral_comp_div (f := T) (a := (0 : ℝ)) (b := X) hk.ne'
    simpa [smul_eq_mul] using h
  rw [hsub]
  field_simp [hk.ne', hX.ne']

/-- The boundary operator `I - H` commutes with positive dilations. -/
theorem boundary_dilation_commutes (T : ℝ → ℝ) {k X : ℝ} (hk : 0 < k) (hX : 0 < X) :
    boundaryOp (fun t => T (t / k)) X = boundaryOp T (X / k) := by
  unfold boundaryOp
  rw [hardy_dilation_commutes T hk hX]

/-! ### 3. Elementary Properties & Boundary Transfer (B16.1) -/

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

private lemma harmonic_Icc_le' {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Icc a b, 1 / (n : ℝ)) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [div_self (by positivity : (a : ℝ) ≠ 0)]
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans ha hm
    have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have hneg : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    have hlog_add : Real.log ((m : ℝ) / (a : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    linarith

private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : 1 ≤ M
  · have htel : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        have hsp : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith
    linarith [htel M hM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · have h0 : M = 0 := by omega
    subst h0; simp

private lemma intervalIntegrable_finset_sum_b16 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- `elemT X = 0` for all `X ≤ 1 / eC`. -/
theorem elemT_eq_zero_of_le {X : ℝ} (hX : X ≤ 1 / eC) : elemT X = 0 := by
  by_cases hpos : 0 < X
  · rw [elemT_eq_finset_sum hpos]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnot : (n : ℝ) / X ∉ Set.Ico eA eC := fun hmem => by
      have hlt : (n : ℝ) < eC * X := (div_lt_iff₀ hpos).mp hmem.2
      have hle : eC * X ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hX eC_pos.le
        rwa [mul_one_div_cancel eC_pos.ne'] at this
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [elemW_eq_zero_of_not_mem hnot, mul_zero]
  · unfold elemT
    rw [show (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X)) = 0 from
      funext fun n => by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          have hnot : (n : ℝ) / X ∉ Set.Ico eA eC := fun hmem => by
            have hle0 : (n : ℝ) / X ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt hpos)
            linarith [hmem.1, eA_pos]
          rw [elemW_eq_zero_of_not_mem hnot, mul_zero]; rfl]
    exact tsum_zero

/-- Uniform unconditional bound `|elemT X| ≤ 1 + Real.log (25 / 16)` for all `X : ℝ`. -/
theorem abs_elemT_le (X : ℝ) : |elemT X| ≤ 1 + Real.log (25 / 16) := by
  have hlog_nn : 0 ≤ Real.log (25 / 16) := Real.log_nonneg (by norm_num)
  by_cases hX : 0 < X
  · rw [elemT_eq_finset_sum hX]
    let S : Finset ℕ := (Finset.Icc 1 ⌊eC * X⌋₊).filter (fun n => (n : ℝ) / X ∈ Set.Ico eA eC)
    have hrew : (∑ n ∈ Finset.Icc 1 ⌊eC * X⌋₊, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)) =
        ∑ n ∈ S, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hnm : (n : ℝ) / X ∉ Set.Ico eA eC := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      rw [elemW_eq_zero_of_not_mem hnm, mul_zero]
    rw [hrew]
    by_cases hne : S.Nonempty
    · let a : ℕ := S.min' hne
      let b : ℕ := S.max' hne
      have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
      have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_mem.1).1
      have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
      have hsub : S ⊆ Finset.Icc a b := fun n hn =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
      have hba : (b : ℝ) / (a : ℝ) ≤ 25 / 16 := by
        have ha_lo : eA * X ≤ (a : ℝ) := (le_div_iff₀ hX).mp ha_mem.2.1
        have hb_hi : (b : ℝ) < eC * X := (div_lt_iff₀ hX).mp hb_mem.2.2
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ))]
        have hratio : eC = (25 / 16 : ℝ) * eA := by unfold eC eA; norm_num
        have hmul : (25 / 16 : ℝ) * (eA * X) ≤ (25 / 16 : ℝ) * (a : ℝ) :=
          mul_le_mul_of_nonneg_left ha_lo (by norm_num : (0 : ℝ) ≤ 25 / 16)
        linarith [show (25 / 16 : ℝ) * (eA * X) = eC * X by rw [hratio]; ring]
      have h1a : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast ha1
      calc |∑ n ∈ S, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)|
          ≤ ∑ n ∈ S, |((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S, 1 / (n : ℝ) := Finset.sum_le_sum fun n _ => by
            rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
            have hm := abs_moebius_le_one n
            have hw := elemW_abs_le_one ((n : ℝ) / X)
            calc |(μ n : ℝ)| / (n : ℝ) * |elemW ((n : ℝ) / X)|
                ≤ (1 / (n : ℝ)) * 1 := mul_le_mul
                    (div_le_div_of_nonneg_right hm (Nat.cast_nonneg n)) hw
                    (abs_nonneg _) (by positivity)
              _ = 1 / (n : ℝ) := mul_one _
        _ ≤ ∑ n ∈ Finset.Icc a b, 1 / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := harmonic_Icc_le' ha1 hab
        _ ≤ 1 + Real.log (25 / 16) := by
            have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < a) hab)
            linarith [Real.log_le_log (div_pos hb_pos (by positivity)) hba]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
  · rw [elemT_eq_zero_of_le (le_trans (le_of_not_gt hX) (by positivity [eC_pos]))]
    simp; linarith

/-- `elemT` is Borel measurable on `ℝ`. -/
theorem elemT_measurable : Measurable elemT := by
  let S : ℕ → ℝ → ℝ := fun N x =>
    ∑ n ∈ Finset.range N, if n = 0 then 0 else ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / x)
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N =>
    Finset.measurable_sum _ fun n _ => by
      by_cases h0 : n = 0
      · simp [h0, measurable_const]
      · simp only [h0, ↓reduceIte]
        exact measurable_const.mul (elemW_measurable.comp (measurable_const.div measurable_id))
  have htend : ∀ x : ℝ, Filter.Tendsto (fun N : ℕ => S N x) Filter.atTop (nhds (elemT x)) := by
    intro x
    let K : ℕ := if 0 < x then ⌊eC * x⌋₊ + 1 else 0
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun N hN => ?_
    dsimp only [S]
    unfold elemT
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

/-- `elemT` is interval integrable on any interval `a..b`. -/
theorem intervalIntegrable_elemT (a b : ℝ) : IntervalIntegrable elemT volume a b := by
  let B : ℝ := 1 + Real.log (25 / 16)
  refine (intervalIntegrable_const (c := B)).mono_fun elemT_measurable.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])]
  exact abs_elemT_le x

/-- `moebiusBoundary X = 0` for all `X ≤ 1 / eC`. -/
theorem moebiusBoundary_eq_zero_of_le {X : ℝ} (hX : X ≤ 1 / eC) : moebiusBoundary X = 0 := by
  unfold moebiusBoundary boundaryOp hardyOp
  rw [elemT_eq_zero_of_le hX]
  have hint0 : (∫ t in (0 : ℝ)..X, elemT t) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨_, htX⟩ | ⟨_, ht0⟩
    · exact elemT_eq_zero_of_le (le_trans htX hX)
    · exact elemT_eq_zero_of_le (le_trans ht0 (by positivity [eC_pos]))
  rw [hint0, zero_div, sub_zero]

/-- Uniform unconditional bound `|moebiusBoundary X| ≤ 2 * (1 + Real.log (25 / 16))` for `X > 0`. -/
theorem abs_moebiusBoundary_le {X : ℝ} (hX : 0 < X) :
    |moebiusBoundary X| ≤ 2 * (1 + Real.log (25 / 16)) := by
  set B : ℝ := 1 + Real.log (25 / 16)
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have h1 : |elemT X| ≤ B := abs_elemT_le X
  have h2 : |hardyOp elemT X| ≤ B := by
    unfold hardyOp
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := X)
      (C := B) (f := elemT) (fun t _ => by simpa [Real.norm_eq_abs] using abs_elemT_le t)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hX] at hbd
    exact hbd
  unfold moebiusBoundary boundaryOp
  calc |elemT X - hardyOp elemT X|
      ≤ |elemT X| + |hardyOp elemT X| := abs_sub _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- Exact Möbius boundary transfer (B16.1): for every `X > 0`,
`moebiusBoundary X = ∑_{1 ≤ k ≤ ⌊eC * X⌋₊} (μ(k) / k²) * elemPf (X / k)`. -/
theorem moebius_boundary_transfer {X : ℝ} (hX : 0 < X) :
    moebiusBoundary X =
      ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ)) := by
  set N := ⌊eC * X⌋₊
  have hsum_t : ∀ t : ℝ, t ≤ X →
      elemT t = ∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ)) := by
    intro t htX
    by_cases ht_pos : 0 < t
    · rw [elemT_eq_sum_elemTf ht_pos]
      have hsub : Finset.Icc 1 ⌊eC * t⌋₊ ⊆ Finset.Icc 1 N := fun k hk =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          le_trans (Finset.mem_Icc.mp hk).2 (Nat.floor_mono (mul_le_mul_of_nonneg_left htX eC_pos.le))⟩
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      have hk_gt : ⌊eC * t⌋₊ < k := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        have := (Finset.mem_Icc.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have htk : t / (k : ℝ) ≤ 1 / eC := by
        have h1 : eC * t < (k : ℝ) := Nat.lt_of_floor_lt hk_gt
        rw [div_le_div_iff₀ hk_pos eC_pos]; linarith
      rw [CasuCasu.A11BoundaryDecomposition.elemTf_eq_zero_of_le htk, mul_zero]
    · rw [elemT_eq_zero_of_le (le_trans (le_of_not_gt ht_pos) (by positivity [eC_pos]))]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have htk : t / (k : ℝ) ≤ 1 / eC :=
        le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht_pos) hk_pos.le) (by positivity [eC_pos])
      rw [CasuCasu.A11BoundaryDecomposition.elemTf_eq_zero_of_le htk, mul_zero]
  have hterm_int : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun t : ℝ => ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ))) volume 0 X := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hi : IntervalIntegrable elemTf volume (0 * (k : ℝ)⁻¹) (X * (k : ℝ)⁻¹) := by
      rw [zero_mul]; exact intervalIntegrable_elemTf (by positivity)
    have hcomp := hi.comp_mul_right (c := (k : ℝ)⁻¹)
    rw [zero_mul, zero_div, mul_div_cancel_right₀ X (inv_ne_zero hk_pos.ne')] at hcomp
    have hdiv : IntervalIntegrable (fun t : ℝ => elemTf (t / (k : ℝ))) volume 0 X := by
      simpa [div_eq_mul_inv] using hcomp
    exact hdiv.const_mul _
  have hhardy : hardyOp elemT X =
      ∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemQf (X / (k : ℝ)) := by
    unfold hardyOp
    have hcongr : (∫ t in (0 : ℝ)..X, elemT t) =
        ∫ t in (0 : ℝ)..X, ∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (t / (k : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hX.le] at ht
      exact hsum_t t ht.2
    rw [hcongr, intervalIntegral.integral_finsetSum hterm_int, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    have hc := hardy_dilation_commutes elemTf hk_pos hX
    unfold hardyOp at hc
    rw [hc]
    unfold elemQf
    rw [ite_eq_right (not_le_of_gt (div_pos hX hk_pos))]
    congr 1
    ring
  unfold moebiusBoundary boundaryOp
  rw [elemT_eq_sum_elemTf hX, hhardy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [← mul_sub]
  congr 1
  linarith [elemTf_eq_elemPf_add_elemQf (div_pos hX hk_pos)]

/-! ### 4. Sharp Reduced-Cutoff Decomposition (B16.2) -/

/-- Unconditional sharp reduced-cutoff bound for `moebiusBoundary - shortBoundarySum` (B16.2). -/
theorem moebius_boundary_eq_short_add_O_inv_sqrt :
    ∃ κ C_P : ℝ, 0 < κ ∧ 0 < C_P ∧ ∀ X : ℝ, 1 ≤ X →
      |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2) := by
  obtain ⟨c, _, _, C_P, hc, _, _, hCP, hbd⟩ := singular_tail_sharp_cutoff_uncond
  set κ : ℝ := c / Real.sqrt 2
  have hκ_pos : 0 < κ := div_pos hc (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨κ, C_P, hκ_pos, hCP, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  set K_X : ℕ := ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊
  have hK_le : K_X ≤ ⌊eC * X⌋₊ := Nat.floor_mono (by
    have hexp1 : Real.exp (-κ * Real.sqrt (Real.log X)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])
    have hsq : Real.sqrt X ≤ X := by
      have := Real.sqrt_le_sqrt (by nlinarith : X ≤ X ^ 2)
      rwa [Real.sqrt_sq hX_pos.le] at this
    have heC : (1 : ℝ) ≤ eC := by unfold eC; norm_num
    nlinarith [Real.sqrt_nonneg X])
  have hunion : Finset.Icc 1 ⌊eC * X⌋₊ = Finset.Icc 1 K_X ∪ Finset.Ioc K_X ⌊eC * X⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K_X) (Finset.Ioc K_X ⌊eC * X⌋₊) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hsplit : moebiusBoundary X - shortBoundarySum κ X = fareyA11Tail_rand K_X X := by
    rw [moebius_boundary_transfer hX_pos, hunion, Finset.sum_union hdisj]
    unfold shortBoundarySum fareyA11Tail_rand
    change ((∑ k ∈ Finset.Icc 1 K_X, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))) +
      ∑ k ∈ Finset.Ioc K_X ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))) -
      (∑ k ∈ Finset.Icc 1 K_X, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))) = _
    ring
  rw [hsplit]
  exact (hbd X hX).2.2

/-! ### 5. Exact Mellin Transform of `moebiusBoundary` (B16.4) -/

private lemma ofReal_cpow_eq_exp_b16 {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

private lemma aestronglyMeasurable_ofReal_cpow_b16 {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioi (0 : ℝ)) (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w) (volume.restrict S) := by
  have hm : Measurable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hSm] with t ht
  exact (ofReal_cpow_eq_exp_b16 (hS ht) w).symm

/-- Continuity of `X ↦ ∫ t in 0..X, elemT t` on `ℝ`. -/
private lemma continuous_primitive_elemT : Continuous (fun X : ℝ => ∫ t in (0 : ℝ)..X, elemT t) := by
  set B : ℝ := 1 + Real.log (25 / 16)
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun X Y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB_nn]
  have hsub : (∫ t in (0 : ℝ)..X, elemT t) - (∫ t in (0 : ℝ)..Y, elemT t) =
      ∫ t in Y..X, elemT t := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_elemT 0 Y) (intervalIntegrable_elemT Y X)
    linarith
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := X)
    (C := B) (f := elemT) (fun t _ => by simpa [Real.norm_eq_abs] using abs_elemT_le t)
  simpa [Real.norm_eq_abs] using hbd

/-- `moebiusBoundary` is Borel measurable on `ℝ`. -/
theorem moebiusBoundary_measurable : Measurable moebiusBoundary := by
  unfold moebiusBoundary boundaryOp hardyOp
  exact elemT_measurable.sub (continuous_primitive_elemT.measurable.div measurable_id)

/-- Mellin–Laplace integral substitution `X = exp u` on `Ioi 1` for complex integrands. -/
private lemma mellin_Ioi_one_eq_laplace (f : ℝ → ℝ) (s : ℂ) :
    (∫ X in Set.Ioi (1 : ℝ), (f X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      laplaceC (fun u => f (Real.exp u)) s := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext X; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr hu
    · intro hX; exact ⟨Real.log X, Real.log_pos hX, Real.exp_log (by linarith)⟩
  rw [← himg]
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt Real.exp (Real.exp u) (Set.Ioi (0 : ℝ)) u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    Real.exp_injective.injOn]
  unfold laplaceC
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have he : 0 < Real.exp u := Real.exp_pos u
  rw [abs_of_pos he, Complex.real_smul, ofReal_cpow_eq_exp_b16 he, Real.log_exp,
      Complex.ofReal_exp]
  calc Complex.exp (u : ℂ) * ((f (Real.exp u) : ℂ) * Complex.exp ((-s - 1) * (u : ℂ)))
      = (f (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp ((-s - 1) * (u : ℂ))) := by ring
    _ = (f (Real.exp u) : ℂ) * Complex.exp ((u : ℂ) + (-s - 1) * (u : ℂ)) := by rw [← Complex.exp_add]
    _ = (f (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) := by congr 2; ring

/-- `X ↦ (elemT X : ℂ) * X^(-s-1)` is integrable on `Ioi 0` for `0 < s.re`. -/
theorem elemT_mellin_integrableOn {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun X : ℝ => (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · set B : ℝ := (1 + Real.log (25 / 16)) * eC ^ (s.re + 1)
    have hm : AEStronglyMeasurable (fun X : ℝ => (elemT X : ℂ) * (X : ℂ) ^ (-s - 1))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (Complex.continuous_ofReal.measurable.comp elemT_measurable).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioc (fun _ h => h.1) (-s - 1))
    refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
    by_cases hle : X ≤ 1 / eC
    · rw [elemT_eq_zero_of_le hle, Complex.ofReal_zero, zero_mul, norm_zero]
      dsimp [B]
      exact mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
        (Real.rpow_nonneg eC_pos.le _)
    · push Not at hle
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX.1, show (-s - 1).re = -s.re - 1 by simp]
      have hpow : X ^ (-s.re - 1) ≤ (1 / eC) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos (div_pos zero_lt_one eC_pos) hle.le (by linarith)
      have hval : (1 / eC) ^ (-s.re - 1) = eC ^ (s.re + 1) := by
        rw [one_div, Real.inv_rpow eC_pos.le, ← Real.rpow_neg eC_pos.le]
        congr 1; ring
      rw [hval] at hpow
      exact mul_le_mul (abs_elemT_le X) hpow (Real.rpow_nonneg hX.1.le _)
        (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
  · have hm : AEStronglyMeasurable (fun X : ℝ => (elemT X : ℂ) * (X : ℂ) ^ (-s - 1))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp elemT_measurable).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioi
          (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
    refine ⟨hm, ?_⟩
    have hlint := RH.A11.mellin_lintegral_eq_laplace (fun u => ENNReal.ofReal |elemT (Real.exp u)|) s.re
    have hlt_lap := (elemT_laplace_integrableOn hs).hasFiniteIntegral
    have hlhs : (∫⁻ X in Set.Ioi (1 : ℝ), ‖(elemT X : ℂ) * (X : ℂ) ^ (-s - 1)‖ₑ) =
        ∫⁻ X in Set.Ioi (1 : ℝ), ENNReal.ofReal |elemT (Real.exp (Real.log X))| *
          ENNReal.ofReal (X ^ (-s.re - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      rw [Real.exp_log hX_pos, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp,
          ENNReal.ofReal_mul (abs_nonneg _)]
    have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal |elemT (Real.exp u)| *
          ENNReal.ofReal (Real.exp (-s.re * u))) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ‖(elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (-s * (u : ℂ)).re = -s.re * u by simp, ENNReal.ofReal_mul (abs_nonneg _)]
    change (∫⁻ X in Set.Ioi (1 : ℝ), ‖(elemT X : ℂ) * (X : ℂ) ^ (-s - 1)‖ₑ) < ⊤
    rw [hlhs, hlint, hrhs]
    exact hlt_lap

/-- Exact Mellin transform of `elemT` on `0 < s.re`. -/
theorem elemT_mellin_eq_ratio {s : ℂ} (hs : 0 < s.re) :
    (∫ X in Set.Ioi (0 : ℝ), (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      mellinElemW s / riemannZeta (s + 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro x h1 h2; exact not_lt_of_ge h1.2 h2
  have hint := elemT_mellin_integrableOn hs
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (by intro x hx; exact hx.1))
    (hint.mono_set (by intro x hx; exact Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))]
  have hleft : (∫ X in Set.Ioc (0 : ℝ) 1, (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      mellinElemW s := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hcongr : (∫ X in Set.Ioo (0 : ℝ) 1, (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
        ∫ X in Set.Ioo (0 : ℝ) 1, (elemTf X : ℂ) * (X : ℂ) ^ (-s - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun X hX => by
        rw [elemT_eq_elemW_inv_of_lt_one hX.1 hX.2, elemTf_eq_elemW_inv_on_Ioc hX.1 hX.2.le]
    rw [hcongr, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        mellin_elemTf_Ioc_eq_mellinElemW hs0]
  have hright : (∫ X in Set.Ioi (1 : ℝ), (elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      ((riemannZeta (s + 1))⁻¹ - 1) * mellinElemW s := by
    rw [mellin_Ioi_one_eq_laplace elemT s]
    unfold laplaceC
    rw [elemT_laplace_eq_LSeries_mul_mellin hs]
    have h1s : 1 < (1 + s).re := by simp; linarith
    rw [LSeries_moebius_eq_inv_riemannZeta h1s, show 1 + s = s + 1 by ring,
        ← mellinElemW_eq_closed hs0]
  rw [hleft, hright]
  have hz_ne : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  field_simp [hz_ne]
  ring

/-- Tail power integral `∫ t^∞ X^(-s-2) dX = t^(-s-1) / (s + 1)` for `t > 0`, `0 < s.re`. -/
private lemma integral_Ioi_cpow_neg_sub_two {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : 0 < s.re) :
    (∫ X in Set.Ioi t, (X : ℂ) ^ (-s - 2)) = (t : ℂ) ^ (-s - 1) / (s + 1) := by
  have hs1_ne : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hderiv : ∀ X ∈ Set.Ici t,
      HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s - 1)) / (s + 1)) ((X : ℂ) ^ (-s - 2)) X := by
    intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le ht hX
    have hX_ne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s - 1))
        ((-s - 1) * (X : ℂ) ^ (-s - 1 - 1)) X := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (-s - 1)) ((-s - 1) * (X : ℂ) ^ (-s - 1 - 1)) (X : ℂ) := by
        simpa using (hasDerivAt_id (X : ℂ)).cpow_const (c := -s - 1) (Or.inl (by exact_mod_cast hX_pos))
      simpa using hc.comp_ofReal
    have h2 := h1.neg.div_const (s + 1)
    convert h2 using 1
    rw [show -s - 1 - 1 = -s - 2 by ring]
    field_simp [hs1_ne]
    ring
  have hint : IntegrableOn (fun X : ℝ => (X : ℂ) ^ (-s - 2)) (Set.Ioi t) volume := by
    have hr : IntegrableOn (fun X : ℝ => X ^ (-s.re - 2)) (Set.Ioi t) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    refine hr.mono' (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioi
      (fun _ h => lt_trans ht h) (-s - 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hX_pos : 0 < X := lt_trans ht hX
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 2).re = -s.re - 2 by simp]
  have htend : Tendsto (fun x : ℝ => -((x : ℂ) ^ (-s - 1)) / (s + 1)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => x ^ (-s.re - 1) / ‖s + 1‖) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).div_const ‖s + 1‖
        |>.congr fun x => by congr 2; ring
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        show (-s - 1).re = -s.re - 1 by simp]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv t (Set.mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
    (fun X hX => hderiv X (Set.mem_Ici.mpr hX.le)) hint htend
  rw [hval]; ring

/-- Joint Fubini integrability & exact Mellin transform of `hardyOp elemT` on `0 < s.re`. -/
private lemma hardyOp_elemT_mellin_aux {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun X : ℝ => (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ X in Set.Ioi (0 : ℝ), (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      (1 / (s + 1)) * ∫ t in Set.Ioi (0 : ℝ), (elemT t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℂ := fun p =>
    if p.2 < p.1 then (elemT p.2 : ℂ) * (p.1 : ℂ) ^ (-s - 2) else 0
  have hK_meas : AEStronglyMeasurable K (μ₀.prod μ₀) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hm_t : Measurable (fun p : ℝ × ℝ => (elemT p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (elemT_measurable.comp measurable_snd)
    have hm_X : Measurable (fun p : ℝ × ℝ => Complex.exp ((-s - 2) * (Real.log p.1 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp measurable_fst)))
    have hm_base : Measurable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then (elemT p.2 : ℂ) * Complex.exp ((-s - 2) * (Real.log p.1 : ℂ)) else 0) :=
      Measurable.ite hset (hm_t.mul hm_X) measurable_const
    refine hm_base.aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ p ∂(μ₀.prod μ₀), p.1 ∈ Set.Ioi (0 : ℝ) := by
      have : ∀ᵐ X ∂μ₀, X ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst this
    filter_upwards [hae] with p hp
    dsimp only [K]
    by_cases hlt : p.2 < p.1
    · simp [hlt, ofReal_cpow_eq_exp_b16 hp (-s - 2)]
    · simp [hlt]
  have hK_int : Integrable K (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hK_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hr : IntegrableOn (fun X : ℝ => |elemT t| * X ^ (-s.re - 2)) (Set.Ioi t) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) ht_pos).const_mul |elemT t|
      have hind : Integrable (fun X : ℝ => (Set.Ioi t).indicator
          (fun x => |elemT t| * x ^ (-s.re - 2)) X) μ₀ :=
        (IntegrableOn.integrable_indicator hr measurableSet_Ioi).integrableOn
      have hsec_m : AEStronglyMeasurable (fun X : ℝ => K (X, t)) μ₀ := by
        have hm : AEStronglyMeasurable (fun X : ℝ =>
            (Set.Ioi t).indicator (fun x => (elemT t : ℂ) * (x : ℂ) ^ (-s - 2)) X) μ₀ := by
          have hm1 : AEStronglyMeasurable (fun x : ℝ => (elemT t : ℂ) * (x : ℂ) ^ (-s - 2)) μ₀ :=
            (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioi (fun _ h => h) (-s - 2)).const_mul _
          exact hm1.indicator measurableSet_Ioi
        refine hm.congr ?_
        filter_upwards with X
        dsimp only [K]
        by_cases hlt : t < X <;> simp [hlt]
      refine hind.mono' hsec_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      dsimp only [K]
      by_cases hlt : t < X
      · simp only [hlt, ↓reduceIte, Set.indicator_of_mem (show X ∈ Set.Ioi t from hlt)]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hX, show (-s - 2).re = -s.re - 2 by simp]
      · simp [hlt]
    · have hdom := (elemT_mellin_integrableOn hs).norm.const_mul (1 / (s.re + 1))
      refine hdom.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have heq_sec : (∫ X, ‖K (X, t)‖ ∂μ₀) = |elemT t| * ∫ X in Set.Ioi t, X ^ (-s.re - 2) := by
        have hsub : Set.Ioi t ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_trans ht_pos hx
        have hrew : (∫ X, ‖K (X, t)‖ ∂μ₀) =
            ∫ X in Set.Ioi (0 : ℝ), (Set.Ioi t).indicator (fun x => |elemT t| * x ^ (-s.re - 2)) X := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
          dsimp only [K]
          by_cases hlt : t < X
          · simp only [hlt, ↓reduceIte, Set.indicator_of_mem (show X ∈ Set.Ioi t from hlt)]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_cpow_eq_rpow_re_of_pos hX, show (-s - 2).re = -s.re - 2 by simp]
          · simp [hlt]
        rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_self_of_subset_right hsub, MeasureTheory.integral_const_mul]
      rw [heq_sec, integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) ht_pos,
          show -s.re - 2 + 1 = -s.re - 1 by ring,
          show -t ^ (-s.re - 1) / (-s.re - 1) = (1 / (s.re + 1)) * t ^ (-s.re - 1) by
            have hne : s.re + 1 ≠ 0 := by linarith
            have hne2 : -s.re - 1 ≠ 0 := by linarith
            field_simp [hne, hne2]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, show (-s - 1).re = -s.re - 1 by simp]
      ring
  have hinner_X : ∀ X ∈ Set.Ioi (0 : ℝ),
      (∫ t, K (X, t) ∂μ₀) = (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1) := by
    intro X hX
    have hX_pos : 0 < X := hX
    have hX_ne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
    have hrew : (∫ t, K (X, t) ∂μ₀) =
        (∫ t in Set.Ioo (0 : ℝ) X, (elemT t : ℂ)) * (X : ℂ) ^ (-s - 2) := by
      have hsub : Set.Ioo (0 : ℝ) X ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
      rw [← MeasureTheory.integral_mul_const,
          ← Set.inter_eq_self_of_subset_right hsub,
          ← MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      dsimp only [K]
      by_cases hlt : t < X
      · rw [ite_eq_left hlt, Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) X from ⟨ht, hlt⟩)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem (fun hm => hlt hm.2)]
    rw [hrew, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hX_pos.le, intervalIntegral.integral_ofReal]
    unfold hardyOp
    rw [Complex.ofReal_div,
        show (X : ℂ) ^ (-s - 2) = (X : ℂ) ^ (-s - 1) / (X : ℂ) by
          rw [show -s - 2 = (-s - 1) + (-1) by ring, Complex.cpow_add _ _ hX_ne,
              Complex.cpow_neg_one, div_eq_mul_inv]]
    ring
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ X, K (X, t) ∂μ₀) = (1 / (s + 1)) * ((elemT t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hsub : Set.Ioi t ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_trans ht_pos hx
    have hrew : (∫ X, K (X, t) ∂μ₀) =
        (elemT t : ℂ) * ∫ X in Set.Ioi t, (X : ℂ) ^ (-s - 2) := by
      rw [← MeasureTheory.integral_const_mul,
          ← Set.inter_eq_self_of_subset_right hsub,
          ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun X _ => ?_
      dsimp only [K]
      by_cases hlt : t < X
      · rw [ite_eq_left hlt, Set.indicator_of_mem (show X ∈ Set.Ioi t from hlt)]
      · rw [ite_eq_right hlt, Set.indicator_of_notMem (show X ∉ Set.Ioi t from hlt)]
    rw [hrew, integral_Ioi_cpow_neg_sub_two ht_pos hs]
    ring
  constructor
  · exact hK_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      exact hinner_X X hX)
  · calc (∫ X in Set.Ioi (0 : ℝ), (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1))
        = ∫ X, (∫ t, K (X, t) ∂μ₀) ∂μ₀ :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun X hX => (hinner_X X hX).symm
      _ = ∫ t, (∫ X, K (X, t) ∂μ₀) ∂μ₀ := MeasureTheory.integral_integral_swap hK_int
      _ = ∫ t in Set.Ioi (0 : ℝ), (1 / (s + 1)) * ((elemT t : ℂ) * (t : ℂ) ^ (-s - 1)) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner_t
      _ = (1 / (s + 1)) * ∫ t in Set.Ioi (0 : ℝ), (elemT t : ℂ) * (t : ℂ) ^ (-s - 1) :=
          MeasureTheory.integral_const_mul _ _

/-- `X ↦ (moebiusBoundary X : ℂ) * X^(-s-1)` is integrable on `Ioi 0` for `0 < s.re`. -/
theorem boundary_mellin_integrableOn {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun X : ℝ => (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1))
      (Set.Ioi (0 : ℝ)) volume := by
  have hrew : (fun X : ℝ => (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      fun X => (elemT X : ℂ) * (X : ℂ) ^ (-s - 1) -
        (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1) := by
    funext X; unfold moebiusBoundary boundaryOp; push_cast; ring
  rw [hrew]
  exact (elemT_mellin_integrableOn hs).sub (hardyOp_elemT_mellin_aux hs).1

/-- Exact Mellin transform ratio identity for `moebiusBoundary` on `0 < s.re`. -/
theorem boundary_mellin_eq_ratio {s : ℂ} (hs : 0 < s.re) :
    (∫ X in Set.Ioi (0 : ℝ), (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      (s / (s + 1)) * (mellinElemW s / riemannZeta (s + 1)) := by
  have hs1_ne : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hrew : (fun X : ℝ => (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      fun X => (elemT X : ℂ) * (X : ℂ) ^ (-s - 1) -
        (hardyOp elemT X : ℂ) * (X : ℂ) ^ (-s - 1) := by
    funext X; unfold moebiusBoundary boundaryOp; push_cast; ring
  have ⟨hH_int, hH_eq⟩ := hardyOp_elemT_mellin_aux hs
  rw [hrew, MeasureTheory.integral_sub (elemT_mellin_integrableOn hs) hH_int,
      hH_eq, elemT_mellin_eq_ratio hs]
  field_simp [hs1_ne]
  ring

/-- **Exact Mellin transform of `moebiusBoundary` (B16.4):** for every `s : ℂ` with `0 < s.re`,
`∫ X in Ioi 0, (moebiusBoundary X : ℂ) * X^(-s-1) = -(eA^s * (1 - (5/4)^s)^2) / ((s + 1) * ζ(s + 1))`. -/
theorem boundary_mellin_exact {s : ℂ} (hs : 0 < s.re) :
    (∫ X in Set.Ioi (0 : ℝ), (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      -((eA : ℂ) ^ s * (1 - ((5 / 4 : ℝ) : ℂ) ^ s) ^ 2) / ((s + 1) * riemannZeta (s + 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1_ne : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz_ne : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  rw [boundary_mellin_eq_ratio hs, mellinElemW_factor hs0]
  have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by norm_num
  rw [h54]
  field_simp [hs0, hs1_ne, hz_ne]

/-! ### 6. Non-Cancellation of Off-Line Zeros -/

/-- No zero `ρ` of `riemannZeta` in `1 / 2 < ρ.re < 1` is cancelled by the boundary Mellin
numerator or denominator factor at `s₀ = ρ - 1`. -/
theorem boundary_no_zero_cancellation {ρ : ℂ}
    (hlo : 1 / 2 < ρ.re) (hhi : ρ.re < 1) (_hz : riemannZeta ρ = 0) :
    let s₀ := ρ - 1;
    -1 / 2 < s₀.re ∧ s₀.re < 0 ∧
      s₀ + 1 ≠ 0 ∧ 1 - ((5 / 4 : ℝ) : ℂ) ^ s₀ ≠ 0 ∧ (eA : ℂ) ^ s₀ ≠ 0 := by
  dsimp only
  set s₀ : ℂ := ρ - 1
  have hre_lo : -1 / 2 < s₀.re := by simp [s₀]; linarith
  have hre_hi : s₀.re < 0 := by simp [s₀]; linarith
  have hs1_ne : s₀ + 1 ≠ 0 := by
    have : s₀ + 1 = ρ := by dsimp [s₀]; ring
    rw [this]; intro h; rw [h, Complex.zero_re] at hlo; linarith
  have hq_ne : 1 - ((5 / 4 : ℝ) : ℂ) ^ s₀ ≠ 0 := by
    intro h
    have heq : ((5 / 4 : ℝ) : ℂ) ^ s₀ = 1 := (sub_eq_zero.mp h).symm
    have hnorm : (5 / 4 : ℝ) ^ s₀.re = 1 := by
      have := congrArg norm heq
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5 / 4), norm_one] at this
      exact this
    have hlt : (5 / 4 : ℝ) ^ s₀.re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hre_hi
    linarith
  have hA_ne : (eA : ℂ) ^ s₀ ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast eA_pos.ne')]
    exact Complex.exp_ne_zero _
  exact ⟨hre_lo, hre_hi, hs1_ne, hq_ne, hA_ne⟩

/-! ### 7. Dyadic Negative-Part Integrability & Holomorphy -/

private lemma measurable_elemPf : Measurable elemPf := by
  unfold elemPf
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  have hterm : ∀ c : ℝ, Measurable (fun Y : ℝ => fareyFLt (c * Y) / (c * Y)) := fun c =>
    (measurable_fareyFLt.comp (measurable_const.mul measurable_id)).div
      (measurable_const.mul measurable_id)
  have htermB : Measurable (fun Y : ℝ => 2 * fareyFLt (eB * Y) / (eB * Y)) :=
    (measurable_const.mul (measurable_fareyFLt.comp (measurable_const.mul measurable_id))).div
      (measurable_const.mul measurable_id)
  exact (htermB.sub (hterm eA)).sub (hterm eC)

private lemma abs_elemPf_le_four (Y : ℝ) : |elemPf Y| ≤ 4 := by
  have hterm : ∀ v : ℝ, 0 < v → |fareyFLt v / v| ≤ 1 := fun v hv => by
    rw [abs_div, abs_of_pos hv, div_le_one hv]
    unfold fareyFLt
    calc |∑ n ∈ (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v), fareyF n|
        ≤ ∑ n ∈ (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v), |fareyF n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => abs_fareyF_le_one n
      _ = (((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)).card : ℝ) := by simp
      _ ≤ (⌊v⌋₊ : ℝ) := by
          have hsub : (Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v) ⊆
              Finset.Icc 1 ⌊v⌋₊ := fun n hn => by
            rcases Finset.mem_filter.mp hn with ⟨hnI, hlt⟩
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, Nat.le_floor hlt.le⟩
          have hc : ((Finset.Icc 1 ⌈v⌉₊).filter (fun n : ℕ => (n : ℝ) < v)).card ≤ ⌊v⌋₊ :=
            (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hc
      _ ≤ v := Nat.floor_le hv.le
  unfold elemPf
  by_cases hY : Y ≤ 0
  · simp [hY]
  · push Not at hY
    rw [ite_eq_right (not_le_of_gt hY)]
    have hA := hterm (eA * Y) (mul_pos eA_pos hY)
    have hB := hterm (eB * Y) (mul_pos eB_pos hY)
    have hC := hterm (eC * Y) (mul_pos eC_pos hY)
    calc |2 * fareyFLt (eB * Y) / (eB * Y) - fareyFLt (eA * Y) / (eA * Y) -
            fareyFLt (eC * Y) / (eC * Y)|
        ≤ |2 * (fareyFLt (eB * Y) / (eB * Y)) - fareyFLt (eA * Y) / (eA * Y)| +
            |fareyFLt (eC * Y) / (eC * Y)| := by
          have := abs_sub (2 * (fareyFLt (eB * Y) / (eB * Y)) - fareyFLt (eA * Y) / (eA * Y))
            (fareyFLt (eC * Y) / (eC * Y))
          rwa [show 2 * fareyFLt (eB * Y) / (eB * Y) = 2 * (fareyFLt (eB * Y) / (eB * Y)) by ring]
      _ ≤ |2 * (fareyFLt (eB * Y) / (eB * Y))| + |fareyFLt (eA * Y) / (eA * Y)| +
            |fareyFLt (eC * Y) / (eC * Y)| := by linarith [abs_sub (2 * (fareyFLt (eB * Y) / (eB * Y))) (fareyFLt (eA * Y) / (eA * Y))]
      _ = 2 * |fareyFLt (eB * Y) / (eB * Y)| + |fareyFLt (eA * Y) / (eA * Y)| +
            |fareyFLt (eC * Y) / (eC * Y)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 := by linarith

private lemma measurable_shortBoundarySum (κ : ℝ) : Measurable (shortBoundarySum κ) := by
  let R : ℝ → ℝ := fun X => Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))
  have hR_m : Measurable R :=
    Real.continuous_sqrt.measurable.mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp Real.measurable_log)))
  have hfl_m : Measurable (fun X : ℝ => ⌊R X⌋₊) := by
    refine measurable_to_countable' fun m => ?_
    change MeasurableSet {X : ℝ | ⌊R X⌋₊ = m}
    by_cases hm : m = 0
    · subst hm
      have heq : {X : ℝ | ⌊R X⌋₊ = 0} = R ⁻¹' Set.Iio 1 := by
        ext X; simp [Nat.floor_eq_zero]
      rw [heq]; exact hR_m measurableSet_Iio
    · have heq : {X : ℝ | ⌊R X⌋₊ = m} = R ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
        ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
        constructor
        · intro h; subst h
          have hnn : 0 ≤ R X := by
            by_contra hneg; push Not at hneg
            have := Nat.floor_eq_zero.mpr (by linarith : R X < 1)
            exact hm this
          exact ⟨Nat.floor_le hnn, Nat.lt_floor_add_one (R X)⟩
        · rintro ⟨h1, h2⟩
          exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h1) |>.mpr ⟨h1, h2⟩
      rw [heq]; exact hR_m measurableSet_Ico
  have hrew : shortBoundarySum κ = fun X : ℝ =>
      ∑' k : ℕ, if 1 ≤ k ∧ k ≤ ⌊R X⌋₊ then ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ)) else 0 := by
    funext X
    unfold shortBoundarySum
    symm
    refine (tsum_eq_sum (s := Finset.Icc 1 ⌊R X⌋₊) fun k hk => ?_).trans ?_
    · have hnot : ¬ (1 ≤ k ∧ k ≤ ⌊R X⌋₊) := fun h => hk (Finset.mem_Icc.mpr h)
      simp [hnot]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hk)]
  rw [hrew]
  refine Measurable.tsum fun k => ?_
  have hset : MeasurableSet {X : ℝ | 1 ≤ k ∧ k ≤ ⌊R X⌋₊} := by
    by_cases hk1 : 1 ≤ k
    · have : {X : ℝ | 1 ≤ k ∧ k ≤ ⌊R X⌋₊} = (fun X => ⌊R X⌋₊) ⁻¹' Set.Ici k := by
        ext X; simp [hk1]
      rw [this]; exact hfl_m measurableSet_Ici
    · have : {X : ℝ | 1 ≤ k ∧ k ≤ ⌊R X⌋₊} = ∅ := by ext X; simp [hk1]
      rw [this]; exact MeasurableSet.empty
  exact Measurable.ite hset
    (measurable_const.mul (measurable_elemPf.comp (measurable_id.div_const (k : ℝ))))
    measurable_const

private lemma abs_shortBoundarySum_le_eight (κ X : ℝ) : |shortBoundarySum κ X| ≤ 8 := by
  unfold shortBoundarySum
  calc |∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊,
          ((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))|
      ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊,
          |((μ k : ℝ) / (k : ℝ) ^ 2) * elemPf (X / (k : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊,
          (1 / (k : ℝ) ^ 2) * 4 := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _))
          (abs_elemPf_le_four _) (abs_nonneg _) (by positivity)
    _ = (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X * Real.exp (-κ * Real.sqrt (Real.log X))⌋₊,
          (1 : ℝ) / (k : ℝ) ^ 2) * 4 := by rw [Finset.sum_mul]
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two _) (by norm_num)
    _ = 8 := by norm_num

/-- **Dyadic negative-part Mellin integrability:** from the sharp tail bound and
`NegativeBoundaryBudget κ`, `max 0 (-moebiusBoundary X) * X^(-σ-1)` is integrable on `(1, ∞)`
for every `σ > -1 / 2`. -/
theorem negative_dyadic_mellin_integrable {κ C_P : ℝ} (hCP : 0 ≤ C_P)
    (hdiff : ∀ X : ℝ, 1 ≤ X →
      |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2))
    (hbud : NegativeBoundaryBudget κ) {σ : ℝ} (hσ : -1 / 2 < σ) :
    IntegrableOn (fun X : ℝ => max 0 (-moebiusBoundary X) * X ^ (-σ - 1))
      (Set.Ioi (1 : ℝ)) volume := by
  set ε : ℝ := (σ + 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC_nn, hC_bd⟩ := hbud ε hε_pos
  have hm_S : Measurable (fun X : ℝ => max 0 (-shortBoundarySum κ X)) :=
    measurable_const.max (measurable_shortBoundarySum κ).neg
  have hm_B : Measurable (fun X : ℝ => max 0 (-moebiusBoundary X)) :=
    measurable_const.max moebiusBoundary_measurable.neg
  have hm_S_pow : Measurable (fun X : ℝ => max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)) :=
    hm_S.mul (measurable_id.pow_const (-σ - 1))
  have hm_B_pow : Measurable (fun X : ℝ => max 0 (-moebiusBoundary X) * X ^ (-σ - 1)) :=
    hm_B.mul (measurable_id.pow_const (-σ - 1))
  have hint_S : IntegrableOn (fun X : ℝ => max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1))
      (Set.Ioi (1 : ℝ)) volume := by
    refine ⟨hm_S_pow.aestronglyMeasurable, ?_⟩
    have hcov : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
      ext X; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hX
        have hpos : 0 < Real.log X / Real.log 2 :=
          div_pos (Real.log_pos hX) (Real.log_pos (by norm_num))
        set n : ℕ := ⌈Real.log X / Real.log 2⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈Real.log X / Real.log 2⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (fun h0 => by linarith [Nat.ceil_eq_zero.mp h0])
        refine ⟨n, ?_, ?_⟩
        · have hlt : (n : ℝ) < Real.log X / Real.log 2 :=
            Nat.lt_ceil.mp (by omega : n < ⌈Real.log X / Real.log 2⌉₊)
          have hlog : (n : ℝ) * Real.log 2 < Real.log X :=
            (lt_div_iff₀ (Real.log_pos (by norm_num))).mp hlt
          have := Real.exp_lt_exp.mpr hlog
          rwa [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
        · have hle : Real.log X / Real.log 2 ≤ ((n + 1 : ℕ) : ℝ) := by
            rw [show n + 1 = ⌈Real.log X / Real.log 2⌉₊ by omega]
            exact Nat.le_ceil _
          have hlog : Real.log X ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 :=
            (div_le_iff₀ (Real.log_pos (by norm_num))).mp hle
          have := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
      · rintro ⟨n, h1, _⟩
        exact lt_of_le_of_lt (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) h1
    have hsum_r : Summable (fun n : ℕ => C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      have hlt : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt).mul_left C
    have hdyad : ∀ n : ℕ,
        (∫⁻ X in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      intro n
      set Y : ℝ := (2 : ℝ) ^ n
      have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hY_pos : 0 < Y := by linarith
      have h2Y : (2 : ℝ) ^ (n + 1) = 2 * Y := by dsimp [Y]; ring
      rw [h2Y]
      have hle_pt : ∀ X ∈ Set.Ioc Y (2 * Y),
          ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ ≤
          ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (max 0 (-shortBoundarySum κ X)) := by
        intro X hX
        have hX_pos : 0 < X := lt_trans hY_pos hX.1
        have hnn : 0 ≤ max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1) :=
          mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)
        rw [← ofReal_norm, Real.norm_of_nonneg hnn, mul_comm,
            ENNReal.ofReal_mul (Real.rpow_nonneg hX_pos.le _)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hY_pos hX.1.le (by linarith))
      have hint_Y : IntegrableOn (fun X : ℝ => max 0 (-shortBoundarySum κ X)) (Set.Ioc Y (2 * Y)) volume := by
        refine (integrableOn_const (C := (8 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          hm_S.aestronglyMeasurable ?_
        filter_upwards with X
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (le_trans (neg_le_abs _) (abs_shortBoundarySum_le_eight κ X))
      calc ∫⁻ X in Set.Ioc Y (2 * Y), ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ
          ≤ ∫⁻ X in Set.Ioc Y (2 * Y),
              ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (max 0 (-shortBoundarySum κ X)) :=
            setLIntegral_mono' measurableSet_Ioc hle_pt
        _ = ENNReal.ofReal (Y ^ (-σ - 1)) *
              ∫⁻ X in Set.Ioc Y (2 * Y), ENNReal.ofReal (max 0 (-shortBoundarySum κ X)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Y ^ (-σ - 1)) *
              ENNReal.ofReal (∫ X in Y..(2 * Y), max 0 (-shortBoundarySum κ X)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_Y
                  (Filter.Eventually.of_forall fun _ => le_max_left _ _),
                ← intervalIntegral.integral_of_le (by linarith : Y ≤ 2 * Y)]
        _ ≤ ENNReal.ofReal (Y ^ (-σ - 1)) * ENNReal.ofReal (C * Y ^ ((1 : ℝ) / 2 + ε)) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hC_bd Y hY1)) zero_le
        _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hY_pos.le _)]
            congr 1
            have hexp : Y ^ (-σ - 1) * Y ^ ((1 : ℝ) / 2 + ε) = ((2 : ℝ) ^ (-ε)) ^ n := by
              rw [← Real.rpow_add hY_pos, show (-σ - 1) + ((1 : ℝ) / 2 + ε) = -ε by dsimp [ε]; ring]
              dsimp [Y]
              rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            calc Y ^ (-σ - 1) * (C * Y ^ ((1 : ℝ) / 2 + ε))
                = C * (Y ^ (-σ - 1) * Y ^ ((1 : ℝ) / 2 + ε)) := by ring
              _ = C * ((2 : ℝ) ^ (-ε)) ^ n := by rw [hexp]
    have hle_tot : (∫⁻ X in Set.Ioi (1 : ℝ), ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, C * ((2 : ℝ) ^ (-ε)) ^ n) := by
      rw [hcov]
      calc ∫⁻ X in ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
              ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ
          ≤ ∑' n : ℕ, ∫⁻ X in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
              ‖max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1)‖ₑ :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ n) :=
            ENNReal.tsum_le_tsum hdyad
        _ = ENNReal.ofReal (∑' n : ℕ, C * ((2 : ℝ) ^ (-ε)) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_r).symm
    exact lt_of_le_of_lt hle_tot ENNReal.ofReal_lt_top
  have hint_err : IntegrableOn (fun X : ℝ => C_P * X ^ (-σ - 3 / 2)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 3 / 2 < -1) zero_lt_one).const_mul C_P
  refine (hint_S.add hint_err).mono' hm_B_pow.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hX_pos : 0 < X := lt_trans zero_lt_one hX
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _))]
  have hneg_bd : max 0 (-moebiusBoundary X) ≤
      max 0 (-shortBoundarySum κ X) + C_P * X ^ (-(1 : ℝ) / 2) := by
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hCP (Real.rpow_nonneg hX_pos.le _))) ?_
    have h1 := (abs_le.mp (hdiff X hX.le)).1
    linarith [le_max_right (0 : ℝ) (-shortBoundarySum κ X)]
  calc max 0 (-moebiusBoundary X) * X ^ (-σ - 1)
      ≤ (max 0 (-shortBoundarySum κ X) + C_P * X ^ (-(1 : ℝ) / 2)) * X ^ (-σ - 1) :=
        mul_le_mul_of_nonneg_right hneg_bd (Real.rpow_nonneg hX_pos.le _)
    _ = max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1) + C_P * (X ^ (-(1 : ℝ) / 2) * X ^ (-σ - 1)) := by
        ring
    _ = max 0 (-shortBoundarySum κ X) * X ^ (-σ - 1) + C_P * X ^ (-σ - 3 / 2) := by
        rw [← Real.rpow_add hX_pos]; congr 3; ring

/-- Complex Mellin integrand of the negative part of `moebiusBoundary` is integrable on `(1, ∞)`
for every `s : ℂ` with `-1 / 2 < s.re`. -/
theorem negative_boundary_mellin_integrableOn {κ C_P : ℝ} (hCP : 0 ≤ C_P)
    (hdiff : ∀ X : ℝ, 1 ≤ X →
      |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2))
    (hbud : NegativeBoundaryBudget κ) {s : ℂ} (hs : -1 / 2 < s.re) :
    IntegrableOn (fun X : ℝ => ((max 0 (-moebiusBoundary X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) volume := by
  have hr := negative_dyadic_mellin_integrable hCP hdiff hbud hs
  have hm : AEStronglyMeasurable
      (fun X : ℝ => ((max 0 (-moebiusBoundary X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.max moebiusBoundary_measurable.neg)).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioi
        (fun _ h => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h))) (-s - 1))
  refine hr.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hX_pos : 0 < X := lt_trans zero_lt_one hX
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp]

private lemma neg_part_laplace_integrableOn {κ C_P : ℝ} (hCP : 0 ≤ C_P)
    (hdiff : ∀ X : ℝ, 1 ≤ X →
      |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2))
    (hbud : NegativeBoundaryBudget κ) {σ : ℝ} (hσ : -1 / 2 < σ) :
    IntegrableOn (fun u : ℝ => max 0 (-moebiusBoundary (Real.exp u)) * Real.exp (-σ * u))
      (Set.Ioi (0 : ℝ)) volume := by
  have hm : AEStronglyMeasurable
      (fun u : ℝ => max 0 (-moebiusBoundary (Real.exp u)) * Real.exp (-σ * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((measurable_const.max moebiusBoundary_measurable.neg).comp Real.continuous_exp.measurable).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      |>.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hr := (negative_dyadic_mellin_integrable hCP hdiff hbud hσ).hasFiniteIntegral
  have hlint := RH.A11.mellin_lintegral_eq_laplace
    (fun u => ENNReal.ofReal (max 0 (-moebiusBoundary (Real.exp u)))) σ
  have hlhs : (∫⁻ X in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (max 0 (-moebiusBoundary (Real.exp (Real.log X)))) *
          ENNReal.ofReal (X ^ (-σ - 1))) =
      ∫⁻ X in Set.Ioi (1 : ℝ), ‖max 0 (-moebiusBoundary X) * X ^ (-σ - 1)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    have hX_pos : 0 < X := lt_trans zero_lt_one hX
    rw [Real.exp_log hX_pos, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)),
        ENNReal.ofReal_mul (le_max_left _ _)]
  have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (max 0 (-moebiusBoundary (Real.exp u))) *
          ENNReal.ofReal (Real.exp (-σ * u))) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ‖max 0 (-moebiusBoundary (Real.exp u)) * Real.exp (-σ * u)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (le_max_left _ _)]
  change (∫⁻ u in Set.Ioi (0 : ℝ),
    ‖max 0 (-moebiusBoundary (Real.exp u)) * Real.exp (-σ * u)‖ₑ) < ⊤
  rw [← hrhs, ← hlint, hlhs]
  exact hr

/-- Holomorphy of the negative-part Mellin transform `F_-(s)` on `{s : ℂ | -1 / 2 < s.re}`. -/
theorem negative_boundary_mellin_differentiableOn {κ C_P : ℝ} (hCP : 0 ≤ C_P)
    (hdiff : ∀ X : ℝ, 1 ≤ X →
      |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2))
    (hbud : NegativeBoundaryBudget κ) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ X in Set.Ioi (1 : ℝ),
        ((max 0 (-moebiusBoundary X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1))
      {s : ℂ | -1 / 2 < s.re} := by
  have heq : (fun s : ℂ => ∫ X in Set.Ioi (1 : ℝ),
        ((max 0 (-moebiusBoundary X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1)) =
      laplaceC (fun u => max 0 (-moebiusBoundary (Real.exp u))) := by
    funext s
    exact mellin_Ioi_one_eq_laplace (fun X => max 0 (-moebiusBoundary X)) s
  rw [heq]
  intro s hs
  set σ : ℝ := (-1 / 2 + s.re) / 2
  have hσ_gt : -1 / 2 < σ := by dsimp [σ]; linarith [show -1 / 2 < s.re from hs]
  have hσ_lt : σ < s.re := by dsimp [σ]; linarith [show -1 / 2 < s.re from hs]
  have hm_g : AEStronglyMeasurable (fun u : ℝ => max 0 (-moebiusBoundary (Real.exp u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((measurable_const.max moebiusBoundary_measurable.neg).comp
      Real.continuous_exp.measurable).aestronglyMeasurable
  exact (laplaceC_differentiableAt hm_g (fun _ _ => le_max_left _ _)
    (neg_part_laplace_integrableOn hCP hdiff hbud hσ_gt) hσ_lt).differentiableWithinAt

/-! ### 8. Conditional RH Transfer via Landau's Finite Taylor Continuation -/

/-- Entirety of the compactly supported low-end integral
`I₀(s) = ∫ X in Ioc 0 1, (moebiusBoundary X : ℂ) * X^(-s-1)`. -/
private lemma low_end_mellin_differentiable :
    Differentiable ℂ (fun s : ℂ =>
      ∫ X in Set.Ioc (0 : ℝ) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) := by
  set M : ℝ := 2 * (1 + Real.log (25 / 16))
  have hM_nn : 0 ≤ M := by dsimp [M]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have hIoc_eq : ∀ s : ℂ,
      (∫ X in Set.Ioc (0 : ℝ) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      ∫ X in Set.Ioc (1 / eC) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1) := by
    intro s
    have hsub : Set.Ioc (1 / eC) 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun x hx => ⟨lt_trans (by positivity [eC_pos]) hx.1, hx.2⟩
    rw [← Set.inter_eq_self_of_subset_right hsub,
        ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    by_cases hgt : 1 / eC < X
    · rw [Set.indicator_of_mem (show X ∈ Set.Ioc (1 / eC) 1 from ⟨hgt, hX.2⟩)]
    · rw [Set.indicator_of_notMem (fun hm => hgt hm.1),
          moebiusBoundary_eq_zero_of_le (le_of_not_gt hgt), Complex.ofReal_zero, zero_mul]
  have hrew : (fun s : ℂ =>
        ∫ X in Set.Ioc (0 : ℝ) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
      fun s : ℂ => ∫ X in Set.Ioc (1 / eC) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1) :=
    funext hIoc_eq
  rw [hrew]
  intro s₀
  let Φ : ℂ → ℝ → ℂ := fun s X => (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s X => -((Real.log X : ℂ) * ((moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)))
  set B : ℝ := Real.log eC * (M * eC ^ (|s₀.re| + 2))
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Real.log_nonneg (by unfold eC; norm_num))
      (mul_nonneg hM_nn (Real.rpow_nonneg eC_pos.le _))
  have hbound_int : IntegrableOn (fun _ : ℝ => B) (Set.Ioc (1 / eC) 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hX_pow_bd : ∀ X ∈ Set.Ioc (1 / eC) 1, ∀ s ∈ Metric.ball s₀ 1,
      X ^ (-s.re - 1) ≤ eC ^ (|s₀.re| + 2) := by
    intro X hX s hs
    have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
    have hs_re : s.re ≤ |s₀.re| + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
      simp only [Complex.sub_re] at h
      linarith [(abs_lt.mp h).2, le_abs_self s₀.re]
    have heC_ge1 : (1 : ℝ) ≤ eC := by unfold eC; norm_num
    by_cases hexp : -s.re - 1 ≤ 0
    · calc X ^ (-s.re - 1)
          ≤ (1 / eC) ^ (-s.re - 1) :=
            Real.rpow_le_rpow_of_nonpos (div_pos zero_lt_one eC_pos) hX.1.le hexp
        _ = eC ^ (s.re + 1) := by
            rw [one_div, Real.inv_rpow eC_pos.le, ← Real.rpow_neg eC_pos.le]; congr 1; ring
        _ ≤ eC ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le heC_ge1 (by linarith)
    · push Not at hexp
      calc X ^ (-s.re - 1)
          ≤ (1 : ℝ) ^ (-s.re - 1) := Real.rpow_le_rpow hX_pos.le hX.2 hexp.le
        _ = 1 := Real.one_rpow _
        _ ≤ eC ^ (|s₀.re| + 2) := Real.one_le_rpow heC_ge1 (by linarith [abs_nonneg s₀.re])
  have hderiv : HasDerivAt (fun s : ℂ => ∫ X in Set.Ioc (1 / eC) 1, Φ s X)
      (∫ X in Set.Ioc (1 / eC) 1, Φ' s₀ X) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := fun _ => B) (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        (Complex.continuous_ofReal.measurable.comp moebiusBoundary_measurable).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioc
            (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s - 1))
    · refine (integrableOn_const (C := M * eC ^ (|s₀.re| + 2))
        (hs := measure_Ioc_lt_top.ne)).mono'
        ((Complex.continuous_ofReal.measurable.comp moebiusBoundary_measurable).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioc
            (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s₀ - 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s₀ - 1).re = -s₀.re - 1 by simp]
      exact mul_le_mul (abs_moebiusBoundary_le hX_pos)
        (hX_pow_bd X hX s₀ (Metric.mem_ball_self zero_lt_one))
        (Real.rpow_nonneg hX_pos.le _) hM_nn
    · have hm_b : AEStronglyMeasurable (fun X : ℝ => (moebiusBoundary X : ℂ))
          (volume.restrict (Set.Ioc (1 / eC) 1)) :=
        (Complex.continuous_ofReal.measurable.comp moebiusBoundary_measurable).aestronglyMeasurable
      have hm_l : AEStronglyMeasurable (fun X : ℝ => (Real.log X : ℂ))
          (volume.restrict (Set.Ioc (1 / eC) 1)) :=
        (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
      exact (hm_l.mul (hm_b.mul (aestronglyMeasurable_ofReal_cpow_b16 measurableSet_Ioc
        (fun _ h => lt_trans (by positivity [eC_pos]) h.1) (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX s hs
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      have hlog_bd : |Real.log X| ≤ Real.log eC := by
        rw [abs_of_nonpos (Real.log_nonpos hX_pos.le hX.2)]
        have h1 : Real.log (1 / eC) ≤ Real.log X := Real.log_le_log (by positivity [eC_pos]) hX.1.le
        rw [one_div, Real.log_inv] at h1
        linarith
      dsimp only [Φ', B]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp]
      exact mul_le_mul hlog_bd
        (mul_le_mul (abs_moebiusBoundary_le hX_pos) (hX_pow_bd X hX s hs)
          (Real.rpow_nonneg hX_pos.le _) hM_nn)
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        (Real.log_nonneg (by unfold eC; norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX s _
      have hX_pos : 0 < X := lt_trans (by positivity [eC_pos]) hX.1
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 := h1.const_cpow (Or.inl (show (X : ℂ) ≠ 0 by exact_mod_cast hX_pos.ne'))
      have h3 := h2.const_mul (moebiusBoundary X : ℂ)
      rw [← Complex.ofReal_log hX_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1; ring
  exact hderiv.differentiableAt

/-- Deduce `RiemannHypothesis` from the absence of zeros of `riemannZeta` in `1 / 2 < ρ.re < 1`. -/
private lemma riemannHypothesis_of_no_zero_right_strip
    (hno : ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → riemannZeta ρ ≠ 0) :
    RiemannHypothesis := by
  intro ρ hz hnt hne1
  have ⟨hre_pos, hre_lt1⟩ := nontrivial_zero_mem_open_strip hz hnt hne1
  have hno_gt : ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → s.re ≤ 1 / 2 := by
    intro s hsz _
    by_contra hgt; push Not at hgt
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hsz
    exact hno s hgt hlt1 hsz
  have hle : ρ.re ≤ 1 / 2 := hno_gt ρ hz hne1
  have hge : 1 / 2 ≤ ρ.re := by
    set w := 1 - ρ
    have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n hn => by
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      have hw_pos : 0 < w.re := by dsimp [w]; simp; linarith
      linarith
    have hw_ne1 : w ≠ 1 := fun hw1 => by
      have : ρ = 0 := by dsimp [w] at hw1; linear_combination -hw1
      rw [this] at hre_pos; simp at hre_pos
    have hfe := riemannZeta_one_sub hw_neg hw_ne1
    rw [show 1 - w = ρ by dsimp [w]; ring, hz] at hfe
    have hgam_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_neg
    have hpi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
      exact Complex.exp_ne_zero _
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hw_eq : w = 2 * (k : ℂ) + 1 :=
        mul_left_cancel₀ hpi_c (by linear_combination 2 * hk)
      have hw_re_eq : w.re = 2 * (k : ℝ) + 1 := by rw [hw_eq]; simp
      have hw_in : 0 < w.re ∧ w.re < 1 := by dsimp [w]; simp; constructor <;> linarith
      have hk_gtZ : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hw_re_eq, hw_in.1] : (-1 : ℝ) < (k : ℝ))
      have hk_ltZ : k < (0 : ℤ) := by exact_mod_cast (by linarith [hw_re_eq, hw_in.2] : (k : ℝ) < (0 : ℝ))
      omega
    have hw_z : riemannZeta w = 0 :=
      (mul_eq_zero.mp hfe.symm).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hgam_ne) hcos_ne)
    have hw_le : w.re ≤ 1 / 2 := hno_gt w hw_z hw_ne1
    dsimp [w] at hw_le; simp at hw_le; linarith
  linarith

/-- **Conditional RH transfer from the negative-part boundary budget (`CONDITIONAL_TRANSFER`):**
Given a cutoff `κ` satisfying the tail bound `|moebiusBoundary X - shortBoundarySum κ X| ≤ C_P X^{-1/2}`
and the **open** hypothesis `NegativeBoundaryBudget κ`, Mathlib's `RiemannHypothesis` follows
via Landau's finite Taylor continuation.

**Honesty status:** `NegativeBoundaryBudget κ` is strictly open and taken explicitly as a
hypothesis. Standalone `RiemannHypothesis` remains `STRICTLY OPEN`. -/
theorem rh_of_negative_boundary_budget
    (h : ∃ κ : ℝ,
      (∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ X : ℝ, 1 ≤ X →
        |moebiusBoundary X - shortBoundarySum κ X| ≤ C_P * X ^ (-(1 : ℝ) / 2)) ∧
      NegativeBoundaryBudget κ) :
    RiemannHypothesis := by
  obtain ⟨κ, ⟨C_P, hCP, hdiff⟩, hbud⟩ := h
  let g : ℝ → ℝ := fun u => moebiusBoundary (Real.exp u) + max 0 (-moebiusBoundary (Real.exp u))
  have hg_m : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((moebiusBoundary_measurable.add
      (measurable_const.max moebiusBoundary_measurable.neg)).comp
      Real.continuous_exp.measurable).aestronglyMeasurable
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u := fun u _ => by
    dsimp only [g]
    linarith [le_max_right (0 : ℝ) (-moebiusBoundary (Real.exp u))]
  let I₀ : ℂ → ℂ := fun s =>
    ∫ X in Set.Ioc (0 : ℝ) 1, (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)
  let Fneg : ℂ → ℂ := fun s =>
    laplaceC (fun u => max 0 (-moebiusBoundary (Real.exp u))) s
  have hFneg_eq : ∀ s : ℂ, Fneg s =
      ∫ X in Set.Ioi (1 : ℝ), ((max 0 (-moebiusBoundary X) : ℝ) : ℂ) * (X : ℂ) ^ (-s - 1) :=
    fun s => (mellin_Ioi_one_eq_laplace (fun X => max 0 (-moebiusBoundary X)) s).symm
  have hFneg_diff : DifferentiableOn ℂ Fneg {s : ℂ | -1 / 2 < s.re} := by
    have := negative_boundary_mellin_differentiableOn hCP hdiff hbud
    exact this.congr fun s _ => hFneg_eq s
  let Q : ℂ → ℂ := fun s =>
    ((s ^ 2 * elemMellinClosed s) / ((s + 1) * zetaJ s)) - I₀ s + Fneg s
  have hQ_diffAt : ∀ {s : ℂ}, -1 / 2 < s.re → zetaJ s ≠ 0 → DifferentiableAt ℂ Q s := by
    intro s hs hJ
    have hs1_ne : s + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hnum : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 * elemMellinClosed w) s :=
      (differentiableAt_id.pow 2).mul (elemMellinClosed_differentiable s)
    have hden : DifferentiableAt ℂ (fun w : ℂ => (w + 1) * zetaJ w) s :=
      (differentiableAt_id.add_const 1).mul (zetaJ_differentiable s)
    have hF_d : DifferentiableAt ℂ Fneg s :=
      hFneg_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
    exact ((hnum.div hden (mul_ne_zero hs1_ne hJ)).sub (low_end_mellin_differentiable s)).add hF_d
  have hB_lap_int : ∀ {s : ℂ}, 0 < s.re →
      IntegrableOn (fun u : ℝ => (moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) volume := by
    intro s hs
    have hm : AEStronglyMeasurable
        (fun u : ℝ => (moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        (moebiusBoundary_measurable.comp Real.continuous_exp.measurable)).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    have hr := ((boundary_mellin_integrableOn hs).mono_set
      (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) :
        Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ))).hasFiniteIntegral
    have hlint := RH.A11.mellin_lintegral_eq_laplace
      (fun u => ENNReal.ofReal |moebiusBoundary (Real.exp u)|) s.re
    have hlhs : (∫⁻ X in Set.Ioi (1 : ℝ),
          ENNReal.ofReal |moebiusBoundary (Real.exp (Real.log X))| *
            ENNReal.ofReal (X ^ (-s.re - 1))) =
        ∫⁻ X in Set.Ioi (1 : ℝ), ‖(moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
      have hX_pos : 0 < X := lt_trans zero_lt_one hX
      rw [Real.exp_log hX_pos, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-s - 1).re = -s.re - 1 by simp,
          ENNReal.ofReal_mul (abs_nonneg _)]
    have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |moebiusBoundary (Real.exp u)| * ENNReal.ofReal (Real.exp (-s.re * u))) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ‖(moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (-s * (u : ℂ)).re = -s.re * u by simp, ENNReal.ofReal_mul (abs_nonneg _)]
    change (∫⁻ u in Set.Ioi (0 : ℝ),
      ‖(moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ) < ⊤
    rw [← hrhs, ← hlint, hlhs]
    exact hr
  have hFneg_int_pos : ∀ {s : ℂ}, -1 / 2 < s.re →
      IntegrableOn (fun u : ℝ => ((max 0 (-moebiusBoundary (Real.exp u)) : ℝ) : ℂ) *
        Complex.exp (-s * (u : ℂ))) (Set.Ioi (0 : ℝ)) volume := by
    intro s hs
    have hr := neg_part_laplace_integrableOn hCP hdiff hbud hs
    have hm : AEStronglyMeasurable
        (fun u : ℝ => ((max 0 (-moebiusBoundary (Real.exp u)) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.max moebiusBoundary_measurable.neg).comp
          Real.continuous_exp.measurable)).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    refine hr.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _), Complex.norm_exp,
        show (-s * (u : ℂ)).re = -s.re * u by simp]
  have hlap_eq_Q : ∀ {s : ℂ}, 0 < s.re → laplaceC g s = Q s := by
    intro s hs
    have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
    have hs1_ne : s + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hz_ne : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    unfold laplaceC
    have hsplit : (fun u : ℝ => (g u : ℂ) * Complex.exp (-s * (u : ℂ))) =
        fun u => (moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) +
          ((max 0 (-moebiusBoundary (Real.exp u)) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
      funext u; dsimp only [g]; push_cast; ring
    rw [hsplit, MeasureTheory.integral_add (hB_lap_int hs) (hFneg_int_pos (by linarith))]
    have hB_tail : (∫ u in Set.Ioi (0 : ℝ),
          (moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) =
        (∫ X in Set.Ioi (0 : ℝ), (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) - I₀ s := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
        · rintro (⟨hx, _⟩ | hx); exact hx; linarith
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro x h1 h2; exact not_lt_of_ge h1.2 h2
      have hint := boundary_mellin_integrableOn hs
      have hsum : (∫ X in Set.Ioi (0 : ℝ), (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1)) =
          I₀ s + ∫ X in Set.Ioi (1 : ℝ), (moebiusBoundary X : ℂ) * (X : ℂ) ^ (-s - 1) := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (hint.mono_set (fun _ hx => hx.1))
          (hint.mono_set (fun _ hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))]
      rw [hsum, mellin_Ioi_one_eq_laplace moebiusBoundary s]
      unfold laplaceC; ring
    rw [hB_tail, boundary_mellin_eq_ratio hs]
    dsimp only [Q, Fneg]; unfold laplaceC
    rw [zetaJ_of_ne_zero hs_ne, show 1 + s = s + 1 by ring, mellinElemW_eq_closed hs_ne]
    field_simp [hs_ne, hs1_ne, hz_ne]
  have hint_all : ∀ σ : ℝ, -1 / 2 < σ →
      IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) volume := by
    intro σ hσ
    by_cases hle1 : σ ≤ 1
    · let U : Set ℂ := {w : ℂ | -1 / 2 < w.re ∧ zetaJ w ≠ 0}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_compl_singleton.preimage zetaJ_differentiable.continuous)
      have hsub : (fun x : ℝ => (x : ℂ)) '' Set.Icc σ 1 ⊆ U := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨by simp; linarith [hx.1],
          zetaJ_ne_zero_of_real_gt_neg_one_uncond (by linarith [hx.1])⟩
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := compact_interval_uniform_ball hU_open hsub
      set r : ℝ := min r₀ 1
      have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
      have hr_sub : ∀ b ∈ Set.Icc σ 1, Metric.ball (b : ℂ) r ⊆ U :=
        fun b hb => (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₀_sub b hb)
      have hstep_pos : 0 < r / 4 := by linarith
      let P : ℝ → Prop := fun b =>
        IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume ∧
        (∀ w ∈ Metric.ball (b : ℂ) (r / 4), laplaceC g w = Q w)
      have hP0 : P 1 := by
        have hpos_shift : 0 < 1 - r / 4 := by have : r ≤ 1 := min_le_right _ _; linarith
        set s0 : ℂ := ((1 - r / 4 : ℝ) : ℂ)
        have hB_r : IntegrableOn (fun u : ℝ => moebiusBoundary (Real.exp u) *
            Real.exp (-(1 - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume := by
          refine (hB_lap_int (s := s0) (by simp [s0, hpos_shift])).re.congr_fun
            (fun u _ => ?_) measurableSet_Ioi
          change (((moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-s0 * (u : ℂ))).re) = _
          have : Complex.exp (-s0 * (u : ℂ)) = ((Real.exp (-(1 - r / 4) * u) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; simp [s0]
          rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hN_r : IntegrableOn (fun u : ℝ => max 0 (-moebiusBoundary (Real.exp u)) *
            Real.exp (-(1 - r / 4) * u)) (Set.Ioi (0 : ℝ)) volume :=
          neg_part_laplace_integrableOn hCP hdiff hbud (by linarith)
        refine ⟨(hB_r.add hN_r).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi, ?_⟩
        intro w hw
        have hw_re : 0 < w.re := by
          have hd : ‖w - 1‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have := (Complex.abs_re_le_norm (w - 1)).trans_lt hd
          simp only [Complex.sub_re, Complex.one_re] at this; linarith [(abs_lt.mp this).1]
        exact hlap_eq_Q hw_re
      have hadv : ∀ b ∈ Set.Icc σ 1, P b → P (max σ (b - r / 4)) := by
        intro b hb ⟨hint_b, heq_b⟩
        have hQ_diff : DifferentiableOn ℂ Q (Metric.ball (b : ℂ) r) := fun w hw =>
          (hQ_diffAt (hr_sub b hb hw).1 (hr_sub b hb hw).2).differentiableWithinAt
        let R : NNReal := ⟨3 * r / 4, by linarith⟩
        have hR_pos : 0 < R := by exact_mod_cast (by linarith : 0 < 3 * r / 4)
        have hQ_ps : HasFPowerSeriesOnBall Q (cauchyPowerSeries Q (b : ℂ) R) (b : ℂ) R :=
          ((hQ_diff.mono (Metric.closedBall_subset_ball
            (by change 3 * r / 4 < r; linarith))).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall hR_pos
        have hF_ps : HasFPowerSeriesOnBall (laplaceC g)
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ)
            (ENNReal.ofReal (r / 4)) :=
          laplaceC_hasFPowerSeriesOnBall hg_m hg_nn hstep_pos hint_b
        have hQ_ps_eq : HasFPowerSeriesAt Q
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ) := by
          refine (hF_ps.congr ?_).hasFPowerSeriesAt
          intro w hw
          apply heq_b w
          rw [Metric.mem_eball, edist_dist] at hw
          rw [Metric.mem_ball]
          exact (ENNReal.ofReal_lt_ofReal_iff hstep_pos).mp hw
        have hseries_eq : cauchyPowerSeries Q (b : ℂ) R =
            FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b) :=
          hQ_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ_ps_eq
        have hz_mem : (-(r / 2) : ℂ) ∈ Metric.eball (0 : ℂ) R := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
          have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (3 * r / 4) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 3 * r / 4)]; rfl
          rw [hR_eq]
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
          rw [norm_neg, show ((r / 2 : ℂ)) = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        have hhasSum_half := hQ_ps.hasSum hz_mem
        rw [hseries_eq] at hhasSum_half
        have hsum_half : Summable (fun n : ℕ =>
            ((r / 2) ^ n / (n ! : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
          have hsum_c : Summable (fun n : ℕ =>
              (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ))) :=
            hhasSum_half.summable
          have hpos_eq : ∀ n : ℕ,
              (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ)) =
              ((((r / 2) ^ n / (n ! : ℝ)) *
                ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
            intro n
            simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, momentCoeff]
            have hcast : (∫ u in Set.Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
                ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) :=
              _root_.integral_ofReal
            rw [hcast]
            have hsign : (-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n = ((r / 2 : ℝ) : ℂ) ^ n := by
              rw [← mul_pow]; congr 1; push_cast; ring
            calc ((-1 : ℂ) ^ n / (n ! : ℂ) *
                  ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) * (-(r / 2 : ℂ)) ^ n
                = (((-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n) / (n ! : ℂ)) *
                    ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by ring
              _ = (((r / 2 : ℝ) : ℂ) ^ n / (n ! : ℂ)) *
                    ((∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by rw [hsign]
              _ = ((((r / 2) ^ n / (n ! : ℝ)) *
                    ∫ u in Set.Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by push_cast; rfl
          refine (Complex.reCLM.summable hsum_c).congr fun n => ?_
          change ((FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n
            (fun _ => (-(r / 2) : ℂ))).re = _
          rw [hpos_eq n, Complex.ofReal_re]
        have hm_int := moment_integrableOn_of_laplace_shift hg_m hg_nn hstep_pos hint_b
        have hint_halfC := laplace_step_left hg_m hg_nn (by linarith : 0 ≤ r / 2) hm_int hsum_half
        have hint_halfR : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 2) * u))
            (Set.Ioi (0 : ℝ)) volume := by
          refine hint_halfC.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
          change (((g u : ℂ) * Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ))).re) = _
          have : Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ)) =
              ((Real.exp (-(b - r / 2) * u) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
        set b' : ℝ := max σ (b - r / 4)
        have hb'_le : b - r / 2 ≤ b' - r / 4 := by linarith [le_max_right σ (b - r / 4)]
        have hint_b' : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b' - r / 4) * u))
            (Set.Ioi (0 : ℝ)) volume := by
          refine hint_halfR.mono'
            (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
        have heq_b' : ∀ w ∈ Metric.ball (b' : ℂ) (r / 4), laplaceC g w = Q w := by
          let V : Set ℂ := Metric.ball (b' : ℂ) (r / 4)
          have hV_sub_U : V ⊆ U := by
            intro w hw
            have hb'_mem : b' ∈ Set.Icc σ 1 :=
              ⟨le_max_left _ _, max_le (by linarith [hb.1]) (by linarith [hb.2])⟩
            exact hr_sub b' hb'_mem (Metric.ball_subset_ball (by linarith : r / 4 ≤ r) hw)
          have hF_diffV : DifferentiableOn ℂ (laplaceC g) V := fun w hw =>
            (laplaceC_differentiableAt hg_m hg_nn hint_b' (by
              have hd : ‖w - (b' : ℂ)‖ < r / 4 := by
                dsimp only [V] at hw; simpa [Metric.mem_ball, dist_eq_norm] using hw
              have h := (Complex.abs_re_le_norm (w - (b' : ℂ))).trans_lt hd
              simp only [Complex.sub_re, Complex.ofReal_re] at h
              linarith [(abs_lt.mp h).1])).differentiableWithinAt
          have hF_ana : AnalyticOnNhd ℂ (laplaceC g) V := hF_diffV.analyticOnNhd isOpen_ball
          have hQ_diffV : DifferentiableOn ℂ Q V := fun w hw =>
            (hQ_diffAt (hV_sub_U hw).1 (hV_sub_U hw).2).differentiableWithinAt
          have hQ_ana : AnalyticOnNhd ℂ Q V := hQ_diffV.analyticOnNhd isOpen_ball
          set m : ℝ := (b' + b) / 2
          have hb'_ge : b - r / 4 ≤ b' := le_max_right _ _
          have hb'_le_b : b' ≤ b := max_le hb.1 (by linarith)
          have hm_in_b' : (m : ℂ) ∈ V := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs, abs_lt]
            dsimp [m]; constructor <;> linarith
          have hm_in_b : (m : ℂ) ∈ Metric.ball (b : ℂ) (r / 4) := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs, abs_lt]
            dsimp [m]; constructor <;> linarith
          have hfreq : ∃ᶠ w in nhdsWithin (m : ℂ) {(m : ℂ)}ᶜ, laplaceC g w = Q w := by
            have hev : laplaceC g =ᶠ[nhds (m : ℂ)] Q := by
              filter_upwards [isOpen_ball.mem_nhds hm_in_b] with w hw
              exact heq_b w hw
            exact (hev.filter_mono nhdsWithin_le_nhds).frequently
          exact fun w hw => hF_ana.eqOn_of_preconnected_of_frequently_eq hQ_ana
            (convex_ball (b' : ℂ) (r / 4)).isPreconnected hm_in_b' hfreq hw
        exact ⟨hint_b', heq_b'⟩
      have hPσ : P σ := laplace_finite_continuation hstep_pos hle1 hP0 hadv
      refine hPσ.1.mono'
        (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
    · push Not at hle1
      have hB_r : IntegrableOn (fun u : ℝ => moebiusBoundary (Real.exp u) * Real.exp (-1 * u))
          (Set.Ioi (0 : ℝ)) volume := by
        refine (hB_lap_int (s := (1 : ℂ)) (by norm_num)).re.congr_fun
          (fun u _ => ?_) measurableSet_Ioi
        change (((moebiusBoundary (Real.exp u) : ℂ) * Complex.exp (-(1 : ℂ) * (u : ℂ))).re) = _
        have : Complex.exp (-(1 : ℂ) * (u : ℂ)) = ((Real.exp (-1 * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hN_r := neg_part_laplace_integrableOn hCP hdiff hbud (by norm_num : (-1 / 2 : ℝ) < 1)
      have h1 : IntegrableOn (fun u : ℝ => g u * Real.exp (-1 * u)) (Set.Ioi (0 : ℝ)) volume :=
        (hB_r.add hN_r).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi
      refine h1.mono'
        (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hg_nn u hu)
  -- Holomorphic product identity on H = {w | -1/2 < w.re}
  let H : Set ℂ := {w : ℂ | -1 / 2 < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := by
    refine Convex.isPreconnected fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => ?_
    change -1 / 2 < (t₁ • x + t₂ • y).re
    rw [show (t₁ • x + t₂ • y).re = t₁ * x.re + t₂ * y.re by simp]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht2 : t₂ = 1 := by linarith
      subst ht2; linarith [show -1 / 2 < y.re from hy]
    · nlinarith [show -1 / 2 < x.re from hx, show -1 / 2 < y.re from hy]
  let lhs : ℂ → ℂ := fun w => (w + 1) * zetaJ w * (laplaceC g w + I₀ w - Fneg w)
  let rhs : ℂ → ℂ := fun w => w ^ 2 * elemMellinClosed w
  have hlhs_diff : DifferentiableOn ℂ lhs H := fun w hw => by
    have hw' : -1 / 2 < w.re := hw
    set σ : ℝ := (-1 / 2 + w.re) / 2
    have hL_d : DifferentiableAt ℂ (laplaceC g) w :=
      laplaceC_differentiableAt hg_m hg_nn (hint_all σ (by dsimp [σ]; linarith))
        (by dsimp [σ]; linarith)
    have hF_d : DifferentiableAt ℂ Fneg w := hFneg_diff.differentiableAt (hH_open.mem_nhds hw)
    exact (((differentiableAt_id.add_const 1).mul (zetaJ_differentiable w)).mul
      ((hL_d.add (low_end_mellin_differentiable w)).sub hF_d)).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs H := fun w _ =>
    ((differentiableAt_id.pow 2).mul (elemMellinClosed_differentiable w)).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ H := by change -1 / 2 < (1 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, lhs w = rhs w := by
    have hev : lhs =ᶠ[nhds (1 : ℂ)] rhs := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : 0 < (1 : ℂ).re)] with w hw
      dsimp only [lhs, rhs]
      rw [hlap_eq_Q hw]
      dsimp only [Q]
      have hw1_ne : w + 1 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hJ : zetaJ w ≠ 0 := zetaJ_ne_zero_of_re_nonneg hw.le
      field_simp [hw1_ne, hJ]
      ring
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hid : ∀ w : ℂ, -1 / 2 < w.re → lhs w = rhs w := fun w hw =>
    (hlhs_diff.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
      (hrhs_diff.analyticOnNhd hH_open) hH_conn h1_mem hfreq hw
  refine riemannHypothesis_of_no_zero_right_strip fun ρ hlo hhi hζ => ?_
  set s₀ : ℂ := ρ - 1
  have ⟨hs0_lo, hs0_hi, _, _, _⟩ := boundary_no_zero_cancellation hlo hhi hζ
  have hρ_ne1 : ρ ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hhi; linarith
  have hs0_ne : s₀ ≠ 0 := sub_ne_zero.mpr hρ_ne1
  have hJ0 : zetaJ s₀ = 0 := zetaJ_eq_zero_of_zeta_zero hζ hρ_ne1
  have heval := hid s₀ hs0_lo
  dsimp only [lhs, rhs] at heval
  rw [hJ0, mul_zero, zero_mul] at heval
  exact mul_ne_zero (pow_ne_zero 2 hs0_ne)
    (elemMellinClosed_ne_zero_of_re_ne_zero (ne_of_lt hs0_hi)) heval.symm

/-- Sharp unconditional-tail corollary (`CONDITIONAL_TRANSFER`): there exists `κ > 0`
such that the single open hypothesis `NegativeBoundaryBudget κ` alone implies `RiemannHypothesis`.

**Honesty status:** `NegativeBoundaryBudget κ` remains `STRICTLY OPEN`. -/
theorem rh_of_sharp_negative_boundary_budget :
    ∃ κ : ℝ, 0 < κ ∧ (NegativeBoundaryBudget κ → RiemannHypothesis) := by
  obtain ⟨κ, C_P, hκ, hCP, hdiff⟩ := moebius_boundary_eq_short_add_O_inv_sqrt
  exact ⟨κ, hκ, fun hbud => rh_of_negative_boundary_budget ⟨κ, ⟨C_P, hCP.le, hdiff⟩, hbud⟩⟩

end

end CasuCasu.B16NegativeBoundaryClosure
