import Mathlib
import EnergyToA11
import A11DirectClosure

/-!
# A11CoprimeReduction — Exact Coprime Factorization of `elemT` & One-Sided Closure Target

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `EnergyToA11` + `A11DirectClosure`.
Status label: `CONDITIONAL_TRANSFER` (ZERO `HybridB4`, ZERO `grh-compact`, ZERO `sorry`,
ZERO extra axioms).

**Scientific honesty notice:** This module formalizes the exact finite Vaughan reduction,
diagonal bound, short-factor bound, coprime `(a, b, g)` factorization, and conditional
reduction to `RH.A11.Closure.riemannHypothesis_of_elem_producer`.
The remaining one-sided coprime Möbius–sawtooth upper bound (`coprimeCoreSum X ε ≤ C_ε X^(-1/2+ε)`)
and standalone Casu–Casu RH remain **`STRICTLY OPEN`**.

Proves:
1. `elemT_eq_neg_full_vaughan_sum`: exact `elemT X = - ∑_{(d,e) ∈ [1,H]^2} vaughanTerm X (d, e)`
   for `X ≥ 2`, `H = ⌊√(15X/8)⌋₊` (zero error term `R_X = 0`).
2. `diag_vaughan_abs_le`: `|∑_{d=1}^H vaughanTerm X (d, d)| ≤ (3/2) * √(15/8) * X^(-1/2)`.
3. `short_vaughan_abs_le`: `|∑_{min(d,e) ≤ D} vaughanTerm X (d, e)| ≤ 3 * √(15/8) * X^(-1/2+ε)`
   for `D = ⌊X^ε⌋₊`, `ε > 0`, `X ≥ 2`.
4. `neg_elemT_eq_coprime_sum`: exact factorization `d = g*a, e = g*b, (a, b) = 1, (g, a*b) = 1`:
   `-elemT X = ∑_{a,b ≤ H, (a,b)=1} (μ(a)μ(b)/(ab)) ∑_{g ≤ H/max(a,b), (g,ab)=1} (μ(g)²/g²) K_W(g²ab/X)`.
5. `neg_elemT_eq_coprime_core_add_rem` & `coprime_rem_abs_le`.
6. `riemannHypothesis_of_coprime_core_upper_bound`: conditional call to
   `RH.A11.Closure.riemannHypothesis_of_elem_producer` from the **one-sided** upper bound on
   `coprimeCoreSum X ε` alone.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.A11CoprimeReduction

open CasuCasu.EnergyToA11
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge
open RH.A11.Arith RH.A11.Elem RH.A11.Dirichlet RH.A11.Closure

/-- Exact full finite Vaughan identity on `[1, H]²` with `H = ⌊√(15X/8)⌋₊` for `X ≥ 2`
(exact identity, zero remainder `R_X = 0`). -/
theorem elemT_eq_neg_full_vaughan_sum {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    elemT X = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hCX_nn : 0 ≤ PTATGKernelAndHybridBridge.eC * X := by
    unfold PTATGKernelAndHybridBridge.eC; linarith
  have hH_lt : (H : ℝ) < RH.A11.Elem.eA * X := by
    have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : PTATGKernelAndHybridBridge.eC * X < (RH.A11.Elem.eA * X) ^ 2 := by
      unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA; nlinarith
    exact lt_of_le_of_lt hH_le ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; linarith)).mpr hsq)
  have hH_sq : PTATGKernelAndHybridBridge.eC * X < ((H + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : Real.sqrt (PTATGKernelAndHybridBridge.eC * X) < ((H + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hCX_nn] at hsq
  rw [elemT_eq_finset_two_intervals hX_pos]
  let S_n : Finset ℕ := Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eC * X))
  have hLHS :
      (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) -
      (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
        if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) =
      ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
    have hAB := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hX_pos.le)
    have hBC := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX_pos.le)
    have hsplit_S : S_n = Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)) ∪
        Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)) :=
      (Finset.Ico_union_Ico_eq_Ico hAB hBC).symm
    rw [hsplit_S, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h1 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_n := (ceil_mul_le_iff_le_div hX_pos n).mp (Finset.mem_Ico.mp hn).1
      have hhi_n := (lt_ceil_mul_iff_div_lt hX_pos n).mp (Finset.mem_Ico.mp hn).2
      have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eA at hlo_n; linarith
      rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
      unfold elemWStar RH.A11.Elem.eA RH.A11.Elem.eB at *; simp [hlo_n, hhi_n]
    have h2 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        -∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_n := (ceil_mul_le_iff_le_div hX_pos n).mp (Finset.mem_Ico.mp hn).1
      have hhi_n := (lt_ceil_mul_iff_div_lt hX_pos n).mp (Finset.mem_Ico.mp hn).2
      have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eB at hlo_n; linarith
      rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
      have hnot_lo : ¬ (n : ℝ) / X < (3 / 2 : ℝ) := by unfold RH.A11.Elem.eB at hlo_n; linarith
      unfold elemWStar RH.A11.Elem.eB RH.A11.Elem.eC at *; simp [hlo_n, hhi_n, hnot_lo]
    rw [h1, h2]; ring
  rw [hLHS]
  have hsub : ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
      -∑ n ∈ S_n, ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n hn => ?_
    have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    have hhi_r : (n : ℝ) < RH.A11.Elem.eC * X := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
    have hlo_n : H < n := by exact_mod_cast lt_of_lt_of_le hH_lt hlo_r
    have hhi_n : n < (H + 1) ^ 2 := by
      have : (n : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 :=
        lt_trans hhi_r (by simpa [PTATGKernelAndHybridBridge.eC, RH.A11.Elem.eC] using hH_sq)
      exact_mod_cast this
    rw [moebius_eq_neg_vaughan_sum hlo_n hhi_n, neg_div, neg_mul]
    rw [show (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)) =
        (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemW ((n : ℝ) / X) by rw [Finset.sum_div, Finset.sum_mul]]
  rw [hsub]; congr 1
  let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  have hswap : ∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
      ∑ x ∈ sq, ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
        ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
    calc _ = ∑ n ∈ S_n, ∑ x ∈ sq, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
          Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
      _ = ∑ x ∈ sq, ∑ n ∈ S_n, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
  rw [hswap]; refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_product.mp hx
  have hde_pos : 0 < x.1 * x.2 := Nat.mul_pos (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1
  have hde_rpos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hde_pos
  set y : ℝ := ((x.1 : ℝ) * (x.2 : ℝ)) / X
  have hy_pos : 0 < y := div_pos hde_rpos hX_pos
  unfold vaughanTerm elemKStar; rw [Finset.mul_sum]
  have hmem_iff : ∀ m : ℕ, 1 ≤ m →
      (x.1 * x.2 * m ∈ S_n ↔ (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC) := by
    intro m _
    have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by dsimp [y]; push_cast; ring
    simp only [S_n, Finset.mem_Ico, Set.mem_Ico, ceil_mul_le_iff_le_div hX_pos, lt_ceil_mul_iff_div_lt hX_pos, heq_r]
  let Mset : Finset ℕ := (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
    (fun m : ℕ => (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC)
  calc ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n), ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)
      = ∑ m ∈ Mset, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
          refine Finset.sum_nbij' (fun n => n / (x.1 * x.2)) (fun m => x.1 * x.2 * m) ?_ ?_ ?_ ?_ ?_
          · intro n hn; have hn' := Finset.mem_filter.mp hn; obtain ⟨m, hm⟩ := hn'.2
            rw [hm, Nat.mul_div_cancel_left m hde_pos]
            have hm1 : 1 ≤ m := by
              by_contra h0; have : m = 0 := by omega
              rw [this, mul_zero] at hm
              have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn'.1).1)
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
            have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by dsimp [y]; push_cast; ring
            rw [heq_r]; push_cast; ring
    _ = ∑ m ∈ Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊,
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
          dsimp only [Mset]; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
          have hnot_ico : (m : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := fun h => hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
          rw [elemWStar_eq_elemW, elemW_eq_zero_of_not_mem hnot_ico]; simp

private lemma abs_vaughanTerm_le {X : ℝ} (hX : 0 < X) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    |vaughanTerm X (d, e)| ≤ 3 / (2 * X) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := mul_pos hd_pos he_pos
  have hmu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast this
  unfold vaughanTerm
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
  calc (|(μ d : ℝ)| * |(μ e : ℝ)|) / ((d : ℝ) * (e : ℝ)) * |elemKStar ((d : ℝ) * (e : ℝ) / X)|
      ≤ (1 / ((d : ℝ) * (e : ℝ))) * ((3 / 2) * ((d : ℝ) * (e : ℝ) / X)) :=
        mul_le_mul (div_le_div_of_nonneg_right (by nlinarith [hmu d, hmu e, abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)]) hde_pos.le)
          (elemKStar_abs_le_three_halves_mul (div_pos hde_pos hX)) (abs_nonneg _) (by positivity)
    _ = 3 / (2 * X) := by field_simp [hde_pos.ne', hX.ne']

/-- Unconditional diagonal bound `|D_X| ≤ (3/2) * √(15/8) * X^(-1/2)` (sharper by factor 2
than the `3 * √(15/8)` total-variation bound). -/
theorem diag_vaughan_abs_le {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    |∑ d ∈ Finset.Icc 1 H, vaughanTerm X (d, d)| ≤
      (3 / 2) * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-(1 : ℝ) / 2) := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  calc |∑ d ∈ Finset.Icc 1 H, vaughanTerm X (d, d)|
      ≤ ∑ d ∈ Finset.Icc 1 H, |vaughanTerm X (d, d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 H, (3 / (2 * X)) :=
        Finset.sum_le_sum fun d hd => abs_vaughanTerm_le hX_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).1
    _ = (H : ℝ) * (3 / (2 * X)) := by simp [Nat.card_Icc]
    _ ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right hH_le (by positivity)
    _ = (3 / 2) * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num),
            Real.sqrt_eq_rpow X]
        have hX_r : X ^ (1 / 2 : ℝ) / X = X ^ (-(1 : ℝ) / 2) := by
          rw [show X ^ (1 / 2 : ℝ) / X = X ^ (1 / 2 : ℝ) / X ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hX_pos]; norm_num
        calc Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (1 / 2 : ℝ) * (3 / (2 * X))
            = (3 / 2) * Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ (1 / 2 : ℝ) / X) := by ring
          _ = _ := by rw [hX_r]

/-- Unconditional short-factor bound for `min(d, e) ≤ ⌊X^ε⌋₊`:
`|∑_{min(d,e) ≤ D} vaughanTerm X (d, e)| ≤ 3 * √(15/8) * X^(-1/2+ε)`. -/
theorem short_vaughan_abs_le {X ε : ℝ} (hX : 2 ≤ X) (_hε0 : 0 < ε) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    let D : ℕ := Nat.floor (X ^ ε)
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => min x.1 x.2 ≤ D),
        vaughanTerm X x| ≤
      3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
  intro H D
  have hX_pos : 0 < X := by linarith
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hD_le : (D : ℝ) ≤ X ^ ε := Nat.floor_le (by positivity)
  set S_short := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => min x.1 x.2 ≤ D)
  have hsub : S_short ⊆ (Finset.Icc 1 D ×ˢ Finset.Icc 1 H) ∪ (Finset.Icc 1 H ×ˢ Finset.Icc 1 D) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hmem, hmin⟩
    rcases Finset.mem_product.mp hmem with ⟨hd, he⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
    rcases min_le_iff.mp hmin with h1 | h2
    · exact Or.inl ⟨⟨(Finset.mem_Icc.mp hd).1, h1⟩, Finset.mem_Icc.mp he⟩
    · exact Or.inr ⟨Finset.mem_Icc.mp hd, ⟨(Finset.mem_Icc.mp he).1, h2⟩⟩
  have hcard : (S_short.card : ℝ) ≤ 2 * (D : ℝ) * (H : ℝ) := by
    have h1 : S_short.card ≤ (Finset.Icc 1 D ×ˢ Finset.Icc 1 H).card +
        (Finset.Icc 1 H ×ˢ Finset.Icc 1 D).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast (show S_short.card ≤ 2 * D * H by linarith)
  calc |∑ x ∈ S_short, vaughanTerm X x|
      ≤ ∑ x ∈ S_short, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S_short, (3 / (2 * X)) :=
        Finset.sum_le_sum fun x hx =>
          abs_vaughanTerm_le hX_pos (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
    _ = (S_short.card : ℝ) * (3 / (2 * X)) := by simp
    _ ≤ (2 * (D : ℝ) * (H : ℝ)) * (3 / (2 * X)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (2 * X ^ ε * Real.sqrt (PTATGKernelAndHybridBridge.eC * X)) * (3 / (2 * X)) := by
        have hDH : 2 * (D : ℝ) * (H : ℝ) ≤ 2 * X ^ ε * Real.sqrt (PTATGKernelAndHybridBridge.eC * X) := by
          nlinarith [Real.rpow_nonneg hX_pos.le ε, Nat.cast_nonneg (α := ℝ) D]
        exact mul_le_mul_of_nonneg_right hDH (by positivity)
    _ = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
        rw [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num), Real.sqrt_eq_rpow X]
        have hX_r : X ^ ε * X ^ (1 / 2 : ℝ) / X = X ^ (-1 / 2 + ε) := by
          rw [← Real.rpow_add hX_pos,
              show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hX_pos]; congr 1; ring
        calc 2 * X ^ ε * (Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (1 / 2 : ℝ)) * (3 / (2 * X))
            = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ ε * X ^ (1 / 2 : ℝ) / X) := by
              field_simp [hX_pos.ne']
          _ = _ := by rw [hX_r]

/-- Exact coprime factorization `(d, e) = (g * a, g * b)` with `gcd(a, b) = 1` and
`gcd(g, a * b) = 1`: separates the common squarefree scale `g` from signed coprime
directions `(a, b)`. -/
theorem neg_elemT_eq_coprime_sum {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X));
    -elemT X =
      (∑ p ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun p => Nat.Coprime p.1 p.2),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          (∑ g ∈ (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2)),
            ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
              elemKStar ((g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) / X))) := by
  intro H
  rw [elemT_eq_neg_full_vaughan_sum hX, neg_neg]
  let S_pair := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  let S_cop := S_pair.filter (fun p => Nat.Coprime p.1 p.2)
  let T_idx := S_cop.sigma fun p => (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2))
  let F_val : ℕ × ℕ → ℝ := vaughanTerm X
  have hdrop : ∑ x ∈ S_pair, F_val x =
      ∑ x ∈ S_pair.filter (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
        F_val x := by
    rw [← Finset.sum_filter_add_sum_filter_not S_pair
      (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2)))]
    have hzero : ∑ x ∈ S_pair.filter (fun x => ¬ Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
        F_val x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnc := (Finset.mem_filter.mp hx).2
      set g := Nat.gcd x.1 x.2
      set a := x.1 / g
      set b := x.2 / g
      have hgx1 : x.1 = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2)).symm
      have hgx2 : x.2 = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)).symm
      have hmu_zero : (μ x.1 : ℝ) * (μ x.2 : ℝ) = 0 := by
        rw [Nat.coprime_mul_iff_right] at hnc
        push Not at hnc
        obtain ⟨q, hq_p, hq_div⟩ : ∃ q : ℕ, q.Prime ∧ (q ∣ g ∧ q ∣ a * b) := by
          by_cases h1 : Nat.Coprime g a
          · have h2 : ¬ Nat.Coprime g b := hnc h1
            have hne1 : Nat.gcd g b ≠ 1 := h2
            obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
            exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left g b),
              (hq_dvd.trans (Nat.gcd_dvd_right g b)).trans (dvd_mul_left b a)⟩
          · obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd h1
            exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left g a),
              (hq_dvd.trans (Nat.gcd_dvd_right g a)).trans (dvd_mul_right a b)⟩
        have hq2 : q ^ 2 ∣ x.1 ∨ q ^ 2 ∣ x.2 := by
          rcases hq_p.dvd_mul.mp hq_div.2 with ha | hb
          · left; rw [hgx1, sq]; exact mul_dvd_mul hq_div.1 ha
          · right; rw [hgx2, sq]; exact mul_dvd_mul hq_div.1 hb
        rcases hq2 with h1 | h2
        · have hnsq : ¬ Squarefree x.1 := fun hs =>
            hq_p.not_isUnit (hs q (by rwa [← sq]))
          have : μ x.1 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
          simp [this]
        · have hnsq : ¬ Squarefree x.2 := fun hs =>
            hq_p.not_isUnit (hs q (by rwa [← sq]))
          have : μ x.2 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
          simp [this]
      change ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * _ = 0
      rw [hmu_zero, zero_div, zero_mul]
    rw [hzero, add_zero]
  rw [hdrop]
  have hbij :
      ∑ x ∈ S_pair.filter (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
          F_val x =
      ∑ t ∈ T_idx, F_val (t.2 * t.1.1, t.2 * t.1.2) := by
    refine Finset.sum_nbij'
      (fun x => ⟨(x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2), Nat.gcd x.1 x.2⟩)
      (fun t => (t.2 * t.1.1, t.2 * t.1.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hcop_g⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp h1).1
      have hdH : x.1 ≤ H := (Finset.mem_Icc.mp h1).2
      have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp h2).1
      have heH : x.2 ≤ H := (Finset.mem_Icc.mp h2).2
      set g := Nat.gcd x.1 x.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 hd1
      have ha_pos : 1 ≤ x.1 / g := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hb_pos : 1 ≤ x.2 / g := Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg_pos
      have haH : x.1 / g ≤ H := le_trans (Nat.div_le_self _ _) hdH
      have hbH : x.2 / g ≤ H := le_trans (Nat.div_le_self _ _) heH
      have hcop_ab : Nat.Coprime (x.1 / g) (x.2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hg_le : g ≤ H / max (x.1 / g) (x.2 / g) := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hmul1 : g * (x.1 / g) = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hmul2 : g * (x.2 / g) = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        rw [max_def]; split_ifs
        · rw [hmul2]; exact heH
        · rw [hmul1]; exact hdH
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, haH⟩,
        Finset.mem_Icc.mpr ⟨hb_pos, hbH⟩⟩, hcop_ab⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, hcop_g⟩⟩
    · intro t ht
      rcases Finset.mem_sigma.mp ht with ⟨hp, hg⟩
      rcases Finset.mem_filter.mp hp with ⟨hprod, hcop_ab⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      rcases Finset.mem_filter.mp hg with ⟨hgI, hcop_g⟩
      have ha1 : 1 ≤ t.1.1 := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ t.1.2 := (Finset.mem_Icc.mp hb).1
      have hg1 : 1 ≤ t.2 := (Finset.mem_Icc.mp hgI).1
      have hmax_pos : 0 < max t.1.1 t.1.2 := by omega
      have hgm : t.2 * max t.1.1 t.1.2 ≤ H := (Nat.le_div_iff_mul_le hmax_pos).mp (Finset.mem_Icc.mp hgI).2
      have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
        rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 ha1, ?_⟩,
        Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 hb1, ?_⟩⟩, ?_⟩
      · exact le_trans (Nat.mul_le_mul_left t.2 (le_max_left _ _)) hgm
      · exact le_trans (Nat.mul_le_mul_left t.2 (le_max_right _ _)) hgm
      · rw [hgcd_eq, Nat.mul_div_cancel_left _ hg1, Nat.mul_div_cancel_left _ hg1]; exact hcop_g
    · intro x _; dsimp only
      exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2))
    · intro t ht; dsimp only
      have hcop_ab := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).1).2
      have hg1 : 0 < t.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1).1
      have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
        rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
      cases t with | mk p g =>
        simp only [hgcd_eq, Nat.mul_div_cancel_left _ hg1]
    · intro x _; dsimp only
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hcop_ab : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp hp).2
  have hcop_g : Nat.Coprime g (p.1 * p.2) := (Finset.mem_filter.mp hg).2
  have hcop_ga : Nat.Coprime g p.1 := hcop_g.coprime_dvd_right (dvd_mul_right _ _)
  have hcop_gb : Nat.Coprime g p.2 := hcop_g.coprime_dvd_right (dvd_mul_left _ _)
  have hmu1 : μ (g * p.1) = μ g * μ p.1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ga
  have hmu2 : μ (g * p.2) = μ g * μ p.2 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gb
  change ((μ (g * p.1) : ℝ) * (μ (g * p.2) : ℝ) / (((g * p.1 : ℕ) : ℝ) * ((g * p.2 : ℕ) : ℝ))) *
      elemKStar ((((g * p.1 : ℕ) : ℝ) * ((g * p.2 : ℕ) : ℝ)) / X) = _
  rw [hmu1, hmu2]; push_cast
  have hrew : (↑(g ^ 2 * p.1 * p.2) : ℝ) = (g : ℝ) * (p.1 : ℝ) * ((g : ℝ) * (p.2 : ℝ)) := by
    push_cast; ring
  rw [show (g : ℝ) * (p.1 : ℝ) * ((g : ℝ) * (p.2 : ℝ)) = (g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) by ring]
  ring

/-- The remaining open coprime bilinear sum with `min(g*a, g*b) > ⌊X^ε⌋₊` and `a ≠ b`. -/
noncomputable def coprimeCoreSum (X ε : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  let D : ℕ := Nat.floor (X ^ ε)
  ∑ p ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun p => Nat.Coprime p.1 p.2 ∧ p.1 ≠ p.2),
    ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
      ∑ g ∈ (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2) ∧ D < g * min p.1 p.2),
        ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
          elemKStar ((g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) / X)

/-- Conditional reduction to the exact one-sided producer required by
`RH.A11.Closure.riemannHypothesis_of_elem_producer`.
**Honesty status:** the hypothesis `hcop` is `STRICTLY OPEN`. -/
theorem riemannHypothesis_of_coprime_core_upper_bound
    (hcop : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → coprimeCoreSum X ε ≤ C * X ^ (-1 / 2 + ε)) :
    RiemannHypothesis := by
  refine RH.A11.Closure.riemannHypothesis_of_elem_producer fun ε hε0 hε1 => ?_
  obtain ⟨C, hC, hbd⟩ := hcop ε hε0 hε1
  let C_rem : ℝ := (9 / 2) * Real.sqrt PTATGKernelAndHybridBridge.eC
  refine ⟨max (C + C_rem) 4, fun X hX1 => ?_⟩
  by_cases hX2 : 2 ≤ X
  · have hX_pos : 0 < X := by linarith
    set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    set D : ℕ := Nat.floor (X ^ ε)
    have hneg_eq : -elemT X = coprimeCoreSum X ε +
        (∑ d ∈ Finset.Icc 1 H, vaughanTerm X (d, d)) +
        (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D),
          vaughanTerm X x) := by
      have hfull := elemT_eq_neg_full_vaughan_sum hX2
      have hfull' : -elemT X = ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x := by
        linarith
      rw [hfull']
      let P_all := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
      let P_diag := P_all.filter (fun x => x.1 = x.2)
      let P_short := P_all.filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D)
      let P_core := P_all.filter (fun x => x.1 ≠ x.2 ∧ D < min x.1 x.2)
      have hpart : ∑ x ∈ P_all, vaughanTerm X x =
          (∑ x ∈ P_core, vaughanTerm X x) + (∑ x ∈ P_diag, vaughanTerm X x) +
          (∑ x ∈ P_short, vaughanTerm X x) := by
        rw [← Finset.sum_filter_add_sum_filter_not P_all (fun x => x.1 = x.2)]
        have hnd : P_all.filter (fun x => ¬ x.1 = x.2) = P_core ∪ P_short := by
          ext x; simp only [P_all, P_core, P_short, Finset.mem_filter, Finset.mem_union]; constructor
          · rintro ⟨hp, hne⟩; by_cases hlt : D < min x.1 x.2
            · exact Or.inl ⟨hp, hne, hlt⟩
            · exact Or.inr ⟨hp, hne, not_lt.mp hlt⟩
          · rintro (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩) <;> exact ⟨hp, hne⟩
        have hdj : Disjoint P_core P_short := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
        rw [hnd, Finset.sum_union hdj]; ring
      have hdiag_eq : ∑ x ∈ P_diag, vaughanTerm X x = ∑ d ∈ Finset.Icc 1 H, vaughanTerm X (d, d) := by
        refine Finset.sum_nbij' (fun x => x.1) (fun d => (d, d))
          (fun x hx => (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)
          (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, hd⟩, rfl⟩)
          (fun x hx => Prod.ext rfl (Finset.mem_filter.mp hx).2)
          (fun _ _ => rfl)
          (fun x hx => by rcases x with ⟨a, b⟩; have heq : a = b := (Finset.mem_filter.mp hx).2; subst heq; rfl)
      have hcore_eq : ∑ x ∈ P_core, vaughanTerm X x = coprimeCoreSum X ε := by
        -- Same coprime bijection restricted to x.1 ≠ x.2 ∧ D < min x.1 x.2
        unfold coprimeCoreSum
        let S_pair := P_core
        let S_cop := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun p => Nat.Coprime p.1 p.2 ∧ p.1 ≠ p.2)
        let T_idx := S_cop.sigma fun p =>
          (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2) ∧ D < g * min p.1 p.2)
        have hdrop : ∑ x ∈ S_pair, vaughanTerm X x =
            ∑ x ∈ S_pair.filter (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
              vaughanTerm X x := by
          rw [← Finset.sum_filter_add_sum_filter_not S_pair
            (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2)))]
          have hzero : ∑ x ∈ S_pair.filter (fun x => ¬ Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
              vaughanTerm X x = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hnc := (Finset.mem_filter.mp hx).2
            set g := Nat.gcd x.1 x.2
            have hgx1 : x.1 = g * (x.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2)).symm
            have hgx2 : x.2 = g * (x.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)).symm
            have hmu_z : (μ x.1 : ℝ) * (μ x.2 : ℝ) = 0 := by
              rw [Nat.coprime_mul_iff_right] at hnc; push Not at hnc
              obtain ⟨q, hq_p, hq_d⟩ : ∃ q : ℕ, q.Prime ∧ (q ∣ g ∧ q ∣ (x.1 / g) * (x.2 / g)) := by
                by_cases h1 : Nat.Coprime g (x.1 / g)
                · obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd (hnc h1)
                  exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left _ _),
                    (hq_dvd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_mul_left _ _)⟩
                · obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd h1
                  exact ⟨q, hq_p, hq_dvd.trans (Nat.gcd_dvd_left _ _),
                    (hq_dvd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_mul_right _ _)⟩
              rcases hq_p.dvd_mul.mp hq_d.2 with ha | hb
              · have hsq : q ^ 2 ∣ x.1 := by rw [hgx1, sq]; exact mul_dvd_mul hq_d.1 ha
                have h0 : μ x.1 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => hq_p.not_isUnit (hs q (by rwa [← sq]))
                rw [h0]; simp
              · have hsq : q ^ 2 ∣ x.2 := by rw [hgx2, sq]; exact mul_dvd_mul hq_d.1 hb
                have h0 : μ x.2 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => hq_p.not_isUnit (hs q (by rwa [← sq]))
                rw [h0]; simp
            change ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * _ = 0
            rw [hmu_z, zero_div, zero_mul]
          rw [hzero, add_zero]
        rw [hdrop]
        have hbij :
            ∑ x ∈ S_pair.filter (fun x => Nat.Coprime (Nat.gcd x.1 x.2) ((x.1 / Nat.gcd x.1 x.2) * (x.2 / Nat.gcd x.1 x.2))),
                vaughanTerm X x =
            ∑ t ∈ T_idx, vaughanTerm X (t.2 * t.1.1, t.2 * t.1.2) := by
          refine Finset.sum_nbij'
            (fun x => ⟨(x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2), Nat.gcd x.1 x.2⟩)
            (fun t => (t.2 * t.1.1, t.2 * t.1.2))
            ?_ ?_ ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hmem, hcop_g⟩
            rcases Finset.mem_filter.mp hmem with ⟨hprod, hne, hgt⟩
            rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
            set g := Nat.gcd x.1 x.2
            have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp h1).1
            have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp h2).1
            have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 hd1
            have hmul1 : g * (x.1 / g) = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
            have hmul2 : g * (x.2 / g) = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
            have hne' : x.1 / g ≠ x.2 / g := fun heq => hne (by rw [← hmul1, ← hmul2, heq])
            have hmin_eq : g * min (x.1 / g) (x.2 / g) = min x.1 x.2 := by
              rw [mul_min_of_nonneg _ _ (Nat.zero_le g), hmul1, hmul2]
            have hg_le : g ≤ H / max (x.1 / g) (x.2 / g) := by
              refine (Nat.le_div_iff_mul_le (by
                have := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos; exact lt_of_lt_of_le this (le_max_left _ _))).mpr ?_
              rw [max_def]; split_ifs
              · rw [hmul2]; exact (Finset.mem_Icc.mp h2).2
              · rw [hmul1]; exact (Finset.mem_Icc.mp h1).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos, le_trans (Nat.div_le_self _ _) (Finset.mem_Icc.mp h1).2⟩,
               Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg_pos, le_trans (Nat.div_le_self _ _) (Finset.mem_Icc.mp h2).2⟩⟩,
              Nat.coprime_div_gcd_div_gcd hg_pos, hne'⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, hcop_g, hmin_eq ▸ hgt⟩⟩
          · intro t ht
            rcases Finset.mem_sigma.mp ht with ⟨hp, hg⟩
            rcases Finset.mem_filter.mp hp with ⟨hprod, hcop_ab, hne⟩
            rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
            rcases Finset.mem_filter.mp hg with ⟨hgI, hcop_g, hgt⟩
            have ha1 : 1 ≤ t.1.1 := (Finset.mem_Icc.mp ha).1
            have hb1 : 1 ≤ t.1.2 := (Finset.mem_Icc.mp hb).1
            have hg1 : 1 ≤ t.2 := (Finset.mem_Icc.mp hgI).1
            have hgm : t.2 * max t.1.1 t.1.2 ≤ H := (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp hgI).2
            have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
              rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 ha1, le_trans (Nat.mul_le_mul_left t.2 (le_max_left _ _)) hgm⟩,
               Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 hb1, le_trans (Nat.mul_le_mul_left t.2 (le_max_right _ _)) hgm⟩⟩,
              fun heq => hne (Nat.eq_of_mul_eq_mul_left hg1 heq),
              by rwa [← mul_min_of_nonneg _ _ (Nat.zero_le t.2)]⟩, ?_⟩
            rw [hgcd_eq, Nat.mul_div_cancel_left _ hg1, Nat.mul_div_cancel_left _ hg1]; exact hcop_g
          · intro x _; exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)) (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
          · intro t ht
            have hcop_ab := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).1).2.1
            have hg1 : 0 < t.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1).1
            have hgcd_eq : Nat.gcd (t.2 * t.1.1) (t.2 * t.1.2) = t.2 := by
              rw [Nat.gcd_mul_left, hcop_ab.gcd_eq_one, mul_one]
            cases t with | mk p g => simp only [hgcd_eq, Nat.mul_div_cancel_left _ hg1]
          · intro x _; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        rw [hbij, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hcop_g : Nat.Coprime g (p.1 * p.2) := (Finset.mem_filter.mp hg).2.1
        have hmu1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_g.coprime_dvd_right (dvd_mul_right _ _))
        have hmu2 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_g.coprime_dvd_right (dvd_mul_left _ _))
        change ((μ (g * p.1) : ℝ) * (μ (g * p.2) : ℝ) / (((g * p.1 : ℕ) : ℝ) * ((g * p.2 : ℕ) : ℝ))) *
            elemKStar ((((g * p.1 : ℕ) : ℝ) * ((g * p.2 : ℕ) : ℝ)) / X) = _
        rw [hmu1, hmu2]; push_cast
        rw [show (g : ℝ) * (p.1 : ℝ) * ((g : ℝ) * (p.2 : ℝ)) = (g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) by ring]
        ring
      rw [hpart, hdiag_eq, hcore_eq]
    have hdiag_le : |∑ d ∈ Finset.Icc 1 H, vaughanTerm X (d, d)| ≤
        (3 / 2) * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
      refine (diag_vaughan_abs_le hX2).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
    have hshort_le : |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D),
        vaughanTerm X x| ≤ 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
      have hsub : ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D) ⊆
          ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => min x.1 x.2 ≤ D) := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨h1, _, h2⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
      have hD_le : (D : ℝ) ≤ X ^ ε := Nat.floor_le (by positivity)
      have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsub2 : ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => min x.1 x.2 ≤ D) ⊆
          (Finset.Icc 1 D ×ˢ Finset.Icc 1 H) ∪ (Finset.Icc 1 H ×ˢ Finset.Icc 1 D) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hmem, hmin⟩
        rcases Finset.mem_product.mp hmem with ⟨hd, he⟩
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
        rcases min_le_iff.mp hmin with h1 | h2
        · exact Or.inl ⟨⟨(Finset.mem_Icc.mp hd).1, h1⟩, Finset.mem_Icc.mp he⟩
        · exact Or.inr ⟨Finset.mem_Icc.mp hd, ⟨(Finset.mem_Icc.mp he).1, h2⟩⟩
      have hcard : ((((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D)).card : ℝ) ≤
          2 * (D : ℝ) * (H : ℝ) := by
        have h1 := ((Finset.card_le_card (hsub.trans hsub2)).trans (Finset.card_union_le _ _))
        simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact_mod_cast (show _ ≤ 2 * D * H by linarith)
      calc _ ≤ ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D),
                |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≠ x.2 ∧ min x.1 x.2 ≤ D),
                (3 / (2 * X)) :=
              Finset.sum_le_sum fun x hx =>
                abs_vaughanTerm_le hX_pos (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
                  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
        _ = _ * (3 / (2 * X)) := by simp
        _ ≤ (2 * (D : ℝ) * (H : ℝ)) * (3 / (2 * X)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (2 * X ^ ε * Real.sqrt (PTATGKernelAndHybridBridge.eC * X)) * (3 / (2 * X)) :=
              mul_le_mul_of_nonneg_right (by nlinarith [Real.rpow_nonneg hX_pos.le ε, Nat.cast_nonneg (α := ℝ) D]) (by positivity)
        _ = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
              rw [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num), Real.sqrt_eq_rpow X]
              have hX_r : X ^ ε * X ^ (1 / 2 : ℝ) / X = X ^ (-1 / 2 + ε) := by
                rw [← Real.rpow_add hX_pos,
                    show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
                    ← Real.rpow_sub hX_pos]; congr 1; ring
              calc 2 * X ^ ε * (Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (1 / 2 : ℝ)) * (3 / (2 * X))
                  = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ ε * X ^ (1 / 2 : ℝ) / X) := by
                    field_simp [hX_pos.ne']
                _ = _ := by rw [hX_r]
    have hneg_le : -elemT X ≤ (C + C_rem) * X ^ (-1 / 2 + ε) := by
      have hc := hbd X hX2
      have h1 := (abs_le.mp hdiag_le).2
      have h2 := (abs_le.mp hshort_le).2
      dsimp only [C_rem]; linarith
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (C + C_rem) 4) (Real.rpow_nonneg hX_pos.le (-1 / 2 + ε))
    linarith
  · -- Trivial bound on 1 ≤ X < 2: |elemT X| ≤ 2 ≤ 4 * X^(-1/2+ε)
    push Not at hX2
    have hX_pos : 0 < X := by linarith
    have htriv : |elemT X| ≤ 2 := by
      rw [elemT_eq_finset_two_intervals hX_pos]
      have h1 : |∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
        calc _ ≤ ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
                  |if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)), (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := by
                have := (Finset.mem_Ico.mp hn).1
                have hgt : (1 : ℝ) < RH.A11.Elem.eA * X := by unfold RH.A11.Elem.eA; linarith
                have : 1 < Nat.ceil (RH.A11.Elem.eA * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                omega
              rw [ite_eq_right (by omega), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
              have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              exact div_le_div₀ zero_le_one hmu (by norm_num) (by exact_mod_cast hn2)
          _ ≤ 1 := by
              have hcard : (Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X))).card ≤ 2 := by
                have hlo : 2 ≤ Nat.ceil (RH.A11.Elem.eA * X) := by
                  have hgt : (1 : ℝ) < RH.A11.Elem.eA * X := by unfold RH.A11.Elem.eA; linarith
                  have : 1 < Nat.ceil (RH.A11.Elem.eA * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                  omega
                have hhi : Nat.ceil (RH.A11.Elem.eB * X) ≤ 3 :=
                  Nat.ceil_le.mpr (by unfold RH.A11.Elem.eB; linarith)
                rw [Nat.card_Ico]; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              have : ((Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X))).card : ℝ) ≤ 2 := by exact_mod_cast hcard
              linarith
      have h2 : |∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
        calc _ ≤ ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
                  |if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)), (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := by
                have := (Finset.mem_Ico.mp hn).1
                have hgt : (1 : ℝ) < RH.A11.Elem.eB * X := by unfold RH.A11.Elem.eB; linarith
                have : 1 < Nat.ceil (RH.A11.Elem.eB * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                omega
              rw [ite_eq_right (by omega), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
              have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              exact div_le_div₀ zero_le_one hmu (by norm_num) (by exact_mod_cast hn2)
          _ ≤ 1 := by
              have hcard : (Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X))).card ≤ 2 := by
                have hlo : 2 ≤ Nat.ceil (RH.A11.Elem.eB * X) := by
                  have hgt : (1 : ℝ) < RH.A11.Elem.eB * X := by unfold RH.A11.Elem.eB; linarith
                  have : 1 < Nat.ceil (RH.A11.Elem.eB * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                  omega
                have hhi : Nat.ceil (RH.A11.Elem.eC * X) ≤ 4 :=
                  Nat.ceil_le.mpr (by unfold RH.A11.Elem.eC; linarith)
                rw [Nat.card_Ico]; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              have : ((Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X))).card : ℝ) ≤ 2 := by exact_mod_cast hcard
              linarith
      linarith [abs_sub
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ))
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ))]
    have hpow_ge : (1 / 2 : ℝ) ≤ X ^ (-1 / 2 + ε) := by
      have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ X ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hX2.le (by norm_num)
      have h2 : X ^ (-(1 : ℝ) / 2) ≤ X ^ (-1 / 2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
            ← Real.sqrt_eq_rpow 2]
        have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) this
      linarith
    have h4 : 4 * (1 / 2 : ℝ) ≤ max (C + C_rem) 4 * X ^ (-1 / 2 + ε) := by
      have := le_max_right (C + C_rem) 4
      nlinarith
    linarith [(abs_le.mp htriv).1]

end CasuCasu.A11CoprimeReduction
