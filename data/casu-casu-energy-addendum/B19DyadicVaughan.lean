import Mathlib
import B15ProductCompression

/-!
# B19DyadicVaughan — Dyadic Vaughan Identity & Divisor Moment Bounds (B19.1–B19.2)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib (`56a00585`) + `B15ProductCompression`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `RiemannHypothesis`, zero `sorry`, zero custom axioms).

Formalizes:
1. `dyadicCutoff Y := ⌊√(2 * eC * Y)⌋₊`, `b19U H Z X`, `b19V H Z X`.
2. `elemT_eq_neg_vaughan_sum_of_bounds`: general finite Vaughan identity for any cutoff `H`
   satisfying `H < eA * X` and `eC * X < (H + 1)^2`.
3. `neg_elemT_eq_dyadic_vaughan` (B19.1): uniform cutoff `H_Y = dyadicCutoff Y` for all
   `4 ≤ Y`, `Y ≤ X ≤ 2 * Y`.
4. `vaughanCoeff_abs_le_divisors`: `|(vaughanCoeff H n : ℝ)| ≤ (n.divisors.card : ℝ)`.
5. `neg_elemT_eq_compressed_dyadic` (B19.2): exact split `-elemT X = b19U H_Y Z X + b19V H_Y Z X`.
6. `sum_inv_Icc_le`, `sum_divisors_card_le`, `sum_divisors_card_div_le`, `divisors_card_mul_le`,
   and `sum_tau4_le` (`∑_{n=1}^N τ(n)^2 ≤ N * (1 + log N)^3` via `τ(n)^2 ≤ τ_4(n)`).
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B19DyadicVaughan

open CasuCasu.EnergyToA11 CasuCasu.A11CoprimeReduction CasuCasu.B15ProductCompression
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge RH.A11.Arith RH.A11.Dirichlet RH.A11.Elem

/-! ## Definitions -/

/-- Uniform dyadic Vaughan cutoff `H_Y = ⌊√(2 * eC * Y)⌋₊` valid for all `X ∈ [Y, 2Y]`. -/
noncomputable def dyadicCutoff (Y : ℝ) : ℕ :=
  Nat.floor (Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y))

/-- Low compressed Vaughan sum `U_H(Z, X) = ∑_{1 ≤ n ≤ ⌊Z⌋} (c_H(n) / n) * K_*(n / X)`. -/
noncomputable def b19U (H : ℕ) (Z X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
    (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)

/-- High compressed Vaughan sum `V_H(Z, X) = ∑_{⌊Z⌋ < n ≤ H²} (c_H(n) / n) * K_*(n / X)`. -/
noncomputable def b19V (H : ℕ) (Z X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor Z) (H ^ 2),
    (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)

/-! ## B19.1: Uniform Dyadic Vaughan Identity -/

/-- General finite Vaughan representation of `elemT X` for any cutoff `H` satisfying
`H < eA * X` and `eC * X < (H + 1)^2`. -/
theorem elemT_eq_neg_vaughan_sum_of_bounds {X : ℝ} {H : ℕ}
    (hX_pos : 0 < X)
    (hH_lt : (H : ℝ) < RH.A11.Elem.eA * X)
    (hH_sq : PTATGKernelAndHybridBridge.eC * X < ((H + 1 : ℕ) : ℝ) ^ 2) :
    elemT X = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x := by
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

/-- B19.1: Uniform dyadic Vaughan identity on `[Y, 2Y]` with `H_Y = ⌊√(2 * eC * Y)⌋₊`. -/
theorem neg_elemT_eq_dyadic_vaughan {Y X : ℝ} (hY : 4 ≤ Y) (hXY1 : Y ≤ X) (hXY2 : X ≤ 2 * Y) :
    -elemT X = ∑ x ∈ (Finset.Icc 1 (dyadicCutoff Y)) ×ˢ (Finset.Icc 1 (dyadicCutoff Y)),
      vaughanTerm X x := by
  have hX_pos : 0 < X := by linarith
  have h2CY_nn : 0 ≤ 2 * PTATGKernelAndHybridBridge.eC * Y := by
    unfold PTATGKernelAndHybridBridge.eC; linarith
  have hH_lt : (dyadicCutoff Y : ℝ) < RH.A11.Elem.eA * X := by
    have hle : (dyadicCutoff Y : ℝ) ≤ Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : 2 * PTATGKernelAndHybridBridge.eC * Y < (RH.A11.Elem.eA * X) ^ 2 := by
      unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA
      nlinarith
    exact lt_of_le_of_lt hle ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; linarith)).mpr hsq)
  have hH_sq : PTATGKernelAndHybridBridge.eC * X < ((dyadicCutoff Y + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y) < ((dyadicCutoff Y + 1 : ℕ) : ℝ) := by
      unfold dyadicCutoff
      simpa [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt h2CY_nn] at hsq
    have hle : PTATGKernelAndHybridBridge.eC * X ≤ 2 * PTATGKernelAndHybridBridge.eC * Y := by
      unfold PTATGKernelAndHybridBridge.eC; nlinarith
    exact lt_of_le_of_lt hle hsq
  have := elemT_eq_neg_vaughan_sum_of_bounds hX_pos hH_lt hH_sq
  linarith

/-! ## B19.2: Vaughan Coefficient Bounds & Compressed Dyadic Split -/

/-- `vaughanCoeff H n = 0` whenever `H² < n`. -/
theorem vaughanCoeff_eq_zero_of_gt_sq {H n : ℕ} (h : H ^ 2 < n) : vaughanCoeff H n = 0 := by
  unfold vaughanCoeff
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨hprod, hmul⟩
  rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
  have h1 : x.1 ≤ H := (Finset.mem_Icc.mp hd).2
  have h2 : x.2 ≤ H := (Finset.mem_Icc.mp he).2
  have hle : x.1 * x.2 ≤ H ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h2
  omega

/-- Pointwise divisor bound `|c_H(n)| ≤ τ(n)`. -/
theorem vaughanCoeff_abs_le_divisors (H n : ℕ) :
    |(vaughanCoeff H n : ℝ)| ≤ (n.divisors.card : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [vaughanCoeff_zero]
  · unfold vaughanCoeff
    push_cast
    set S := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 = n)
    have hmu : ∀ k : ℕ, |(μ k : ℝ)| ≤ 1 := fun k => by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    have hcard : S.card ≤ n.divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hmul⟩
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hmul.symm⟩, hn0⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 * x₁.2 = n := (Finset.mem_filter.mp hx₁).2
        have h2 : x₂.1 * x₂.2 = n := (Finset.mem_filter.mp hx₂).2
        have hp1 : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1).1
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1 (by rw [h1, ← h2, heq]))
    calc |∑ x ∈ S, (μ x.1 : ℝ) * (μ x.2 : ℝ)|
        ≤ ∑ x ∈ S, |(μ x.1 : ℝ) * (μ x.2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [abs_mul]
            nlinarith [hmu x.1, hmu x.2, abs_nonneg (μ x.1 : ℝ), abs_nonneg (μ x.2 : ℝ)]
      _ = (S.card : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast hcard

/-- B19.2: Exact compressed dyadic Vaughan splitting at any threshold `Z ≥ 0`. -/
theorem neg_elemT_eq_compressed_dyadic {Y X Z : ℝ}
    (hY : 4 ≤ Y) (hXY1 : Y ≤ X) (hXY2 : X ≤ 2 * Y) (_hZ : 0 ≤ Z) :
    -elemT X = b19U (dyadicCutoff Y) Z X + b19V (dyadicCutoff Y) Z X := by
  set H := dyadicCutoff Y
  rw [neg_elemT_eq_dyadic_vaughan hY hXY1 hXY2]
  have hgroup :
      ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x =
      ∑ n ∈ Finset.Icc 1 (H ^ 2),
        (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H))
      (t := Finset.Icc 1 (H ^ 2))
      (g := fun x => x.1 * x.2) (fun x hx => by
        rcases Finset.mem_product.mp hx with ⟨hd, he⟩
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1,
          by rw [sq]; exact Nat.mul_le_mul (Finset.mem_Icc.mp hd).2 (Finset.mem_Icc.mp he).2⟩)]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold vaughanCoeff
    have hcongr :
        ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 = n),
          vaughanTerm X x =
        ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 = n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemKStar ((n : ℝ) / X) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmul : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
      have hcast : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      unfold vaughanTerm; rw [hcast]
    rw [hcongr, ← Finset.sum_mul, ← Finset.sum_div]
    push_cast; rfl
  rw [hgroup]
  unfold b19U b19V
  set M := Nat.floor Z
  set f : ℕ → ℝ := fun n => (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)
  by_cases hle : M ≤ H ^ 2
  · have hunion : Finset.Icc 1 (H ^ 2) = Finset.Icc 1 M ∪ Finset.Ioc M (H ^ 2) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M (H ^ 2)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
  · push Not at hle
    have hempty : Finset.Ioc M (H ^ 2) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero]
    refine Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans hle.le⟩) fun n hn hnot => ?_
    have hgt : H ^ 2 < n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot hn
      omega
    rw [vaughanCoeff_eq_zero_of_gt_sq hgt]; simp

/-! ## Elementary Harmonic and Divisor Moment Bounds -/

/-- Elementary harmonic bound: `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`. -/
theorem sum_inv_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith [ih hk1]

/-- Elementary divisor sum bound: `∑_{n=1}^N τ(n) ≤ N * (1 + log N)` for `N ≥ 1`. -/
theorem sum_divisors_card_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hcount :
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        (n.divisors.card : ℝ) = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, hn0⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩
      rw [hset]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]; simp
  rw [hcount]
  have hfib : ∀ d ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
      refine (Finset.card_le_card_of_injOn (fun n => n / d) (t := Finset.Icc 1 (N / d)) ?_ ?_).trans
        (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdvd) hd1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
        rw [← h1, ← h2, heq]
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
    exact (by exact_mod_cast hcard : _ ≤ ((N / d : ℕ) : ℝ)).trans hdiv
  calc ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := Finset.sum_le_sum hfib
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le hN) (Nat.cast_nonneg N)

/-- Submultiplicativity of the divisor function: `τ(m * b) ≤ τ(m) * τ(b)`. -/
theorem divisors_card_mul_le (m b : ℕ) :
    (m * b).divisors.card ≤ m.divisors.card * b.divisors.card := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => (Nat.gcd d m, d / Nat.gcd d m)) ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ m * b := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    set g := Nat.gcd d m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd_pos
    have hg_d : g ∣ d := Nat.gcd_dvd_left d m
    have hg_m : g ∣ m := Nat.gcd_dvd_right d m
    have hd_div_b : d / g ∣ b := by
      have hcop : Nat.Coprime (d / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul_dvd : g * (d / g) ∣ g * ((m / g) * b) := by
        rw [Nat.mul_div_cancel' hg_d, ← mul_assoc, Nat.mul_div_cancel' hg_m]; exact hd_dvd
      have h1 : d / g ∣ (m / g) * b := (mul_dvd_mul_iff_left hg_pos.ne').mp hmul_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg_m, hm⟩, Nat.mem_divisors.mpr ⟨hd_div_b, hb⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ m)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ m)
    have hfst : Nat.gcd d₁ m = Nat.gcd d₂ m := congrArg Prod.fst heq
    have hsnd : d₁ / Nat.gcd d₁ m = d₂ / Nat.gcd d₂ m := congrArg Prod.snd heq
    rw [← h1, ← h2, hsnd, hfst]

/-- Weighted divisor sum bound: `∑_{m=1}^M τ(m) / m ≤ (1 + log M)²` for `M ≥ 1`. -/
theorem sum_divisors_card_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) ≤ (1 + Real.log (M : ℝ)) ^ 2 := by
  have hrew :
      ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 (M / d), (1 : ℝ) / (q : ℝ) := by
    have h1 : ∀ m ∈ Finset.Icc 1 M,
        (m.divisors.card : ℝ) / (m : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ m then (1 : ℝ) / (m : ℝ) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 M).filter (fun d => d ∣ m) = m.divisors := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hmM⟩, hd⟩
      rw [hset, Finset.sum_const, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun m => m / d) (fun q => d * q) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdvd) hd1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩
    · intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqM⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1,
          by have := (Nat.le_div_iff_mul_le hd1).mp hqM; rwa [mul_comm] at this⟩, ⟨q, rfl⟩⟩
    · intro m hm; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    · intro q _; exact Nat.mul_div_cancel_left q hd1
    · intro m hm
      have hmul : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
      rw [← hmul]; ring
  rw [hrew]
  have hlog_nn : 0 ≤ 1 + Real.log (M : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)]
  calc ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 (M / d), (1 : ℝ) / (q : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) * (1 + Real.log (M : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : Finset.Icc 1 (M / d) ⊆ Finset.Icc 1 M := fun q hq =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1,
              (Finset.mem_Icc.mp hq).2.trans (Nat.div_le_self M d)⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_inv_Icc_le hM)
    _ = (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (M : ℝ)) := by
          rw [← Finset.sum_mul]
    _ ≤ (1 + Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_Icc_le hM) hlog_nn
    _ = (1 + Real.log (M : ℝ)) ^ 2 := by ring

/-- `k`-fold divisor arithmetic function `τ_k = ζ^k`. -/
private def tauAF : ℕ → ArithmeticFunction ℕ
  | 0 => 1
  | k + 1 => tauAF k * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)

private lemma isMultiplicative_tauAF : ∀ k : ℕ, (tauAF k).IsMultiplicative
  | 0 => ArithmeticFunction.isMultiplicative_one
  | k + 1 => (isMultiplicative_tauAF k).mul ArithmeticFunction.isMultiplicative_zeta

private lemma tauAF_apply_succ (k n : ℕ) :
    tauAF (k + 1) n = ∑ d ∈ n.divisors, tauAF k d := by
  change (tauAF k * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) n = _
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => tauAF k x * (ArithmeticFunction.zeta : ArithmeticFunction ℕ) y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hnd : n / d ≠ 0 := fun h0 => by
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [h0, mul_zero] at hmul; exact (Nat.mem_divisors.mp hd).2 hmul.symm
  simp [ArithmeticFunction.zeta_apply, hnd]

private lemma tauAF_two_eq_card (n : ℕ) : tauAF 2 n = n.divisors.card := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, tauAF_apply_succ]
  have h1 : ∀ d ∈ n.divisors, tauAF 1 d = 1 := fun d hd => by
    have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    change (1 * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) d = 1
    rw [one_mul, ArithmeticFunction.zeta_apply, ite_eq_right hd_ne]
  rw [Finset.sum_congr rfl h1]; simp

private lemma tauAF_prime_pow_two {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tauAF 2 (p ^ e) = e + 1 := by
  rw [tauAF_two_eq_card, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma tauAF_prime_pow_three {p : ℕ} (hp : p.Prime) (e : ℕ) :
    2 * tauAF 3 (p ^ e) = (e + 1) * (e + 2) := by
  induction e with
  | zero =>
    rw [pow_zero, (isMultiplicative_tauAF 3).map_one]; norm_num
  | succ k ih =>
    rw [show (3 : ℕ) = 2 + 1 by rfl, tauAF_apply_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsplit : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) :=
      Finset.range_add_one
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hprev : ∑ x ∈ Finset.range (k + 1), tauAF 2 (p ^ x) = tauAF 3 (p ^ k) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, tauAF_apply_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
      simp [Function.Embedding.coeFn_mk]
    rw [hprev, tauAF_prime_pow_two hp (k + 1)]
    have : 2 * tauAF 3 (p ^ k) = (k + 1) * (k + 2) := ih
    linarith

private lemma tauAF_prime_pow_four {p : ℕ} (hp : p.Prime) (e : ℕ) :
    6 * tauAF 4 (p ^ e) = (e + 1) * (e + 2) * (e + 3) := by
  induction e with
  | zero =>
    rw [pow_zero, (isMultiplicative_tauAF 4).map_one]; norm_num
  | succ k ih =>
    rw [show (4 : ℕ) = 3 + 1 by rfl, tauAF_apply_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsplit : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) :=
      Finset.range_add_one
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hprev : ∑ x ∈ Finset.range (k + 1), tauAF 3 (p ^ x) = tauAF 4 (p ^ k) := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, tauAF_apply_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
      simp [Function.Embedding.coeFn_mk]
    rw [hprev]
    have h3 := tauAF_prime_pow_three hp (k + 1)
    nlinarith

private lemma divisors_card_sq_le_tauAF_four {n : ℕ} (_hn : n ≠ 0) :
    n.divisors.card ^ 2 ≤ tauAF 4 n := by
  rw [← tauAF_two_eq_card]
  have h1 : ∀ m : ℕ, tauAF 2 m ^ 2 ≤ tauAF 4 m := by
    intro m
    induction m using Nat.recOnPrimeCoprime with
    | zero =>
      rw [show tauAF 2 0 = 0 from (tauAF 2).map_zero,
          show tauAF 4 0 = 0 from (tauAF 4).map_zero]; simp
    | prime_pow p e hp =>
      rw [tauAF_prime_pow_two hp e]
      have h4 := tauAF_prime_pow_four hp e
      have hbound : 6 * (e + 1) ^ 2 ≤ (e + 1) * (e + 2) * (e + 3) := by
        cases e with
        | zero => norm_num
        | succ k =>
          have hlin : 6 * (k + 2) ≤ (k + 3) * (k + 4) := by nlinarith
          have := Nat.mul_le_mul_left (k + 2) hlin
          linarith [show (k + 2) * (6 * (k + 2)) = 6 * (k + 2) ^ 2 by ring,
                    show (k + 2) * ((k + 3) * (k + 4)) = (k + 2) * (k + 3) * (k + 4) by ring]
      omega
    | coprime a b _ha _hb hcop iha ihb =>
      rw [(isMultiplicative_tauAF 2).map_mul_of_coprime hcop,
          (isMultiplicative_tauAF 4).map_mul_of_coprime hcop, mul_pow]
      exact Nat.mul_le_mul iha ihb
  exact h1 n

private lemma sum_tauAF_le : ∀ (k N : ℕ), 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, (tauAF (k + 1) n : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k
  | 0, N, _hN => by
    have h1 : ∀ n ∈ Finset.Icc 1 N, (tauAF 1 n : ℝ) = 1 := fun n hn => by
      have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      change (((1 * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) n : ℕ) : ℝ) = 1
      rw [one_mul, ArithmeticFunction.zeta_apply, ite_eq_right hn_ne]; norm_num
    rw [Finset.sum_congr rfl h1]; simp [Nat.card_Icc]
  | k + 1, N, hN => by
    have hrew :
        ∑ n ∈ Finset.Icc 1 N, (tauAF (k + 2) n : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / m), (tauAF (k + 1) q : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          (tauAF (k + 2) n : ℝ) =
          ∑ m ∈ Finset.Icc 1 N, if m ∣ n then (tauAF (k + 1) (n / m) : ℝ) else 0 := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        rw [show k + 2 = (k + 1) + 1 by omega, tauAF_apply_succ, Nat.cast_sum,
            ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun d => n / d) (fun m => n / m) ?_ ?_ ?_ ?_ ?_
        · intro d hd
          have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hmul := Nat.mul_div_cancel' hd_dvd
          have hq_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq_pos, (Nat.div_le_self n d).trans hnN⟩, ⟨d, by rw [mul_comm]; exact hmul.symm⟩⟩
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨_hmI, hdvd⟩
          have hmul := Nat.mul_div_cancel' hdvd
          have hq_pos : 0 < n / m := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          exact Nat.mem_divisors.mpr ⟨⟨m, by rw [mul_comm]; exact hmul.symm⟩, by omega⟩
        · intro d hd
          have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hq_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          exact Nat.div_eq_of_eq_mul_left hq_pos hmul.symm
        · intro m hm
          have hmul := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
          have hq_pos : 0 < n / m := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          exact Nat.div_eq_of_eq_mul_left hq_pos hmul.symm
        · intro d hd
          have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hq_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hmul; omega
          have heq : n / (n / d) = d := Nat.div_eq_of_eq_mul_left hq_pos hmul.symm
          rw [heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun n => n / m) (fun q => m * q) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdvd) hm1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
      · intro q hq
        rcases Finset.mem_Icc.mp hq with ⟨hq1, hqM⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hq1,
            by have := (Nat.le_div_iff_mul_le hm1).mp hqM; rwa [mul_comm] at this⟩, ⟨q, rfl⟩⟩
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro q _; exact Nat.mul_div_cancel_left q hm1
      · intro _ _; rfl
    rw [hrew]
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        ∑ q ∈ Finset.Icc 1 (N / m), (tauAF (k + 1) q : ℝ) ≤
          ((N : ℝ) / (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hNm : 1 ≤ N / m := Nat.div_pos (Finset.mem_Icc.mp hm).2 hm1
      have hlog_le : 1 + Real.log ((N / m : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
        have hpos : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast hNm
        have hle : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N m
        linarith [Real.log_le_log hpos hle]
      have hlog_m_nn : 0 ≤ 1 + Real.log ((N / m : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) by exact_mod_cast hNm)]
      calc ∑ q ∈ Finset.Icc 1 (N / m), (tauAF (k + 1) q : ℝ)
          ≤ ((N / m : ℕ) : ℝ) * (1 + Real.log ((N / m : ℕ) : ℝ)) ^ k :=
            sum_tauAF_le k (N / m) hNm
        _ ≤ ((N : ℝ) / (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
            mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ hlog_m_nn hlog_le k)
              (pow_nonneg hlog_m_nn k) (by positivity)
    calc ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / m), (tauAF (k + 1) q : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N, ((N : ℝ) / (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
            Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le hN)
              (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hlog_nn k))
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

/-- Fourth-divisor moment bound: `∑_{n=1}^N τ(n)² ≤ N * (1 + log N)³` for `N ≥ 1`. -/
theorem sum_tau4_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  calc ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, (tauAF 4 n : ℝ) :=
          Finset.sum_le_sum fun n hn => by
            have hne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            exact_mod_cast divisors_card_sq_le_tauAF_four hne
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := sum_tauAF_le 3 N hN

end CasuCasu.B19DyadicVaughan
