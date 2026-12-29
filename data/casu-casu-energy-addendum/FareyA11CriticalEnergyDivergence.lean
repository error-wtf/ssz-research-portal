import Mathlib
import FareyA11GroundEnergy
import FareyA11MellinObstruction
import ZetaExplicitZero

/-!
# FareyA11CriticalEnergyDivergence — Unconditional Divergence of `X * fareyWindowEnergy X`

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11GroundEnergy`
+ `FareyA11MellinObstruction` + `ZetaExplicitZero` (and transitive dependencies
`FareyA11WindowEnergy`, `FareyA11Transfer`, `FareyScaleDecomposition`,
`SawtoothFareyGram`, `ElementaryMellinKernel`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- Exact piecewise-constant finite partition decomposition of `∫₀^L elemTf(y)² dy`
  and scaled-interval Abel summation lower bound `fareyA11_renorm_liminf_ge_integral`:
  for every `L > 0` and `ε > 0`, eventually as `X → ∞`,
  `(1 / (12 * (riemannZeta 3).re)) * (∫ y in 0..L, elemTf y ^ 2) - ε ≤ X * fareyWindowEnergy X`.
- Conditional divergence `farey_a11_renorm_energy_tendsto_top_of_nontrivial_zero` from any
  zeta zero `ρ` with `1/2 ≤ ρ.re < 1`.
- Parameter-free unconditional theorems (instantiating `ZetaExplicitZero.exists_critical_zero_lt_17`):
  - `not_integrableOn_elemTf_sq_uncond`
  - `farey_a11_renorm_energy_tendsto_top_uncond`
-/

open scoped BigOperators
open Finset Real MeasureTheory Filter Topology

set_option autoImplicit false

namespace CasuCasu.FareyA11CriticalEnergyDivergence

open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11WindowEnergy
open CasuCasu.FareyA11GroundEnergy
open CasuCasu.FareyA11MellinObstruction
open CasuCasu.ZetaExplicitZero
open RH.A11.Elem

/-- Helper: additivity of interval integrals along a finite partition `t : Fin (m + 1) → ℝ`. -/
private lemma intervalIntegral_sum_fin {f : ℝ → ℝ} :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ),
      (∀ i : Fin m, IntervalIntegrable f volume (t i.castSucc) (t i.succ)) →
      (∫ y in t 0..t (Fin.last m), f y) =
        ∑ i : Fin m, ∫ y in t i.castSucc..t i.succ, f y
  | 0, t, _ => by simp
  | m + 1, t, hint => by
    have hfront : (∫ y in t 0..t (Fin.last m).castSucc, f y) =
        ∑ i : Fin m, ∫ y in t i.castSucc.castSucc..t i.succ.castSucc, f y :=
      intervalIntegral_sum_fin (fun j => t j.castSucc) fun i => by
        simpa only [Fin.succ_castSucc] using hint i.castSucc
    have hfirst_int : IntervalIntegrable f volume (t 0) (t (Fin.last m).castSucc) := by
      clear hfront
      induction m with
      | zero => simp
      | succ r ihr =>
        have h1 := ihr (fun j => t j.castSucc) (fun i => by
          simpa only [Fin.succ_castSucc] using hint i.castSucc)
        exact h1.trans (by simpa only [Fin.succ_castSucc, Fin.succ_last] using hint (Fin.last r).castSucc)
    have hfront' : (∫ y in t 0..t (Fin.last m).castSucc, f y) =
        ∑ i : Fin m, ∫ y in t i.castSucc.castSucc..t i.castSucc.succ, f y := by
      simpa only [Fin.succ_castSucc] using hfront
    have hlast : IntervalIntegrable f volume (t (Fin.last m).castSucc) (t (Fin.last (m + 1))) := by
      simpa only [Fin.succ_last] using hint (Fin.last m)
    rw [Fin.sum_univ_castSucc, ← hfront', Fin.succ_last,
        intervalIntegral.integral_add_adjacent_intervals hfirst_int hlast]

/-- Helper: finite-sum representation of `elemTf y` valid for all `0 < y ≤ L`. -/
private lemma elemTf_eq_sum_of_le {L y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    elemTf y =
      ∑ n ∈ Finset.Icc 1 ⌊eC * L⌋₊, (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / y) := by
  rw [elemTf_eq_finset_sum hy0]
  have hsub : Finset.Icc 1 ⌊eC * y⌋₊ ⊆ Finset.Icc 1 ⌊eC * L⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hyL eC_pos.le))
  refine Finset.sum_subset hsub fun n hn hnot => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hgt : ⌊eC * y⌋₊ < n := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    omega
  have hnot_mem : (n : ℝ) / y ∉ Set.Ico eA eC := fun hm => by
    have hlt : (n : ℝ) < eC * y := (div_lt_iff₀ hy0).mp hm.2
    have hle : n ≤ ⌊eC * y⌋₊ := Nat.le_floor hlt.le
    omega
  rw [elemW_eq_zero_of_not_mem hnot_mem, mul_zero]

/-- Helper: nonnegativity of `fareyWindowEnergy X` for all `X`. -/
private lemma fareyWindowEnergy_nonneg (X : ℝ) : 0 ≤ fareyWindowEnergy X := by
  unfold fareyWindowEnergy
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

/-- Asymptotic liminf lower bound for the renormalized A11 window energy:
for every `L > 0` and every `ε > 0`, eventually as `X → +∞`,
`(1 / (12 * ζ(3))) * (∫ y in 0..L, elemTf y ^ 2) - ε ≤ X * fareyWindowEnergy X`. -/
theorem fareyA11_renorm_liminf_ge_integral (L : ℝ) (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      (1 / (12 * (riemannZeta 3).re)) * (∫ y in (0 : ℝ)..L, elemTf y ^ 2) - ε ≤
        X * fareyWindowEnergy X := by
  intro ε hε
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  by_cases hLsmall : L ≤ 1 / eC
  · have hint0 : (∫ y in (0 : ℝ)..L, elemTf y ^ 2) = 0 := by
      have hcongr : Set.EqOn (fun y : ℝ => elemTf y ^ 2) (fun _ => (0 : ℝ)) (Set.uIcc 0 L) := by
        intro y hy
        rw [Set.uIcc_of_le hL.le] at hy
        simp [elemTf_eq_zero_of_le (le_trans hy.2 hLsmall)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hint0, mul_zero, zero_sub]
    refine Filter.eventually_atTop.mpr ⟨0, fun X hX => ?_⟩
    linarith [mul_nonneg hX (fareyWindowEnergy_nonneg X)]
  · push Not at hLsmall
    -- Build finite breakpoint partition of `[0, L]`
    set M : ℕ := ⌊eC * L⌋₊
    let rawPts : Finset ℝ :=
      ({0, 1 / eC, L} : Finset ℝ) ∪
        ((Finset.Icc 1 M).biUnion fun n => {(n : ℝ) / eC, (n : ℝ) / eB, (n : ℝ) / eA})
    let pts : Finset ℝ := rawPts.filter (fun x : ℝ => 0 ≤ x ∧ x ≤ L)
    have h0_mem : (0 : ℝ) ∈ pts :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), le_rfl, hL.le⟩
    have hC_mem : (1 / eC : ℝ) ∈ pts :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp),
        div_nonneg zero_le_one eC_pos.le, hLsmall.le⟩
    have hL_mem : L ∈ pts :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hL.le, le_rfl⟩
    have hcard_ge2 : 2 ≤ pts.card := by
      have hsub : ({0, L} : Finset ℝ) ⊆ pts := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0_mem
        · rw [Finset.mem_singleton.mp hx']; exact hL_mem
      have h2 : ({0, L} : Finset ℝ).card = 2 := Finset.card_pair hL.ne
      rw [← h2]; exact Finset.card_le_card hsub
    set m : ℕ := pts.card - 1
    have hcard : pts.card = m + 1 := by omega
    let t : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hcard
    have ht_mem : ∀ j : Fin (m + 1), t j ∈ pts := fun j => Finset.orderEmbOfFin_mem pts hcard j
    have ht_bounds : ∀ j : Fin (m + 1), 0 ≤ t j ∧ t j ≤ L :=
      fun j => (Finset.mem_filter.mp (ht_mem j)).2
    have ht0 : t 0 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), t j = 0 := by
        have : (0 : ℝ) ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact h0_mem
        exact this
      exact le_antisymm (by rw [← hj]; exact t.monotone (Fin.zero_le j)) (ht_bounds 0).1
    have htlast : t (Fin.last m) = L := by
      obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), t j = L := by
        have : L ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hL_mem
        exact this
      exact le_antisymm (ht_bounds (Fin.last m)).2 (by rw [← hj]; exact t.monotone (Fin.le_last j))
    have ht_lt : ∀ i : Fin m, t i.castSucc < t i.succ :=
      fun i => t.strictMono Fin.castSucc_lt_succ
    have hno_bp : ∀ (i : Fin m) (p : ℝ), p ∈ pts → ¬ (t i.castSucc < p ∧ p < t i.succ) := by
      intro i p hp ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), t j = p := by
        have : p ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hp
        exact this
      have hj1 : i.val < j.val := t.strictMono.lt_iff_lt.mp h1
      have hj2 : j.val < i.val + 1 := t.strictMono.lt_iff_lt.mp h2
      omega
    -- Define midpoint values `c i = elemTf ((t i + t (i + 1)) / 2)`
    let mid : Fin m → ℝ := fun i => (t i.castSucc + t i.succ) / 2
    let c : Fin m → ℝ := fun i => elemTf (mid i)
    have hmid_mem : ∀ i : Fin m, t i.castSucc < mid i ∧ mid i < t i.succ := fun i => by
      dsimp only [mid]; constructor <;> linarith [ht_lt i]
    -- `elemTf` is constant equal to `c i` on every open subinterval `(t i, t (i + 1))`
    have hconst_on : ∀ (i : Fin m) (y : ℝ), t i.castSucc < y → y < t i.succ →
        elemTf y = c i := by
      intro i y hy1 hy2
      have hy_pos : 0 < y := lt_of_le_of_lt (ht_bounds i.castSucc).1 hy1
      have hy_le : y ≤ L := le_trans hy2.le (ht_bounds i.succ).2
      have hm_pos : 0 < mid i := lt_of_le_of_lt (ht_bounds i.castSucc).1 (hmid_mem i).1
      have hm_le : mid i ≤ L := le_trans (hmid_mem i).2.le (ht_bounds i.succ).2
      dsimp only [c]
      rw [elemTf_eq_sum_of_le hy_pos hy_le, elemTf_eq_sum_of_le hm_pos hm_le]
      refine Finset.sum_congr rfl fun n hn => ?_
      congr 1
      have hcmp_le : ∀ {r : ℝ}, 0 < r → (n : ℝ) / r ∈ rawPts →
          (r ≤ (n : ℝ) / y ↔ r ≤ (n : ℝ) / mid i) := by
        intro r hr hraw
        have hnot_in : ¬ (t i.castSucc < (n : ℝ) / r ∧ (n : ℝ) / r < t i.succ) := fun hboth =>
          hno_bp i ((n : ℝ) / r)
            (Finset.mem_filter.mpr ⟨hraw,
              le_trans (ht_bounds i.castSucc).1 hboth.1.le,
              le_trans hboth.2.le (ht_bounds i.succ).2⟩) hboth
        have hor : (n : ℝ) / r ≤ t i.castSucc ∨ t i.succ ≤ (n : ℝ) / r := by
          by_contra h; push Not at h; exact hnot_in h
        rw [le_div_iff₀ hy_pos, le_div_iff₀ hm_pos]
        rcases hor with hle | hge
        · have hnr : (n : ℝ) ≤ r * t i.castSucc := by
            have := (div_le_iff₀ hr).mp hle; linarith
          constructor
          · intro h; exfalso; nlinarith
          · intro h; exfalso; nlinarith [(hmid_mem i).1]
        · have hnr : r * t i.succ ≤ (n : ℝ) := by
            have := (le_div_iff₀ hr).mp hge; linarith
          exact ⟨fun _ => by nlinarith [(hmid_mem i).2], fun _ => by nlinarith⟩
      have hcmp_lt : ∀ {r : ℝ}, 0 < r → (n : ℝ) / r ∈ rawPts →
          ((n : ℝ) / y < r ↔ (n : ℝ) / mid i < r) := by
        intro r hr hraw
        have hnot_in : ¬ (t i.castSucc < (n : ℝ) / r ∧ (n : ℝ) / r < t i.succ) := fun hboth =>
          hno_bp i ((n : ℝ) / r)
            (Finset.mem_filter.mpr ⟨hraw,
              le_trans (ht_bounds i.castSucc).1 hboth.1.le,
              le_trans hboth.2.le (ht_bounds i.succ).2⟩) hboth
        have hor : (n : ℝ) / r ≤ t i.castSucc ∨ t i.succ ≤ (n : ℝ) / r := by
          by_contra h; push Not at h; exact hnot_in h
        rw [div_lt_iff₀ hy_pos, div_lt_iff₀ hm_pos]
        rcases hor with hle | hge
        · have hnr : (n : ℝ) ≤ r * t i.castSucc := by
            have := (div_le_iff₀ hr).mp hle; linarith
          exact ⟨fun _ => by nlinarith [(hmid_mem i).1], fun _ => by nlinarith⟩
        · have hnr : r * t i.succ ≤ (n : ℝ) := by
            have := (le_div_iff₀ hr).mp hge; linarith
          constructor
          · intro h; exfalso; nlinarith
          · intro h; exfalso; nlinarith [(hmid_mem i).2]
      have hrawA : (n : ℝ) / eA ∈ rawPts :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n, hn, by simp⟩)
      have hrawB : (n : ℝ) / eB ∈ rawPts :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n, hn, by simp⟩)
      have hrawC : (n : ℝ) / eC ∈ rawPts :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n, hn, by simp⟩)
      have hIco1 : (n : ℝ) / y ∈ Set.Ico eA eB ↔ (n : ℝ) / mid i ∈ Set.Ico eA eB :=
        and_congr (hcmp_le eA_pos hrawA) (hcmp_lt eB_pos hrawB)
      have hIco2 : (n : ℝ) / y ∈ Set.Ico eB eC ↔ (n : ℝ) / mid i ∈ Set.Ico eB eC :=
        and_congr (hcmp_le eB_pos hrawB) (hcmp_lt eC_pos hrawC)
      unfold elemW
      by_cases h1 : (n : ℝ) / y ∈ Set.Ico eA eB
      · have h2 : (n : ℝ) / y ∉ Set.Ico eB eC := fun h => not_lt_of_ge h.1 h1.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_mem (hIco1.mp h1), Set.indicator_of_notMem (mt hIco2.mpr h2)]
      · by_cases h2 : (n : ℝ) / y ∈ Set.Ico eB eC
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
              Set.indicator_of_notMem (mt hIco1.mpr h1), Set.indicator_of_mem (hIco2.mp h2)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (mt hIco1.mpr h1), Set.indicator_of_notMem (mt hIco2.mpr h2)]
    -- If `t i = 0`, then `t (i + 1) ≤ 1 / eC` so `c i = 0`
    have hc_zero_of_left_zero : ∀ i : Fin m, t i.castSucc = 0 → c i = 0 := by
      intro i hi0
      have hle : t i.succ ≤ 1 / eC := by
        by_contra hgt; push Not at hgt
        exact hno_bp i (1 / eC) hC_mem ⟨by rw [hi0]; exact div_pos one_pos eC_pos, hgt⟩
      exact elemTf_eq_zero_of_le (le_trans (hmid_mem i).2.le hle)
    -- If `0 < t i`, then `1 / eC ≤ t i`
    have hleft_ge_inv_eC : ∀ i : Fin m, 0 < t i.castSucc → 1 / eC ≤ t i.castSucc := by
      intro i hpos
      have hraw : t i.castSucc ∈ rawPts := (Finset.mem_filter.mp (ht_mem i.castSucc)).1
      rcases Finset.mem_union.mp hraw with hbase | hbi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
        rcases hbase with h0 | hC | hLeq
        · linarith
        · linarith
        · linarith
      · rcases Finset.mem_biUnion.mp hbi with ⟨n, hn, hnmem⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnmem
        rcases hnmem with heq | heq | heq
        · rw [heq]; exact div_le_div_of_nonneg_right hn1 eC_pos.le
        · rw [heq]
          exact le_trans (one_div_le_one_div_of_le eB_pos elem_order.2.2.1.le)
            (div_le_div_of_nonneg_right hn1 eB_pos.le)
        · rw [heq]
          exact le_trans (one_div_le_one_div_of_le eA_pos (lt_trans elem_order.2.1 elem_order.2.2.1).le)
            (div_le_div_of_nonneg_right hn1 eA_pos.le)
    -- Exact evaluation of `∫₀^L elemTf(y)² dy`
    let Ipos : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < t i.castSucc)
    have hint_eq : (∫ y in (0 : ℝ)..L, elemTf y ^ 2) =
        ∑ i ∈ Ipos, c i ^ 2 * (t i.succ - t i.castSucc) := by
      have hsplit : (∫ y in (0 : ℝ)..L, elemTf y ^ 2) =
          ∑ i : Fin m, ∫ y in t i.castSucc..t i.succ, elemTf y ^ 2 := by
        rw [← ht0, ← htlast]
        exact intervalIntegral_sum_fin t fun i =>
          (elemTf_sq_intervalIntegrable hL.le).mono_set
            (by rw [Set.uIcc_of_le (ht_lt i).le, Set.uIcc_of_le hL.le]
                exact Set.Icc_subset_Icc (ht_bounds i.castSucc).1 (ht_bounds i.succ).2)
      rw [hsplit]
      have hterm : ∀ i : Fin m, (∫ y in t i.castSucc..t i.succ, elemTf y ^ 2) =
          c i ^ 2 * (t i.succ - t i.castSucc) := by
        intro i
        have hcongr : (∫ y in t i.castSucc..t i.succ, elemTf y ^ 2) =
            ∫ _y in t i.castSucc..t i.succ, c i ^ 2 := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ y ∂volume, y ≠ t i.succ := by simp [ae_iff]
          filter_upwards [hne] with y hyn hy
          rw [Set.uIoc_of_le (ht_lt i).le] at hy
          rw [hconst_on i y hy.1 (lt_of_le_of_ne hy.2 hyn)]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      simp_rw [hterm]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      have hi_le : t i.castSucc ≤ 0 := by
        simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      have hi0 : t i.castSucc = 0 := le_antisymm hi_le (ht_bounds i.castSucc).1
      rw [hc_zero_of_left_zero i hi0]; simp
    -- Apply scaled-interval Abel summation to each positive subinterval `(t i, t (i + 1))`
    have hex_C : ∀ i : Fin m, i ∈ Ipos →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
          |X * (∑ k ∈ (Finset.Icc 1 ⌊(1 / t i.castSucc) * X⌋₊).filter
                  (fun k : ℕ => (1 / t i.succ) * X < (k : ℝ) ∧ (k : ℝ) < (1 / t i.castSucc) * X),
                (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (t i.succ - t i.castSucc)| ≤ C / X := by
      intro i hi
      have hti_pos : 0 < t i.castSucc := (Finset.mem_filter.mp hi).2
      have hti1_pos : 0 < t i.succ := lt_trans hti_pos (ht_lt i)
      have ha_pos : 0 < 1 / t i.succ := div_pos one_pos hti1_pos
      have hab : 1 / t i.succ < 1 / t i.castSucc := one_div_lt_one_div_of_lt hti_pos (ht_lt i)
      obtain ⟨C, hC_nn, hC⟩ := sum_jordanTotient2_div_fourth_Ioo_approx ha_pos hab
      refine ⟨C, hC_nn, fun X hX => ?_⟩
      simpa only [one_div_one_div] using hC X hX
    choose Cfun hCfun_nn hCfun using hex_C
    let Ctot : ℝ := (1 / 12 : ℝ) * ∑ i ∈ Ipos.attach, c i.1 ^ 2 * Cfun i.1 i.2
    have hCtot_nn : 0 ≤ Ctot :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (sq_nonneg _) (hCfun_nn i.1 i.2))
    refine Filter.eventually_atTop.mpr ⟨max 1 (Ctot / ε), fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : 0 < X := by linarith
    have hCtot_le : Ctot / X ≤ ε := by
      have hXge : Ctot / ε ≤ X := le_trans (le_max_right _ _) hX
      rw [div_le_iff₀ hX_pos]
      have := (div_le_iff₀ hε).mp hXge
      linarith
    -- Disjoint subinterval sums inside `fareyWindowEnergy X`
    let Sset : Fin m → Finset ℕ := fun i =>
      (Finset.Icc 1 ⌊(1 / t i.castSucc) * X⌋₊).filter
        (fun k : ℕ => (1 / t i.succ) * X < (k : ℝ) ∧ (k : ℝ) < (1 / t i.castSucc) * X)
    have hsub_full : ∀ i ∈ Ipos, Sset i ⊆ Finset.Icc 1 ⌊eC * X⌋₊ := by
      intro i hi k hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hge := hleft_ge_inv_eC i (Finset.mem_filter.mp hi).2
      have hle_inv : 1 / t i.castSucc ≤ eC := by
        have := one_div_le_one_div_of_le (div_pos one_pos eC_pos) hge
        rwa [one_div_one_div] at this
      exact Finset.mem_Icc.mpr ⟨hkI.1, le_trans hkI.2
        (Nat.floor_mono (mul_le_mul_of_nonneg_right hle_inv hX_pos.le))⟩
    have hdisj : Set.PairwiseDisjoint (Ipos : Set (Fin m)) Sset := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      have hti_pos : 0 < t i.castSucc := (Finset.mem_filter.mp hi).2
      have hti1_pos : 0 < t i.succ := lt_trans hti_pos (ht_lt i)
      have htj_pos : 0 < t j.castSucc := (Finset.mem_filter.mp hj).2
      have htj1_pos : 0 < t j.succ := lt_trans htj_pos (ht_lt j)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hki).1).1
      have hci := (Finset.mem_filter.mp hki).2
      have hcj := (Finset.mem_filter.mp hkj).2
      have hi_lo : t i.castSucc < X / (k : ℝ) := by
        rw [lt_div_iff₀ hk_pos]
        have := (lt_div_iff₀ hti_pos).mp (show (k : ℝ) < X / t i.castSucc by
          rw [← one_div_mul_eq_div]; exact hci.2)
        linarith
      have hi_hi : X / (k : ℝ) < t i.succ := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ hti1_pos).mp (show X / t i.succ < (k : ℝ) by
          rw [← one_div_mul_eq_div]; exact hci.1)
        linarith
      have hj_lo : t j.castSucc < X / (k : ℝ) := by
        rw [lt_div_iff₀ hk_pos]
        have := (lt_div_iff₀ htj_pos).mp (show (k : ℝ) < X / t j.castSucc by
          rw [← one_div_mul_eq_div]; exact hcj.2)
        linarith
      have hj_hi : X / (k : ℝ) < t j.succ := by
        rw [div_lt_iff₀ hk_pos]
        have := (div_lt_iff₀ htj1_pos).mp (show X / t j.succ < (k : ℝ) by
          rw [← one_div_mul_eq_div]; exact hcj.1)
        linarith
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : t i.succ ≤ t j.castSucc := t.monotone (by change i.val + 1 ≤ j.val; omega)
        linarith
      · have : t j.succ ≤ t i.castSucc := t.monotone (by change j.val + 1 ≤ i.val; omega)
        linarith
    have hlow_energy :
        (1 / 12 : ℝ) * ∑ i ∈ Ipos, c i ^ 2 *
            (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) ≤
          fareyWindowEnergy X := by
      rw [fareyWindowEnergy_eq_sum_elemTf hX1]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have heq_bi :
          (∑ i ∈ Ipos, c i ^ 2 * (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) =
          ∑ k ∈ Ipos.biUnion Sset,
            ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hti_pos : 0 < t i.castSucc := (Finset.mem_filter.mp hi).2
        have hti1_pos : 0 < t i.succ := lt_trans hti_pos (ht_lt i)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hck := (Finset.mem_filter.mp hk).2
        have hlo : t i.castSucc < X / (k : ℝ) := by
          rw [lt_div_iff₀ hk_pos]
          have := (lt_div_iff₀ hti_pos).mp (show (k : ℝ) < X / t i.castSucc by
            rw [← one_div_mul_eq_div]; exact hck.2)
          linarith
        have hhi : X / (k : ℝ) < t i.succ := by
          rw [div_lt_iff₀ hk_pos]
          have := (div_lt_iff₀ hti1_pos).mp (show X / t i.succ < (k : ℝ) by
            rw [← one_div_mul_eq_div]; exact hck.1)
          linarith
        rw [hconst_on i (X / (k : ℝ)) hlo hhi, mul_comm]
      rw [heq_bi]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr hsub_full) fun k hk _ =>
          mul_nonneg (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity))
            (sq_nonneg _)
    have hlow_sum :
        (1 / (12 * (riemannZeta 3).re)) * (∫ y in (0 : ℝ)..L, elemTf y ^ 2) - Ctot / X ≤
          X * ((1 / 12 : ℝ) * ∑ i ∈ Ipos, c i ^ 2 *
            (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) := by
      rw [hint_eq]
      have hterm_lo : ∀ i ∈ Ipos.attach,
          c i.1 ^ 2 * ((1 / (riemannZeta 3).re) * (t i.1.succ - t i.1.castSucc)) -
            (c i.1 ^ 2 * Cfun i.1 i.2) / X ≤
          c i.1 ^ 2 * (X * ∑ k ∈ Sset i.1, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) := by
        intro i _
        have hbd := (abs_le.mp (hCfun i.1 i.2 X hX1)).1
        have h1 := mul_le_mul_of_nonneg_left hbd (sq_nonneg (c i.1))
        have heq : c i.1 ^ 2 * (X * (∑ k ∈ Sset i.1, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            (1 / (riemannZeta 3).re) * (t i.1.succ - t i.1.castSucc)) =
            c i.1 ^ 2 * (X * ∑ k ∈ Sset i.1, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) -
            c i.1 ^ 2 * ((1 / (riemannZeta 3).re) * (t i.1.succ - t i.1.castSucc)) := by ring
        rw [heq] at h1
        have h2 : c i.1 ^ 2 * (-(Cfun i.1 i.2 / X)) = -(c i.1 ^ 2 * Cfun i.1 i.2 / X) := by ring
        linarith
      have hsum_lo := Finset.sum_le_sum hterm_lo
      rw [Finset.sum_sub_distrib,
          Finset.sum_attach Ipos (fun i => c i ^ 2 * ((1 / (riemannZeta 3).re) * (t i.succ - t i.castSucc))),
          Finset.sum_attach Ipos (fun i => c i ^ 2 * (X * ∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4))]
        at hsum_lo
      have hL_eq : (1 / (12 * (riemannZeta 3).re)) *
          (∑ i ∈ Ipos, c i ^ 2 * (t i.succ - t i.castSucc)) - Ctot / X =
          (1 / 12 : ℝ) *
            ((∑ i ∈ Ipos, c i ^ 2 * ((1 / (riemannZeta 3).re) * (t i.succ - t i.castSucc))) -
             ∑ i ∈ Ipos.attach, c i.1 ^ 2 * Cfun i.1 i.2 / X) := by
        dsimp only [Ctot]
        rw [mul_div_assoc, Finset.sum_div, mul_sub]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hz_pos.ne']
      have hR_eq : X * ((1 / 12 : ℝ) * ∑ i ∈ Ipos, c i ^ 2 *
          (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) =
          (1 / 12 : ℝ) * ∑ i ∈ Ipos, c i ^ 2 *
            (X * ∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4) := by
        rw [show X * ((1 / 12 : ℝ) * ∑ i ∈ Ipos, c i ^ 2 *
              (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) =
            (1 / 12 : ℝ) * (X * ∑ i ∈ Ipos, c i ^ 2 *
              (∑ k ∈ Sset i, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 4)) by ring,
            Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hL_eq, hR_eq]
      exact mul_le_mul_of_nonneg_left hsum_lo (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hlow_energy hX_pos.le]

/-- Divergence `X * fareyWindowEnergy X → +∞` from any zero `ρ` with `1/2 ≤ ρ.re < 1, ζ(ρ) = 0`. -/
theorem farey_a11_renorm_energy_tendsto_top_of_nontrivial_zero
    {ρ : ℂ} (hρ_lo : 1 / 2 ≤ ρ.re) (hρ_hi : ρ.re < 1) (hζρ : riemannZeta ρ = 0) :
    Filter.Tendsto (fun X : ℝ => X * fareyWindowEnergy X) Filter.atTop Filter.atTop := by
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  have hdiv := tendsto_integral_elemTf_sq_atTop_of_nontrivial_zero hρ_lo hρ_hi hζρ
  rw [Filter.tendsto_atTop] at hdiv ⊢
  intro M
  have hbig := (hdiv ((M + 1) * (12 * (riemannZeta 3).re))).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨L, hL_int, hL1⟩ := hbig.exists
  have hlim := fareyA11_renorm_liminf_ge_integral L (by linarith) 1 one_pos
  filter_upwards [hlim] with X hX
  have hM1 : M + 1 ≤ (1 / (12 * (riemannZeta 3).re)) * (∫ y in (0 : ℝ)..L, elemTf y ^ 2) := by
    calc M + 1 = (1 / (12 * (riemannZeta 3).re)) * ((M + 1) * (12 * (riemannZeta 3).re)) := by
            field_simp [hz_pos.ne']
      _ ≤ (1 / (12 * (riemannZeta 3).re)) * (∫ y in (0 : ℝ)..L, elemTf y ^ 2) :=
            mul_le_mul_of_nonneg_left hL_int (by positivity)
  linarith

/-- Parameter-free unconditional non-integrability of `elemTf(x)²` on `(1, ∞)`. -/
theorem not_integrableOn_elemTf_sq_uncond :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => elemTf x ^ 2) (Set.Ioi (1 : ℝ))
      MeasureTheory.volume := by
  obtain ⟨ρ, hre, _, _, hζ⟩ := exists_critical_zero_lt_17
  exact not_integrableOn_elemTf_sq_of_nontrivial_zero hre.ge (by linarith) hζ

/-- Parameter-free unconditional divergence `lim_{X → ∞} X * fareyWindowEnergy X = +∞`. -/
theorem farey_a11_renorm_energy_tendsto_top_uncond :
    Filter.Tendsto (fun X : ℝ => X * fareyWindowEnergy X) Filter.atTop Filter.atTop := by
  obtain ⟨ρ, hre, _, _, hζ⟩ := exists_critical_zero_lt_17
  exact farey_a11_renorm_energy_tendsto_top_of_nontrivial_zero hre.ge (by linarith) hζ

end CasuCasu.FareyA11CriticalEnergyDivergence
