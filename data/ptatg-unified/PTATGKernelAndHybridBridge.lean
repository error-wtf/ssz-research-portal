import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import PTATGCoupledPairAndPlateaus

/-!
# PTATGKernelAndHybridBridge — Sharpened `|K_*(y)| ≤ (3/2)y` & Littlewood–Mertens–Hybrid Bridge

Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation).
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, zero custom axioms).

Part A — Unconditional sharpened kernel & localization constants:
1. `elemKStar_abs_le_three_halves_mul`: `∀ y : ℝ, 0 < y → |elemKStar y| ≤ (3 / 2) * y`
   (via exact Jordan-variation quadrature decomposition `K_*(y) = I_+(y) - I_-(y)` with
   `0 ≤ I_±(y) ≤ (3/2) y`, proved elementarily from `Real.log_le_sub_one_of_pos`).
2. `elemTerm_abs_le_three_halves_div_X`: `|μ(d) μ(e) / (d e) * K_*(d e / X)| ≤ 3 / (2 * X)`.
3. `coarse_global_bound_half`: `(3 / 2) * (15 / 8) = 45 / 16` (`2.8125`).
4. `rational_direction_sum_exact`: `∑_{q=1}^D (2q - 1)/q = 2D - ∑_{q=1}^D 1/q`.
5. `rational_direction_card_le`: exact count of `badSet D H = {(d,e) ∈ (D,H]² | max d e / gcd d e ≤ D}`
   is `≤ H * (2D - H_D)`.
6. `rational_direction_rem_bound`: for any outer weight `|a(d)| ≤ 1`,
   `|R_X(a)| ≤ (3 * H / (2 * X)) * (2D - H_D) ≤ 3 * √(15/8) * X^(-1/2 + ε)`.
7. `a11_vaughan_remainder_bound_half`: `3 * (D + Q) * H / X ≤ 6 * √(15/8) * X^(-1/2 + ε)`.

Part B — Finite Abel Littlewood–Mertens transfer (NO `∑ μ(n)/n = 0` needed!) & Hybrid bridge:
8. `mertensSum`, `mertensHarm` (matching `RH.A11.Arith.mertensHarm` definitionally: `∑_{0 ≤ n < N} μ(n)/n`).
9. `mertensHarm_sub_eq_abel`: exact discrete Abel summation identity on `Finset.Ico N T`.
10. `mertensHarm_interval_abs_le_five_mul`: purely FINITE Abel bound from `|M(n)| ≤ K * n^(1/2 + ε/2)`
    ALONE (no infinite Möbius series, no `∑ μ(n)/n = 0`!):
    `∀ N T, 1 ≤ N → N ≤ T → |mertensHarm T - mertensHarm N| ≤ 5 * K * N^(-1/2 + ε)`.
11. `elemT_abs_le_ten_mul`: halved two-sided bound `|T_*(X)| ≤ 10 * K * X^(-1/2 + ε)`.
12. `core_sum_abs_le_of_mertens_bound`: `|S_X| ≤ (10 * K + 6 * √(15/8)) * X^(-1/2 + ε)`.
13. `ptatg_producer_of_hybrid_zero_free`: explicitly parameterized transfer from
    `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re`'s exact type
    `(∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)` + classical Titchmarsh Theorem 14.25
    ALONE (only 2 external inputs — NO `∑ μ(n)/n = 0`!) to both `|S_X| ≤ (10K + 6√C) X^(-1/2+ε)`
    and the `A11-DIRECT` producer `-(10K) * X^(-1/2 + ε) ≤ elemT X`.

**Provenance & honesty:** This bridge is **NOT** an independent second proof of RH; it transfers
the external Hybrid zero-free half-plane via classical Littlewood–Mertens (Titchmarsh 14.25,
passed as an explicit hypothesis; zero custom axioms). The standalone Casu-Casu PTATG producer
without Hybrid remains **STRICTLY OPEN**.
-/

open scoped BigOperators
open Filter Topology ArithmeticFunction PTATGCoupledPairAndPlateaus

namespace PTATGKernelAndHybridBridge

noncomputable def eA : ℝ := 6 / 5
noncomputable def eB : ℝ := 3 / 2
noncomputable def eC : ℝ := 15 / 8

/-- Right-continuous sawtooth weight `ψ_y(t) = t - (⌈t/y⌉₊ - 1) * y ∈ (0, y]` for `y > 0, t > 0`. -/
noncomputable def psiSaw (y t : ℝ) : ℝ :=
  t - ((Nat.ceil (t / y) - 1 : ℕ) : ℝ) * y

theorem psiSaw_pos_and_le {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    0 < psiSaw y t ∧ psiSaw y t ≤ y := by
  unfold psiSaw
  have hdiv_pos : 0 < t / y := div_pos ht hy
  have hceil_pos : 1 ≤ Nat.ceil (t / y) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
  have hcast : ((Nat.ceil (t / y) - 1 : ℕ) : ℝ) = (Nat.ceil (t / y) : ℝ) - 1 :=
    by simpa using Nat.cast_sub hceil_pos
  have hle : t / y ≤ (Nat.ceil (t / y) : ℝ) := Nat.le_ceil (t / y)
  have hlt : (Nat.ceil (t / y) : ℝ) < t / y + 1 := Nat.ceil_lt_add_one hdiv_pos.le
  rw [hcast]
  have h1 : t ≤ (Nat.ceil (t / y) : ℝ) * y := (div_le_iff₀ hy).mp hle
  have h2 : (Nat.ceil (t / y) : ℝ) * y < t + y := by
    have := mul_lt_mul_of_pos_right hlt hy
    rw [add_mul, div_mul_cancel₀ t hy.ne', one_mul] at this
    exact this
  constructor <;> linarith

/-- Elementary cell integral `∫_u^v (t - m*y)/t² dt = log(v/u) - m*y*(1/u - 1/v)`. -/
noncomputable def cellQuad (y : ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  let u := max a ((m : ℝ) * y)
  let v := min b (((m + 1 : ℕ) : ℝ) * y)
  Real.log (v / u) - (m : ℝ) * y * (1 / u - 1 / v)

/-- Finite sum of cell quadratures across `[a, b]`. -/
noncomputable def JQuad (y a b : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (b / y)), cellQuad y a b m

theorem cellQuad_bounds {y a b : ℝ} {m : ℕ}
    (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b)
    (hm_lo : Nat.ceil (a / y) - 1 ≤ m) (hm_hi : m < Nat.ceil (b / y)) :
    0 ≤ cellQuad y a b m ∧
      cellQuad y a b m ≤ y * (1 / max a ((m : ℝ) * y) - 1 / min b (((m + 1 : ℕ) : ℝ) * y)) := by
  set u : ℝ := max a ((m : ℝ) * y)
  set v : ℝ := min b (((m + 1 : ℕ) : ℝ) * y)
  have hu_pos : 0 < u := lt_of_lt_of_le ha (le_max_left _ _)
  have ha_le_m1 : a ≤ ((m + 1 : ℕ) : ℝ) * y := by
    have hdiv_pos : 0 < a / y := div_pos ha hy
    have hc1 : 1 ≤ Nat.ceil (a / y) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
    have hcm : Nat.ceil (a / y) ≤ m + 1 := by omega
    have hle : a / y ≤ ((m + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hcm)
    exact (div_le_iff₀ hy).mp hle
  have hmy_lt_b : (m : ℝ) * y < b := by
    have : (m : ℝ) < b / y := Nat.lt_ceil.mp hm_hi
    exact (lt_div_iff₀ hy).mp this
  have huv : u ≤ v := by
    refine max_le (le_min hab ha_le_m1) (le_min hmy_lt_b.le ?_)
    push_cast; linarith
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hmy_le_u : (m : ℝ) * y ≤ u := le_max_right _ _
  have hv_le_m1 : v ≤ ((m + 1 : ℕ) : ℝ) * y := min_le_right _ _
  have hinv_nn : 0 ≤ 1 / u - 1 / v := by
    have := one_div_le_one_div_of_le hu_pos huv; linarith
  change 0 ≤ Real.log (v / u) - (m : ℝ) * y * (1 / u - 1 / v) ∧
    Real.log (v / u) - (m : ℝ) * y * (1 / u - 1 / v) ≤ y * (1 / u - 1 / v)
  constructor
  · have hlog_lo : 1 - u / v ≤ Real.log (v / u) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      rw [show u / v = (v / u)⁻¹ by rw [inv_div], Real.log_inv] at h1
      rw [inv_div] at h1
      linarith
    have hmy_bd : (m : ℝ) * y * (1 / u - 1 / v) ≤ u * (1 / u - 1 / v) :=
      mul_le_mul_of_nonneg_right hmy_le_u hinv_nn
    have hsimp : u * (1 / u - 1 / v) = 1 - u / v := by field_simp [hu_pos.ne', hv_pos.ne']
    linarith
  · have hlog_hi : Real.log (v / u) ≤ v / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hmy_ge : v - y ≤ (m : ℝ) * y := by push_cast at hv_le_m1; linarith
    have hmy_bd : (v - y) * (1 / u - 1 / v) ≤ (m : ℝ) * y * (1 / u - 1 / v) :=
      mul_le_mul_of_nonneg_right hmy_ge hinv_nn
    have hsimp : (v - y) * (1 / u - 1 / v) = (v / u - 1) - y * (1 / u - 1 / v) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    linarith

/-- Exact telescoping formula for `∑_{m=c_a-1}^{c_b-1} cellQuad y a b m`! -/
theorem JQuad_exact {y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b) :
    JQuad y a b = Real.log (b / a) + psiSaw y a / a - psiSaw y b / b -
      ∑ m ∈ Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (b / y)), (1 : ℝ) / (m : ℝ) := by
  have hca_pos : 1 ≤ Nat.ceil (a / y) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ha hy)).ne'
  have hcb_ge : Nat.ceil (a / y) ≤ Nat.ceil (b / y) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hab hy.le)
  have hstep : ∀ k : ℕ, Nat.ceil (a / y) ≤ k → k ≤ Nat.ceil (b / y) →
      let bk := if k = Nat.ceil (b / y) then b else (k : ℝ) * y
      ∑ m ∈ Finset.Ico (Nat.ceil (a / y) - 1) k, cellQuad y a b m =
        Real.log (bk / a) + psiSaw y a / a -
          (bk - ((k - 1 : ℕ) : ℝ) * y) / bk -
          ∑ m ∈ Finset.Ico (Nat.ceil (a / y)) k, (1 : ℝ) / (m : ℝ) := by
    intro k hk1 hk2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction d with
    | zero =>
      simp only [add_zero]
      have hset : Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y)) = {Nat.ceil (a / y) - 1} := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have hempty : Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (a / y)) = ∅ := Finset.Ico_self _
      rw [hset, Finset.sum_singleton, hempty, Finset.sum_empty, sub_zero]
      set m0 := Nat.ceil (a / y) - 1
      have hm0_le : (m0 : ℝ) * y ≤ a := by
        have hlt : (m0 : ℝ) < a / y := Nat.lt_ceil.mp (by omega)
        exact ((lt_div_iff₀ hy).mp hlt).le
      have ha_le_m01 : a ≤ ((m0 + 1 : ℕ) : ℝ) * y := by
        have hm01 : m0 + 1 = Nat.ceil (a / y) := by omega
        rw [hm01]
        exact (div_le_iff₀ hy).mp (Nat.le_ceil _)
      have hbk_eq : (if Nat.ceil (a / y) = Nat.ceil (b / y) then b else (Nat.ceil (a / y) : ℝ) * y) =
          min b (((m0 + 1 : ℕ) : ℝ) * y) := by
        have hm01 : m0 + 1 = Nat.ceil (a / y) := by omega
        rw [hm01]
        split_ifs with heq
        · rw [heq]
          exact (min_eq_left (by
            have : Nat.ceil (b / y) = Nat.ceil (b / y) := rfl
            exact (div_le_iff₀ hy).mp (Nat.le_ceil (b / y)))).symm
        · have hlt_c : Nat.ceil (a / y) < Nat.ceil (b / y) := lt_of_le_of_ne hk2 heq
          have hlt_b : (Nat.ceil (a / y) : ℝ) * y < b := (lt_div_iff₀ hy).mp (Nat.lt_ceil.mp hlt_c)
          exact (min_eq_right hlt_b.le).symm
      unfold cellQuad psiSaw
      rw [max_eq_left hm0_le, ← hbk_eq]
      have hbk_pos : 0 < min b (((m0 + 1 : ℕ) : ℝ) * y) := lt_min (lt_of_lt_of_le ha hab) (by
        have hm01 : m0 + 1 = Nat.ceil (a / y) := by omega
        rw [hm01]; exact mul_pos (by exact_mod_cast (by omega : 0 < Nat.ceil (a / y))) hy)
      rw [hbk_eq]
      have hne1 : a ≠ 0 := ha.ne'
      have hne2 : min b (((m0 + 1 : ℕ) : ℝ) * y) ≠ 0 := hbk_pos.ne'
      have hm0_def : (m0 : ℝ) = ((Nat.ceil (a / y) - 1 : ℕ) : ℝ) := rfl
      rw [hm0_def]
      field_simp [hne1, hne2]
      ring
    | succ d ih =>
      have hk_le : Nat.ceil (a / y) + d ≤ Nat.ceil (b / y) := by omega
      have hprev := ih (by omega) hk_le
      have hne_end : Nat.ceil (a / y) + d ≠ Nat.ceil (b / y) := by omega
      have hico_split : Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + (d + 1)) =
          insert (Nat.ceil (a / y) + d) (Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + d)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_in : Nat.ceil (a / y) + d ∉ Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + d) := by
        simp only [Finset.mem_Ico]; omega
      have hico2 : Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (a / y) + (d + 1)) =
          insert (Nat.ceil (a / y) + d) (Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (a / y) + d)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_in2 : Nat.ceil (a / y) + d ∉ Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (a / y) + d) := by
        simp only [Finset.mem_Ico]; omega
      rw [hico_split, Finset.sum_insert hnot_in, hico2, Finset.sum_insert hnot_in2, hprev]
      dsimp only
      rw [ite_eq_right hne_end]
      set m := Nat.ceil (a / y) + d
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have ha_le_my : a ≤ (m : ℝ) * y := by
        have : a / y ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (a / y) ≤ m))
        exact (div_le_iff₀ hy).mp this
      have hbk_eq : (if m + 1 = Nat.ceil (b / y) then b else ((m + 1 : ℕ) : ℝ) * y) =
          min b (((m + 1 : ℕ) : ℝ) * y) := by
        split_ifs with heq
        · rw [heq]; exact (min_eq_left ((div_le_iff₀ hy).mp (Nat.le_ceil (b / y)))).symm
        · have hlt_c : m + 1 < Nat.ceil (b / y) := by omega
          exact (min_eq_right ((lt_div_iff₀ hy).mp (Nat.lt_ceil.mp hlt_c)).le).symm
      set bk1 := min b (((m + 1 : ℕ) : ℝ) * y)
      have hbk1_pos : 0 < bk1 := lt_min (lt_of_lt_of_le ha hab) (mul_pos (by exact_mod_cast Nat.succ_pos m) hy)
      have hlog_add : Real.log (bk1 / ((m : ℝ) * y)) + Real.log ((m : ℝ) * y / a) = Real.log (bk1 / a) := by
        rw [← Real.log_mul (div_pos hbk1_pos (mul_pos hm_pos hy)).ne' (div_pos (mul_pos hm_pos hy) ha).ne']
        congr 1; field_simp [(mul_pos hm_pos hy).ne', ha.ne']
      have hprev_rem : ((m : ℝ) * y - ((m - 1 : ℕ) : ℝ) * y) / ((m : ℝ) * y) = (1 : ℝ) / (m : ℝ) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ m)
        rw [hm1]; field_simp [hm_pos.ne', hy.ne']; ring
      unfold cellQuad
      have hrhs_cast : (if Nat.ceil (a / y) + (d + 1) = Nat.ceil (b / y) then b else ((Nat.ceil (a / y) + (d + 1) : ℕ) : ℝ) * y) = bk1 := by
        simpa [m, Nat.add_assoc] using hbk_eq
      have hsub_cast : Nat.ceil (a / y) + (d + 1) - 1 = m := by omega
      rw [max_eq_right ha_le_my, hrhs_cast, hsub_cast]
      change (Real.log (bk1 / ((m : ℝ) * y)) - (m : ℝ) * y * (1 / ((m : ℝ) * y) - 1 / bk1)) +
          (Real.log ((m : ℝ) * y / a) + psiSaw y a / a - ((m : ℝ) * y - ((m - 1 : ℕ) : ℝ) * y) / ((m : ℝ) * y) -
            ∑ i ∈ Finset.Ico (Nat.ceil (a / y)) m, (1 : ℝ) / (i : ℝ)) =
        Real.log (bk1 / a) + psiSaw y a / a - (bk1 - (m : ℝ) * y) / bk1 -
          ((1 : ℝ) / (m : ℝ) + ∑ i ∈ Finset.Ico (Nat.ceil (a / y)) m, (1 : ℝ) / (i : ℝ))
      rw [hprev_rem]
      have hrat : (m : ℝ) * y * (1 / ((m : ℝ) * y) - 1 / bk1) = (bk1 - (m : ℝ) * y) / bk1 := by
        field_simp [(mul_pos hm_pos hy).ne', hbk1_pos.ne']
      rw [hrat]
      linarith [hlog_add]
  have hfinal := hstep (Nat.ceil (b / y)) hcb_ge le_rfl
  dsimp only at hfinal
  rw [ite_eq_left rfl] at hfinal
  simpa [JQuad, psiSaw] using hfinal

theorem JQuad_bounds {y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ JQuad y a b ∧ JQuad y a b ≤ y * (1 / a - 1 / b) := by
  have hca_pos : 1 ≤ Nat.ceil (a / y) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ha hy)).ne'
  have hcb_ge : Nat.ceil (a / y) ≤ Nat.ceil (b / y) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hab hy.le)
  constructor
  · exact Finset.sum_nonneg fun m hm =>
      (cellQuad_bounds hy ha hab (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2).1
  · have hsum_le : JQuad y a b ≤
        ∑ m ∈ Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (b / y)),
          y * (1 / max a ((m : ℝ) * y) - 1 / min b (((m + 1 : ℕ) : ℝ) * y)) :=
      Finset.sum_le_sum fun m hm =>
        (cellQuad_bounds hy ha hab (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2).2
    have htel : ∀ k : ℕ, Nat.ceil (a / y) ≤ k → k ≤ Nat.ceil (b / y) →
        ∑ m ∈ Finset.Ico (Nat.ceil (a / y) - 1) k,
          (1 / max a ((m : ℝ) * y) - 1 / min b (((m + 1 : ℕ) : ℝ) * y)) =
        1 / a - 1 / (if k = Nat.ceil (b / y) then b else (k : ℝ) * y) := by
      intro k hk1 hk2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
      induction d with
      | zero =>
        simp only [add_zero]
        have hset : Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y)) = {Nat.ceil (a / y) - 1} := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_singleton]
        set m0 := Nat.ceil (a / y) - 1
        have hm0_le : (m0 : ℝ) * y ≤ a := ((lt_div_iff₀ hy).mp (Nat.lt_ceil.mp (by omega))).le
        have hm01 : m0 + 1 = Nat.ceil (a / y) := by omega
        rw [max_eq_left hm0_le, hm01]
        split_ifs with heq
        · have heq' : Nat.ceil (a / y) = Nat.ceil (b / y) := by omega
          rw [heq', min_eq_left ((div_le_iff₀ hy).mp (Nat.le_ceil (b / y)))]
        · have hne' : Nat.ceil (a / y) < Nat.ceil (b / y) := by omega
          rw [min_eq_right ((lt_div_iff₀ hy).mp (Nat.lt_ceil.mp hne')).le]
      | succ d ih =>
        have hk_le : Nat.ceil (a / y) + d ≤ Nat.ceil (b / y) := by omega
        have hprev := ih (by omega) hk_le
        have hne_end : Nat.ceil (a / y) + d ≠ Nat.ceil (b / y) := by omega
        have hico : Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + (d + 1)) =
            insert (Nat.ceil (a / y) + d) (Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + d)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : Nat.ceil (a / y) + d ∉ Finset.Ico (Nat.ceil (a / y) - 1) (Nat.ceil (a / y) + d) := by
          simp only [Finset.mem_Ico]; omega
        rw [hico, Finset.sum_insert hnot, hprev, ite_eq_right hne_end]
        set m := Nat.ceil (a / y) + d
        have ha_le_my : a ≤ (m : ℝ) * y :=
          (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (a / y) ≤ m)))
        rw [max_eq_right ha_le_my]
        have hidx : Nat.ceil (a / y) + (d + 1) = m + 1 := by omega
        rw [hidx]
        split_ifs with heq
        · rw [heq, min_eq_left ((div_le_iff₀ hy).mp (Nat.le_ceil (b / y)))]; ring
        · rw [min_eq_right ((lt_div_iff₀ hy).mp (Nat.lt_ceil.mp (by omega : m + 1 < Nat.ceil (b / y)))).le]; ring
    have hft := htel (Nat.ceil (b / y)) hcb_ge le_rfl
    rw [ite_eq_left rfl] at hft
    rw [← Finset.mul_sum, hft] at hsum_le
    exact hsum_le

/-- Express `elemKStar y` via harmonic sums on `[⌈A/y⌉, ⌈B/y⌉)` and `[⌈B/y⌉, ⌈C/y⌉)` for `0 < y < 6/5`. -/
theorem elemKStar_eq_harmonic_diff {y : ℝ} (hy : 0 < y) (hy_hi : y < 6 / 5) :
    elemKStar y =
      (∑ m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)), (1 : ℝ) / (m : ℝ)) -
      (∑ m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)), (1 : ℝ) / (m : ℝ)) := by
  unfold elemKStar
  have h1A : 1 ≤ Nat.ceil (eA / y) := by
    unfold eA
    have : (1 : ℝ) < (6 / 5 : ℝ) / y := (one_lt_div hy).mpr hy_hi
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hAB : Nat.ceil (eA / y) ≤ Nat.ceil (eB / y) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by unfold eA eB; norm_num) hy.le)
  have hBC : Nat.ceil (eB / y) ≤ Nat.ceil (eC / y) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by unfold eB eC; norm_num) hy.le)
  have hsub1 : ∀ m : ℕ, elemWStar ((m : ℝ) * y) / (m : ℝ) =
      (if m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)) then (1 : ℝ) / (m : ℝ) else 0) -
      (if m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)) then (1 : ℝ) / (m : ℝ) else 0) := by
    intro m
    unfold elemWStar
    have hiff : ∀ a b : ℝ, m ∈ Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (b / y)) ↔ a ≤ (m : ℝ) * y ∧ (m : ℝ) * y < b := by
      intro a b
      rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hy, lt_div_iff₀ hy]
    have h1 := hiff eA eB; have h2 := hiff eB eC
    by_cases hm1 : (6 : ℝ) / 5 ≤ (m : ℝ) * y ∧ (m : ℝ) * y < 3 / 2
    · have hnot2 : ¬ ((3 : ℝ) / 2 ≤ (m : ℝ) * y ∧ (m : ℝ) * y < 15 / 8) := fun h => by linarith [hm1.2, h.1]
      have hm1' : eA ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eB := by unfold eA eB; exact hm1
      have hnot2' : ¬ (eB ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eC) := by unfold eB eC; exact hnot2
      rw [ite_eq_left hm1, ite_eq_left (h1.mpr hm1'), ite_eq_right (mt h2.mp hnot2'), sub_zero]
    · by_cases hm2 : (3 : ℝ) / 2 ≤ (m : ℝ) * y ∧ (m : ℝ) * y < 15 / 8
      · have hnot1' : ¬ (eA ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eB) := by unfold eA eB; exact hm1
        have hm2' : eB ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eC := by unfold eB eC; exact hm2
        rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_right (mt h1.mp hnot1'), ite_eq_left (h2.mpr hm2')]; ring
      · have hnot1' : ¬ (eA ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eB) := by unfold eA eB; exact hm1
        have hnot2' : ¬ (eB ≤ (m : ℝ) * y ∧ (m : ℝ) * y < eC) := by unfold eB eC; exact hm2
        rw [ite_eq_right hm1, ite_eq_right hm2, ite_eq_right (mt h1.mp hnot1'), ite_eq_right (mt h2.mp hnot2'), zero_div, sub_zero]
  simp_rw [hsub1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hf1 : (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
      (fun m => m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y))) =
      Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · exact And.right
    · intro hm
      refine ⟨⟨by omega, ?_⟩, hm⟩
      have hlt : (m : ℝ) < ((15 : ℝ) / 8) / y := Nat.lt_ceil.mp (lt_of_lt_of_le hm.2 hBC)
      exact Nat.le_floor hlt.le
  have hf2 : (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
      (fun m => m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y))) =
      Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · exact And.right
    · intro hm
      refine ⟨⟨by omega, ?_⟩, hm⟩
      have hlt : (m : ℝ) < ((15 : ℝ) / 8) / y := Nat.lt_ceil.mp hm.2
      exact Nat.le_floor hlt.le
  rw [hf1, hf2]

/-- **Sharpened global kernel bound:** `|K_*(y)| ≤ (3 / 2) * y` unconditionally for ALL `y > 0`. -/
theorem elemKStar_abs_le_three_halves_mul {y : ℝ} (hy : 0 < y) :
    |elemKStar y| ≤ (3 / 2) * y := by
  by_cases hy_big : (6 : ℝ) / 5 ≤ y
  · by_cases hy_mid : y < 3 / 2
    · rw [elemKStar_eq_one_of_pos_band hy_big hy_mid, abs_one]; linarith
    · by_cases hy_top : y < 15 / 8
      · rw [elemKStar_eq_neg_one_of_neg_band (by linarith) hy_top, abs_neg, abs_one]; linarith
      · have h0 : elemKStar y = 0 := by
          unfold elemKStar
          apply Finset.sum_eq_zero
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hge : (15 : ℝ) / 8 ≤ (m : ℝ) * y := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            nlinarith
          unfold elemWStar
          rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_right (by intro h; linarith [h.2]), zero_div]
        rw [h0, abs_zero]; linarith
  · push Not at hy_big
    rw [elemKStar_eq_harmonic_diff hy hy_big]
    have hA_pos : 0 < eA := by unfold eA; norm_num
    have hB_pos : 0 < eB := by unfold eB; norm_num
    have hC_pos : 0 < eC := by unfold eC; norm_num
    have hAB : eA ≤ eB := by unfold eA eB; norm_num
    have hBC : eB ≤ eC := by unfold eB eC; norm_num
    have hJ1 := JQuad_exact hy hA_pos hAB
    have hJ2 := JQuad_exact hy hB_pos hBC
    have hlog_eq : Real.log (eB / eA) = Real.log (eC / eB) := by
      congr 1; unfold eA eB eC; norm_num
    set Ipos : ℝ := psiSaw y eA / eA + psiSaw y eC / eC + JQuad y eB eC
    set Ineg : ℝ := 2 * psiSaw y eB / eB + JQuad y eA eB
    have hdiff : (∑ m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)), (1 : ℝ) / (m : ℝ)) -
        (∑ m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)), (1 : ℝ) / (m : ℝ)) =
        Ipos - Ineg := by
      dsimp only [Ipos, Ineg]
      have h2B : 2 * psiSaw y eB / eB = 2 * (psiSaw y eB / eB) := by ring
      linarith [hJ1, hJ2, hlog_eq, h2B]
    rw [hdiff]
    have hψA := psiSaw_pos_and_le hy hA_pos
    have hψB := psiSaw_pos_and_le hy hB_pos
    have hψC := psiSaw_pos_and_le hy hC_pos
    have hJB1 := JQuad_bounds hy hA_pos hAB
    have hJB2 := JQuad_bounds hy hB_pos hBC
    have hpos_lo : 0 ≤ Ipos := by
      dsimp only [Ipos]
      have : 0 ≤ psiSaw y eA / eA := div_nonneg hψA.1.le hA_pos.le
      have : 0 ≤ psiSaw y eC / eC := div_nonneg hψC.1.le hC_pos.le
      linarith [hJB2.1]
    have hpos_hi : Ipos ≤ (3 / 2) * y := by
      dsimp only [Ipos]
      have h1 : psiSaw y eA / eA ≤ y / eA := div_le_div_of_nonneg_right hψA.2 hA_pos.le
      have h2 : psiSaw y eC / eC ≤ y / eC := div_le_div_of_nonneg_right hψC.2 hC_pos.le
      have hsum : y / eA + y / eC + y * (1 / eB - 1 / eC) = (3 / 2) * y := by
        unfold eA eB eC; ring
      linarith [hJB2.2]
    have hneg_lo : 0 ≤ Ineg := by
      dsimp only [Ineg]
      have : 0 ≤ 2 * psiSaw y eB / eB := div_nonneg (by linarith [hψB.1]) hB_pos.le
      linarith [hJB1.1]
    have hneg_hi : Ineg ≤ (3 / 2) * y := by
      dsimp only [Ineg]
      have h1 : 2 * psiSaw y eB / eB ≤ 2 * y / eB :=
        div_le_div_of_nonneg_right (by linarith [hψB.2]) hB_pos.le
      have hsum : 2 * y / eB + y * (1 / eA - 1 / eB) = (3 / 2) * y := by
        unfold eA eB; ring
      linarith [hJB1.2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharpened per-pair amplitude bound: `|μ(d) μ(e) / (d e) * K_*(d e / X)| ≤ 3 / (2 * X)`. -/
theorem elemTerm_abs_le_three_halves_div_X {d e : ℕ} {X : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hX : 0 < X) :
    |((moebius d : ℝ) * (moebius e : ℝ) / ((d : ℝ) * (e : ℝ))) * elemKStar (((d : ℝ) * (e : ℝ)) / X)| ≤
      3 / (2 * X) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := mul_pos hd_pos he_pos
  have hmu_le : ∀ n : ℕ, |(moebius n : ℝ)| ≤ 1 := fun n => by
    by_cases hsq : Squarefree n
    · rw [moebius_apply_of_squarefree hsq]; norm_cast; simp [abs_pow]
    · rw [moebius_eq_zero_of_not_squarefree hsq]; norm_num
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
  calc |(moebius d : ℝ)| * |(moebius e : ℝ)| / ((d : ℝ) * (e : ℝ)) * |elemKStar (((d : ℝ) * (e : ℝ)) / X)|
      ≤ (1 * 1) / ((d : ℝ) * (e : ℝ)) * ((3 / 2) * (((d : ℝ) * (e : ℝ)) / X)) := by
        refine mul_le_mul ?_ (elemKStar_abs_le_three_halves_mul (div_pos hde_pos hX)) (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul (hmu_le d) (hmu_le e) (abs_nonneg _) zero_le_one) hde_pos.le
    _ = 3 / (2 * X) := by field_simp [hde_pos.ne', hX.ne']

/-- Exact halved coarse global bound `(3/2) * (15/8) = 45/16 = 2.8125`. -/
theorem coarse_global_bound_half : (3 / 2 : ℝ) * eC = 45 / 16 := by
  unfold eC; norm_num

/-- Exact rational-direction harmonic identity `∑_{q=1}^D (2q - 1)/q = 2D - H_D`. -/
theorem rational_direction_sum_exact (D : ℕ) :
    ∑ q ∈ Finset.Icc 1 D, ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) =
      2 * (D : ℝ) - ∑ q ∈ Finset.Icc 1 D, (1 : ℝ) / (q : ℝ) := by
  have hcongr : ∀ q ∈ Finset.Icc 1 D, ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) = 2 - (1 : ℝ) / (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
    push_cast
    field_simp [hq_pos.ne']
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show D + 1 - 1 = D by omega, nsmul_eq_mul, mul_comm]

/-- Removed rational-direction pairs inside `(D, H]²`. -/
def badSet (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)).filter (fun x => max x.1 x.2 / Nat.gcd x.1 x.2 ≤ D)

/-- Exact finite cardinality bound `#badSet D H ≤ H * (2D - H_D)`. -/
theorem rational_direction_card_le (D H : ℕ) :
    ((badSet D H).card : ℝ) ≤ (H : ℝ) * (2 * (D : ℝ) - ∑ q ∈ Finset.Icc 1 D, (1 : ℝ) / (q : ℝ)) := by
  rw [← rational_direction_sum_exact D]
  let idx := (Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)
  let T : Finset (ℕ × ℕ) :=
    idx.biUnion fun ab => (Finset.Icc 1 (H / max ab.1 ab.2)).image fun g => (g * ab.1, g * ab.2)
  have hsub : badSet D H ⊆ T := by
    intro x hx
    simp only [badSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨⟨hx1l, hx1h⟩, ⟨hx2l, hx2h⟩⟩, hq⟩
    set g := Nat.gcd x.1 x.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 (by omega)
    set a := x.1 / g; set b := x.2 / g
    have ha_mul : g * a = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2)
    have hb_mul : g * b = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)
    have hmax_eq : max x.1 x.2 / g = max a b := by
      rw [← ha_mul, ← hb_mul, ← mul_max_of_nonneg a b (Nat.zero_le g), Nat.mul_div_cancel_left _ hg_pos]
    rw [hmax_eq] at hq
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at ha_mul; omega
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hb_mul; omega
    have hg_le : g ≤ H / max a b := by
      rw [Nat.le_div_iff_mul_le (lt_of_lt_of_le (by omega : 0 < a) (le_max_left a b))]
      calc g * max a b = max (g * a) (g * b) := mul_max_of_nonneg a b (Nat.zero_le g)
        _ = max x.1 x.2 := by rw [ha_mul, hb_mul]
        _ ≤ H := max_le hx1h hx2h
    refine Finset.mem_biUnion.mpr ⟨(a, b), ?_, Finset.mem_image.mpr ⟨g, Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, Prod.ext ha_mul hb_mul⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, le_trans (le_max_left a b) hq⟩,
      Finset.mem_Icc.mpr ⟨hb_pos, le_trans (le_max_right a b) hq⟩⟩
  have hcard1 : ((badSet D H).card : ℝ) ≤ ∑ ab ∈ idx, ((H / max ab.1 ab.2 : ℕ) : ℝ) := by
    have hle : (badSet D H).card ≤ ∑ ab ∈ idx, H / max ab.1 ab.2 := calc
      (badSet D H).card ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ idx, ((Finset.Icc 1 (H / max ab.1 ab.2)).image fun g => (g * ab.1, g * ab.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ab ∈ idx, (Finset.Icc 1 (H / max ab.1 ab.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ ab ∈ idx, H / max ab.1 ab.2 :=
          Finset.sum_congr rfl fun _ _ => by simp [Nat.card_Icc]
    exact_mod_cast hle
  have hcard2 : ∑ ab ∈ idx, ((H / max ab.1 ab.2 : ℕ) : ℝ) ≤
      ∑ ab ∈ idx, (H : ℝ) / (max ab.1 ab.2 : ℝ) :=
    Finset.sum_le_sum fun ab _ => by
      have hm_pos : (0 : ℝ) < (max ab.1 ab.2 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Finset.mem_Icc.mp (Finset.mem_product.mp ‹_›).1).1 (le_max_left _ _)
      exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self H (max ab.1 ab.2))
  have hgroup : ∑ ab ∈ idx, (1 : ℝ) / (max ab.1 ab.2 : ℝ) =
      ∑ q ∈ Finset.Icc 1 D, ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) := by
    have hfib : idx = (Finset.Icc 1 D).biUnion fun q => idx.filter fun ab => max ab.1 ab.2 = q := by
      ext ab; simp only [idx, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h; exact ⟨max ab.1 ab.2, ⟨le_trans h.1.1 (le_max_left _ _), max_le h.1.2 h.2.2⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    rw [hfib, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hq_mem := Finset.mem_Icc.mp hq
      have hval : ∀ ab ∈ idx.filter (fun ab => max ab.1 ab.2 = q), (1 : ℝ) / (max ab.1 ab.2 : ℝ) = (1 : ℝ) / (q : ℝ) := by
        intro ab hab
        have hm : max (ab.1 : ℝ) (ab.2 : ℝ) = (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hab).2
        rw [hm]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (idx.filter fun ab => max ab.1 ab.2 = q).card = 2 * q - 1 := by
        have hsub_sq : ((Finset.Icc 1 (q - 1)) ×ˢ (Finset.Icc 1 (q - 1))) ⊆ ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 q)) := by
          intro ab hab; simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega
        have hsq : idx.filter (fun ab => max ab.1 ab.2 = q) =
            ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 q)) \ ((Finset.Icc 1 (q - 1)) ×ˢ (Finset.Icc 1 (q - 1))) := by
          ext ab; simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sdiff]
          omega
        rw [hsq, Finset.card_sdiff_of_subset hsub_sq]
        simp only [Finset.card_product, Nat.card_Icc, show q + 1 - 1 = q by omega]
        cases q with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          have hmul : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
          omega
      rw [hcnt]; ring
    · intro q1 _ q2 _ hne
      exact Finset.disjoint_left.mpr fun ab h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc ((badSet D H).card : ℝ)
      ≤ ∑ ab ∈ idx, (H : ℝ) / (max ab.1 ab.2 : ℝ) := hcard1.trans hcard2
    _ = (H : ℝ) * ∑ ab ∈ idx, (1 : ℝ) / (max ab.1 ab.2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (H : ℝ) * ∑ q ∈ Finset.Icc 1 D, ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) := by rw [hgroup]

/-- **Sharpened rational-direction remainder bound** for ANY outer weight `|a(d)| ≤ 1`. -/
theorem rational_direction_rem_bound (D H : ℕ) {X ε : ℝ} (hX : 0 < X)
    (hH : (H : ℝ) ≤ Real.sqrt (eC * X)) (hD : (D : ℝ) ≤ X ^ ε)
    (a : ℕ → ℝ) (ha : ∀ d : ℕ, |a d| ≤ 1) :
    |∑ x ∈ badSet D H, (a x.1 * (moebius x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
      elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)| ≤ 3 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by
  have hterm : ∀ x ∈ badSet D H,
      |(a x.1 * (moebius x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)| ≤
        3 / (2 * X) := by
    intro x hx
    have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hd1 : 1 ≤ x.1 := by have := (Finset.mem_Ioc.mp hx'.1).1; omega
    have he1 : 1 ≤ x.2 := by have := (Finset.mem_Ioc.mp hx'.2).1; omega
    have hd_pos : (0 : ℝ) < x.1 := by exact_mod_cast (by omega : 0 < x.1)
    have he_pos : (0 : ℝ) < x.2 := by exact_mod_cast (by omega : 0 < x.2)
    have hde_pos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := mul_pos hd_pos he_pos
    have hmu_le : |(moebius x.2 : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree x.2
      · rw [moebius_apply_of_squarefree hsq]; norm_cast; simp [abs_pow]
      · rw [moebius_eq_zero_of_not_squarefree hsq]; norm_num
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
    calc |a x.1| * |(moebius x.2 : ℝ)| / ((x.1 : ℝ) * (x.2 : ℝ)) * |elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)|
        ≤ (1 * 1) / ((x.1 : ℝ) * (x.2 : ℝ)) * ((3 / 2) * (((x.1 : ℝ) * (x.2 : ℝ)) / X)) := by
          refine mul_le_mul ?_ (elemKStar_abs_le_three_halves_mul (div_pos hde_pos hX)) (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul (ha x.1) hmu_le (abs_nonneg _) zero_le_one) hde_pos.le
      _ = 3 / (2 * X) := by field_simp [hde_pos.ne', hX.ne']
  have hcard := rational_direction_card_le D H
  have hHD_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 D, (1 : ℝ) / (q : ℝ) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hC_pos : 0 < eC := by unfold eC; norm_num
  have hsqrt_eq : Real.sqrt (eC * X) = Real.sqrt eC * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow X]
  have hpow : X ^ ε * X ^ ((1 : ℝ) / 2) / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX, show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX]; congr 1; ring
  calc |∑ x ∈ badSet D H, (a x.1 * (moebius x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)|
      ≤ ∑ x ∈ badSet D H, |(a x.1 * (moebius x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((badSet D H).card : ℝ) * (3 / (2 * X)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (H : ℝ) * (2 * (D : ℝ)) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg H))) (by positivity)
    _ = 3 * ((D : ℝ) * (H : ℝ)) / X := by ring
    _ ≤ 3 * (X ^ ε * Real.sqrt (eC * X)) / X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hD hH (Nat.cast_nonneg H) (Real.rpow_pos_of_pos hX ε).le) (by norm_num)) hX.le
    _ = 3 * Real.sqrt eC * (X ^ ε * X ^ ((1 : ℝ) / 2) / X) := by rw [hsqrt_eq]; ring
    _ = 3 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by rw [hpow]

/-- **Halved total Vaughan localization remainder:** `3 * (D + Q) * H / X ≤ 6 * √C * X^(-1/2 + ε)`. -/
theorem a11_vaughan_remainder_bound_half {X H D Q ε : ℝ}
    (hX : 0 < X) (hH0 : 0 ≤ H) (hH : H ≤ Real.sqrt (eC * X))
    (hD : D ≤ X ^ ε) (hQ : Q ≤ X ^ ε) :
    3 * (D + Q) * H / X ≤ 6 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by
  have hC_pos : 0 < eC := by unfold eC; norm_num
  have hprod : (D + Q) * H ≤ 2 * X ^ ε * Real.sqrt (eC * X) :=
    mul_le_mul (by linarith) hH hH0 (by positivity)
  have hsqrt_eq : Real.sqrt (eC * X) = Real.sqrt eC * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow X]
  have hpow : X ^ ε * X ^ ((1 : ℝ) / 2) / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX, show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX]; congr 1; ring
  calc 3 * (D + Q) * H / X = 3 * ((D + Q) * H) / X := by ring
    _ ≤ 3 * (2 * X ^ ε * Real.sqrt (eC * X)) / X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hX.le
    _ = 6 * Real.sqrt eC * (X ^ ε * X ^ ((1 : ℝ) / 2) / X) := by rw [hsqrt_eq]; ring
    _ = 6 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by rw [hpow]

/-! ### Part B: Littlewood–Mertens Partial Summation & Parameterized Hybrid–PTATG Bridge -/

/-- Classical Mertens sum `M(n) = ∑_{1 ≤ k ≤ n} μ(k)`. -/
def mertensSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ)

/-- Weighted Mertens partial sum `M₁(N) = ∑_{0 ≤ n < N} μ(n) / n` (matches `RH.A11.Arith.mertensHarm`). -/
noncomputable def mertensHarm (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (moebius n : ℝ) / (n : ℝ)

/-- Exact discrete Abel summation on `[N, T)` for `1 ≤ N ≤ T`. -/
theorem mertensHarm_sub_eq_abel {N T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    mertensHarm T - mertensHarm N =
      mertensSum (T - 1) / (T : ℝ) - mertensSum (N - 1) / (N : ℝ) +
      ∑ n ∈ Finset.Ico N T, mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNT
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hprev := ih (by omega)
    set k := N + d
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hmh_step : mertensHarm (k + 1) = mertensHarm k + (moebius k : ℝ) / (k : ℝ) := by
      unfold mertensHarm
      rw [Finset.sum_range_succ, ite_eq_right (by omega : k ≠ 0)]
    have hm_step : mertensSum k = mertensSum (k - 1) + (moebius k : ℝ) := by
      unfold mertensSum
      have hico : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hico, Finset.sum_insert hnot]; ring
    have hico_step : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_i : k ∉ Finset.Ico N k := by simp only [Finset.mem_Ico]; omega
    change mertensHarm (k + 1) - mertensHarm N =
      mertensSum k / ((k + 1 : ℕ) : ℝ) - mertensSum (N - 1) / (N : ℝ) +
      ∑ n ∈ Finset.Ico N (k + 1), mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
    rw [hmh_step, hico_step, Finset.sum_insert hnot_i]
    have hprev' : mertensHarm k - mertensHarm N =
        mertensSum (k - 1) / (k : ℝ) - mertensSum (N - 1) / (N : ℝ) +
        ∑ n ∈ Finset.Ico N k, mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := hprev
    have hterm : mertensSum k / ((k + 1 : ℕ) : ℝ) + mertensSum k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        mertensSum (k - 1) / (k : ℝ) + (moebius k : ℝ) / (k : ℝ) := by
      rw [hm_step]; field_simp [hk_pos.ne', hk1_pos.ne']; ring
    linarith [hprev', hterm]

/-- **Purely finite Littlewood–Mertens Abel transfer** (NO infinite Möbius series, NO `∑ μ(n)/n = 0`!):
from `|M(n)| ≤ K * n^(1/2 + ε/2)` alone, proves
`|mertensHarm T - mertensHarm N| ≤ 5 * K * N^(-1/2 + ε)` for ALL `1 ≤ N ≤ T` and `0 < ε < 1/2`. -/
theorem mertensHarm_interval_abs_le_five_mul {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hK : 0 ≤ K)
    (hM : ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) :
    ∀ N T : ℕ, 1 ≤ N → N ≤ T → |mertensHarm T - mertensHarm N| ≤ 5 * K * (N : ℝ) ^ (-1 / 2 + ε) := by
  intro N T hN hNT
  set α : ℝ := (1 : ℝ) / 2 + ε / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have h1mα_gt : (1 : ℝ) / 4 < 1 - α := by dsimp [α]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbdT : |mertensSum (T - 1) / (T : ℝ)| ≤ K * (T : ℝ) ^ (α - 1) := by
    rw [abs_div, abs_of_pos hT_pos]
    have hmT : |mertensSum (T - 1)| ≤ K * (T : ℝ) ^ α :=
      (hM (T - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le T 1) hα_pos.le) hK)
    calc |mertensSum (T - 1)| / (T : ℝ)
        ≤ K * (T : ℝ) ^ α / (T : ℝ) := div_le_div_of_nonneg_right hmT hT_pos.le
      _ = K * (T : ℝ) ^ (α - 1) := by
          rw [mul_div_assoc, show (T : ℝ) ^ α / (T : ℝ) = (T : ℝ) ^ α / (T : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hT_pos]
  have hbdN : |mertensSum (N - 1) / (N : ℝ)| ≤ K * (N : ℝ) ^ (α - 1) := by
    rw [abs_div, abs_of_pos hN_pos]
    have hmN : |mertensSum (N - 1)| ≤ K * (N : ℝ) ^ α :=
      (hM (N - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) hα_pos.le) hK)
    calc |mertensSum (N - 1)| / (N : ℝ)
        ≤ K * (N : ℝ) ^ α / (N : ℝ) := div_le_div_of_nonneg_right hmN hN_pos.le
      _ = K * (N : ℝ) ^ (α - 1) := by
          rw [mul_div_assoc, show (N : ℝ) ^ α / (N : ℝ) = (N : ℝ) ^ α / (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hN_pos]
  have hstep_bd : ∀ n ∈ Finset.Ico N T,
      |mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
        K / (1 - α) * ((n : ℝ) ^ (α - 1) - ((n + 1 : ℕ) : ℝ) ^ (α - 1)) := by
    intro n hn
    have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ (n + 1 : ℕ)); linarith
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    have hint_eq : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (α - 2) =
        (((n + 1 : ℕ) : ℝ) ^ (α - 1) - (n : ℝ) ^ (α - 1)) / (α - 1) := by
      have h := integral_rpow (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (r := α - 2)
        (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hn_pos hn1_pos⟩)
      simpa [show α - 2 + 1 = α - 1 by ring] using h
    have hinv_eq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ ((-2 : ℝ)) := by
      have h := integral_rpow (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (r := (-2 : ℝ))
        (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt hn_pos hn1_pos⟩)
      rw [h]; norm_num [Real.rpow_neg_one]; ring
    have hmono_int : (n : ℝ) ^ α * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ ((-2 : ℝ)) ≤
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (α - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ n)
        (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hn_pos ht.1).ne').intervalIntegrable_of_Icc
          (by exact_mod_cast Nat.le_succ n)).const_mul _)
        ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hn_pos ht.1).ne').intervalIntegrable_of_Icc
          (by exact_mod_cast Nat.le_succ n)) ?_
      · intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        have hpow1 : (n : ℝ) ^ α ≤ t ^ α := Real.rpow_le_rpow hn_pos.le ht.1 hα_pos.le
        have hpow2 : t ^ α * t ^ (-2 : ℝ) = t ^ (α - 2) := by
          rw [← Real.rpow_add ht_pos]; congr 1
        calc (n : ℝ) ^ α * t ^ (-2 : ℝ)
            ≤ t ^ α * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hpow1 (Real.rpow_pos_of_pos ht_pos _).le
          _ = t ^ (α - 2) := hpow2
    calc |mertensSum n| * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
        ≤ (K * (n : ℝ) ^ α) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hM n) hdiff_nn
      _ = K * ((n : ℝ) ^ α * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ ((-2 : ℝ))) := by
          rw [hinv_eq, mul_assoc]
      _ ≤ K * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (α - 2) :=
          mul_le_mul_of_nonneg_left hmono_int hK
      _ = K / (1 - α) * ((n : ℝ) ^ (α - 1) - ((n + 1 : ℕ) : ℝ) ^ (α - 1)) := by
          rw [hint_eq]
          have hne1 : α - 1 ≠ 0 := by linarith
          have hne2 : 1 - α ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
  have htel_sum : ∑ n ∈ Finset.Ico N T, ((n : ℝ) ^ (α - 1) - ((n + 1 : ℕ) : ℝ) ^ (α - 1)) =
      (N : ℝ) ^ (α - 1) - (T : ℝ) ^ (α - 1) := by
    have hgen : ∀ d : ℕ, ∑ n ∈ Finset.Ico N (N + d), ((n : ℝ) ^ (α - 1) - ((n + 1 : ℕ) : ℝ) ^ (α - 1)) =
        (N : ℝ) ^ (α - 1) - ((N + d : ℕ) : ℝ) ^ (α - 1) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hico : Finset.Ico N (N + (d + 1)) = insert (N + d) (Finset.Ico N (N + d)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]
        ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNT
    exact hgen d
  have hsum_bd : |∑ n ∈ Finset.Ico N T, mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| ≤
      K / (1 - α) * ((N : ℝ) ^ (α - 1) - (T : ℝ) ^ (α - 1)) := by
    calc |∑ n ∈ Finset.Ico N T, mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico N T, |mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico N T, K / (1 - α) * ((n : ℝ) ^ (α - 1) - ((n + 1 : ℕ) : ℝ) ^ (α - 1)) :=
          Finset.sum_le_sum hstep_bd
      _ = K / (1 - α) * ((N : ℝ) ^ (α - 1) - (T : ℝ) ^ (α - 1)) := by
          rw [← Finset.mul_sum, htel_sum]
  -- Exact cancellation of the T^(α-1) boundary term: 1 - 1/(1-α) = -α/(1-α) < 0!
  have hT_cancel : K * (T : ℝ) ^ (α - 1) - K / (1 - α) * (T : ℝ) ^ (α - 1) ≤ 0 := by
    have h1_le : 1 ≤ 1 / (1 - α) := (one_le_div (by linarith : 0 < 1 - α)).mpr (by linarith)
    have hK_le : K ≤ K / (1 - α) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1_le hK
    have hpow_nn : 0 ≤ (T : ℝ) ^ (α - 1) := (Real.rpow_pos_of_pos hT_pos _).le
    nlinarith
  have htri1 := abs_add_le
    (mertensSum (T - 1) / (T : ℝ) - mertensSum (N - 1) / (N : ℝ))
    (∑ n ∈ Finset.Ico N T, mertensSum n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
  have htri2 := abs_sub (mertensSum (T - 1) / (T : ℝ)) (mertensSum (N - 1) / (N : ℝ))
  have hfin_bd : |mertensHarm T - mertensHarm N| ≤ K * (1 + 1 / (1 - α)) * (N : ℝ) ^ (α - 1) := by
    rw [mertensHarm_sub_eq_abel hN hNT]
    have hcomb : K * (N : ℝ) ^ (α - 1) + K / (1 - α) * (N : ℝ) ^ (α - 1) =
        K * (1 + 1 / (1 - α)) * (N : ℝ) ^ (α - 1) := by ring
    linarith [htri1, htri2, hbdT, hbdN, hsum_bd, hT_cancel, hcomb]
  have hconst_le : 1 + 1 / (1 - α) ≤ 5 := by
    have : 1 / (1 - α) ≤ 4 := (div_le_iff₀ (by linarith : 0 < 1 - α)).mpr (by linarith)
    linarith
  have hpow_le : (N : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ (-1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [α]; linarith)
  calc |mertensHarm T - mertensHarm N|
      ≤ K * (1 + 1 / (1 - α)) * (N : ℝ) ^ (α - 1) := hfin_bd
    _ ≤ (5 * K) * (N : ℝ) ^ (α - 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_pos_of_pos hN_pos _).le
    _ ≤ 5 * K * (N : ℝ) ^ (-1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)

/-- **Halved two-sided A11 bound:** `|T_*(X)| ≤ 10 * K * X^(-1/2 + ε)` using ONLY the finite
two-interval Abel estimate (NO `∑ μ(n)/n = 0`!). -/
theorem elemT_abs_le_ten_mul {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hK : 0 ≤ K)
    (hInt : ∀ N T : ℕ, 1 ≤ N → N ≤ T → |mertensHarm T - mertensHarm N| ≤ 5 * K * (N : ℝ) ^ (-1 / 2 + ε)) :
    ∀ X : ℝ, 1 ≤ X →
      |2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) -
        mertensHarm (Nat.ceil (eC * X))| ≤ 10 * K * X ^ (-1 / 2 + ε) := by
  intro X hX
  have hX_pos : 0 < X := by linarith
  have hAB : Nat.ceil (eA * X) ≤ Nat.ceil (eB * X) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by unfold eA eB; norm_num) hX_pos.le)
  have hBC : Nat.ceil (eB * X) ≤ Nat.ceil (eC * X) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by unfold eB eC; norm_num) hX_pos.le)
  have hXA : X ≤ (Nat.ceil (eA * X) : ℝ) :=
    (by unfold eA; nlinarith : X ≤ eA * X).trans (Nat.le_ceil _)
  have hXB : X ≤ (Nat.ceil (eB * X) : ℝ) :=
    (by unfold eB; nlinarith : X ≤ eB * X).trans (Nat.le_ceil _)
  have h1A : 1 ≤ Nat.ceil (eA * X) := by exact_mod_cast hX.trans hXA
  have h1B : 1 ≤ Nat.ceil (eB * X) := by exact_mod_cast hX.trans hXB
  have hb1 : |mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X))| ≤ 5 * K * X ^ (-1 / 2 + ε) :=
    (hInt _ _ h1A hAB).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX_pos hXA (by linarith)) (by linarith))
  have hb2 : |mertensHarm (Nat.ceil (eC * X)) - mertensHarm (Nat.ceil (eB * X))| ≤ 5 * K * X ^ (-1 / 2 + ε) :=
    (hInt _ _ h1B hBC).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX_pos hXB (by linarith)) (by linarith))
  have hrewrite :
      2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) - mertensHarm (Nat.ceil (eC * X)) =
      (mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X))) -
      (mertensHarm (Nat.ceil (eC * X)) - mertensHarm (Nat.ceil (eB * X))) := by ring
  rw [hrewrite]
  have htri := abs_sub (mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)))
    (mertensHarm (Nat.ceil (eC * X)) - mertensHarm (Nat.ceil (eB * X)))
  linarith

/-- Two-sided core-sum bound `|S_X| ≤ (10 * K + 6 * √C) * X^(-1/2 + ε)` using finite Abel + halved remainder. -/
theorem core_sum_abs_le_of_mertens_bound {ε K X T_star S_X rem : ℝ}
    (hsplit : T_star = -S_X + rem)
    (hT : |T_star| ≤ 10 * K * X ^ (-1 / 2 + ε))
    (hrem : |rem| ≤ 6 * Real.sqrt eC * X ^ (-1 / 2 + ε)) :
    |S_X| ≤ (10 * K + 6 * Real.sqrt eC) * X ^ (-1 / 2 + ε) := by
  have heq : S_X = rem - T_star := by linarith
  rw [heq]
  have htri := abs_sub rem T_star
  linarith

/-- **Shortened parameterized Hybrid-to-PTATG bridge** (ZERO custom axioms, ZERO `sorry`, NO `∑ μ(n)/n = 0`!).
Takes ONLY (1) the exact signature of `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re`, and
(2) classical Littlewood–Mertens (Titchmarsh Theorem 14.25), outputting both
`|S_X| ≤ (10*K + 6*√C) * X^(-1/2+ε)` and the `A11-DIRECT` producer `-(10*K) * X^(-1/2+ε) ≤ elemT X`. -/
theorem ptatg_producer_of_hybrid_zero_free
    (h_zf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (h_littlewood : (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ X : ℝ, 1 ≤ X →
          -(10 * K) * X ^ (-1 / 2 + ε) ≤
            2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) -
              mertensHarm (Nat.ceil (eC * X))) ∧
        (∀ X S_X rem : ℝ, 1 ≤ X →
          2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) -
              mertensHarm (Nat.ceil (eC * X)) = -S_X + rem →
          |rem| ≤ 6 * Real.sqrt eC * X ^ (-1 / 2 + ε) →
          |S_X| ≤ (10 * K + 6 * Real.sqrt eC) * X ^ (-1 / 2 + ε)) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hM⟩ := h_littlewood h_zf (ε / 2) (by linarith) (by linarith)
  have hInt := mertensHarm_interval_abs_le_five_mul hε0 hε1 hK hM
  have hT := elemT_abs_le_ten_mul hε0 hε1 hK hInt
  refine ⟨K, hK, ?_, ?_⟩
  · intro X hX
    linarith [(abs_le.mp (hT X hX)).1]
  · intro X S_X rem hX hsplit hrem
    exact core_sum_abs_le_of_mertens_bound hsplit (hT X hX) hrem

/-- Connects the shortened Hybrid–Littlewood–PTATG bridge directly to any `A11-DIRECT` consumer
(NO `∑ μ(n)/n = 0` hypothesis required!). -/
theorem riemannHypothesis_of_hybrid_zero_free_via_ptatg
    (RH_target : Prop) (elemT : ℝ → ℝ)
    (helemT : ∀ X : ℝ, 1 ≤ X →
      elemT X = 2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) -
        mertensHarm (Nat.ceil (eC * X)))
    (h_a11 : (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ elemT X) → RH_target)
    (h_zf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (h_littlewood : (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    RH_target := by
  refine h_a11 fun ε hε0 hε1 => ?_
  obtain ⟨K, _, hlo, _⟩ := ptatg_producer_of_hybrid_zero_free h_zf h_littlewood ε hε0 hε1
  refine ⟨10 * K, fun X hX => ?_⟩
  rw [helemT X hX]
  exact hlo X hX

end PTATGKernelAndHybridBridge
