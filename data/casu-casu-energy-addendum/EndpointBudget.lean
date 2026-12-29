import Mathlib
import CasuCasuEnergyCore
import DyadicEnergy
import CollectiveEnergy

/-!
# EndpointBudget — Exact Discrete Trapezoid Identity & Endpoint-Corrected Collective Energy Budget
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore` + `DyadicEnergy` + `CollectiveEnergy`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Formalizes the exact endpoint-corrected collective energy comparison from PR #2 (`research/casu-casu-energy-addendum-20261229`):
- `blockTrapezoid` & `exact_trapezoid_identity`: for integer length `ℓ ≥ 1` and endpoints `U, V : ℝ`,
  `T_block = ℓ * (U² + U * V + V²) / 3 + (V - U)² / (6 * ℓ)`.
- `blockTrapezoid_lower` & `blockTrapezoid_upper`:
  `ℓ * (U² + V²) / 6 ≤ T_block ≤ ℓ * (U² + V²) / 2`.
- `inverseSquareWeight_diff_bounds`: for `h ≥ 1` and `k + 1 < h`,
  `1 / (4 * h³) ≤ 1 / (h + k + 1)² - 1 / (h + k + 2)² ≤ 2 / h³`.
- `endpoint_corrected_budget_bounds`: for ALL `h ≥ 1`, `L ≥ 1`, any sequence `a : ℕ → ℝ`, letting
  `c := blockAvg h L a`, `m := numBlocks h L`, `x j := min h (j * L)`, `S j := prefixSum a (x j)`,
  and `B := ∑ j ∈ range m, (x (j+1) - x j) * (S j ^ 2 + S (j+1) ^ 2)`:
  `B / (24 * h³) + (S m)² / (8 * h²) ≤ shellEnergy h c ≤ B / h³ + (S m)² / (4 * h²)`.
  Covers shorter final blocks AND the degenerate case `h = 1`!
- `endpoint_atom_counterexample_h1`: explicit witness (`h = 1, L = 1, a = fun _ => 1`) showing the
  interior sum `∑_{t=1}^{h-1} (prefixSum c t)² = 0` while `Q_1(c) = 1/4 > 0`, proving why the
  terminal endpoint atom `S_m² / (4h²)` cannot be omitted from a general equivalence!
-/

open scoped BigOperators
open Finset Real
set_option autoImplicit false

namespace CasuCasu.EndpointBudget

open CasuCasu.EnergyCore CasuCasu.DyadicEnergy CasuCasu.CollectiveEnergy

/-! ## 1. Exact discrete trapezoid identity on a single block -/

/-- Discrete trapezoidal sum of the affine interpolation from `U` to `V` over `ℓ` unit steps:
`U²/2 + ∑_{t=1}^{ℓ-1} (U + (t/ℓ)(V-U))² + V²/2`. -/
noncomputable def blockTrapezoid (ℓ : ℕ) (U V : ℝ) : ℝ :=
  (∑ t ∈ range ℓ, (U + ((t : ℝ) / (ℓ : ℝ)) * (V - U)) ^ 2) + (V ^ 2 - U ^ 2) / 2

theorem sum_range_nat_sq_cast (ℓ : ℕ) :
    (∑ t ∈ range ℓ, (t : ℝ) ^ 2) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) - 1) / 6 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_nat_cast (ℓ : ℕ) :
    (∑ t ∈ range ℓ, (t : ℝ)) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact discrete trapezoid identity for `ℓ ≥ 1`:
`blockTrapezoid ℓ U V = ℓ * (U² + U * V + V²) / 3 + (V - U)² / (6 * ℓ)`. -/
theorem exact_trapezoid_identity {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (U V : ℝ) :
    blockTrapezoid ℓ U V =
    (ℓ : ℝ) * (U ^ 2 + U * V + V ^ 2) / 3 + (V - U) ^ 2 / (6 * (ℓ : ℝ)) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  unfold blockTrapezoid
  have hexp : ∀ t ∈ range ℓ,
      (U + ((t : ℝ) / (ℓ : ℝ)) * (V - U)) ^ 2 =
      U ^ 2 + (2 * U * (V - U) / (ℓ : ℝ)) * (t : ℝ) + ((V - U) ^ 2 / (ℓ : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
    intro t _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_nat_cast ℓ, sum_range_nat_sq_cast ℓ]
  field_simp [hℓ_ne]; ring

/-- Lower convexity bound: `ℓ * (U² + V²) / 6 ≤ blockTrapezoid ℓ U V` for `ℓ ≥ 1`. -/
theorem blockTrapezoid_lower {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (U V : ℝ) :
    (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 6 ≤ blockTrapezoid ℓ U V := by
  rw [exact_trapezoid_identity hℓ U V]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1 : (U ^ 2 + V ^ 2) / 2 ≤ U ^ 2 + U * V + V ^ 2 := by nlinarith [sq_nonneg (U + V)]
  have h2 : 0 ≤ (V - U) ^ 2 / (6 * (ℓ : ℝ)) := by positivity
  nlinarith

/-- Upper convexity bound: `blockTrapezoid ℓ U V ≤ ℓ * (U² + V²) / 2` for `ℓ ≥ 1`. -/
theorem blockTrapezoid_upper {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (U V : ℝ) :
    blockTrapezoid ℓ U V ≤ (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 2 := by
  rw [exact_trapezoid_identity hℓ U V]
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have h1 : U ^ 2 + U * V + V ^ 2 ≤ (3 / 2 : ℝ) * (U ^ 2 + V ^ 2) := by nlinarith [sq_nonneg (U - V)]
  have h2 : (V - U) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by nlinarith [sq_nonneg (U + V)]
  have h3 : (V - U) ^ 2 / (6 * (ℓ : ℝ)) ≤ (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have hsq : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg U, sq_nonneg V]
  have : (ℓ : ℝ) * (U ^ 2 + U * V + V ^ 2) / 3 ≤ (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 2 := by nlinarith
  have htight : (ℓ : ℝ) * (U ^ 2 + U * V + V ^ 2) / 3 + (V - U) ^ 2 / (6 * (ℓ : ℝ)) ≤
      (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 2 := by
    rw [← sub_nonneg]
    have hnum : (ℓ : ℝ) * (U ^ 2 + V ^ 2) / 2 -
        ((ℓ : ℝ) * (U ^ 2 + U * V + V ^ 2) / 3 + (V - U) ^ 2 / (6 * (ℓ : ℝ))) =
        ((ℓ : ℝ) ^ 2 - 1) * (V - U) ^ 2 / (6 * (ℓ : ℝ)) := by
      field_simp [hℓ_pos.ne']; ring
    rw [hnum]
    apply div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (by positivity)
  linarith

/-! ## 2. Exact two-sided bounds on the inverse-square difference weights -/

/-- On `0 ≤ k` with `k + 1 < h` (so `h + 1 ≤ h + k + 1 ≤ 2h - 1`),
`1 / (4 h³) ≤ 1 / (h + k + 1)² - 1 / (h + k + 2)² ≤ 2 / h³`. -/
theorem inverseSquareWeight_diff_bounds {h k : ℕ} (hh : 1 ≤ h) (hk : k + 1 < h) :
    1 / (4 * (h : ℝ) ^ 3) ≤ inverseSquareWeight h k - inverseSquareWeight h (k + 1) ∧
    inverseSquareWeight h k - inverseSquareWeight h (k + 1) ≤ 2 / (h : ℝ) ^ 3 := by
  unfold inverseSquareWeight
  set x : ℝ := ((h + k + 1 : ℕ) : ℝ)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hx_lo : (h : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : h ≤ h + k + 1)
  have hx_hi : x + 1 ≤ 2 * (h : ℝ) := by
    have : h + k + 2 ≤ 2 * h := by omega
    have hR : ((h + k + 2 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
    dsimp only [x]; push_cast at hR ⊢; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hh_pos hx_lo
  have hsucc : ((h + (k + 1) + 1 : ℕ) : ℝ) = x + 1 := by dsimp only [x]; push_cast; ring
  rw [hsucc, div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one,
      show (x + 1) ^ 2 - x ^ 2 = 2 * x + 1 by ring]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx_le2h : x ≤ 2 * (h : ℝ) := by linarith
    have hx1_sq : (x + 1) ^ 2 ≤ 4 * (h : ℝ) ^ 2 := by nlinarith
    have hx_mul : x * (x + 1) ^ 2 ≤ 8 * (h : ℝ) ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx_mul hx_pos.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx2 : (h : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have h1 : 2 * x + 1 ≤ 2 * (x + 1) := by linarith
    have h2 : (h : ℝ) ^ 3 ≤ x ^ 2 * (x + 1) := by nlinarith [mul_le_mul_of_nonneg_right hx2 (by linarith : 0 ≤ x + 1)]
    nlinarith

/-! ## 3. Linear interpolation property of block-averaged prefix sums -/

/-- Block endpoint sequence `x j = min h (j * L)` for `j = 0, …, numBlocks h L`. -/
def blockEnd (h L j : ℕ) : ℕ := min h (j * L)

theorem blockEnd_zero (h L : ℕ) : blockEnd h L 0 = 0 := by simp [blockEnd]

theorem blockEnd_numBlocks {h L : ℕ} (hL : 1 ≤ L) : blockEnd h L (numBlocks h L) = h := by
  unfold blockEnd numBlocks
  apply min_eq_left
  have hdiv : L * ((h + L - 1) / L) + (h + L - 1) % L = h + L - 1 := Nat.div_add_mod (h + L - 1) L
  have hmod : (h + L - 1) % L < L := Nat.mod_lt (h + L - 1) hL
  rw [mul_comm]; omega

theorem blockEnd_lt_succ {h L j : ℕ} (hL : 1 ≤ L) (hj : j < numBlocks h L) :
    blockEnd h L j < blockEnd h L (j + 1) := by
  unfold blockEnd
  have hjl_lt : j * L < h := by
    unfold numBlocks at hj
    have h1 : j + 1 ≤ (h + L - 1) / L := hj
    have h2 : (j + 1) * L ≤ ((h + L - 1) / L) * L := Nat.mul_le_mul_right L h1
    have h3 : ((h + L - 1) / L) * L ≤ h + L - 1 := Nat.div_mul_le_self (h + L - 1) L
    have h4 : (j + 1) * L = j * L + L := by ring
    omega
  rw [min_eq_right hjl_lt.le]
  have hbl : (j + 1) * L = j * L + L := by ring
  exact lt_min hjl_lt (by omega)

theorem blockSet_eq_Ico_blockEnd (h L j : ℕ) :
    blockSet h L j = Finset.Ico (blockEnd h L j) (blockEnd h L (j + 1)) := by
  unfold blockSet blockEnd
  ext n; simp only [mem_Ico, lt_min_iff, min_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr h1, h2, h3⟩
  · rintro ⟨h1 | h1, h2, h3⟩ <;> omega

theorem prefixSum_blockAvg_at_end {h L j : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ) (_hj : j ≤ numBlocks h L) :
    prefixSum (blockAvg h L a) (blockEnd h L j) = prefixSum a (blockEnd h L j) := by
  have hzero : ∀ b, ∑ n ∈ blockSet h L b, blockResid h L a n = 0 := fun _ => blockResid_sum_zero hL a
  have hres : prefixSum (blockResid h L a) (blockEnd h L j) = 0 := by
    rw [prefix_blockResid_eq_local hL _ hzero (show blockEnd h L j ≤ h from min_le_left _ _)]
    by_cases hfull : blockEnd h L j = h
    · rw [hfull]
      have hfilt : (blockSet h L (h / L)).filter (fun n => n < h) = blockSet h L (h / L) := by
        rw [Finset.filter_eq_self]; intro n hn; exact mem_range.mp (blockSet_subset_range h L _ hn)
      rw [hfilt, hzero]
    · have hjlt : blockEnd h L j = j * L := by
        unfold blockEnd at hfull ⊢
        rcases min_cases h (j * L) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact absurd heq hfull
        · exact heq
      rw [hjlt, Nat.mul_div_cancel j hL]
      have hemp : (blockSet h L j).filter (fun n => n < j * L) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n hn; have := (mem_Ico.mp hn).1; omega
      rw [hemp, Finset.sum_empty]
  have hdiff : prefixSum a (blockEnd h L j) - prefixSum (blockAvg h L a) (blockEnd h L j) =
      prefixSum (blockResid h L a) (blockEnd h L j) := by
    unfold prefixSum blockResid; rw [← Finset.sum_sub_distrib]
  linarith

theorem prefixSum_blockAvg_linear {h L j t : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ)
    (hj : j < numBlocks h L) (ht : t ≤ blockEnd h L (j + 1) - blockEnd h L j) :
    let x0 := blockEnd h L j
    let x1 := blockEnd h L (j + 1)
    let ℓ := x1 - x0
    prefixSum (blockAvg h L a) (x0 + t) =
    prefixSum a x0 + ((t : ℝ) / (ℓ : ℝ)) * (prefixSum a x1 - prefixSum a x0) := by
  intro x0 x1 ℓ
  have hlt : x0 < x1 := blockEnd_lt_succ hL hj
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hB : blockSet h L j = Finset.Ico x0 x1 := blockSet_eq_Ico_blockEnd h L j
  have hcard : (blockSet h L j).card = ℓ := by rw [hB, Nat.card_Ico]
  set m : ℝ := (∑ n ∈ blockSet h L j, a n) / (ℓ : ℝ)
  have hS_diff : prefixSum a x1 - prefixSum a x0 = ∑ n ∈ blockSet h L j, a n := by
    rw [hB]; unfold prefixSum
    have hu : Finset.range x0 ∪ Finset.Ico x0 x1 = Finset.range x1 := by
      ext n; simp only [mem_union, mem_range, mem_Ico]; omega
    have hd : Disjoint (Finset.range x0) (Finset.Ico x0 x1) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
    have := Finset.sum_union hd (f := a); rw [hu] at this; linarith
  have hstep : prefixSum (blockAvg h L a) (x0 + t) = prefixSum (blockAvg h L a) x0 + (t : ℝ) * m := by
    unfold prefixSum
    have hu : Finset.range x0 ∪ Finset.Ico x0 (x0 + t) = Finset.range (x0 + t) := by
      ext n; simp only [mem_union, mem_range, mem_Ico]; omega
    have hd : Disjoint (Finset.range x0) (Finset.Ico x0 (x0 + t)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
    rw [← hu, Finset.sum_union hd]; congr 1
    calc ∑ n ∈ Finset.Ico x0 (x0 + t), blockAvg h L a n
        = ∑ _n ∈ Finset.Ico x0 (x0 + t), m := by
            apply Finset.sum_congr rfl; intro n hn
            have hnB : n ∈ blockSet h L j := by
              rw [hB]; exact mem_Ico.mpr ⟨(mem_Ico.mp hn).1, by have := (mem_Ico.mp hn).2; omega⟩
            rw [blockAvg_const_on_block hL a hnB, hcard]
      _ = (t : ℝ) * m := by rw [Finset.sum_const, Nat.card_Ico, show x0 + t - x0 = t by omega, nsmul_eq_mul]
  rw [hstep, prefixSum_blockAvg_at_end hL a hj.le]
  dsimp only [m]; rw [← hS_diff]; ring

/-! ## 4. Exact global trapezoid sum and endpoint-corrected budget theorem -/

theorem sum_blockTrapezoid_eq_global {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) (a : ℕ → ℝ) :
    let m := numBlocks h L
    let c := blockAvg h L a
    (∑ j ∈ range m, blockTrapezoid (blockEnd h L (j + 1) - blockEnd h L j)
      (prefixSum a (blockEnd h L j)) (prefixSum a (blockEnd h L (j + 1)))) =
    (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2) + (prefixSum a h) ^ 2 / 2 := by
  intro m c
  have hblk_eq : ∀ j ∈ range m,
      blockTrapezoid (blockEnd h L (j + 1) - blockEnd h L j)
        (prefixSum a (blockEnd h L j)) (prefixSum a (blockEnd h L (j + 1))) =
      (∑ n ∈ blockSet h L j, (prefixSum c n) ^ 2) +
        ((prefixSum a (blockEnd h L (j + 1))) ^ 2 - (prefixSum a (blockEnd h L j)) ^ 2) / 2 := by
    intro j hj
    have hjlt : j < m := mem_range.mp hj
    set x0 := blockEnd h L j
    set x1 := blockEnd h L (j + 1)
    set ℓ := x1 - x0
    have hlt : x0 < x1 := blockEnd_lt_succ hL hjlt
    unfold blockTrapezoid; congr 1
    rw [blockSet_eq_Ico_blockEnd h L j]
    refine Finset.sum_nbij' (fun t => x0 + t) (fun n => n - x0) ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩
    · intro n hn; exact mem_range.mpr (by have := mem_Ico.mp hn; omega)
    · intro t _; omega
    · intro n hn; have := (mem_Ico.mp hn).1; omega
    · intro t ht
      have hlin := prefixSum_blockAvg_linear hL a hjlt (show t ≤ ℓ by have := mem_range.mp ht; omega)
      rw [hlin]
  rw [Finset.sum_congr rfl hblk_eq, Finset.sum_add_distrib]
  have hpart : (∑ j ∈ range m, ∑ n ∈ blockSet h L j, (prefixSum c n) ^ 2) =
      ∑ n ∈ range h, (prefixSum c n) ^ 2 := by
    rw [← Finset.sum_biUnion, biUnion_blockSet h L hL]
    intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne
  have htel : ∀ r : ℕ,
      (∑ j ∈ range r, ((prefixSum a (blockEnd h L (j + 1))) ^ 2 - (prefixSum a (blockEnd h L j)) ^ 2) / 2) =
      ((prefixSum a (blockEnd h L r)) ^ 2 - (prefixSum a (blockEnd h L 0)) ^ 2) / 2 := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hpart, htel m, blockEnd_zero, blockEnd_numBlocks hL, prefixSum_zero]
  have hsplit : ∑ n ∈ range h, (prefixSum c n) ^ 2 = ∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 := by
    have h1 : h = (h - 1) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ']
    simp [prefixSum_zero]
  rw [hsplit]; ring

/-- **Exact endpoint-corrected collective energy budget (`UNCONDITIONAL_STRUCTURE`):**
For ALL `h ≥ 1`, `L ≥ 1`, and ANY sequence `a : ℕ → ℝ`, with `c = blockAvg h L a`,
`x j = min h (j * L)`, `S j = prefixSum a (x j)`, and `B = ∑_{j < m} (x(j+1) - x j) * (S j² + S(j+1)²)`:
`B / (24 h³) + (S m)² / (8 h²) ≤ Q_h(c) ≤ B / h³ + (S m)² / (4 h²)`.
Covers shorter last blocks AND `h = 1`! -/
theorem endpoint_corrected_budget_bounds {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) (a : ℕ → ℝ) :
    let m := numBlocks h L
    let c := blockAvg h L a
    let B := ∑ j ∈ range m, ((blockEnd h L (j + 1) - blockEnd h L j : ℕ) : ℝ) *
      ((prefixSum a (blockEnd h L j)) ^ 2 + (prefixSum a (blockEnd h L (j + 1))) ^ 2)
    let Sk := prefixSum a (blockEnd h L m)
    B / (24 * (h : ℝ) ^ 3) + Sk ^ 2 / (8 * (h : ℝ) ^ 2) ≤ shellEnergy h c ∧
    shellEnergy h c ≤ B / (h : ℝ) ^ 3 + Sk ^ 2 / (4 * (h : ℝ) ^ 2) := by
  intro m c B Sk
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hSk_eq : Sk = prefixSum a h := by dsimp only [Sk]; rw [blockEnd_numBlocks hL]
  have hc_end : prefixSum c h = Sk := by
    rw [hSk_eq, ← blockEnd_numBlocks (h := h) hL, prefixSum_blockAvg_at_end hL a le_rfl]
  set T : ℝ := (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2) + Sk ^ 2 / 2
  have hT_eq : T = ∑ j ∈ range m, blockTrapezoid (blockEnd h L (j + 1) - blockEnd h L j)
      (prefixSum a (blockEnd h L j)) (prefixSum a (blockEnd h L (j + 1))) := by
    dsimp only [T]; rw [hSk_eq, sum_blockTrapezoid_eq_global hh hL a]
  have hB_bounds : B / 6 ≤ T ∧ T ≤ B / 2 := by
    rw [hT_eq]
    constructor
    · rw [show B / 6 = ∑ j ∈ range m, ((blockEnd h L (j + 1) - blockEnd h L j : ℕ) : ℝ) *
            ((prefixSum a (blockEnd h L j)) ^ 2 + (prefixSum a (blockEnd h L (j + 1))) ^ 2) / 6 by
          dsimp only [B]; rw [Finset.sum_div]]
      exact Finset.sum_le_sum fun j hj =>
        blockTrapezoid_lower (by have := blockEnd_lt_succ hL (mem_range.mp hj); omega) _ _
    · rw [show B / 2 = ∑ j ∈ range m, ((blockEnd h L (j + 1) - blockEnd h L j : ℕ) : ℝ) *
            ((prefixSum a (blockEnd h L j)) ^ 2 + (prefixSum a (blockEnd h L (j + 1))) ^ 2) / 2 by
          dsimp only [B]; rw [Finset.sum_div]]
      exact Finset.sum_le_sum fun j hj =>
        blockTrapezoid_upper (by have := blockEnd_lt_succ hL (mem_range.mp hj); omega) _ _
  have hQ_eq : shellEnergy h c =
      (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 *
        (inverseSquareWeight h t - inverseSquareWeight h (t + 1))) +
      Sk ^ 2 * inverseSquareWeight h (h - 1) := by
    rw [shellEnergy_eq_local, localEnergy]
    have h1 : h = (h - 1) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ]
    rw [show h - 1 + 1 = h by omega, hc_end]
    have hlast : inverseSquareWeight h (h - 1) - inverseSquareWeight h h + inverseSquareWeight h h =
        inverseSquareWeight h (h - 1) := by ring
    linarith
  have hlast_wt : inverseSquareWeight h (h - 1) = 1 / (4 * (h : ℝ) ^ 2) := by
    unfold inverseSquareWeight
    rw [show h + (h - 1) + 1 = 2 * h by omega]; push_cast; ring
  rw [hQ_eq, hlast_wt]
  constructor
  · have hlow_sum : (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2) / (4 * (h : ℝ) ^ 3) ≤
        ∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 *
          (inverseSquareWeight h t - inverseSquareWeight h (t + 1)) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro t ht
      have hwt := (inverseSquareWeight_diff_bounds hh (by have := mem_range.mp ht; omega : t + 1 < h)).1
      have := mul_le_mul_of_nonneg_left hwt (sq_nonneg (prefixSum c (t + 1)))
      simpa [div_eq_mul_inv] using this
    have hSk_coef : 1 / (8 * (h : ℝ) ^ 2) ≤ 1 / (4 * (h : ℝ) ^ 2) - 1 / (8 * (h : ℝ) ^ 3) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hle : 1 / (8 * (h : ℝ) ^ 3) ≤ 1 / (8 * (h : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have heq : 1 / (4 * (h : ℝ) ^ 2) - 1 / (8 * (h : ℝ) ^ 2) = 1 / (8 * (h : ℝ) ^ 2) := by ring
      linarith
    calc B / (24 * (h : ℝ) ^ 3) + Sk ^ 2 / (8 * (h : ℝ) ^ 2)
        = (B / 6) / (4 * (h : ℝ) ^ 3) + Sk ^ 2 * (1 / (8 * (h : ℝ) ^ 2)) := by ring
      _ ≤ T / (4 * (h : ℝ) ^ 3) + Sk ^ 2 * (1 / (4 * (h : ℝ) ^ 2) - 1 / (8 * (h : ℝ) ^ 3)) :=
          add_le_add (div_le_div_of_nonneg_right hB_bounds.1 (by positivity))
            (mul_le_mul_of_nonneg_left hSk_coef (sq_nonneg _))
      _ = (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2) / (4 * (h : ℝ) ^ 3) +
            Sk ^ 2 * (1 / (4 * (h : ℝ) ^ 2)) := by dsimp only [T]; ring
      _ ≤ _ := by linarith
  · have hup_sum : ∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 *
          (inverseSquareWeight h t - inverseSquareWeight h (t + 1)) ≤
        (2 / (h : ℝ) ^ 3) * ∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t ht
      have hwt := (inverseSquareWeight_diff_bounds hh (by have := mem_range.mp ht; omega : t + 1 < h)).2
      have := mul_le_mul_of_nonneg_left hwt (sq_nonneg (prefixSum c (t + 1)))
      linarith
    have hsum_le_T : ∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 ≤ T := by
      dsimp only [T]; linarith [sq_nonneg Sk]
    calc (∑ t ∈ range (h - 1), (prefixSum c (t + 1)) ^ 2 *
            (inverseSquareWeight h t - inverseSquareWeight h (t + 1))) +
          Sk ^ 2 * (1 / (4 * (h : ℝ) ^ 2))
        ≤ (2 / (h : ℝ) ^ 3) * T + Sk ^ 2 / (4 * (h : ℝ) ^ 2) :=
          add_le_add (hup_sum.trans (mul_le_mul_of_nonneg_left hsum_le_T (by positivity))) (by ring_nf; rfl)
      _ ≤ (2 / (h : ℝ) ^ 3) * (B / 2) + Sk ^ 2 / (4 * (h : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hB_bounds.2 (by positivity : (0 : ℝ) ≤ 2 / (h : ℝ) ^ 3); linarith
      _ = B / (h : ℝ) ^ 3 + Sk ^ 2 / (4 * (h : ℝ) ^ 2) := by ring

/-- Concrete counterexample showing the terminal endpoint atom cannot be dropped:
at `h = 1, L = 1, a = fun _ => 1`, the interior prefix-sum energy vanishes identically
while `shellEnergy 1 (blockAvg 1 1 a) = 1 / 4 > 0`. -/
theorem endpoint_atom_counterexample_h1 :
    let a : ℕ → ℝ := fun _ => 1
    let c := blockAvg 1 1 a
    (∑ t ∈ range (1 - 1), (prefixSum c (t + 1)) ^ 2) = 0 ∧
    shellEnergy 1 c = 1 / 4 := by
  intro a c
  constructor
  · simp
  · have hblk : blockSet 1 1 0 = {0} := by
      unfold blockSet; ext n; simp
    have hc0 : c 0 = 1 := by
      have h0 : 0 ∈ blockSet 1 1 0 := by rw [hblk]; simp
      dsimp only [c]; rw [blockAvg_const_on_block le_rfl a h0, hblk]; simp [a]
    unfold shellEnergy gramEnergy inverseSquareWeight
    simp [hc0]; norm_num

end CasuCasu.EndpointBudget
