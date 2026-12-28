import Mathlib
import CasuCasuEnergyCore
import DyadicEnergy
import GramArithmeticEnergy

/-!
# CollectiveEnergy — Block Projection, High-Frequency Bound `Q_h(r) ≤ 8/h` & Courant–Fischer `λ_{k+1} ≤ 8/(hk²)`
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore` + `DyadicEnergy` + `GramArithmeticEnergy`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms).

Implements §5 (second half) of `FORMALIZATION.md`:
- Consecutive block partition of `range h` into blocks of length `≤ L` (final block ends at `h`, i.e., `2h`)
- Block average `blockAvg`, zero-sum residual `blockResid`, exact `ℓ²` projection inequality
- Exact discrete Cauchy–Schwarz bound `high_freq_energy_le_two_L_sq`:
  `Q_h(r) ≤ (2 * L² / h³) * ∑_{i<h} (a i)²`
- Möbius specialization with `L = ⌈√h⌉₊`: **`high_freq_mobius_energy_le_eight_div_h`: `Q_h(r_h) ≤ 8 / h`**
- General `k`-block subspace Rayleigh bound (`1 ≤ k < h`, `L = ⌈h/k⌉`):
  `Q_h(r) ≤ (8 / (h * k²)) * ‖r‖₂²`
- True **Courant–Fischer** eigenvalue corollary on `Matrix.IsHermitian.eigenvalues`:
  for any `1 ≤ k < h`, at most `k` eigenvalues of the positive Gram matrix `G_h` exceed `8 / (h * k²)`
  (equivalently, the `(k+1)`-st largest eigenvalue is `≤ 8 / (h * k²)`)
-/

open scoped BigOperators
open Finset Real
set_option autoImplicit false

namespace CasuCasu.CollectiveEnergy

open CasuCasu.EnergyCore CasuCasu.DyadicEnergy CasuCasu.GramArithmeticEnergy

/-- Block index set for block `b` inside `range h` with block length `L ≥ 1`: `[b*L, min(h, (b+1)*L))`. -/
def blockSet (h L b : ℕ) : Finset ℕ :=
  Ico (b * L) (min h ((b + 1) * L))

/-- Number of blocks covering `range h`: `⌈h / L⌉ = (h + L - 1) / L`. -/
def numBlocks (h L : ℕ) : ℕ := (h + L - 1) / L

theorem blockSet_subset_range (h L b : ℕ) : blockSet h L b ⊆ range h := by
  intro i hi; exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 (min_le_left _ _))

theorem blockSet_card_le (h L b : ℕ) : (blockSet h L b).card ≤ L := by
  unfold blockSet
  rw [Nat.card_Ico]
  have := min_le_right h ((b + 1) * L)
  have : (b + 1) * L = b * L + L := by ring
  omega

theorem blockSet_disjoint (h L : ℕ) {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (blockSet h L b₁) (blockSet h L b₂) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rcases mem_Ico.mp hi1 with ⟨l1, r1⟩
  rcases mem_Ico.mp hi2 with ⟨l2, r2⟩
  have r1' : i < (b₁ + 1) * L := lt_of_lt_of_le r1 (min_le_right _ _)
  have r2' : i < (b₂ + 1) * L := lt_of_lt_of_le r2 (min_le_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (b₁ + 1) * L ≤ b₂ * L := Nat.mul_le_mul_right L hlt; omega
  · have : (b₂ + 1) * L ≤ b₁ * L := Nat.mul_le_mul_right L hgt; omega

theorem biUnion_blockSet (h L : ℕ) (hL : 1 ≤ L) :
    (range (numBlocks h L)).biUnion (blockSet h L) = range h := by
  ext i
  simp only [mem_biUnion, mem_range, blockSet, mem_Ico]
  constructor
  · rintro ⟨b, _, _, h2⟩; exact lt_of_lt_of_le h2 (min_le_left _ _)
  · intro hi
    refine ⟨i / L, ?_, Nat.div_mul_le_self i L, lt_min hi ?_⟩
    · unfold numBlocks
      have h1 : i + 1 ≤ h := by omega
      have h2 : i / L * L + L ≤ h + L - 1 := by
        have := Nat.div_mul_le_self i L; omega
      have h3 : (i / L + 1) ≤ (h + L - 1) / L := by
        rw [Nat.le_div_iff_mul_le hL]
        calc (i / L + 1) * L = i / L * L + L := by ring
          _ ≤ h + L - 1 := h2
      omega
    · rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hL

/-- Block average of `a` on the block containing `i`. -/
noncomputable def blockAvg (h L : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  let B := blockSet h L (i / L)
  (∑ n ∈ B, a n) / (B.card : ℝ)

/-- High-frequency residual `r = a - c` (zero sum on every block). -/
noncomputable def blockResid (h L : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  a i - blockAvg h L a i

theorem blockAvg_const_on_block {h L b i : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ) (hi : i ∈ blockSet h L b) :
    blockAvg h L a i = (∑ n ∈ blockSet h L b, a n) / ((blockSet h L b).card : ℝ) := by
  have hdiv : i / L = b := by
    rcases mem_Ico.mp hi with ⟨hl, hr⟩
    have hr' : i < (b + 1) * L := lt_of_lt_of_le hr (min_le_right _ _)
    have hbl : (b + 1) * L = b * L + L := by ring
    rw [Nat.div_eq_iff hL]; exact ⟨hl, by omega⟩
  simp [blockAvg, hdiv]

theorem blockResid_sum_zero {h L b : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ) :
    ∑ n ∈ blockSet h L b, blockResid h L a n = 0 := by
  set B := blockSet h L b
  by_cases hB : B.card = 0
  · rw [Finset.card_eq_zero.mp hB, Finset.sum_empty]
  · have hpos : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB
    calc (∑ n ∈ B, blockResid h L a n)
        = ∑ n ∈ B, (a n - (∑ m ∈ B, a m) / (B.card : ℝ)) :=
            Finset.sum_congr rfl fun n hn => by unfold blockResid; rw [blockAvg_const_on_block hL a hn]
      _ = (∑ n ∈ B, a n) - (B.card : ℝ) * ((∑ m ∈ B, a m) / (B.card : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by field_simp; ring

/-- Orthogonal projection contracts `ℓ²`: `∑_{n ∈ B} (r n)² ≤ ∑_{n ∈ B} (a n)²`. -/
theorem blockResid_l2_le_on_block {h L b : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ) :
    ∑ n ∈ blockSet h L b, (blockResid h L a n) ^ 2 ≤ ∑ n ∈ blockSet h L b, (a n) ^ 2 := by
  set B := blockSet h L b
  by_cases hB : B.card = 0
  · rw [Finset.card_eq_zero.mp hB]; simp
  · set m := (∑ n ∈ B, a n) / (B.card : ℝ)
    have hsum_r : ∑ n ∈ B, blockResid h L a n = 0 := blockResid_sum_zero hL a
    have hexp : ∑ n ∈ B, (a n) ^ 2 = ∑ n ∈ B, (blockResid h L a n) ^ 2 + (B.card : ℝ) * m ^ 2 := by
      have ha_eq : ∀ n ∈ B, a n = blockResid h L a n + m := fun n hn => by
        unfold blockResid; rw [blockAvg_const_on_block hL a hn]; ring
      calc ∑ n ∈ B, (a n) ^ 2
          = ∑ n ∈ B, (blockResid h L a n + m) ^ 2 := Finset.sum_congr rfl fun n hn => by rw [ha_eq n hn]
        _ = ∑ n ∈ B, ((blockResid h L a n) ^ 2 + 2 * m * blockResid h L a n + m ^ 2) :=
              Finset.sum_congr rfl fun n _ => by ring
        _ = (∑ n ∈ B, (blockResid h L a n) ^ 2) + 2 * m * (∑ n ∈ B, blockResid h L a n) + (B.card : ℝ) * m ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hsum_r]; ring
    linarith [mul_nonneg (Nat.cast_nonneg B.card) (sq_nonneg m)]

theorem blockResid_l2_le {h L : ℕ} (hL : 1 ≤ L) (a : ℕ → ℝ) :
    ∑ n ∈ range h, (blockResid h L a n) ^ 2 ≤ ∑ n ∈ range h, (a n) ^ 2 := by
  rw [← biUnion_blockSet h L hL, Finset.sum_biUnion, Finset.sum_biUnion]
  · exact Finset.sum_le_sum fun b _ => blockResid_l2_le_on_block hL a
  · intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne
  · intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne

/-- Prefix of a zero-sum-per-block vector vanishes at every block boundary and reduces to the active block. -/
theorem prefix_blockResid_eq_local {h L : ℕ} (hL : 1 ≤ L) (r : ℕ → ℝ)
    (hzero : ∀ b, ∑ n ∈ blockSet h L b, r n = 0) {k : ℕ} (hk : k ≤ h) :
    prefixSum r k = ∑ n ∈ (blockSet h L (k / L)).filter (fun n => n < k), r n := by
  unfold prefixSum
  have hpart : range k = (range (k / L)).biUnion (blockSet h L) ∪
      (blockSet h L (k / L)).filter (fun n => n < k) := by
    ext n; simp only [mem_range, mem_union, mem_biUnion, blockSet, mem_Ico, mem_filter]
    constructor
    · intro hnk
      have hnh : n < h := lt_of_lt_of_le hnk hk
      by_cases hb : n / L < k / L
      · left; exact ⟨n / L, hb, Nat.div_mul_le_self n L, lt_min hnh (by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hL)⟩
      · right
        have heq : n / L = k / L := le_antisymm (Nat.div_le_div_right hnk.le) (le_of_not_gt hb)
        exact ⟨⟨by rw [← heq]; exact Nat.div_mul_le_self n L,
                lt_min hnh (by rw [← heq, Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hL)⟩, hnk⟩
    · rintro (⟨b, hb, _, hnr⟩ | ⟨_, hnk⟩)
      · have h1 : n < (b + 1) * L := lt_of_lt_of_le hnr (min_le_right _ _)
        have h2 : (b + 1) * L ≤ (k / L) * L := Nat.mul_le_mul_right L hb
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.div_mul_le_self k L)
      · exact hnk
  have hdisj : Disjoint ((range (k / L)).biUnion (blockSet h L))
      ((blockSet h L (k / L)).filter (fun n => n < k)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rcases mem_biUnion.mp h1 with ⟨b, hb, hnb⟩
    have hne : b ≠ k / L := ne_of_lt (mem_range.mp hb)
    exact Finset.disjoint_left.mp (blockSet_disjoint h L hne) hnb (mem_filter.mp h2).1
  rw [hpart, Finset.sum_union hdisj, Finset.sum_biUnion]
  · simp [hzero]
  · intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne

/-- High-frequency shell energy bound for any zero-sum-per-block vector `r`:
`Q_h(r) ≤ (2 * L² / h³) * ∑_{n < h} (r n)²` (for `h ≥ 1`, `L ≥ 1`). -/
theorem shellEnergy_zero_block_sum_le {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) (r : ℕ → ℝ)
    (hzero : ∀ b, ∑ n ∈ blockSet h L b, r n = 0) :
    shellEnergy h r ≤ (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (r n) ^ 2 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hterm0 : prefixSum r h = 0 := by
    rw [prefix_blockResid_eq_local hL r hzero le_rfl]
    have hfilt : (blockSet h L (h / L)).filter (fun n => n < h) = blockSet h L (h / L) := by
      rw [Finset.filter_eq_self]; intro n hn; exact mem_range.mp (blockSet_subset_range h L _ hn)
    rw [hfilt, hzero]
  have hwt : ∀ k, inverseSquareWeight h k - inverseSquareWeight h (k + 1) ≤ 2 / ((h : ℝ) ^ 3) := by
    intro k; unfold inverseSquareWeight
    set x : ℝ := ((h + k + 1 : ℕ) : ℝ)
    have hxh : (h : ℝ) ≤ x := Nat.cast_le.mpr (by omega : h ≤ h + k + 1)
    have hx_pos : 0 < x := lt_of_lt_of_le hh_pos hxh
    have hsucc : ((h + (k + 1) + 1 : ℕ) : ℝ) = x + 1 := by simp only [x]; push_cast; ring
    rw [hsucc, div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (x + 1) ^ 2 - x ^ 2 = 2 * x + 1 := by ring
    rw [hnum]
    have h1 : 2 * x + 1 ≤ 2 * (x + 1) := by linarith
    nlinarith [sq_nonneg x, sq_nonneg (h : ℝ), mul_le_mul_of_nonneg_left hxh hx_pos.le,
               pow_le_pow_left₀ hh_pos.le hxh 3]
  have hcs_blk : ∀ b : ℕ, ∑ k ∈ blockSet h L b, (prefixSum r (k + 1)) ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ n ∈ blockSet h L b, (r n) ^ 2 := by
    intro b
    set B := blockSet h L b
    have hcard : (B.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast blockSet_card_le h L b
    have hpt : ∀ k ∈ B, (prefixSum r (k + 1)) ^ 2 ≤ (L : ℝ) * ∑ n ∈ B, (r n) ^ 2 := by
      intro k hk
      have hkh : k + 1 ≤ h := by have := mem_range.mp (blockSet_subset_range h L b hk); omega
      have hloc : prefixSum r (k + 1) = ∑ n ∈ B.filter (fun n => n < k + 1), r n := by
        rw [prefix_blockResid_eq_local hL r hzero hkh]
        by_cases hbk : (k + 1) / L = b
        · rw [hbk]
        · -- k + 1 is the exact start of block b + 1 ⇒ prefix of r at k+1 is 0!
          have hdiv_k : k / L = b := by
            rcases mem_Ico.mp hk with ⟨hl, hr⟩
            have hr' := lt_of_lt_of_le hr (min_le_right _ _)
            have hbl : (b + 1) * L = b * L + L := by ring
            rw [Nat.div_eq_iff hL]; exact ⟨hl, by omega⟩
          have hk1_eq : k + 1 = (b + 1) * L := by
            have := Nat.div_mul_le_self (k + 1) L
            have hlt_k : k < (b + 1) * L := lt_of_lt_of_le (mem_Ico.mp hk).2 (min_le_right _ _)
            have hge : b + 1 ≤ (k + 1) / L := by
              have := Nat.div_le_div_right (c := L) (show k ≤ k + 1 by omega); omega
            have hle : (b + 1) * L ≤ k + 1 := le_trans (Nat.mul_le_mul_right L hge) this
            omega
          have hdiv_k1 : (k + 1) / L = b + 1 := by rw [hk1_eq, Nat.mul_div_cancel _ hL]
          have hzero_left : (blockSet h L ((k + 1) / L)).filter (fun n => n < k + 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro n hn
            have := (mem_Ico.mp hn).1; rw [hdiv_k1] at this; omega
          have hfull_right : B.filter (fun n => n < k + 1) = B := by
            rw [Finset.filter_eq_self]; intro n hn
            have := lt_of_lt_of_le (mem_Ico.mp hn).2 (min_le_right _ _); omega
          rw [hzero_left, hfull_right, Finset.sum_empty, hzero]
      rw [hloc]
      set S := B.filter (fun n => n < k + 1)
      have hcs : (∑ n ∈ S, r n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, (r n) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := S) (f := r))
      have hScard : (S.card : ℝ) ≤ (L : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_filter_le B _) hcard
      have hSsum : ∑ n ∈ S, (r n) ^ 2 ≤ ∑ n ∈ B, (r n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul hScard hSsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc (∑ k ∈ B, (prefixSum r (k + 1)) ^ 2)
        ≤ ∑ _k ∈ B, (L : ℝ) * ∑ n ∈ B, (r n) ^ 2 := Finset.sum_le_sum hpt
      _ = (B.card : ℝ) * ((L : ℝ) * ∑ n ∈ B, (r n) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((L : ℝ) * ∑ n ∈ B, (r n) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by ring
  rw [shellEnergy_eq_local, localEnergy, hterm0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
  calc (∑ k ∈ range h, (prefixSum r (k + 1)) ^ 2 * (inverseSquareWeight h k - inverseSquareWeight h (k + 1)))
      ≤ ∑ k ∈ range h, (prefixSum r (k + 1)) ^ 2 * (2 / ((h : ℝ) ^ 3)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwt k) (sq_nonneg _)
    _ = (2 / ((h : ℝ) ^ 3)) * ∑ k ∈ range h, (prefixSum r (k + 1)) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
    _ = (2 / ((h : ℝ) ^ 3)) * ∑ b ∈ range (numBlocks h L), ∑ k ∈ blockSet h L b, (prefixSum r (k + 1)) ^ 2 := by
          congr 1; rw [← biUnion_blockSet h L hL, Finset.sum_biUnion]
          intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne
    _ ≤ (2 / ((h : ℝ) ^ 3)) * ∑ b ∈ range (numBlocks h L), (L : ℝ) ^ 2 * ∑ n ∈ blockSet h L b, (r n) ^ 2 := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hcs_blk b) (by positivity)
    _ = (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (r n) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_biUnion, biUnion_blockSet h L hL]; ring
          intro b₁ _ b₂ _ hne; exact blockSet_disjoint h L hne

/-- Unconditional high-frequency bound for `blockResid`:
`Q_h(r) ≤ (2 * L² / h³) * ∑_{n < h} (a n)²`. -/
theorem high_freq_energy_le_two_L_sq {h L : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) (a : ℕ → ℝ) :
    shellEnergy h (blockResid h L a) ≤ (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (a n) ^ 2 :=
  (shellEnergy_zero_block_sum_le hh hL _ (fun _ => blockResid_sum_zero hL a)).trans
    (mul_le_mul_of_nonneg_left (blockResid_l2_le hL a) (by positivity))

/-- Unconditional Möbius high-frequency shell bound: with `L = ⌈√h⌉₊`, **`Q_h(r_h) ≤ 8 / h`**. -/
theorem high_freq_mobius_energy_le_eight_div_h {h : ℕ} (hh : 1 ≤ h) :
    shellEnergy h (blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h)) ≤ 8 / (h : ℝ) := by
  set L : ℕ := ⌈Real.sqrt (h : ℝ)⌉₊
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    exact (Nat.ceil_pos.mpr this).ne')
  have hmu_l2 : ∑ n ∈ range h, (mobiusTail h n) ^ 2 ≤ (h : ℝ) := by
    calc (∑ n ∈ range h, (mobiusTail h n) ^ 2)
        ≤ ∑ _n ∈ range h, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            unfold mobiusTail
            have habs : |((ArithmeticFunction.moebius (h + n + 1) : ℤ) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := h + n + 1)
            nlinarith [sq_abs ((ArithmeticFunction.moebius (h + n + 1) : ℤ) : ℝ),
                       abs_nonneg ((ArithmeticFunction.moebius (h + n + 1) : ℤ) : ℝ)]
      _ = (h : ℝ) := by simp
  have hL_le : (L : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
    have h1 : (L : ℝ) < Real.sqrt (h : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : (1 : ℝ) ≤ Real.sqrt (h : ℝ) := by
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      exact Real.one_le_sqrt.mpr this
    linarith
  have hL2 : (L : ℝ) ^ 2 ≤ 4 * (h : ℝ) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)] at this; linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  calc shellEnergy h (blockResid h L (mobiusTail h))
      ≤ (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (mobiusTail h n) ^ 2 :=
          high_freq_energy_le_two_L_sq hh hL (mobiusTail h)
    _ ≤ (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * (h : ℝ) :=
          mul_le_mul_of_nonneg_left hmu_l2 (by positivity)
    _ ≤ (2 * (4 * (h : ℝ)) / ((h : ℝ) ^ 3)) * (h : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hh_pos.le
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 8 / (h : ℝ) := by field_simp; ring

/-- General `k`-block subspace Rayleigh bound: for `1 ≤ k < h`, `L = (h + k - 1) / k = ⌈h / k⌉`,
and any vector `r` orthogonal to all `k` block indicators, `Q_h(r) ≤ (8 / (h * k²)) * ‖r‖₂²`. -/
theorem rayleigh_orthogonal_block_complement {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k < h) (r : ℕ → ℝ)
    (hzero : ∀ b, ∑ n ∈ blockSet h ((h + k - 1) / k) b, r n = 0) :
    shellEnergy h r ≤ (8 / ((h : ℝ) * (k : ℝ) ^ 2)) * ∑ n ∈ range h, (r n) ^ 2 := by
  set L : ℕ := (h + k - 1) / k
  have hh : 1 ≤ h := by omega
  have hL : 1 ≤ L := by
    unfold L; rw [Nat.le_div_iff_mul_le hk1]; omega
  have hL_le : (L : ℝ) ≤ 2 * ((h : ℝ) / (k : ℝ)) := by
    have hmul : L * k ≤ h + k - 1 := Nat.div_mul_le_self (h + k - 1) k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hR : (L : ℝ) * (k : ℝ) ≤ (h : ℝ) + (k : ℝ) := by
      have : L * k ≤ h + k := by omega
      exact_mod_cast this
    have hk_le_h : (k : ℝ) ≤ (h : ℝ) := by exact_mod_cast hkh.le
    rw [mul_div_assoc', le_div_iff₀ hk_pos]; linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  calc shellEnergy h r
      ≤ (2 * (L : ℝ) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (r n) ^ 2 :=
          shellEnergy_zero_block_sum_le hh hL r hzero
    _ ≤ (2 * (2 * ((h : ℝ) / (k : ℝ))) ^ 2 / ((h : ℝ) ^ 3)) * ∑ n ∈ range h, (r n) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2; linarith
    _ = (8 / ((h : ℝ) * (k : ℝ) ^ 2)) * ∑ n ∈ range h, (r n) ^ 2 := by
          field_simp; ring

/-- The positive symmetric Gram matrix `G_h` on `Fin h` (`G_{i,j} = 1 / max(h+i+1, h+j+1)²`). -/
noncomputable def shellGramMatrix (h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  fun i j => inverseSquareWeight h (max i.val j.val)

theorem shellGramMatrix_isHermitian (h : ℕ) : (shellGramMatrix h).IsHermitian := by
  ext i j; simp [shellGramMatrix, max_comm]

theorem shellGramMatrix_quad_eq {h : ℕ} (v : Fin h → ℝ) :
    (∑ i : Fin h, ∑ j : Fin h, v i * shellGramMatrix h i j * v j) =
    shellEnergy h (fun n => if hn : n < h then v ⟨n, hn⟩ else 0) := by
  unfold shellEnergy gramEnergy shellGramMatrix
  let r : ℕ → ℝ := fun n => if hn : n < h then v ⟨n, hn⟩ else 0
  change (∑ i : Fin h, ∑ j : Fin h, v i * inverseSquareWeight h (max i.val j.val) * v j) =
    ∑ i ∈ range h, ∑ j ∈ range h, r i * r j * inverseSquareWeight h (max i j)
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range h, r i * r j * inverseSquareWeight h (max i j)) h]
  apply Finset.sum_congr rfl; intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => r i.val * r j * inverseSquareWeight h (max i.val j)) h]
  apply Finset.sum_congr rfl; intro j _
  simp [r, i.isLt, j.isLt]; ring

/-- Courant–Fischer eigenvalue tail bound: for any `1 ≤ k < h`, **at most `k` eigenvalues**
of `shellGramMatrix h` (counted with multiplicity) exceed `8 / (h * k²)`. -/
theorem card_eigenvalues_gt_le_k {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k < h) :
    (Finset.univ.filter fun j : Fin h =>
      8 / ((h : ℝ) * (k : ℝ) ^ 2) < (shellGramMatrix_isHermitian h).eigenvalues j).card ≤ k := by
  classical
  set hH := shellGramMatrix_isHermitian h
  set L : ℕ := (h + k - 1) / k
  set m : ℕ := numBlocks h L
  have hL : 1 ≤ L := by unfold L; rw [Nat.le_div_iff_mul_le hk1]; omega
  have hm_le_k : m ≤ k := by
    unfold m numBlocks
    have hmul : k * L ≥ h := by
      have hdiv : k * L + (h + k - 1) % k = h + k - 1 := Nat.div_add_mod (h + k - 1) k
      have hmod := Nat.mod_lt (h + k - 1) hk1
      omega
    rw [Nat.div_le_iff_le_mul_add_pred hL]
    have h1 : h ≤ L * k := by rw [mul_comm L k]; exact hmul
    have h2 : L * k + (L - 1) = k * L + L - 1 := by rw [mul_comm L k]; omega
    omega
  -- Define linear map T : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] (Fin m → ℝ) of block sums
  let T : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun v b => ∑ n ∈ (blockSet h L b.val).attach,
      v ⟨n.val, mem_range.mp (blockSet_subset_range h L b.val n.property)⟩
    map_add' := fun u v => by ext b; simp [Finset.sum_add_distrib]
    map_smul' := fun c v => by ext b; simp [Finset.mul_sum]
  }
  set S : Finset (Fin h) := Finset.univ.filter fun j =>
    8 / ((h : ℝ) * (k : ℝ) ^ 2) < hH.eigenvalues j
  by_contra hgt
  push Not at hgt
  -- Span W of eigenvectors indexed by S has dim W = S.card > k ≥ m = finrank (Fin m → ℝ)
  let e : OrthonormalBasis (Fin h) ℝ (EuclideanSpace ℝ (Fin h)) := hH.eigenvectorBasis
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin h)) := Submodule.span ℝ ((e : Fin h → _) '' (S : Set (Fin h)))
  have hlin : LinearIndependent ℝ (fun j : S => e j.val) :=
    e.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hdimW : Module.finrank ℝ W = S.card := by
    have hset : (e : Fin h → _) '' (S : Set (Fin h)) = Set.range (fun j : S => e j.val) := by
      ext x; constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    have : W = Submodule.span ℝ (Set.range (fun j : S => e j.val)) := by
      dsimp only [W]; rw [hset]
    rw [this, finrank_span_eq_card hlin, Fintype.card_coe]
  have hker_nontriv : ∃ v ∈ W, v ≠ 0 ∧ T v = 0 := by
    have hlt_dim : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ W := by
      rw [Module.finrank_fin_fun, hdimW]; omega
    have hnot_inj : ¬ Function.Injective (T.domRestrict W) := by
      intro hinj
      have := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨⟨v, hv⟩, hTv, hvne⟩
    exact ⟨v, hv, fun h => hvne (Subtype.ext h), hTv⟩
  rcases hker_nontriv with ⟨v, hvW, hvne, hTv⟩
  -- Lower bound: since v ∈ span {e_j : j ∈ S}, vᵀ G v > (8 / (h k²)) * ‖v‖²
  have hnorm_pos : 0 < ‖v‖ ^ 2 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    positivity
  have hlower : (8 / ((h : ℝ) * (k : ℝ) ^ 2)) * ‖v‖ ^ 2 <
      ∑ i : Fin h, ∑ j : Fin h, v i * shellGramMatrix h i j * v j := by
    -- Express v in orthonormal basis e: coordinates outside S vanish
    have hcoeff_zero : ∀ j : Fin h, j ∉ S → inner ℝ (e j) v = 0 := by
      intro j hj
      have hmem : v ∈ Submodule.span ℝ (Set.range (fun i : S => e i.val)) := by
        convert hvW; ext x; constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      exact Submodule.span_induction
        (fun x hx => by
          rcases hx with ⟨i, rfl⟩
          have hne : j ≠ i.val := fun heq => hj (heq ▸ i.property)
          exact e.orthonormal.2 hne)
        (inner_zero_right _)
        (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero])
        hmem
    have hparseval : ‖v‖ ^ 2 = ∑ j ∈ S, (inner ℝ (e j) v) ^ 2 := by
      have hp := e.sum_sq_inner_right v
      rw [← hp]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj; rw [hcoeff_zero j hj]; simp
    have hquad_spec : (∑ i : Fin h, ∑ j : Fin h, v i * shellGramMatrix h i j * v j) =
        ∑ j ∈ S, hH.eigenvalues j * (inner ℝ (e j) v) ^ 2 := by
      have hGv : ∀ j : Fin h, hH.eigenvalues j * inner ℝ (e j) v =
          inner ℝ (e j) (WithLp.toLp 2 (Matrix.mulVec (shellGramMatrix h) v.ofLp)) := by
        intro j
        have heig := hH.mulVec_eigenvectorBasis j
        calc hH.eigenvalues j * inner ℝ (e j) v
            = inner ℝ (hH.eigenvalues j • e j) v := by rw [real_inner_smul_left]
          _ = inner ℝ (WithLp.toLp 2 (Matrix.mulVec (shellGramMatrix h) (e j).ofLp)) v := by
              congr 1; ext i; exact (congrFun heig i).symm
          _ = _ := by
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
                Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              have hsym : shellGramMatrix h b a = shellGramMatrix h a b := by
                simp [shellGramMatrix, max_comm]
              rw [hsym]; ring
      have hlhs : (∑ i : Fin h, ∑ j : Fin h, v i * shellGramMatrix h i j * v j) =
          inner ℝ v (WithLp.toLp 2 (Matrix.mulVec (shellGramMatrix h) v.ofLp)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Matrix.mulVec, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      rw [hlhs, ← e.sum_inner_mul_inner v (WithLp.toLp 2 (Matrix.mulVec (shellGramMatrix h) v.ofLp))]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [real_inner_comm (e j) v, hcoeff_zero j hj]; simp)]
      apply Finset.sum_congr rfl; intro j _
      rw [← hGv j, real_inner_comm v (e j)]; ring
    rw [hquad_spec, hparseval, Finset.mul_sum]
    have hSne : ∃ j ∈ S, (inner ℝ (e j) v) ^ 2 > 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ j ∈ S, (inner ℝ (e j) v) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => le_antisymm (hall j hj) (sq_nonneg _)
      linarith
    rcases hSne with ⟨j0, hj0, hpos0⟩
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j0, hj0, ?_⟩
    · exact mul_le_mul_of_nonneg_right (mem_filter.mp hj).2.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (mem_filter.mp hj0).2 hpos0
  -- Upper bound from rayleigh_orthogonal_block_complement
  let r : ℕ → ℝ := fun n => if hn : n < h then v ⟨n, hn⟩ else 0
  have hzero : ∀ b, ∑ n ∈ blockSet h L b, r n = 0 := by
    intro b
    by_cases hb : b < m
    · have hTb := congrFun hTv ⟨b, hb⟩
      change ∑ n ∈ (blockSet h L b).attach, _ = 0 at hTb
      rw [← Finset.sum_attach (blockSet h L b) r]
      convert hTb using 2 with n _
      simp [r, mem_range.mp (blockSet_subset_range h L b n.property)]
    · -- Blocks b ≥ m are empty!
      have hempty : blockSet h L b = ∅ := by
        unfold blockSet; rw [Finset.Ico_eq_empty_iff]; intro hlt
        have hblt : b * L < h := lt_of_lt_of_le hlt (min_le_left _ _)
        have h1 : b < m := by
          unfold m numBlocks
          have hle : (b + 1) * L ≤ h + L - 1 := by
            have : (b + 1) * L = b * L + L := by ring
            omega
          have : b + 1 ≤ (h + L - 1) / L := (Nat.le_div_iff_mul_le hL).mpr hle
          omega
        exact hb h1
      simp [hempty]
  have hr_l2 : ∑ n ∈ range h, (r n) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Fin.sum_univ_eq_sum_range (f := fun n => (r n) ^ 2)]
    apply Finset.sum_congr rfl; intro i _
    simp [r, i.isLt, Real.norm_eq_abs, sq_abs]
  have hupper := rayleigh_orthogonal_block_complement hk1 hkh r hzero
  rw [hr_l2, ← shellGramMatrix_quad_eq v] at hupper
  linarith

end CasuCasu.CollectiveEnergy
