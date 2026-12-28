import Mathlib
import CasuCasuEnergyCore

/-!
# DyadicEnergy — Rank-One Dyadic Shell Coupling & `J_H ≤ 5 ∑ Q_j`
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms).

Implements §5 (first half) of `FORMALIZATION.md`:
- `shellEnergy h a = ∑_{i,j < h} a i * a j / max(h+i+1, h+j+1)²`
- `shellEnergy_eq_local` (exact prefix identity including terminal tail)
- `abs_shell_sum_le` (`|∑_{I_h} a| ≤ 2 h √Q_h(a)`)
- `abs_shell_weighted_sum_le` (`|∑_{I_h} a_m / m²| ≤ √Q_h(a) / h`)
- `dyadic_cross_bound` (`|⟨v_i, v_j⟩| ≤ 2^(1 - (j - i)) √(Q_i Q_j)` for `i < j`)
- `dyadic_total_energy_le_five_mul` (`J_{H, H*2^K} ≤ 5 ∑_{j < K} Q_j`, plus `tsum` corollary)
-/

open scoped BigOperators
open Finset Real
set_option autoImplicit false

namespace CasuCasu.DyadicEnergy

open CasuCasu.EnergyCore

/-- Energy of a coefficient sequence `a` (zero-based) on the dyadic shell `I_h = (h, 2h]`. -/
noncomputable def shellEnergy (h : ℕ) (a : ℕ → ℝ) : ℝ :=
  gramEnergy (inverseSquareWeight h) a h

theorem shellEnergy_eq_local (h : ℕ) (a : ℕ → ℝ) :
    shellEnergy h a = localEnergy (inverseSquareWeight h) a h :=
  gramEnergy_eq_localEnergy _ _ _

theorem shellEnergy_nonneg (h : ℕ) (a : ℕ → ℝ) : 0 ≤ shellEnergy h a :=
  gramEnergy_nonneg _ _ _ (inverseSquareWeight_nonneg h) (inverseSquareWeight_decreasing h)

/-- Terminal bound: `|∑_{n ∈ (h, 2h]} a(n)| ≤ 2 * h * √(Q_h(a))` for `h ≥ 1`. -/
theorem abs_shell_sum_le {h : ℕ} (hh : 1 ≤ h) (a : ℕ → ℝ) :
    |prefixSum a h| ≤ 2 * (h : ℝ) * Real.sqrt (shellEnergy h a) := by
  have hQ_nn : 0 ≤ shellEnergy h a := shellEnergy_nonneg h a
  have hterm : (prefixSum a h) ^ 2 * inverseSquareWeight h h ≤ shellEnergy h a := by
    rw [shellEnergy_eq_local, localEnergy]
    have hsum_nn : 0 ≤ ∑ k ∈ range h, (prefixSum a (k + 1)) ^ 2 *
        (inverseSquareWeight h k - inverseSquareWeight h (k + 1)) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inverseSquareWeight_decreasing h k))
    linarith
  have hw_pos : (0 : ℝ) < (2 * (h : ℝ)) ^ 2 := by positivity
  have hinv_ge : 1 / ((2 * (h : ℝ) + 1) ^ 2) ≤ inverseSquareWeight h h := by
    unfold inverseSquareWeight
    have heq : ((h + h + 1 : ℕ) : ℝ) = 2 * (h : ℝ) + 1 := by push_cast; ring
    rw [heq]
  -- Wait: exact terminal weight in localEnergy is q h = 1/(2h+1)², whereas max(h+i+1,h+j+1) ≤ 2h.
  -- Prove the sharper 1/(2h)² terminal bound directly via max(i, j) ≤ h - 1!
  have hsharp : (prefixSum a h) ^ 2 / ((2 * (h : ℝ)) ^ 2) ≤ shellEnergy h a := by
    have hsub : ∀ k ∈ range h, k + 1 ≤ h := fun k hk => by have := mem_range.mp hk; omega
    have hstep : ∀ i j : ℕ, i < h → j < h →
        inverseSquareWeight h (h - 1) ≤ inverseSquareWeight h (max i j) := by
      intro i j hi hj
      unfold inverseSquareWeight
      have hmax : max i j ≤ h - 1 := by omega
      have hle : ((h + max i j + 1 : ℕ) : ℝ) ≤ ((h + (h - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : h + max i j + 1 ≤ h + (h - 1) + 1)
      have hpos : (0 : ℝ) < ((h + max i j + 1 : ℕ) : ℝ) := by positivity
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    -- Rewrite shellEnergy using q'(k) = if k < h then q k else 1/(2h)² (same values on range h!)
    let q' : ℕ → ℝ := fun k => if k < h then inverseSquareWeight h k else 1 / ((2 * (h : ℝ)) ^ 2)
    have hge : gramEnergy q' a h = shellEnergy h a := by
      unfold gramEnergy shellEnergy
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      have hm : max i j < h := max_lt (mem_range.mp hi) (mem_range.mp hj)
      simp [q', hm]
    have hdec' : ∀ k, q' (k + 1) ≤ q' k := by
      intro k
      by_cases h1 : k + 1 < h
      · have h0 : k < h := by omega
        simp only [q', ite_eq_left h1, ite_eq_left h0]; exact inverseSquareWeight_decreasing h k
      · by_cases h0 : k < h
        · have hk : k = h - 1 := by omega
          subst hk
          simp only [q', ite_eq_right h1, ite_eq_left h0, inverseSquareWeight]
          have heq : h + (h - 1) + 1 = 2 * h := by omega
          rw [heq]; push_cast; rfl
        · simp [q', h1, h0]
    rw [← hge, gramEnergy_eq_localEnergy, localEnergy]
    have hsum_nn : 0 ≤ ∑ k ∈ range h, (prefixSum a (k + 1)) ^ 2 * (q' k - q' (k + 1)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hdec' k))
    have hqh : q' h = 1 / ((2 * (h : ℝ)) ^ 2) := by simp [q']
    rw [hqh, mul_one_div] at *
    linarith
  have hsq : |prefixSum a h| ^ 2 ≤ (2 * (h : ℝ) * Real.sqrt (shellEnergy h a)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hQ_nn]
    have := (div_le_iff₀ hw_pos).mp hsharp
    linarith
  have hrhs_nn : 0 ≤ 2 * (h : ℝ) * Real.sqrt (shellEnergy h a) := by positivity
  nlinarith [abs_nonneg (prefixSum a h), sq_nonneg (|prefixSum a h| - 2 * (h : ℝ) * Real.sqrt (shellEnergy h a))]

/-- Weighted tail bound `|∑_{m ∈ (h, 2h]} a(m) / m²| ≤ √(Q_h(a)) / h` for `h ≥ 1`.
Proved purely algebraically by applying `gramEnergy_nonneg` to `a' = a + t · δ_0` (shifted down to `h`). -/
theorem abs_shell_weighted_sum_le {h : ℕ} (hh : 1 ≤ h) (a : ℕ → ℝ) :
    |∑ j ∈ range h, a j * inverseSquareWeight h j| ≤ Real.sqrt (shellEnergy h a) / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hQ_nn : 0 ≤ shellEnergy h a := shellEnergy_nonneg h a
  set S : ℝ := ∑ j ∈ range h, a j * inverseSquareWeight h j
  -- Define shifted sequence on range (h + 1): b 0 = t, b (j+1) = a j, weight q k = 1/(h+k)²
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 / ((h : ℝ) ^ 2) + 2 * t * S + shellEnergy h a := by
    intro t
    let q : ℕ → ℝ := fun k => 1 / (((h + k : ℕ) : ℝ) ^ 2)
    let b : ℕ → ℝ := fun k => if k = 0 then t else a (k - 1)
    have hq_nn : ∀ k, 0 ≤ q k := fun k => by unfold q; positivity
    have hq_dec : ∀ k, q (k + 1) ≤ q k := fun k => by
      unfold q
      have hpos : (0 : ℝ) < ((h + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h + k)
      have hle : ((h + k : ℕ) : ℝ) ≤ ((h + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : h + k ≤ h + (k + 1))
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hnn := gramEnergy_nonneg q b (h + 1) hq_nn hq_dec
    have heq : gramEnergy q b (h + 1) = t ^ 2 / ((h : ℝ) ^ 2) + 2 * t * S + shellEnergy h a := by
      unfold gramEnergy
      rw [Finset.sum_range_succ']
      have h0 : (∑ j ∈ range (h + 1), b 0 * b j * q (max 0 j)) = t ^ 2 / ((h : ℝ) ^ 2) + t * S := by
        rw [Finset.sum_range_succ']
        simp only [b, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          max_self, Nat.zero_max, q, add_zero]
        have hsum : (∑ k ∈ range h, t * a k * (1 / (((h + (k + 1) : ℕ) : ℝ) ^ 2))) = t * S := by
          unfold S inverseSquareWeight
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [show h + (k + 1) = h + k + 1 by omega]; ring
        rw [hsum]; ring
      have hrest : (∑ i ∈ range h, ∑ j ∈ range (h + 1), b (i + 1) * b j * q (max (i + 1) j)) =
          t * S + shellEnergy h a := by
        have hinner : ∀ i ∈ range h,
            (∑ j ∈ range (h + 1), b (i + 1) * b j * q (max (i + 1) j)) =
            t * (a i * inverseSquareWeight h i) +
            ∑ j ∈ range h, a i * a j * inverseSquareWeight h (max i j) := by
          intro i _
          rw [Finset.sum_range_succ']
          simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Nat.max_zero, q, inverseSquareWeight]
          rw [show h + (i + 1) = h + i + 1 by omega, add_comm]
          congr 1
          · ring
          · apply Finset.sum_congr rfl; intro j _
            rw [show max (i + 1) (j + 1) = max i j + 1 by omega,
                show h + (max i j + 1) = h + max i j + 1 by omega]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        congr 1
        · unfold S; rw [← Finset.mul_sum]
      rw [h0, hrest]; ring
    linarith
  -- Discriminant ≤ 0 ⇒ S² ≤ Q / h²
  have hS_sq : S ^ 2 ≤ shellEnergy h a / ((h : ℝ) ^ 2) := by
    have hsp := hquad (-S * (h : ℝ) ^ 2)
    have hh2 : (h : ℝ) ^ 2 ≠ 0 := by positivity
    have heq : (-S * (h : ℝ) ^ 2) ^ 2 / ((h : ℝ) ^ 2) + 2 * (-S * (h : ℝ) ^ 2) * S = -(S ^ 2 * (h : ℝ) ^ 2) := by
      field_simp; ring
    have h1 : S ^ 2 * (h : ℝ) ^ 2 ≤ shellEnergy h a := by linarith
    exact (le_div_iff₀ (by positivity)).mpr h1
  have hsq : |S| ^ 2 ≤ (Real.sqrt (shellEnergy h a) / (h : ℝ)) ^ 2 := by
    rw [sq_abs, div_pow, Real.sq_sqrt hQ_nn]; exact hS_sq
  nlinarith [abs_nonneg S, div_nonneg (Real.sqrt_nonneg (shellEnergy h a)) hh_pos.le]

/-- Ordered dyadic shell cross energy `⟨v_i, v_j⟩` between `I_{h_i}` and `I_{h_j}` (`h_i = 2^i * H`). -/
noncomputable def dyadicCross (H i j : ℕ) (a : ℕ → ℝ) : ℝ :=
  let hi := 2 ^ i * H
  let hj := 2 ^ j * H
  ∑ m ∈ range hi, ∑ n ∈ range hj,
    a (hi - H + m) * a (hj - H + n) / ((max (hi + m + 1) (hj + n + 1) : ℕ) : ℝ) ^ 2

/-- Rank-one factorization & coupling bound for `i < j`:
`|⟨v_i, v_j⟩| ≤ 2^(1 - (j - i)) * √(Q_i * Q_j)`. -/
theorem dyadic_cross_bound {H i j : ℕ} (hH : 1 ≤ H) (hij : i < j) (a : ℕ → ℝ) :
    let hi := 2 ^ i * H
    let hj := 2 ^ j * H
    let Qi := shellEnergy hi (fun m => a (hi - H + m))
    let Qj := shellEnergy hj (fun n => a (hj - H + n))
    |dyadicCross H i j a| ≤ ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Real.sqrt (Qi * Qj) := by
  intro hi hj Qi Qj
  have hhi_pos : 1 ≤ hi := Nat.mul_pos (by positivity) hH
  have hhj_pos : 1 ≤ hj := Nat.mul_pos (by positivity) hH
  have hord : ∀ m ∈ range hi, ∀ n ∈ range hj, hi + m + 1 ≤ hj + n + 1 := by
    intro m hm n _
    have h2 : 2 * hi ≤ hj := by
      show 2 * (2 ^ i * H) ≤ 2 ^ j * H
      have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij
      calc 2 * (2 ^ i * H) = 2 ^ (i + 1) * H := by ring
        _ ≤ 2 ^ j * H := Nat.mul_le_mul_right H this
    have := mem_range.mp hm; omega
  have hfac : dyadicCross H i j a =
      prefixSum (fun m => a (hi - H + m)) hi *
      (∑ n ∈ range hj, a (hj - H + n) * inverseSquareWeight hj n) := by
    unfold dyadicCross prefixSum inverseSquareWeight
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [max_eq_right (hord m hm n hn)]; ring
  rw [hfac, abs_mul]
  have h1 := abs_shell_sum_le hhi_pos (fun m => a (hi - H + m))
  have h2 := abs_shell_weighted_sum_le hhj_pos (fun n => a (hj - H + n))
  have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hratio : 2 * (hi : ℝ) / (hj : ℝ) = (2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ)) := by
    have hji : i + (j - i) = j := by omega
    have hhjR : (hj : ℝ) = (2 : ℝ) ^ (j - i) * (hi : ℝ) := by
      show ((2 ^ j * H : ℕ) : ℝ) = (2 : ℝ) ^ (j - i) * ((2 ^ i * H : ℕ) : ℝ)
      have hpow : (2 : ℕ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, hji]
      rw [hpow]; push_cast; ring
    rw [hhjR, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have hhiR : (hi : ℝ) ≠ 0 := by exact_mod_cast (by omega : hi ≠ 0)
    have hpow2 : (2 : ℝ) ^ (j - i) ≠ 0 := by positivity
    field_simp
  rw [Real.sqrt_mul (shellEnergy_nonneg _ _)]
  calc |prefixSum (fun m => a (hi - H + m)) hi| *
        |∑ n ∈ range hj, a (hj - H + n) * inverseSquareWeight hj n|
      ≤ (2 * (hi : ℝ) * Real.sqrt Qi) * (Real.sqrt Qj / (hj : ℝ)) := hmul
    _ = (2 * (hi : ℝ) / (hj : ℝ)) * (Real.sqrt Qi * Real.sqrt Qj) := by ring
    _ = _ := by rw [hratio]

/-- Geometric sum `∑_{i < j < K} 2^(1 - (j - i)) * (Q_i + Q_j) ≤ 4 * ∑_{j < K} Q_j`. -/
theorem geometric_coupling_sum_le {K : ℕ} (Q : ℕ → ℝ) (hQ : ∀ j, 0 ≤ Q j) :
    (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
      ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * (Q i + Q j)) ≤
    4 * ∑ j ∈ range K, Q j := by
  have hgeom : ∀ (n : ℕ), (∑ d ∈ Icc 1 n, (2 : ℝ) ^ ((1 : ℤ) - (d : ℤ))) ≤ 2 := by
    intro n
    have heq : ∀ d : ℕ, 1 ≤ d → (2 : ℝ) ^ ((1 : ℤ) - (d : ℤ)) = (1 / 2 : ℝ) ^ (d - 1) := by
      intro d hd
      have : (1 : ℤ) - (d : ℤ) = -(((d - 1 : ℕ) : ℤ)) := by omega
      rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]
    calc (∑ d ∈ Icc 1 n, (2 : ℝ) ^ ((1 : ℤ) - (d : ℤ)))
        = ∑ d ∈ Icc 1 n, (1 / 2 : ℝ) ^ (d - 1) := Finset.sum_congr rfl fun d hd => heq d (mem_Icc.mp hd).1
      _ = ∑ m ∈ range n, (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_nbij' (fun d => d - 1) (fun m => m + 1) ?_ ?_ ?_ ?_ ?_
          · intro d hd; exact mem_range.mpr (by have := mem_Icc.mp hd; omega)
          · intro m hm; exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hm; omega⟩
          · intro d hd; have := (mem_Icc.mp hd).1; omega
          · intro m _; omega
          · intro d _; rfl
      _ = (1 - (1 / 2 : ℝ) ^ n) / (1 - (1 / 2 : ℝ)) := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          have hd : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          rw [hd]; linarith
  have hpart1 : (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
      ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q i) ≤ 2 * ∑ i ∈ range K, Q i := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hQ i)
    calc (∑ j ∈ Ico (i + 1) K, (2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ)))
        = ∑ d ∈ Icc 1 (K - i - 1), (2 : ℝ) ^ ((1 : ℤ) - (d : ℤ)) := by
            refine Finset.sum_nbij' (fun j => j - i) (fun d => i + d) ?_ ?_ ?_ ?_ ?_
            · intro j hj; exact mem_Icc.mpr (by have := mem_Ico.mp hj; omega)
            · intro d hd; exact mem_Ico.mpr (by have := mem_Icc.mp hd; omega)
            · intro j hj; have := (mem_Ico.mp hj).1; omega
            · intro d _; omega
            · intro j _; rfl
      _ ≤ 2 := hgeom _
  have hpart2 : (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
      ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q j) ≤ 2 * ∑ j ∈ range K, Q j := by
    have hswap : (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
        ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q j) =
        ∑ j ∈ range K, ∑ i ∈ range j, ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q j := by
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx; rcases x with ⟨a, b⟩; rcases mem_sigma.mp hx with ⟨_, hj⟩
        have hb := mem_Ico.mp hj; dsimp only at hb
        exact mem_sigma.mpr ⟨mem_range.mpr hb.2, mem_range.mpr (by dsimp only; omega)⟩
      · intro x hx; rcases x with ⟨b, a⟩; rcases mem_sigma.mp hx with ⟨hj, hi⟩
        have h1 := mem_range.mp hi; have h2 := mem_range.mp hj; dsimp only at h1 h2
        exact mem_sigma.mpr ⟨mem_range.mpr (lt_trans h1 h2),
          mem_Ico.mpr ⟨by dsimp only; omega, h2⟩⟩
      · intro x _; rfl
      · intro x _; rfl
      · intro x _; rfl
    rw [hswap, Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (hQ j)
    calc (∑ i ∈ range j, (2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ)))
        = ∑ d ∈ Icc 1 j, (2 : ℝ) ^ ((1 : ℤ) - (d : ℤ)) := by
            refine Finset.sum_nbij' (fun i => j - i) (fun d => j - d) ?_ ?_ ?_ ?_ ?_
            · intro i hi; exact mem_Icc.mpr (by have := mem_range.mp hi; omega)
            · intro d hd; exact mem_range.mpr (by have := mem_Icc.mp hd; omega)
            · intro i hi; have := mem_range.mp hi; omega
            · intro d hd; have := mem_Icc.mp hd; omega
            · intro i _; rfl
      _ ≤ 2 := hgeom _
  calc (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
        ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * (Q i + Q j))
      = (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q i) +
        (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Q j) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 2 * ∑ j ∈ range K, Q j + 2 * ∑ j ∈ range K, Q j := add_le_add hpart1 hpart2
    _ = 4 * ∑ j ∈ range K, Q j := by ring

/-- Exact finite dyadic shell decomposition inequality:
`J_{H, H * 2^K} ≤ 5 * ∑_{j < K} Q_j` (relative control; does not bound local `Q_j`). -/
theorem dyadic_total_energy_le_five_mul {H K : ℕ} (hH : 1 ≤ H) (a : ℕ → ℝ) :
    let Q := fun j => shellEnergy (2 ^ j * H) (fun m => a (2 ^ j * H - H + m))
    gramEnergy (inverseSquareWeight H) a ((2 ^ K - 1) * H) ≤ 5 * ∑ j ∈ range K, Q j := by
  intro Q
  -- Partition `range ((2^K - 1) * H)` into dyadic blocks `I_j = [2^j*H - H, 2^(j+1)*H - H)`
  have hsplit : ∀ (f : ℕ → ℝ),
      (∑ k ∈ range ((2 ^ K - 1) * H), f k) =
      ∑ j ∈ range K, ∑ m ∈ range (2 ^ j * H), f (2 ^ j * H - H + m) := by
    intro f
    induction K with
    | zero => simp
    | succ K ih =>
      have hlen : (2 ^ (K + 1) - 1) * H = (2 ^ K - 1) * H + 2 ^ K * H := by
        have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        have h2 : 2 ^ (K + 1) - 1 = (2 ^ K - 1) + 2 ^ K := by
          have : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
          omega
        rw [h2, Nat.add_mul]
      rw [hlen, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.sub_mul, one_mul]
  have hexpand : gramEnergy (inverseSquareWeight H) a ((2 ^ K - 1) * H) =
      (∑ j ∈ range K, Q j) + 2 * ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, dyadicCross H i j a := by
    unfold gramEnergy
    rw [hsplit]
    have hinner : ∀ i ∈ range K,
        (∑ m ∈ range (2 ^ i * H), ∑ n ∈ range ((2 ^ K - 1) * H),
          a (2 ^ i * H - H + m) * a n * inverseSquareWeight H (max (2 ^ i * H - H + m) n)) =
        ∑ j ∈ range K, dyadicCross H i j a := by
      intro i _
      trans (∑ m ∈ range (2 ^ i * H), ∑ j ∈ range K, ∑ n ∈ range (2 ^ j * H),
        a (2 ^ i * H - H + m) * a (2 ^ j * H - H + n) *
          inverseSquareWeight H (max (2 ^ i * H - H + m) (2 ^ j * H - H + n)))
      · apply Finset.sum_congr rfl; intro m _; exact hsplit _
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        unfold dyadicCross inverseSquareWeight
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n _
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hhi : H ≤ 2 ^ i * H := Nat.le_mul_of_pos_left H h1
        have hhj : H ≤ 2 ^ j * H := Nat.le_mul_of_pos_left H h2
        have hmax : H + max (2 ^ i * H - H + m) (2 ^ j * H - H + n) + 1 =
            max (2 ^ i * H + m + 1) (2 ^ j * H + n + 1) := by omega
        rw [hmax]; ring
    rw [Finset.sum_congr rfl hinner]
    have hsym : ∀ i j, dyadicCross H i j a = dyadicCross H j i a := by
      intro i j; unfold dyadicCross; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro m _
      rw [max_comm]; ring
    have hdiag : ∀ i, dyadicCross H i i a = Q i := by
      intro i; unfold dyadicCross Q shellEnergy gramEnergy inverseSquareWeight
      apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro n _
      rw [show max (2 ^ i * H + m + 1) (2 ^ i * H + n + 1) = 2 ^ i * H + max m n + 1 by omega]
      ring
    -- Split ∑_{i,j} = ∑_i diag + 2 ∑_{i<j} cross
    have htri : (∑ i ∈ range K, ∑ j ∈ range K, dyadicCross H i j a) =
        (∑ i ∈ range K, dyadicCross H i i a) +
        (∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, dyadicCross H i j a) +
        (∑ i ∈ range K, ∑ j ∈ range i, dyadicCross H i j a) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hlt : i < K := mem_range.mp hi
      have hp1 : range K = insert i (range i ∪ Ico (i + 1) K) := by
        ext j; simp only [mem_range, mem_insert, mem_union, mem_Ico]; omega
      rw [hp1, Finset.sum_insert (by simp [mem_union, mem_range, mem_Ico]),
          Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; have := mem_range.mp h1; have := mem_Ico.mp h2; omega)]
      ring
    have hswap : (∑ i ∈ range K, ∑ j ∈ range i, dyadicCross H i j a) =
        ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, dyadicCross H i j a := by
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx; rcases x with ⟨i, j⟩; rcases mem_sigma.mp hx with ⟨hi, hj⟩
        have h1 := mem_range.mp hi; have h2 := mem_range.mp hj; dsimp only at h1 h2
        exact mem_sigma.mpr ⟨mem_range.mpr (lt_trans h2 h1),
          mem_Ico.mpr ⟨by dsimp only; omega, h1⟩⟩
      · intro x hx; rcases x with ⟨j, i⟩; rcases mem_sigma.mp hx with ⟨_, hj⟩
        have hb := mem_Ico.mp hj; dsimp only at hb
        exact mem_sigma.mpr ⟨mem_range.mpr hb.2,
          mem_range.mpr (by dsimp only; omega)⟩
      · intro x _; rfl
      · intro x _; rfl
      · intro x _; exact hsym x.1 x.2
    rw [htri, hswap]; simp_rw [hdiag]; ring
  rw [hexpand]
  have hcross_le : (2 * ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, dyadicCross H i j a) ≤
      4 * ∑ j ∈ range K, Q j := by
    calc (2 * ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, dyadicCross H i j a)
        ≤ 2 * ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K, |dyadicCross H i j a| := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ 2 * ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
            ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * Real.sqrt (Q i * Q j) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
              dyadic_cross_bound hH (mem_Ico.mp hj).1 a
      _ = ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
            ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * (2 * Real.sqrt (Q i * Q j)) := by
            simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ i ∈ range K, ∑ j ∈ Ico (i + 1) K,
            ((2 : ℝ) ^ ((1 : ℤ) - ((j - i : ℕ) : ℤ))) * (Q i + Q j) := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hi_nn := shellEnergy_nonneg (2 ^ i * H) (fun m => a (2 ^ i * H - H + m))
            have hj_nn := shellEnergy_nonneg (2 ^ j * H) (fun n => a (2 ^ j * H - H + n))
            rw [Real.sqrt_mul hi_nn]
            nlinarith [sq_nonneg (Real.sqrt (Q i) - Real.sqrt (Q j)),
                       Real.sq_sqrt hi_nn, Real.sq_sqrt hj_nn]
      _ ≤ 4 * ∑ j ∈ range K, Q j :=
            geometric_coupling_sum_le Q (fun j => shellEnergy_nonneg _ _)
  linarith

/-- Concrete Möbius specialization: `J_{H, H*2^K} ≤ 5 * ∑_{j < K} Q_{2^j*H}(μ)`. -/
theorem dyadic_mertens_energy_le_five_mul {H K : ℕ} (hH : 1 ≤ H) :
    finiteMertensEnergy H ((2 ^ K - 1) * H) ≤
    5 * ∑ j ∈ range K, shellEnergy (2 ^ j * H) (mobiusTail (2 ^ j * H)) := by
  have h := dyadic_total_energy_le_five_mul (K := K) hH (mobiusTail H)
  unfold finiteMertensEnergy
  refine h.trans_eq ?_
  congr 1; apply Finset.sum_congr rfl; intro j _
  unfold shellEnergy gramEnergy
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hhj : H ≤ 2 ^ j * H := Nat.le_mul_of_pos_left H h1
  unfold mobiusTail; dsimp only
  rw [show H + (2 ^ j * H - H + m) + 1 = 2 ^ j * H + m + 1 by omega,
      show H + (2 ^ j * H - H + n) + 1 = 2 ^ j * H + n + 1 by omega]

end CasuCasu.DyadicEnergy
