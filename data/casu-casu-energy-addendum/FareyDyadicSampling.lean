import Mathlib
import FareyScaleDecomposition

/-!
# FareyDyadicSampling — Exact Dyadic-Shell Counting & Two-Sided Farey Energy Equivalence

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyScaleDecomposition`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Proves the unconditional two-sided equivalence between the dyadic average of integer Farey
energies `E(h) = ∫₀¹ D_{2h}(u)² du` and the cumulative critical-scale energy
`I(J) = ∑_{j=1}^J C_j² / (j (j + 1))`:

- `nhCount_le`: `N_H(j) ≤ 24 H² / j²` for `H ≥ 1`, `1 ≤ j ≤ 4 H`.
- `nhCount_ge`: `H² / (36 j²) ≤ N_H(j)` for `H ≥ 1`, `1 ≤ j ≤ 2 H`.
- `farey_dyadic_sampling_bounds`:
  `I(2H) / (72 π²) ≤ (1 / H²) * ∑_{h=H}^{2H} E(h) ≤ 4 * I(4H)` for every `H ≥ 1`.
-/

open scoped BigOperators
open Finset Real

set_option autoImplicit false

namespace CasuCasu.FareyDyadicSampling

open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition

/-- Cumulative critical-scale energy `I(J) = ∑_{j=1}^J C_j² / (j (j + 1))`. -/
noncomputable def cumScaleI (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))

/-- Dyadic-shell average Farey energy `ℰ(H) = H⁻² ∑_{h=H}^{2H} E(h)`. -/
noncomputable def dyadicFareyE (H : ℕ) : ℝ :=
  (1 / (H : ℝ) ^ 2) * ∑ h ∈ Finset.Icc H (2 * H),
    ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2

/-- Pair set `{(h, k) : H ≤ h ≤ 2H, 1 ≤ k ≤ 2h, ⌊2h / k⌋ = j}`. -/
def nhPairs (H j : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc H (2 * H)).sigma (fun h => Finset.Icc 1 (2 * h))).image (fun p => (p.1, p.2))
    |>.filter (fun p => 2 * p.1 / p.2 = j)

/-- Exact integer count `N_H(j) = # nhPairs H j`. -/
def nhCount (H j : ℕ) : ℕ := (nhPairs H j).card

/-- Rearrangement of `∑_{h=H}^{2H} E(h)` over scale levels `j ∈ [1, 4H]`. -/
theorem sum_fareyE_eq_nhCount {H : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc H (2 * H), ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) =
      (1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 (4 * H), scaleC j ^ 2 *
        ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2 := by
  have h1 : ∀ h ∈ Finset.Icc H (2 * H),
      (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * h),
        scaleC (2 * h / k) ^ 2 * (jordanTotient2 k / (k : ℝ) ^ 2) := fun h hh => by
    have hh1 : 1 ≤ h := le_trans hH (Finset.mem_Icc.mp hh).1
    rw [farey_energy_eq_scale_decomp hh1]
    congr 1
    rw [Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum], Finset.sum_sigma']
    symm
    refine Finset.sum_bij' (fun k _ => ⟨2 * h / k, k⟩) (fun x _ => x.2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hj1 : 1 ≤ 2 * h / k := Nat.div_pos hk2 hk1
      have hj2 : 2 * h / k ≤ 2 * h := Nat.div_le_self _ _
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have hlt : 2 * h < (2 * h / k + 1) * k := by
          have := Nat.div_add_mod (2 * h) k
          have := Nat.mod_lt (2 * h) hk1
          nlinarith
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      · exact (Nat.le_div_iff_mul_le hj1).mpr (by
          have := Nat.div_mul_le_self (2 * h) k; linarith)
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hj, hk⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      have hk_pos : 1 ≤ x.2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk1)
      have hk_le : x.2 ≤ 2 * h := by
        have := (Nat.le_div_iff_mul_le hj1).mp hk2; nlinarith
      exact Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
    · intro k _; rfl
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hj, hk⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      have hk_pos : 0 < x.2 := lt_of_le_of_lt (Nat.zero_le _) hk1
      have hlo : x.1 * x.2 ≤ 2 * h := by
        have := (Nat.le_div_iff_mul_le hj1).mp hk2; linarith
      have hhi : 2 * h < (x.1 + 1) * x.2 := by
        have := (Nat.div_lt_iff_lt_mul (by omega)).mp hk1; linarith
      have hq : 2 * h / x.2 = x.1 := by
        have hle : x.1 ≤ 2 * h / x.2 := (Nat.le_div_iff_mul_le hk_pos).mpr hlo
        have hlt : 2 * h / x.2 < x.1 + 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hhi
        omega
      exact Sigma.ext hq (heq_of_eq rfl)
    · intro k _; rfl
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  let S := (Finset.Icc H (2 * H)).sigma (fun h => Finset.Icc 1 (2 * h))
  let P := S.image (fun x => (x.1, x.2))
  have hS_eq_P : (∑ h ∈ Finset.Icc H (2 * H), ∑ k ∈ Finset.Icc 1 (2 * h),
      scaleC (2 * h / k) ^ 2 * (jordanTotient2 k / (k : ℝ) ^ 2)) =
      ∑ p ∈ P, scaleC (2 * p.1 / p.2) ^ 2 * (jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_sigma' (s := Finset.Icc H (2 * H)) (t := fun h => Finset.Icc 1 (2 * h))]
    refine Finset.sum_nbij' (fun x => (x.1, x.2)) (fun p => ⟨p.1, p.2⟩)
      (fun x hx => Finset.mem_image_of_mem _ hx)
      (fun p hp => by rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact hx)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hS_eq_P]
  have hfib : (∑ p ∈ P, scaleC (2 * p.1 / p.2) ^ 2 * (jordanTotient2 p.2 / (p.2 : ℝ) ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (4 * H), ∑ p ∈ P.filter (fun p => 2 * p.1 / p.2 = j),
        scaleC (2 * p.1 / p.2) ^ 2 * (jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rcases Finset.mem_sigma.mp hx with ⟨hh, hk⟩
    rcases Finset.mem_Icc.mp hh with ⟨_, hh2⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hk2 hk1, le_trans (Nat.div_le_self _ _) (by omega)⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hj : 2 * p.1 / p.2 = j := (Finset.mem_filter.mp hp).2
  rw [hj]

/-- Upper counting bound: `N_H(j) ≤ 24 H² / j²` for `H ≥ 1` and `1 ≤ j ≤ 4H`. -/
theorem nhCount_le {H j : ℕ} (_hH : 1 ≤ H) (hj1 : 1 ≤ j) (hj2 : j ≤ 4 * H) :
    (nhCount H j : ℝ) ≤ 24 * (H : ℝ) ^ 2 / (j : ℝ) ^ 2 := by
  have hle_sum : nhCount H j ≤ ∑ k ∈ Finset.Icc 1 (4 * H / j), (k / 2 + 1) := by
    unfold nhCount
    have hsub : nhPairs H j ⊆
        ((Finset.Icc 1 (4 * H / j)).sigma (fun k =>
          Finset.Ico ((j * k + 1) / 2) (((j + 1) * k + 1) / 2))).image (fun x => (x.2, x.1)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hq⟩
      rcases Finset.mem_image.mp hpP with ⟨x, hx, rfl⟩
      rcases Finset.mem_sigma.mp hx with ⟨hh, hk⟩
      rcases Finset.mem_Icc.mp hh with ⟨_, hh2⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      have hlo : j * x.2 ≤ 2 * x.1 := by
        rw [← hq]; exact Nat.mul_div_le _ _ |> fun h => by rwa [mul_comm] at h
      have hhi : 2 * x.1 < (j + 1) * x.2 := by
        rw [← hq]
        have := Nat.div_add_mod (2 * x.1) x.2
        have := Nat.mod_lt (2 * x.1) hk1
        nlinarith
      have hjk : (j + 1) * x.2 = j * x.2 + x.2 := by ring
      have hk_bd : x.2 ≤ 4 * H / j := (Nat.le_div_iff_mul_le hj1).mpr (by nlinarith)
      refine Finset.mem_image.mpr ⟨⟨x.2, x.1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, hk_bd⟩, Finset.mem_Ico.mpr ?_⟩, rfl⟩
      dsimp only
      exact ⟨by omega, by omega⟩
    calc (nhPairs H j).card
        ≤ (((Finset.Icc 1 (4 * H / j)).sigma _).image _).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 (4 * H / j)).sigma _).card := Finset.card_image_le
      _ = ∑ k ∈ Finset.Icc 1 (4 * H / j), (Finset.Ico ((j * k + 1) / 2) (((j + 1) * k + 1) / 2)).card :=
          Finset.card_sigma _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (4 * H / j), (k / 2 + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hjk : (j + 1) * k = j * k + k := by ring
          rw [Nat.card_Ico]; omega
  set K := 4 * H / j
  have hK1 : 1 ≤ K := Nat.div_pos hj2 hj1
  have hK_le : (K : ℝ) ≤ 4 * (H : ℝ) / (j : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : K * j ≤ 4 * H := Nat.div_mul_le_self (4 * H) j
    exact_mod_cast h1
  have hsum_nat : 4 * (∑ k ∈ Finset.Icc 1 K, (k / 2 + 1)) ≤ K * (K + 5) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K, 2 * (k / 2 + 1) ≤ k + 2 := fun k _ => by omega
    have hgauss : 2 * ∑ k ∈ Finset.Icc 1 K, k = K * (K + 1) := by
      have h := Finset.sum_range_id_mul_two (K + 1)
      have heq : ∑ k ∈ Finset.Icc 1 K, k = ∑ k ∈ Finset.range (K + 1), k := by
        symm; rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos K),
          Finset.sum_insert (by simp)]
        simp [show Finset.Ico 1 (K + 1) = Finset.Icc 1 K by ext t; simp]
      rw [heq]
      have hsimp : (K + 1) * (K + 1 - 1) = K * (K + 1) := by simp; ring
      linarith
    calc 4 * ∑ k ∈ Finset.Icc 1 K, (k / 2 + 1)
        = 2 * (2 * ∑ k ∈ Finset.Icc 1 K, (k / 2 + 1)) := by ring
      _ = 2 * ∑ k ∈ Finset.Icc 1 K, 2 * (k / 2 + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ k ∈ Finset.Icc 1 K, (k + 2) := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hpt)
      _ = 2 * (∑ k ∈ Finset.Icc 1 K, k) + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp; ring
      _ = K * (K + 1) + 4 * K := by rw [hgauss]
      _ = K * (K + 5) := by ring
  have hcast : (nhCount H j : ℝ) ≤ ((K : ℝ) ^ 2 + 5 * (K : ℝ)) / 4 := by
    have h1 : (4 : ℝ) * (nhCount H j : ℝ) ≤ (K : ℝ) * ((K : ℝ) + 5) := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_left 4 hle_sum) hsum_nat)
    linarith
  have hK_sq_bd : ((K : ℝ) ^ 2 + 5 * (K : ℝ)) / 4 ≤ (3 / 2 : ℝ) * (K : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    nlinarith
  calc (nhCount H j : ℝ)
      ≤ ((K : ℝ) ^ 2 + 5 * (K : ℝ)) / 4 := hcast
    _ ≤ (3 / 2 : ℝ) * (K : ℝ) ^ 2 := hK_sq_bd
    _ ≤ (3 / 2 : ℝ) * (4 * (H : ℝ) / (j : ℝ)) ^ 2 := by
        have : (K : ℝ) ^ 2 ≤ (4 * (H : ℝ) / (j : ℝ)) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
        linarith
    _ = 24 * (H : ℝ) ^ 2 / (j : ℝ) ^ 2 := by ring

/-- Lower counting bound: `H² / (36 j²) ≤ N_H(j)` for `H ≥ 1` and `1 ≤ j ≤ 2H`. -/
theorem nhCount_ge {H j : ℕ} (hH : 1 ≤ H) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * H) :
    (H : ℝ) ^ 2 / (36 * (j : ℝ) ^ 2) ≤ (nhCount H j : ℝ) := by
  by_cases hj_one : j = 1
  · subst hj_one
    -- For j = 1, every (h, k) with H ≤ h ≤ 2H and h < k ≤ 2h satisfies ⌊2h / k⌋ = 1
    have hsub : ((Finset.Icc H (2 * H)).sigma (fun h => Finset.Ioc h (2 * h))).image (fun x => (x.1, x.2)) ⊆
        nhPairs H 1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rcases Finset.mem_sigma.mp hx with ⟨hh, hk⟩
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hh2⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_sigma.mpr
        ⟨hh, Finset.mem_Icc.mpr ⟨by omega, hk2⟩⟩, rfl⟩, ?_⟩
      have h1 : 1 * x.2 ≤ 2 * x.1 := by omega
      have h2 : 2 * x.1 < 2 * x.2 := by omega
      have hle : 1 ≤ 2 * x.1 / x.2 := (Nat.le_div_iff_mul_le (by omega : 0 < x.2)).mpr h1
      have hlt : 2 * x.1 / x.2 < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.2)).mpr h2
      change 2 * x.1 / x.2 = 1; omega
    have hcard : H * H ≤ nhCount H 1 := by
      unfold nhCount
      calc H * H
          ≤ ∑ _h ∈ Finset.Icc H (2 * H), H := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              nlinarith [show 2 * H + 1 - H = H + 1 by omega]
        _ ≤ ∑ h ∈ Finset.Icc H (2 * H), h :=
            Finset.sum_le_sum fun h hh => (Finset.mem_Icc.mp hh).1
        _ = ((Finset.Icc H (2 * H)).sigma (fun h => Finset.Ioc h (2 * h))).card := by
            rw [Finset.card_sigma]
            refine Finset.sum_congr rfl fun h _ => by rw [Nat.card_Ioc]; omega
        _ = (((Finset.Icc H (2 * H)).sigma (fun h => Finset.Ioc h (2 * h))).image (fun x => (x.1, x.2))).card := by
            symm
            refine Finset.card_image_of_injective _ fun x y heq => ?_
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
        _ ≤ (nhPairs H 1).card := Finset.card_le_card hsub
    have hR : (H : ℝ) ^ 2 ≤ (nhCount H 1 : ℝ) := by
      have : H ^ 2 ≤ nhCount H 1 := by nlinarith
      exact_mod_cast this
    have hpos : (0 : ℝ) ≤ (H : ℝ) ^ 2 := by positivity
    simp only [Nat.cast_one, one_pow, mul_one]; linarith
  · have hj_ge2 : 2 ≤ j := by omega
    by_cases hsmall : 6 * j ≤ H
    · -- Case 2 ≤ j ≤ H / 6: take even k = 2r with H / j ≤ r ≤ 2H / (j + 1)
      let Rset := Finset.Icc ((H + j - 1) / j) (2 * H / (j + 1))
      let fPair : (r : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, 2 * x.1)
      have hsub : (Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).image fPair ⊆ nhPairs H j := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hr, hh⟩
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        rcases Finset.mem_Ico.mp hh with ⟨hh1, hh2⟩
        have hHr : H ≤ j * x.1 := by
          have hq : H + j - 1 ≤ j * ((H + j - 1) / j) + (j - 1) := by
            have hd := Nat.div_add_mod (H + j - 1) j
            have hm := Nat.mod_lt (H + j - 1) (by omega : 0 < j)
            omega
          have hmul : j * ((H + j - 1) / j) ≤ j * x.1 := Nat.mul_le_mul_left j hr1
          omega
        have h2H : (j + 1) * x.1 ≤ 2 * H := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < j + 1)).mp hr2; linarith
        have hr_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hHr; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨x.2, 2 * x.1⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; nlinarith⟩,
            Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; nlinarith⟩⟩, rfl⟩, ?_⟩
        dsimp only [fPair]
        have hle := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * x.1)).mpr (by nlinarith : j * (2 * x.1) ≤ 2 * x.2)
        have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * x.1)).mpr (by nlinarith : 2 * x.2 < (j + 1) * (2 * x.1))
        omega
      have hinj : Function.Injective fPair := fun x y heq => by
        have h1 : x.2 = y.2 := congrArg Prod.fst heq
        have h2 : 2 * x.1 = 2 * y.1 := congrArg Prod.snd heq
        have h1' : x.1 = y.1 := by omega
        cases x; cases y; simp only at h1 h1'; subst h1'; subst h1; rfl
      have hcard_eq : (Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).card =
          ∑ r ∈ Rset, r := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun r _ => by rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
      have hcard_ge : Rset.card * (H / j) ≤ nhCount H j := by
        unfold nhCount
        have hlo : ∀ r ∈ Rset, H / j ≤ r := fun r hr => by
          have := (Finset.mem_Icc.mp hr).1
          have : H / j ≤ (H + j - 1) / j := Nat.div_le_div_right (by omega)
          omega
        calc Rset.card * (H / j)
            = ∑ _r ∈ Rset, (H / j) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ r ∈ Rset, r := Finset.sum_le_sum hlo
          _ = (Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).card := hcard_eq.symm
          _ = ((Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).image fPair).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (nhPairs H j).card := Finset.card_le_card hsub
      have hR_card : (H : ℝ) / (6 * (j : ℝ)) ≤ (Rset.card : ℝ) := by
        have h1 : (Rset.card : ℝ) ≥ ((2 * H / (j + 1) : ℕ) : ℝ) + 1 - (((H + j - 1) / j : ℕ) : ℝ) := by
          have hle : (H + j - 1) / j ≤ 2 * H / (j + 1) + 1 := by
            have hA : (H + j - 1) / j * j ≤ H + j - 1 := Nat.div_mul_le_self _ _
            have hB : 2 * H < (2 * H / (j + 1) + 1) * (j + 1) := by
              have := Nat.div_add_mod (2 * H) (j + 1)
              have := Nat.mod_lt (2 * H) (by omega : 0 < j + 1)
              nlinarith
            have hmul : (H + j - 1) / j * (j * (j + 1)) ≤ (2 * H / (j + 1) + 1) * (j * (j + 1)) := by
              calc (H + j - 1) / j * (j * (j + 1))
                  = ((H + j - 1) / j * j) * (j + 1) := by ring
                _ ≤ (H + j - 1) * (j + 1) := Nat.mul_le_mul_right _ hA
                _ ≤ 2 * H * j := by
                    have hsub1 : H + j - 1 ≤ H + j := Nat.sub_le _ _
                    nlinarith
                _ ≤ ((2 * H / (j + 1) + 1) * (j + 1)) * j := Nat.mul_le_mul_right _ hB.le
                _ = (2 * H / (j + 1) + 1) * (j * (j + 1)) := by ring
            exact Nat.le_of_mul_le_mul_right hmul (by nlinarith)
          have hc : Rset.card = 2 * H / (j + 1) + 1 - (H + j - 1) / j := by
            dsimp only [Rset]; rw [Nat.card_Icc]
          rw [hc, Nat.cast_sub hle]; push_cast; linarith
        have ha : (2 * (H : ℝ)) / ((j : ℝ) + 1) - 1 < ((2 * H / (j + 1) : ℕ) : ℝ) := by
          have hB : 2 * H < (2 * H / (j + 1) + 1) * (j + 1) := by
            have := Nat.div_add_mod (2 * H) (j + 1)
            have := Nat.mod_lt (2 * H) (by omega : 0 < j + 1)
            nlinarith
          have hBR : 2 * (H : ℝ) < (((2 * H / (j + 1) : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) := by
            exact_mod_cast hB
          have hj1p : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have := (div_lt_iff₀ hj1p).mpr hBR; linarith
        have hb : (((H + j - 1) / j : ℕ) : ℝ) < (H : ℝ) / (j : ℝ) + 1 := by
          have hA : (H + j - 1) / j * j ≤ H + j - 1 := Nat.div_mul_le_self _ _
          have hAR : (((H + j - 1) / j : ℕ) : ℝ) * (j : ℝ) ≤ (H : ℝ) + (j : ℝ) - 1 := by
            have hc : (((H + j - 1) / j : ℕ) : ℝ) * (j : ℝ) ≤ ((H + j - 1 : ℕ) : ℝ) := by exact_mod_cast hA
            rw [Nat.cast_sub (by omega : 1 ≤ H + j), Nat.cast_add, Nat.cast_one] at hc; exact hc
          have hjp : (0 : ℝ) < (j : ℝ) := by positivity
          have := (le_div_iff₀ hjp).mpr hAR
          have hsplit : ((H : ℝ) + (j : ℝ) - 1) / (j : ℝ) = (H : ℝ) / (j : ℝ) + 1 - 1 / (j : ℝ) := by
            field_simp [hjp.ne']
          linarith [show (0 : ℝ) < 1 / (j : ℝ) by positivity]
        have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge2
        have hHR : 6 * (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsmall
        have hdiff : (2 * (H : ℝ)) / ((j : ℝ) + 1) - (H : ℝ) / (j : ℝ) - 1 ≥ (H : ℝ) / (6 * (j : ℝ)) := by
          have hjp : (0 : ℝ) < (j : ℝ) := by linarith
          have hj1p : (0 : ℝ) < (j : ℝ) + 1 := by linarith
          have hstep : (2 * (H : ℝ)) / ((j : ℝ) + 1) - (H : ℝ) / (j : ℝ) =
              (H : ℝ) * ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by
            field_simp [hjp.ne', hj1p.ne']; ring
          rw [hstep]
          have hfrac : (1 : ℝ) / 3 ≤ ((j : ℝ) - 1) / ((j : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by norm_num) hj1p]; linarith
          have h13 : (H : ℝ) / (3 * (j : ℝ)) ≤ (H : ℝ) * ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by
            have := mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ (H : ℝ) / (j : ℝ) by positivity)
            calc (H : ℝ) / (3 * (j : ℝ)) = (H : ℝ) / (j : ℝ) * (1 / 3) := by field_simp [hjp.ne']
              _ ≤ (H : ℝ) / (j : ℝ) * (((j : ℝ) - 1) / ((j : ℝ) + 1)) := this
              _ = (H : ℝ) * ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by field_simp [hjp.ne', hj1p.ne']
          have h16 : (1 : ℝ) ≤ (H : ℝ) / (6 * (j : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have hadd : (H : ℝ) / (6 * (j : ℝ)) + (H : ℝ) / (6 * (j : ℝ)) = (H : ℝ) / (3 * (j : ℝ)) := by
            field_simp [hjp.ne']; ring
          linarith
        linarith
      have hcard_direct : (Rset.card : ℝ) * ((H : ℝ) / (j : ℝ)) ≤ (nhCount H j : ℝ) := by
        have hlo : ∀ r ∈ Rset, (H : ℝ) / (j : ℝ) ≤ (r : ℝ) := fun r hr => by
          have hr1 := (Finset.mem_Icc.mp hr).1
          have hHr : H ≤ j * r := by
            have hq : H + j - 1 ≤ j * ((H + j - 1) / j) + (j - 1) := by
              have hd := Nat.div_add_mod (H + j - 1) j
              have hm := Nat.mod_lt (H + j - 1) (by omega : 0 < j)
              omega
            have hmul : j * ((H + j - 1) / j) ≤ j * r := Nat.mul_le_mul_left j hr1
            omega
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ))]
          exact_mod_cast (by linarith : H ≤ r * j)
        have hc : (∑ r ∈ Rset, (r : ℝ)) ≤ (nhCount H j : ℝ) := by
          have hnat : ∑ r ∈ Rset, r ≤ nhCount H j := by
            unfold nhCount
            calc ∑ r ∈ Rset, r
                = (Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).card := hcard_eq.symm
              _ = ((Rset.sigma (fun r => Finset.Ico (j * r) ((j + 1) * r))).image fPair).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (nhPairs H j).card := Finset.card_le_card hsub
          rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
        calc (Rset.card : ℝ) * ((H : ℝ) / (j : ℝ))
            = ∑ _r ∈ Rset, ((H : ℝ) / (j : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ Rset, (r : ℝ) := Finset.sum_le_sum hlo
          _ ≤ (nhCount H j : ℝ) := hc
      have hjp : (0 : ℝ) < (j : ℝ) := by positivity
      calc (H : ℝ) ^ 2 / (36 * (j : ℝ) ^ 2)
          ≤ (H : ℝ) / (6 * (j : ℝ)) * ((H : ℝ) / (j : ℝ)) := by
              rw [show (H : ℝ) / (6 * (j : ℝ)) * ((H : ℝ) / (j : ℝ)) = (H : ℝ) ^ 2 / (6 * (j : ℝ) ^ 2) by
                field_simp [hjp.ne']]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        _ ≤ (Rset.card : ℝ) * ((H : ℝ) / (j : ℝ)) :=
              mul_le_mul_of_nonneg_right hR_card (by positivity)
        _ ≤ (nhCount H j : ℝ) := hcard_direct
    · -- Case H / 6 < j ≤ 2H: witness r = ⌈H / j⌉, k = 2r, h = j * r gives N_H(j) ≥ 1 ≥ H² / (36 j²)
      have hbig : H < 6 * j := by omega
      let r := (H + j - 1) / j
      have hr_lo : H ≤ j * r := by
        have hq : H + j - 1 ≤ j * r + (j - 1) := by
          have hd := Nat.div_add_mod (H + j - 1) j
          have hm := Nat.mod_lt (H + j - 1) (by omega : 0 < j)
          dsimp only [r]; omega
        omega
      have hr_hi : j * r ≤ 2 * H := by
        have h1 : r * j ≤ H + j - 1 := Nat.div_mul_le_self _ _
        have hj_le : j ≤ H ∨ H < j := le_or_gt j H
        rcases hj_le with h | h
        · have : j * r = r * j := mul_comm j r; omega
        · have hr1 : r = 1 := by
            have hle : H + j - 1 < 2 * j := by omega
            have hge : j ≤ H + j - 1 := by omega
            have := Nat.div_lt_of_lt_mul (by linarith : H + j - 1 < j * 2)
            have := Nat.div_pos hge hj1
            omega
          rw [hr1, mul_one]; exact hj2
      have hmem : (j * r, 2 * r) ∈ nhPairs H j := by
        have hr_pos : 0 < r := by
          rcases hr_eq : r with _ | n
          · rw [hr_eq, mul_zero] at hr_lo; omega
          · exact Nat.succ_pos n
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨j * r, 2 * r⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; nlinarith⟩⟩, rfl⟩, ?_⟩
        rw [show 2 * (j * r) = (2 * r) * j by ring, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * r)]
      have hpos1 : (1 : ℝ) ≤ (nhCount H j : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨(j * r, 2 * r), hmem⟩
      have hHR : (H : ℝ) ≤ 6 * (j : ℝ) := by exact_mod_cast hbig.le
      have hle1 : (H : ℝ) ^ 2 / (36 * (j : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith

/-- **Two-sided unconditional dyadic-shell Farey energy equivalence:**
`I(2H) / (72 π²) ≤ (1 / H²) ∑_{h=H}^{2H} E(h) ≤ 4 * I(4H)` for all `H ≥ 1`. -/
theorem farey_dyadic_sampling_bounds {H : ℕ} (hH : 1 ≤ H) :
    cumScaleI (2 * H) / (72 * Real.pi ^ 2) ≤ dyadicFareyE H ∧
      dyadicFareyE H ≤ 4 * cumScaleI (4 * H) := by
  have hrew := sum_fareyE_eq_nhCount hH
  have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  constructor
  · unfold dyadicFareyE cumScaleI
    rw [hrew]
    have hsub : (∑ j ∈ Finset.Icc 1 (2 * H), scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) / (72 * Real.pi ^ 2) =
        ∑ j ∈ Finset.Icc 1 (2 * H), scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ)))) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub]
    have hlow_sum :
        (∑ j ∈ Finset.Icc 1 (2 * H), scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ))))) ≤
        (1 / (H : ℝ) ^ 2) * ((1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 (4 * H), scaleC j ^ 2 *
          ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := by
      have hterm : ∀ j ∈ Finset.Icc 1 (2 * H),
          scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ)))) ≤
          (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 *
            ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := fun j hj => by
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have hJ_lo : (6 / Real.pi ^ 2) * (nhCount H j : ℝ) ≤
            ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2 := by
          calc (6 / Real.pi ^ 2) * (nhCount H j : ℝ)
              = ∑ _p ∈ nhPairs H j, (6 / Real.pi ^ 2) := by unfold nhCount; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun p hp => ?_
                rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
                rcases Finset.mem_image.mp hpP with ⟨x, hx, rfl⟩
                have hk1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).2).1
                have hlo := jordanTotient2_lower_bound hk1
                exact (le_div_iff₀ (by positivity : (0 : ℝ) < (x.2 : ℝ) ^ 2)).mpr hlo
        have hN_lo := nhCount_ge hH hj1 hj2
        have hj_inv : 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤ 1 / (j : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        calc scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ))))
            ≤ scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * (j : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [show 1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) =
                    (1 / (72 * Real.pi ^ 2)) * (1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) by ring,
                    show 1 / (72 * Real.pi ^ 2 * (j : ℝ) ^ 2) =
                    (1 / (72 * Real.pi ^ 2)) * (1 / (j : ℝ) ^ 2) by ring]
                exact mul_le_mul_of_nonneg_left hj_inv (by positivity)
          _ = (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * ((6 / Real.pi ^ 2) * ((H : ℝ) ^ 2 / (36 * (j : ℝ) ^ 2)))) := by
                field_simp [hH2_pos.ne', Real.pi_ne_zero]; ring
          _ ≤ (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * ((6 / Real.pi ^ 2) * (nhCount H j : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hN_lo (by positivity)) (sq_nonneg _)) (by positivity)
          _ ≤ (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_lo (sq_nonneg _)) (by positivity)
      calc (∑ j ∈ Finset.Icc 1 (2 * H), scaleC j ^ 2 * (1 / (72 * Real.pi ^ 2 * ((j : ℝ) * ((j + 1 : ℕ) : ℝ)))))
          ≤ ∑ j ∈ Finset.Icc 1 (2 * H), (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 *
              ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.Icc 1 (4 * H), (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 *
              ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
                (Finset.sum_nonneg fun p hp => by
                  rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
                  rcases Finset.mem_image.mp hpP with ⟨x, hx, rfl⟩
                  exact div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).2).1)
                    (sq_nonneg _)))
        _ = (1 / (H : ℝ) ^ 2) * ((1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 (4 * H), scaleC j ^ 2 *
              ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]; ring
    exact hlow_sum
  · unfold dyadicFareyE cumScaleI
    rw [hrew]
    rw [show (1 / (H : ℝ) ^ 2) * ((1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 (4 * H), scaleC j ^ 2 *
        ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (4 * H), (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 *
          ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hJ_hi : (∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2) ≤ (nhCount H j : ℝ) := by
      calc (∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2)
          ≤ ∑ _p ∈ nhPairs H j, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
              rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
              rcases Finset.mem_image.mp hpP with ⟨x, hx, rfl⟩
              have hk1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).2).1
              exact (div_le_one (by positivity : (0 : ℝ) < (x.2 : ℝ) ^ 2)).mpr (jordanTotient2_le_sq hk1)
        _ = (nhCount H j : ℝ) := by unfold nhCount; simp
    have hN_hi := nhCount_le hH hj1 hj2
    have hfrac : 2 / (j : ℝ) ^ 2 ≤ 4 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    calc (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * ∑ p ∈ nhPairs H j, jordanTotient2 p.2 / (p.2 : ℝ) ^ 2)
        ≤ (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * (nhCount H j : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_hi (sq_nonneg _)) (by positivity)
      _ ≤ (1 / (12 * (H : ℝ) ^ 2)) * (scaleC j ^ 2 * (24 * (H : ℝ) ^ 2 / (j : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_hi (sq_nonneg _)) (by positivity)
      _ = scaleC j ^ 2 * (2 / (j : ℝ) ^ 2) := by field_simp [hH2_pos.ne']; ring
      _ ≤ scaleC j ^ 2 * (4 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = 4 * (scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by ring

end CasuCasu.FareyDyadicSampling
