import Mathlib
import A11CoprimeReduction
import SquarefreeDensityBounds
import BaselSpectralEnergy

/-!
# B15UnsignedCounterexample — Positive-Band Obstruction to Unsigned Power Saving

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction` + `SquarefreeDensityBounds`
+ `BaselSpectralEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `sorry`, zero extra axioms).

Proves:
1. `bandIX X`: integer band `[⌈(11/10) √X⌉₊, ⌊(6/5) √X⌋₊]`.
2. `elemKStar_eq_one_on_bandIX`: `elemKStar (d * e / X) = 1` for all `d, e ∈ bandIX X`, `X ≥ 1`.
3. `signed_bandIX_sum_eq_sq` and `unsigned_bandIX_sum_eq_sq`: exact square factorizations.
4. `unsigned_bandIX_liminf_pos`: the unsigned band sum is eventually `≥ 1 / (4 π⁴) - η` for
   every `η > 0`, using `SquarefreeDensityBounds.squarefree_count_approx` (backed anti-circularly
   by `BaselSpectralEnergy.basel_zeta_two`).
5. `unsigned_bandIX_floor_eq_zeta_two`: identifies `1 / (4 π⁴) = 1 / (144 * (ζ(2).re)²)` via
   `BaselSpectralEnergy.basel_zeta_two`.
6. `not_unsigned_power_saving`: refutes any bound `≤ C * X ^ (-1 / 2 + ε)` with `ε < 1 / 2`
   on the unsigned band sum.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real Filter

set_option autoImplicit false

namespace CasuCasu.B15UnsignedCounterexample

open CasuCasu.EnergyToA11 CasuCasu.A11CoprimeReduction
open CasuCasu.SquarefreeDensityBounds CasuCasu.BaselSpectralEnergy
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge

/-- Positive-plateau test band `I_X = [⌈(11/10) √X⌉₊, ⌊(6/5) √X⌋₊]`. -/
noncomputable def bandIX (X : ℝ) : Finset ℕ :=
  Finset.Icc ⌈(11 / 10 : ℝ) * Real.sqrt X⌉₊ ⌊(6 / 5 : ℝ) * Real.sqrt X⌋₊

/-- On `bandIX X × bandIX X` (for `X ≥ 1`), the kernel is identically `1` since
`121/100 ≤ d * e / X ≤ 36/25`, strictly inside `[6/5, 3/2)`. -/
theorem elemKStar_eq_one_on_bandIX {X : ℝ} (hX : 1 ≤ X) {d e : ℕ}
    (hd : d ∈ bandIX X) (he : e ∈ bandIX X) :
    elemKStar ((d : ℝ) * (e : ℝ) / X) = 1 := by
  have hX_pos : 0 < X := by linarith
  have hsqX_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hd_lo : (11 / 10 : ℝ) * Real.sqrt X ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hd).1)
  have hd_hi : (d : ℝ) ≤ (6 / 5 : ℝ) * Real.sqrt X :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
  have he_lo : (11 / 10 : ℝ) * Real.sqrt X ≤ (e : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp he).1)
  have he_hi : (e : ℝ) ≤ (6 / 5 : ℝ) * Real.sqrt X :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp he).2).trans (Nat.floor_le (by positivity))
  have hmul_lo : (6 / 5 : ℝ) * X ≤ (d : ℝ) * (e : ℝ) := by
    calc (6 / 5 : ℝ) * X ≤ (121 / 100 : ℝ) * X := by linarith
      _ = ((11 / 10 : ℝ) * Real.sqrt X) * ((11 / 10 : ℝ) * Real.sqrt X) := by
          rw [show ((11 / 10 : ℝ) * Real.sqrt X) * ((11 / 10 : ℝ) * Real.sqrt X) =
            (121 / 100 : ℝ) * (Real.sqrt X * Real.sqrt X) by ring, Real.mul_self_sqrt hX_pos.le]
      _ ≤ (d : ℝ) * (e : ℝ) :=
          mul_le_mul hd_lo he_lo (by positivity) (by linarith)
  have hmul_hi : (d : ℝ) * (e : ℝ) < (3 / 2 : ℝ) * X := by
    calc (d : ℝ) * (e : ℝ)
        ≤ ((6 / 5 : ℝ) * Real.sqrt X) * ((6 / 5 : ℝ) * Real.sqrt X) :=
          mul_le_mul hd_hi he_hi (by positivity) (by positivity)
      _ = (36 / 25 : ℝ) * X := by
          rw [show ((6 / 5 : ℝ) * Real.sqrt X) * ((6 / 5 : ℝ) * Real.sqrt X) =
            (36 / 25 : ℝ) * (Real.sqrt X * Real.sqrt X) by ring, Real.mul_self_sqrt hX_pos.le]
      _ < (3 / 2 : ℝ) * X := by linarith
  exact elemKStar_eq_one_of_pos_band
    ((le_div_iff₀ hX_pos).mpr hmul_lo)
    ((div_lt_iff₀ hX_pos).mpr hmul_hi)

/-- Exact square factorization of the signed Vaughan sum on `bandIX X × bandIX X`. -/
theorem signed_bandIX_sum_eq_sq {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
      ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) * elemKStar ((d : ℝ) * (e : ℝ) / X) =
    (∑ d ∈ bandIX X, (μ d : ℝ) / (d : ℝ)) ^ 2 := by
  calc ∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
        ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) * elemKStar ((d : ℝ) * (e : ℝ) / X)
      = ∑ d ∈ bandIX X, ∑ e ∈ bandIX X, ((μ d : ℝ) / (d : ℝ)) * ((μ e : ℝ) / (e : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        rw [elemKStar_eq_one_on_bandIX hX hd he, mul_one]; ring
    _ = (∑ d ∈ bandIX X, (μ d : ℝ) / (d : ℝ)) * (∑ e ∈ bandIX X, (μ e : ℝ) / (e : ℝ)) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = (∑ d ∈ bandIX X, (μ d : ℝ) / (d : ℝ)) ^ 2 := (sq _).symm

/-- Exact square factorization of the unsigned sum on `bandIX X × bandIX X`. -/
theorem unsigned_bandIX_sum_eq_sq {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
      ((μ d : ℝ) ^ 2 * (μ e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) * elemKStar ((d : ℝ) * (e : ℝ) / X) =
    (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 := by
  calc ∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
        ((μ d : ℝ) ^ 2 * (μ e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) *
          elemKStar ((d : ℝ) * (e : ℝ) / X)
      = ∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
          ((μ d : ℝ) ^ 2 / (d : ℝ)) * ((μ e : ℝ) ^ 2 / (e : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        rw [elemKStar_eq_one_on_bandIX hX hd he, mul_one]; ring
    _ = (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) *
          (∑ e ∈ bandIX X, (μ e : ℝ) ^ 2 / (e : ℝ)) :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ = (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 := (sq _).symm

/-- Anti-circular identification of the asymptotic floor via `BaselSpectralEnergy.basel_zeta_two`. -/
theorem unsigned_bandIX_floor_eq_zeta_two :
    1 / (4 * Real.pi ^ 4) = 1 / (144 * ((riemannZeta (2 : ℂ)).re) ^ 2) := by
  rw [basel_zeta_two, Complex.ofReal_re]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Strict asymptotic positivity of the squared unsigned squarefree harmonic sum on `bandIX X`:
for every `η > 0`, eventually `1 / (4 * π⁴) - η ≤ (∑_{d ∈ bandIX X} μ(d)² / d)²`. -/
theorem unsigned_bandIX_liminf_pos :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in Filter.atTop,
      1 / (4 * Real.pi ^ 4) - η ≤ (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 := by
  intro η hη
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set c₀ : ℝ := 1 / (2 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set δ : ℝ := min (c₀ / 2) (η / (2 * c₀))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ c₀ / 2 := min_le_left _ _
  have hδ_η : 2 * c₀ * δ ≤ η := by
    have h1 : δ ≤ η / (2 * c₀) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * c₀)
    field_simp [hc₀_pos.ne'] at this
    linarith
  set X₀ : ℝ := max 400 ((11 / δ) ^ 4)
  refine Filter.eventually_atTop.mpr ⟨X₀, fun X hX => ?_⟩
  have hX400 : 400 ≤ X := (le_max_left _ _).trans hX
  have hX_thr : (11 / δ) ^ 4 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  set sX : ℝ := Real.sqrt X with hsX_def
  have hsX_ge : 20 ≤ sX := by
    calc (20 : ℝ) = Real.sqrt (20 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hsX_pos : 0 < sX := by linarith
  set qX : ℝ := Real.sqrt sX with hqX_def
  have hqX_pos : 0 < qX := Real.sqrt_pos.mpr hsX_pos
  have hqX_ge : 11 / δ ≤ qX := by
    have hsq1 : (11 / δ) ^ 2 ≤ sX := by
      calc (11 / δ) ^ 2 = Real.sqrt (((11 / δ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt ((11 / δ) ^ 4) := by congr 1; ring
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_thr
    calc 11 / δ = Real.sqrt ((11 / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt sX := Real.sqrt_le_sqrt hsq1
  have hqX_le_sX : qX ≤ sX := by
    calc qX ≤ Real.sqrt (sX ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hsX_ge])
      _ = sX := Real.sqrt_sq hsX_pos.le
  set L : ℕ := ⌈(11 / 10 : ℝ) * sX⌉₊ with hL_def
  set U : ℕ := ⌊(6 / 5 : ℝ) * sX⌋₊ with hU_def
  have hband_eq : bandIX X = Finset.Icc L U := by
    simp only [bandIX, ← hsX_def, ← hL_def, ← hU_def]
  have hL_ge : 22 ≤ L := by
    have : (22 : ℝ) ≤ (L : ℝ) := le_trans (by linarith only [hsX_ge]) (Nat.le_ceil ((11 / 10 : ℝ) * sX))
    exact_mod_cast this
  have hU_ge_L : L ≤ U := by
    have hL_lt : (L : ℝ) < (11 / 10 : ℝ) * sX + 1 := Nat.ceil_lt_add_one (by positivity)
    have hU_gt : (6 / 5 : ℝ) * sX - 1 < (U : ℝ) := by
      have := Nat.lt_floor_add_one ((6 / 5 : ℝ) * sX); linarith only [this]
    have : (L : ℝ) ≤ (U : ℝ) := by linarith only [hsX_ge, hL_lt, hU_gt]
    exact_mod_cast this
  have hL1_pos : 1 ≤ L - 1 := by omega
  have hU_pos : 1 ≤ U := by omega
  rw [hband_eq]
  have hsplit : Finset.Icc 1 U = Finset.Icc 1 (L - 1) ∪ Finset.Icc L U := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (L - 1)) (Finset.Icc L U) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hcount_eq : ∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2 =
      (∑ n ∈ Finset.Icc 1 U, (μ n : ℝ) ^ 2) - (∑ n ∈ Finset.Icc 1 (L - 1), (μ n : ℝ) ^ 2) := by
    have := Finset.sum_union hdisj (f := fun n => (μ n : ℝ) ^ 2)
    rw [← hsplit] at this; linarith only [this]
  have hU_app := (abs_le.mp (squarefree_count_approx hU_pos)).1
  have hL_app := (abs_le.mp (squarefree_count_approx hL1_pos)).2
  have hU_lo : (6 / 5 : ℝ) * sX - 1 ≤ (U : ℝ) := by
    have := Nat.lt_floor_add_one ((6 / 5 : ℝ) * sX); linarith only [this]
  have hU_hi : (U : ℝ) ≤ (6 / 5 : ℝ) * sX := Nat.floor_le (by positivity)
  have hL1_hi : ((L - 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * sX := by
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ L)
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (11 / 10 : ℝ) * sX)
    linarith only [hcast, hlt]
  have hsqU_le : Real.sqrt (U : ℝ) ≤ 2 * qX := by
    calc Real.sqrt (U : ℝ) ≤ Real.sqrt (4 * sX) := Real.sqrt_le_sqrt (by linarith only [hU_hi, hsX_pos])
      _ = Real.sqrt 4 * qX := Real.sqrt_mul (by norm_num) sX
      _ = 2 * qX := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqL_le : Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ 2 * qX := by
    calc Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * sX) := Real.sqrt_le_sqrt (by linarith only [hL1_hi, hsX_pos])
      _ = Real.sqrt 4 * qX := Real.sqrt_mul (by norm_num) sX
      _ = 2 * qX := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcount_lo : (6 / Real.pi ^ 2) * ((1 / 10 : ℝ) * sX - 1) - 12 * qX ≤
      ∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2 := by
    rw [hcount_eq]
    have hdiff : (1 / 10 : ℝ) * sX - 1 ≤ (U : ℝ) - ((L - 1 : ℕ) : ℝ) := by
      linarith only [hU_lo, hL1_hi]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 6 / Real.pi ^ 2)
    linarith only [hU_app, hL_app, hsqU_le, hsqL_le, hmul]
  have hharm_lo : (5 / (6 * sX)) * (∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2) ≤
      ∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2 / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have h1 : L ≤ d := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : 0 < d)
    have hd_hi : (d : ℝ) ≤ (6 / 5 : ℝ) * sX :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hU_hi
    have hinv : 5 / (6 * sX) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith only [hd_hi]
    calc (5 / (6 * sX)) * (μ d : ℝ) ^ 2
        ≤ (1 / (d : ℝ)) * (μ d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = (μ d : ℝ) ^ 2 / (d : ℝ) := by ring
  have herr : 5 / (Real.pi ^ 2 * sX) + 10 / qX ≤ δ := by
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi_gt]
    have h1 : 5 / (Real.pi ^ 2 * sX) ≤ 1 / qX := by
      rw [div_le_div_iff₀ (by positivity) hqX_pos]
      nlinarith only [hpi_sq, hqX_le_sX, hqX_pos]
    have h2 : 11 / qX ≤ δ := by
      rw [div_le_iff₀ hqX_pos]
      have := (div_le_iff₀ hδ_pos).mp hqX_ge
      linarith only [this]
    have hadd : 1 / qX + 10 / qX = 11 / qX := by ring
    linarith only [h1, h2, hadd]
  have hsum_lo : c₀ - δ ≤ ∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2 / (d : ℝ) := by
    have hmul_eq : (5 / (6 * sX)) * ((6 / Real.pi ^ 2) * ((1 / 10 : ℝ) * sX - 1) - 12 * qX) =
        c₀ - (5 / (Real.pi ^ 2 * sX) + 10 / qX) := by
      have hsq : qX * qX = sX := Real.mul_self_sqrt hsX_pos.le
      have hterm1 : (5 / (6 * sX)) * ((6 / Real.pi ^ 2) * ((1 / 10 : ℝ) * sX)) = c₀ := by
        dsimp only [c₀]; field_simp [hpi_pos.ne', hsX_pos.ne']; ring
      have hterm2 : (5 / (6 * sX)) * (6 / Real.pi ^ 2) = 5 / (Real.pi ^ 2 * sX) := by
        field_simp [hpi_pos.ne', hsX_pos.ne']
      have hterm3 : (5 / (6 * sX)) * (12 * qX) = 10 / qX := by
        rw [← hsq]; field_simp [hqX_pos.ne']; ring
      linarith only [hterm1, hterm2, hterm3]
    have hmul_le := mul_le_mul_of_nonneg_left hcount_lo (by positivity : 0 ≤ 5 / (6 * sX))
    linarith only [hmul_le, hmul_eq, herr, hharm_lo]
  have hc₀_sq : c₀ ^ 2 = 1 / (4 * Real.pi ^ 4) := by
    dsimp only [c₀]; field_simp [hpi_pos.ne']; ring
  have hc₀_sub_nn : 0 ≤ c₀ - δ := by linarith only [hδ_le_half, hc₀_pos]
  calc 1 / (4 * Real.pi ^ 4) - η
      ≤ c₀ ^ 2 - 2 * c₀ * δ := by linarith only [hc₀_sq, hδ_η]
    _ ≤ (c₀ - δ) ^ 2 := by nlinarith only [hδ_pos]
    _ ≤ (∑ d ∈ Finset.Icc L U, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hc₀_sub_nn hsum_lo 2

/-- **No unsigned power saving (B15.18):** for every `ε < 1 / 2`, the unsigned bilinear sum
on `bandIX X × bandIX X` cannot satisfy a bound `≤ C * X ^ (-1 / 2 + ε)` uniformly for `X ≥ 2`. -/
theorem not_unsigned_power_saving {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      (∑ d ∈ bandIX X, ∑ e ∈ bandIX X,
        ((μ d : ℝ) ^ 2 * (μ e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) *
          elemKStar ((d : ℝ) * (e : ℝ) / X)) ≤
        C * X ^ (-1 / 2 + ε) := by
  rintro ⟨C, hC, hbd⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set η : ℝ := 1 / (8 * Real.pi ^ 4)
  have hη_pos : 0 < η := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (unsigned_bandIX_liminf_pos η hη_pos)
  set α : ℝ := 1 / 2 - ε
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  set T : ℝ := (C + 1) / η
  have hT_pos : 0 < T := by positivity
  set X : ℝ := max (max 2 X₀) (T ^ (1 / α) + 1)
  have hX2 : 2 ≤ X := (le_max_left 2 X₀).trans (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := (le_max_right 2 X₀).trans (le_max_left _ _)
  have hX_pos : 0 < X := by linarith
  have hX_gt : T ^ (1 / α) < X := by
    have := le_max_right (max 2 X₀) (T ^ (1 / α) + 1); linarith
  have hXα_gt : T < X ^ α := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hT_pos.le _) hX_gt hα_pos
    rwa [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
  have hlow : η ≤ (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 := by
    have := hX₀ X hXX₀
    have heq : 1 / (4 * Real.pi ^ 4) - η = η := by dsimp only [η]; ring
    linarith
  have hup : (∑ d ∈ bandIX X, (μ d : ℝ) ^ 2 / (d : ℝ)) ^ 2 ≤ C * X ^ (-α) := by
    have h1 := hbd X hX2
    rw [unsigned_bandIX_sum_eq_sq (by linarith)] at h1
    simpa [show (-1 / 2 + ε : ℝ) = -α by dsimp only [α]; ring] using h1
  have hlt : C * X ^ (-α) < η := by
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv]
    have hXα_pos : 0 < X ^ α := Real.rpow_pos_of_pos hX_pos α
    rw [div_lt_iff₀ hXα_pos]
    have hmul : C + 1 < η * X ^ α := by
      have := mul_lt_mul_of_pos_left hXα_gt hη_pos
      dsimp only [T] at this
      field_simp [hη_pos.ne'] at this
      linarith
    linarith
  linarith

end CasuCasu.B15UnsignedCounterexample
