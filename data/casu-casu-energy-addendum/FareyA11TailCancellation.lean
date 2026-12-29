import Mathlib
import FareyA11Transfer

/-!
# FareyA11TailCancellation — Signed Tail Swap, Mertens-Hypothesis Cancellation & Reduced Cutoff

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11Transfer`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms;
note: the Mertens-error-driven cancellation theorems take the classical de la Vallée Poussin
Mertens bound `hM : ∀ y ≥ 1, |∑_{m ≤ y} μ(m)| ≤ C_M * y * exp (-c * sqrt (log y))` explicitly
as a theorem parameter since Mathlib `56a00585` does not yet include it; zero axioms added).

Proves:
- Exact finite sum swap:
  `fareyA11Tail K X = ∑_{n ≤ ⌊eC*X/K⌋₊} (f(n)/n) * ∑_{K < k ≤ ⌊eC*X/n⌋₊} (μ(k)/k²) * W_*(k*n/X)`.
- Exact Abel summation bound on any Möbius inverse-square box `∑_{u < k ≤ v} μ(k)/k²` from `hM`:
  `|∑_{u < k ≤ v} μ(k)/k²| ≤ 4 * C_M * exp (-c * sqrt (log u)) / u` for `1 ≤ u ≤ v`.
- Inner window cancellation bound with `L_n = max K (eA * X / n)`.
- Full tail cancellation `|R_K(X)| ≤ C' * exp (-c * sqrt (log (max 1 (K / 2)))) / K`.
- Reduced cutoff decomposition with `K_X = ⌊√X * exp (-a * sqrt (log X))⌋₊` (`0 < a < c`):
  `|T_*(X) - ∑_{k ≤ K_X} (μ(k)/k²) T_f(X/k)| ≤ C'' / √X`.

**Honesty note:** This provides a genuine saving in the tail cutoff (`e^{-a√(log X)}` below `√X`),
not a fixed power saving and not a bound on the remaining short signed sum (incl. `k = 1`).
Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.FareyA11TailCancellation

open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open RH.A11.Elem
open RH.A11.Dirichlet

/-- Classical Mertens prefix-sum bound (explicit theorem hypothesis; zero axioms added). -/
def MertensExpBound (C_M c : ℝ) : Prop :=
  0 ≤ C_M ∧ 0 < c ∧ ∀ y : ℝ, 1 ≤ y →
    |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ C_M * y * Real.exp (-c * Real.sqrt (Real.log y))

/-- Exact finite swap of the tail sum `R_K(X)`. -/
theorem fareyA11Tail_swap {K : ℕ} {X : ℝ} (hK : 1 ≤ K) (hX : 0 < X) :
    fareyA11Tail K X =
      ∑ n ∈ Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊, (fareyF n / (n : ℝ)) *
        ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X) := by
  unfold fareyA11Tail
  have hlhs :
      (∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) =
      ∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ∑ n ∈ Finset.Icc 1 ⌊eC * X / (k : ℝ)⌋₊,
        (fareyF n / (n : ℝ)) * (((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hXk : 0 < X / (k : ℝ) := div_pos hX (by positivity)
    rw [elemTf_eq_finset_sum hXk, Finset.mul_sum]
    have hfl : ⌊eC * (X / (k : ℝ))⌋₊ = ⌊eC * X / (k : ℝ)⌋₊ := by
      congr 1; ring
    rw [hfl]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : (n : ℝ) / (X / (k : ℝ)) = ((k * n : ℕ) : ℝ) / X := by
      push_cast; field_simp [hX.ne', (by positivity : (k : ℝ) ≠ 0)]
    rw [harg]; ring
  rw [hlhs]
  have hrhs :
      (∑ n ∈ Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊, (fareyF n / (n : ℝ)) *
        ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)) =
      ∑ n ∈ Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊, ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊,
        (fareyF n / (n : ℝ)) * (((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)) :=
    Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hlhs_s : (∑ k ∈ Finset.Ioc K ⌊eC * X⌋₊, ∑ n ∈ Finset.Icc 1 ⌊eC * X / (k : ℝ)⌋₊,
        (fareyF n / (n : ℝ)) * (((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X))) =
      ∑ x ∈ (Finset.Ioc K ⌊eC * X⌋₊).sigma (fun k => Finset.Icc 1 ⌊eC * X / (k : ℝ)⌋₊),
        (fareyF x.2 / (x.2 : ℝ)) * (((μ x.1 : ℝ) / (x.1 : ℝ) ^ 2) * elemW (((x.1 * x.2 : ℕ) : ℝ) / X)) :=
    (Finset.sum_sigma (s := Finset.Ioc K ⌊eC * X⌋₊) (t := fun k : ℕ => Finset.Icc 1 ⌊eC * X / (k : ℝ)⌋₊)
      (f := fun x : (k : ℕ) × ℕ =>
        (fareyF x.2 / (x.2 : ℝ)) * (((μ x.1 : ℝ) / (x.1 : ℝ) ^ 2) * elemW (((x.1 * x.2 : ℕ) : ℝ) / X)))).symm
  have hrhs_s : (∑ n ∈ Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊, ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊,
        (fareyF n / (n : ℝ)) * (((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X))) =
      ∑ y ∈ (Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊).sigma (fun n => Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊),
        (fareyF y.1 / (y.1 : ℝ)) * (((μ y.2 : ℝ) / (y.2 : ℝ) ^ 2) * elemW (((y.2 * y.1 : ℕ) : ℝ) / X)) :=
    (Finset.sum_sigma (s := Finset.Icc 1 ⌊eC * X / (K : ℝ)⌋₊) (t := fun n : ℕ => Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊)
      (f := fun y : (n : ℕ) × ℕ =>
        (fareyF y.1 / (y.1 : ℝ)) * (((μ y.2 : ℝ) / (y.2 : ℝ) ^ 2) * elemW (((y.2 * y.1 : ℕ) : ℝ) / X)))).symm
  rw [hrhs, hlhs_s, hrhs_s]
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun y => ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hk, hn⟩
    rcases Finset.mem_Ioc.mp hk with ⟨hkK, hkX⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnXk⟩
    have hk_pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < K) hkK.le)
    have hn_pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hn1
    have hkn_le : (x.1 : ℝ) * (x.2 : ℝ) ≤ eC * X := by
      exact (le_div_iff₀ hk_pos).mp (le_trans (Nat.cast_le.mpr hnXk) (Nat.floor_le (div_nonneg (mul_nonneg eC_pos.le hX.le) hk_pos.le))) |> fun h => by linarith
    have hn_bd : x.2 ≤ ⌊eC * X / (K : ℝ)⌋₊ := Nat.le_floor <|
      (le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).mpr <| by
        have hK_le : (K : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hkK.le
        nlinarith
    have hk_bd : x.1 ≤ ⌊eC * X / (x.2 : ℝ)⌋₊ := Nat.le_floor <|
      (le_div_iff₀ hn_pos).mpr hkn_le
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_bd⟩, Finset.mem_Ioc.mpr ⟨hkK, hk_bd⟩⟩
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hn, hk⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, _⟩
    rcases Finset.mem_Ioc.mp hk with ⟨hkK, hkXn⟩
    have hn_pos : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast hn1
    have hk_pos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < K) hkK.le)
    have hkn_le : (y.2 : ℝ) * (y.1 : ℝ) ≤ eC * X :=
      (le_div_iff₀ hn_pos).mp (le_trans (Nat.cast_le.mpr hkXn) (Nat.floor_le (div_nonneg (mul_nonneg eC_pos.le hX.le) hn_pos.le)))
    have hk_bd : y.2 ≤ ⌊eC * X⌋₊ := Nat.le_floor <| by
      have : (1 : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hn_bd : y.1 ≤ ⌊eC * X / (y.2 : ℝ)⌋₊ := Nat.le_floor <|
      (le_div_iff₀ hk_pos).mpr (by linarith)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hkK, hk_bd⟩, Finset.mem_Icc.mpr ⟨hn1, hn_bd⟩⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- Exact discrete Abel summation bound for `∑_{u < k ≤ v} μ(k) / k²` from `MertensExpBound`. -/
theorem moebius_inv_sq_Ioc_bound {C_M c : ℝ} (hM : MertensExpBound C_M c) {u v : ℕ} (hu : 1 ≤ u) :
    |∑ k ∈ Finset.Ioc u v, (μ k : ℝ) / (k : ℝ) ^ 2| ≤
      4 * C_M * Real.exp (-c * Real.sqrt (Real.log (u : ℝ))) / (u : ℝ) := by
  rcases hM with ⟨hCM, hc, hbound⟩
  let M : ℕ → ℝ := fun m => ∑ j ∈ Finset.Icc 1 m, (μ j : ℝ)
  set D : ℝ := Real.exp (-c * Real.sqrt (Real.log (u : ℝ)))
  have hD_nn : 0 ≤ D := (Real.exp_pos _).le
  have hM_le : ∀ m : ℕ, u ≤ m → |M m| ≤ C_M * (m : ℝ) * D := fun m hm => by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hu hm)
    have h1 := hbound (m : ℝ) hm1
    have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
    rw [hfl] at h1
    have hlog : Real.log (u : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hm)
    have hexp : Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) ≤ D :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  by_cases huv : u ≤ v
  · have hsbp : ∀ w : ℕ, u ≤ w →
        (∑ k ∈ Finset.Ioc u w, (μ k : ℝ) / (k : ℝ) ^ 2) =
        M w / (w : ℝ) ^ 2 - M u / (u : ℝ) ^ 2 +
          ∑ k ∈ Finset.Ico u w, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro w hw
      induction w, hw using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsp1 : Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hsp2 : Finset.Ico u (m + 1) = insert m (Finset.Ico u m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hmu : (μ (m + 1) : ℝ) = M (m + 1) - M m := by
          dsimp only [M]
          have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]; ring
        rw [hsp1, Finset.sum_insert (by simp), ih, hsp2, Finset.sum_insert (by simp), hmu]; ring
    rw [hsbp v huv]
    have ht1 : |M v / (v : ℝ) ^ 2| ≤ C_M * D / (v : ℝ) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (v : ℝ))]
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < u) huv)
      exact (div_le_div_of_nonneg_right (hM_le v huv) (sq_nonneg _)).trans_eq (by field_simp [hv_pos.ne'])
    have ht2 : |M u / (u : ℝ) ^ 2| ≤ C_M * D / (u : ℝ) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (u : ℝ))]
      have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
      exact (div_le_div_of_nonneg_right (hM_le u le_rfl) (sq_nonneg _)).trans_eq (by field_simp [hu_pos.ne'])
    have ht3 : |∑ k ∈ Finset.Ico u v, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| ≤
        2 * C_M * D / (u : ℝ) := by
      calc |∑ k ∈ Finset.Ico u v, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)|
          ≤ ∑ k ∈ Finset.Ico u v, |M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico u v, (2 * C_M * D) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hku : u ≤ k := (Finset.mem_Ico.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < u) hku)
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hdiff_nn : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            have hdiff_le : (k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
                2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              have hl : (k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
                  (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
              have hr : 2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
                  (2 * (k : ℝ) + 2) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
              rw [hl, hr]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            calc |M k| * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
                ≤ (C_M * (k : ℝ) * D) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hM_le k hku) hdiff_nn
              _ = (C_M * D) * ((k : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by ring
              _ ≤ (C_M * D) * (2 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hCM hD_nn)
              _ = (2 * C_M * D) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by ring
        _ = (2 * C_M * D) * ∑ k ∈ Finset.Ico u v, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * C_M * D) * (1 / (u : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have heq : ∀ w : ℕ, u ≤ w →
                (∑ k ∈ Finset.Ico u w, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) =
                1 / (u : ℝ) - 1 / (w : ℝ) := fun w hw => by
              induction w, hw using Nat.le_induction with
              | base => simp
              | succ r hr ihr =>
                rw [Finset.sum_Ico_succ_top hr, ihr]; ring
            rw [heq v huv]; linarith [show (0 : ℝ) ≤ 1 / (v : ℝ) by positivity]
        _ = 2 * C_M * D / (u : ℝ) := by ring
    have hv_le_u : C_M * D / (v : ℝ) ≤ C_M * D / (u : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hCM hD_nn) (by positivity) (by exact_mod_cast huv)
    have htri : |M v / (v : ℝ) ^ 2 - M u / (u : ℝ) ^ 2 +
        ∑ k ∈ Finset.Ico u v, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| ≤
        |M v / (v : ℝ) ^ 2| + |M u / (u : ℝ) ^ 2| +
        |∑ k ∈ Finset.Ico u v, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)| := by
      have h1 := abs_add_le (M v / (v : ℝ) ^ 2 - M u / (u : ℝ) ^ 2)
        (∑ k ∈ Finset.Ico u v, M k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2))
      have h2 := abs_sub (M v / (v : ℝ) ^ 2) (M u / (u : ℝ) ^ 2)
      linarith
    linarith [show C_M * D / (u : ℝ) + C_M * D / (u : ℝ) + 2 * C_M * D / (u : ℝ) = 4 * C_M * D / (u : ℝ) by ring]
  · have : Finset.Ioc u v = ∅ := by ext k; simp; omega
    rw [this, Finset.sum_empty, abs_zero]; positivity

/-- Inner window cancellation bound over `elemW` (two boxes `[eA, eB)` and `[eB, eC)`),
with `u_n = max K (⌈eA * X / n⌉₊ - 1)`. -/
theorem inner_moebius_window_bound {C_M c : ℝ} (hM : MertensExpBound C_M c)
    {K n : ℕ} {X : ℝ} (hK : 1 ≤ K) (hn : 1 ≤ n) (hX : 0 < X) :
    let Ln := max (K : ℝ) (eA * X / (n : ℝ) / 2)
    |∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊,
        ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)| ≤
      (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln := by
  intro Ln
  have hCM := hM.1
  have hc := hM.2.1
  have hLn_pos : 0 < Ln := lt_of_lt_of_le (by positivity : (0 : ℝ) < (K : ℝ)) (le_max_left _ _)
  have hLn_ge1 : 1 ≤ Ln := le_trans (by exact_mod_cast hK) (le_max_left _ _)
  have hD_nn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log Ln)) := (Real.exp_pos _).le
  -- Helper: bound a single box {k : K < k ≤ v, α ≤ k * n / X < β} with eA ≤ α < β ≤ eC
  have hbox : ∀ {α β : ℝ}, eA ≤ α → α < β → β ≤ eC →
      |∑ k ∈ (Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊).filter
          (fun k => α ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < β),
        (μ k : ℝ) / (k : ℝ) ^ 2| ≤
      (8 * C_M + 1) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln := by
    intro α β hα _ hβ
    set S := (Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊).filter
      (fun k => α ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < β)
    by_cases hne : S.Nonempty
    · let k₀ := S.min' hne
      let k₁ := S.max' hne
      have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
      have hk₁_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
      have hk₀_gtK : K < k₀ := (Finset.mem_Ioc.mp hk₀_mem.1).1
      have hseq : S = Finset.Ioc (k₀ - 1) k₁ := by
        ext k; simp only [Finset.mem_Ioc]
        constructor
        · intro hk
          exact ⟨by have := Finset.min'_le S k hk; omega, Finset.le_max' S k hk⟩
        · rintro ⟨hlo, hhi⟩
          have hge : k₀ ≤ k := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨lt_of_lt_of_le hk₀_gtK hge, le_trans hhi (Finset.mem_Ioc.mp hk₁_mem.1).2⟩, ?_, ?_⟩
          · have h1 : α ≤ ((k₀ * n : ℕ) : ℝ) / X := hk₀_mem.2.1
            have h2 : ((k₀ * n : ℕ) : ℝ) / X ≤ ((k * n : ℕ) : ℝ) / X :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right n hge) hX.le
            linarith
          · have h1 : ((k₁ * n : ℕ) : ℝ) / X < β := hk₁_mem.2.2
            have h2 : ((k * n : ℕ) : ℝ) / X ≤ ((k₁ * n : ℕ) : ℝ) / X :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right n hhi) hX.le
            linarith
      rw [hseq]
      set u := k₀ - 1
      have hu1 : 1 ≤ u := by omega
      have hu_ge_K : (K : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : K ≤ u)
      have hk₀_ge_eA : eA * X / (n : ℝ) ≤ (k₀ : ℝ) := by
        have h1 : eA ≤ ((k₀ * n : ℕ) : ℝ) / X := le_trans hα hk₀_mem.2.1
        rw [le_div_iff₀ hX] at h1
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        push_cast at h1; linarith
      have hu_ge_half : eA * X / (n : ℝ) / 2 ≤ (u : ℝ) := by
        have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        have h2 : (k₀ : ℝ) = (u : ℝ) + 1 := by exact_mod_cast (by omega : k₀ = u + 1)
        linarith
      have hu_ge_Ln : Ln ≤ (u : ℝ) := max_le hu_ge_K hu_ge_half
      have hlog : Real.log Ln ≤ Real.log (u : ℝ) := Real.log_le_log hLn_pos hu_ge_Ln
      have hexp : Real.exp (-c * Real.sqrt (Real.log (u : ℝ))) ≤
          Real.exp (-c * Real.sqrt (Real.log Ln)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog])
      have hbd := moebius_inv_sq_Ioc_bound hM hu1 (v := k₁)
      calc |∑ k ∈ Finset.Ioc u k₁, (μ k : ℝ) / (k : ℝ) ^ 2|
          ≤ 4 * C_M * Real.exp (-c * Real.sqrt (Real.log (u : ℝ))) / (u : ℝ) := hbd
        _ ≤ 4 * C_M * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hexp (by positivity)) hLn_pos hu_ge_Ln
        _ ≤ (8 * C_M + 1) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hD_nn) hLn_pos.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  -- Split elemW = 1_{[eA, eB)} - 1_{[eB, eC)}
  have hsplit :
      (∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊,
        ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)) =
      (∑ k ∈ (Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊).filter
          (fun k => eA ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eB),
        (μ k : ℝ) / (k : ℝ) ^ 2) -
      (∑ k ∈ (Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊).filter
          (fun k => eB ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eC),
        (μ k : ℝ) / (k : ℝ) ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold elemW
    by_cases h1 : ((k * n : ℕ) : ℝ) / X ∈ Set.Ico eA eB
    · have h2 : ((k * n : ℕ) : ℝ) / X ∉ Set.Ico eB eC := fun h => not_lt_of_ge h.1 h1.2
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero,
        Set.mem_Ico.mp h1, and_self, ↓reduceIte, mul_one]
      have hnot2 : ¬ (eB ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eC) := h2
      rw [ite_eq_right hnot2, sub_zero]
    · by_cases h2 : ((k * n : ℕ) : ℝ) / X ∈ Set.Ico eB eC
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub, mul_neg, mul_one]
        have hnot1 : ¬ (eA ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eB) := h1
        rw [ite_eq_right hnot1, ite_eq_left (Set.mem_Ico.mp h2), zero_sub]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero, mul_zero]
        have hnot1 : ¬ (eA ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eB) := h1
        have hnot2 : ¬ (eB ≤ ((k * n : ℕ) : ℝ) / X ∧ ((k * n : ℕ) : ℝ) / X < eC) := h2
        rw [ite_eq_right hnot1, ite_eq_right hnot2, sub_zero]
  rw [hsplit]
  have hb1 := hbox le_rfl elem_order.2.1 elem_order.2.2.1.le
  have hb2 := hbox elem_order.2.1.le elem_order.2.2.1 le_rfl
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (8 * C_M + 1) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln +
        (8 * C_M + 1) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln := add_le_add hb1 hb2
    _ = (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log Ln)) / Ln := by ring

/-- **Full tail cancellation bound** (conditional only on explicit `MertensExpBound`):
`|R_K(X)| ≤ 4 (16 C_M + 2) * exp (-c * sqrt (log K)) / K` for all `K ≥ 1`, `X ≥ 1`. -/
theorem fareyA11Tail_saved_bound {C_M c : ℝ} (hM : MertensExpBound C_M c)
    {K : ℕ} {X : ℝ} (hK : 1 ≤ K) (hX : 1 ≤ X) :
    |fareyA11Tail K X| ≤
      4 * (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log (K : ℝ))) / (K : ℝ) := by
  have hCM := hM.1
  have hc := hM.2.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set D : ℝ := Real.exp (-c * Real.sqrt (Real.log (K : ℝ)))
  have hD_nn : 0 ≤ D := (Real.exp_pos _).le
  set B : ℝ := (16 * C_M + 2) * D
  have hB_nn : 0 ≤ B := by positivity
  rw [fareyA11Tail_swap hK (by linarith)]
  -- Split n ∈ [1, ⌊eC*X/K⌋₊] into n ≤ N0 := ⌊eA*X/K⌋₊ and N0 < n ≤ N1 := ⌊eC*X/K⌋₊
  set N0 := ⌊eA * X / (K : ℝ)⌋₊
  set N1 := ⌊eC * X / (K : ℝ)⌋₊
  have hN0_le : N0 ≤ N1 := Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_trans elem_order.2.1.le elem_order.2.2.1.le) (by linarith)) hK_pos.le)
  have hpt : ∀ n ∈ Finset.Icc 1 N1,
      |(fareyF n / (n : ℝ)) *
        ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)| ≤
      B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hLn_geK : (K : ℝ) ≤ max (K : ℝ) (eA * X / (n : ℝ) / 2) := le_max_left _ _
    have hexp : Real.exp (-c * Real.sqrt (Real.log (max (K : ℝ) (eA * X / (n : ℝ) / 2)))) ≤ D :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt (Real.log_le_log hK_pos hLn_geK)])
    have hinner := inner_moebius_window_bound hM hK hn1 (by linarith : 0 < X)
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    calc |fareyF n| / (n : ℝ) *
          |∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)|
        ≤ (1 / (n : ℝ)) * ((16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log (max (K : ℝ) (eA * X / (n : ℝ) / 2)))) /
            max (K : ℝ) (eA * X / (n : ℝ) / 2)) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_fareyF_le_one n) (Nat.cast_nonneg n))
            hinner (abs_nonneg _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * (B / max (K : ℝ) (eA * X / (n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)) (by positivity)
      _ = B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) := by ring
  have hsum_split :
      (∑ n ∈ Finset.Icc 1 N1, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2))) =
      (∑ n ∈ Finset.Icc 1 N0, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2))) +
      (∑ n ∈ Finset.Ioc N0 N1, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2))) := by
    have hu : Finset.Icc 1 N1 = Finset.Icc 1 N0 ∪ Finset.Ioc N0 N1 := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 N0) (Finset.Ioc N0 N1) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hu, Finset.sum_union hd]
  have hlow : (∑ n ∈ Finset.Icc 1 N0, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2))) ≤ 2 * B / (K : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N0,
        B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) ≤ 2 * B / (eA * X) := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hge : eA * X / 2 ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) := by
        calc eA * X / 2 = (n : ℝ) * (eA * X / (n : ℝ) / 2) := by field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hn_pos.le
      exact (div_le_div_of_nonneg_left hB_nn (by positivity [eA_pos]) hge).trans_eq (by ring)
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 N0, (2 * B / (eA * X)) := Finset.sum_le_sum h1
      _ = (N0 : ℝ) * (2 * B / (eA * X)) := by rw [Finset.sum_const, Nat.card_Icc]; simp
      _ ≤ (eA * X / (K : ℝ)) * (2 * B / (eA * X)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity [eA_pos])) (by positivity [eA_pos])
      _ = 2 * B / (K : ℝ) := by field_simp [eA_pos.ne', (by linarith : X ≠ 0)]
  have hhigh : (∑ n ∈ Finset.Ioc N0 N1, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2))) ≤ 2 * B / (K : ℝ) := by
    by_cases h1X : (K : ℝ) ≤ eA * X
    · have h1 : ∀ n ∈ Finset.Ioc N0 N1,
          B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) ≤ B / (eA * X) := fun n hn => by
        have hn_gt : eA * X / (K : ℝ) < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1
        have hge : eA * X ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) := by
          calc eA * X = (eA * X / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos.ne']
            _ ≤ (n : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hn_gt.le hK_pos.le
            _ ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        exact div_le_div_of_nonneg_left hB_nn (by positivity [eA_pos]) hge
      have hcard : ((Finset.Ioc N0 N1).card : ℝ) ≤ 2 * eA * X / (K : ℝ) := by
        have hc : (Finset.Ioc N0 N1).card = N1 - N0 := by rw [Nat.card_Ioc]
        rw [hc, Nat.cast_sub hN0_le]
        have hN1_le : (N1 : ℝ) ≤ eC * X / (K : ℝ) := Nat.floor_le (by positivity [eC_pos])
        have hN0_gt : eA * X / (K : ℝ) - 1 < (N0 : ℝ) := by
          have := Nat.lt_floor_add_one (eA * X / (K : ℝ)); linarith
        have hsub : eC - eA = 27 / 40 := by unfold eC eA; norm_num
        have heA_val : eA = 6 / 5 := rfl
        have hge1 : 1 ≤ (6 / 5 : ℝ) * X / (K : ℝ) := by rw [← heA_val]; exact (one_le_div hK_pos).mpr h1X
        have hq : (27 : ℝ) / 40 * X / (K : ℝ) ≤ (6 : ℝ) / 5 * X / (K : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hK_pos.le
        have hdiff : (eC - eA) * X / (K : ℝ) + 1 ≤ 2 * eA * X / (K : ℝ) := by
          rw [hsub, heA_val]
          have : 2 * ((6 : ℝ) / 5) * X / (K : ℝ) = (6 / 5 : ℝ) * X / (K : ℝ) + (6 / 5 : ℝ) * X / (K : ℝ) := by ring
          linarith
        have hlin : eC * X / (K : ℝ) - eA * X / (K : ℝ) = (eC - eA) * X / (K : ℝ) := by ring
        linarith
      calc _ ≤ ∑ _n ∈ Finset.Ioc N0 N1, (B / (eA * X)) := Finset.sum_le_sum h1
        _ = ((Finset.Ioc N0 N1).card : ℝ) * (B / (eA * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * eA * X / (K : ℝ)) * (B / (eA * X)) := mul_le_mul_of_nonneg_right hcard (by positivity [eA_pos])
        _ = 2 * B / (K : ℝ) := by field_simp [eA_pos.ne', (by linarith : X ≠ 0)]
    · -- K > eA * X ⇒ N0 = 0 and eC * X / K < eC / eA = 25/16 < 2 ⇒ N1 ≤ 1!
      have hN0_zero : N0 = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hK_pos).mpr (lt_of_not_ge h1X))
      have hN1_le1 : N1 ≤ 1 := Nat.le_of_lt_succ (Nat.floor_lt (by positivity [eC_pos]) |>.mpr <| by
        have hlt : eC * X / (K : ℝ) < eC / eA := by
          have : X / (K : ℝ) < 1 / eA := by
            rw [div_lt_div_iff₀ hK_pos eA_pos]; linarith
          calc eC * X / (K : ℝ) = eC * (X / (K : ℝ)) := by ring
            _ < eC * (1 / eA) := mul_lt_mul_of_pos_left this eC_pos
            _ = eC / eA := by ring
        have hrat : eC / eA < ((1 + 1 : ℕ) : ℝ) := by unfold eC eA; norm_num
        linarith)
      have hterm : ∀ n ∈ Finset.Ioc N0 N1,
          B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) ≤ B / (K : ℝ) := fun n hn => by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          have := (Finset.mem_Ioc.mp hn).1; exact_mod_cast (by omega : 1 ≤ n)
        have hge : (K : ℝ) ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) := by
          calc (K : ℝ) = 1 * (K : ℝ) := by ring
            _ ≤ (n : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hn1 hK_pos.le
            _ ≤ (n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        exact div_le_div_of_nonneg_left hB_nn hK_pos hge
      have hcard_le1 : ((Finset.Ioc N0 N1).card : ℝ) ≤ 1 := by
        rw [Nat.card_Ioc, hN0_zero]; exact_mod_cast (by omega : N1 - 0 ≤ 1)
      calc _ ≤ ∑ _n ∈ Finset.Ioc N0 N1, (B / (K : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.Ioc N0 N1).card : ℝ) * (B / (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (B / (K : ℝ)) := mul_le_mul_of_nonneg_right hcard_le1 (by positivity)
        _ ≤ 2 * B / (K : ℝ) := by
            have : 0 ≤ B / (K : ℝ) := by positivity
            rw [one_mul, show 2 * B / (K : ℝ) = 2 * (B / (K : ℝ)) by ring]; linarith
  calc |∑ n ∈ Finset.Icc 1 N1, (fareyF n / (n : ℝ)) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)|
      ≤ ∑ n ∈ Finset.Icc 1 N1, |(fareyF n / (n : ℝ)) *
          ∑ k ∈ Finset.Ioc K ⌊eC * X / (n : ℝ)⌋₊, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemW (((k * n : ℕ) : ℝ) / X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N1, B / ((n : ℝ) * max (K : ℝ) (eA * X / (n : ℝ) / 2)) := Finset.sum_le_sum hpt
    _ = _ := hsum_split
    _ ≤ 2 * B / (K : ℝ) + 2 * B / (K : ℝ) := add_le_add hlow hhigh
    _ = 4 * (16 * C_M + 2) * D / (K : ℝ) := by ring

/-- **Reduced cutoff decomposition** with `K_X = ⌊√X * exp (-a * √(log X))⌋₊` (`0 < a < c / 2`):
`|T_*(X) - ∑_{k ≤ K_X} (μ(k)/k²) T_f(X/k)| ≤ 8 (16 C_M + 2) / √X` for sufficiently large `X`. -/
theorem elemT_reduced_cutoff_decomp {C_M c a : ℝ} (hM : MertensExpBound C_M c)
    (ha0 : 0 < a) (hac : a < c / 2) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      let KX := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
      |elemT X - ∑ k ∈ Finset.Icc 1 KX, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))| ≤
        8 * (16 * C_M + 2) / Real.sqrt X := by
  have hCM := hM.1
  have hc := hM.2.1
  -- Pick X0 large enough that:
  -- (1) √X * exp(-a√(log X)) ≥ 2 (so KX ≥ (1/2) √X exp(-a√(log X)) ≥ 1)
  -- (2) log(KX) ≥ (1/4) log X (so √(log KX) ≥ (1/2) √(log X), giving c√(log KX) ≥ (c/2)√(log X) ≥ a√(log X)!)
  -- (3) KX ≤ ⌊eC * X⌋₊
  have h1_ev : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X)) := by
    have hlog_ev : ∀ᶠ t : ℝ in Filter.atTop, 2 ≤ Real.exp (t / 2 - a * Real.sqrt t) := by
      have htend : Filter.Tendsto (fun t : ℝ => t / 2 - a * Real.sqrt t) Filter.atTop Filter.atTop := by
        have hrew : ∀ t : ℝ, 1 ≤ t → t / 2 - a * Real.sqrt t = Real.sqrt t * (Real.sqrt t / 2 - a) := fun t ht => by
          rw [mul_sub, show Real.sqrt t * (Real.sqrt t / 2) = (Real.sqrt t ^ 2) / 2 by ring,
              Real.sq_sqrt (by linarith)]; ring
        refine Filter.tendsto_atTop.mpr fun M => ?_
        filter_upwards [Filter.eventually_ge_atTop (max 1 ((2 * (max M 1 + a)) ^ 2))] with t ht
        have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
        have hsq : 2 * (max M 1 + a) ≤ Real.sqrt t := by
          have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) ht)
          rwa [Real.sqrt_sq (by linarith [le_max_right M 1])] at this
        have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
        rw [hrew t ht1]
        nlinarith [le_max_left M 1, le_max_right M 1]
      filter_upwards [htend.eventually (Filter.eventually_ge_atTop (Real.log 2))] with t ht
      have := Real.exp_le_exp.mpr ht; rwa [Real.exp_log (by norm_num)] at this
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually hlog_ev] with X hX h
    have hsq : Real.sqrt X = Real.exp (Real.log X / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hsq, ← Real.exp_add, show Real.log X / 2 + -a * Real.sqrt (Real.log X) =
        Real.log X / 2 - a * Real.sqrt (Real.log X) by ring]
    exact h
  have h2_ev : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X / 4 ≤ Real.log (Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X)) / 2) := by
    have hlog_ev : ∀ᶠ t : ℝ in Filter.atTop, t / 4 ≤ t / 2 - a * Real.sqrt t - Real.log 2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 ((4 * (a + 2)) ^ 2))] with t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have hsq : 4 * (a + 2) ≤ Real.sqrt t := by
        have := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) ht)
        rwa [Real.sqrt_sq (by linarith)] at this
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have ht_eq : t = Real.sqrt t ^ 2 := (Real.sq_sqrt (by linarith)).symm
      nlinarith [Real.sqrt_nonneg t]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually hlog_ev] with X hX h
    have hsq : Real.sqrt X = Real.exp (Real.log X / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hsq, ← Real.exp_add, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (Filter.Eventually.and (Filter.eventually_ge_atTop (1 : ℝ))
    (Filter.Eventually.and h1_ev h2_ev))
  refine ⟨max X0 1, le_max_right _ _, fun X hX => ?_⟩
  rcases hX0 X (le_trans (le_max_left _ _) hX) with ⟨hX1, h1, h2⟩
  set R := Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))
  set KX := ⌊R⌋₊
  have hKX_ge1 : 1 ≤ KX := Nat.le_floor (by push_cast; linarith)
  have hKX_ge_half : R / 2 ≤ (KX : ℝ) := by
    have := Nat.lt_floor_add_one R
    linarith
  have hKX_le : KX ≤ ⌊eC * X⌋₊ := Nat.floor_mono (by
    have hexp1 : Real.exp (-a * Real.sqrt (Real.log X)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])
    have hsq : Real.sqrt X ≤ X := by
      have := Real.sqrt_le_sqrt (by nlinarith : X ≤ X ^ 2)
      rwa [Real.sqrt_sq (by linarith)] at this
    have heC : (1 : ℝ) ≤ eC := by unfold eC; norm_num
    nlinarith [Real.sqrt_nonneg X])
  dsimp only
  rw [elemT_eq_short_add_tail (by linarith) hKX_le, add_sub_cancel_left]
  have htail := fareyA11Tail_saved_bound hM hKX_ge1 hX1
  have hlogKX : Real.log X / 4 ≤ Real.log (KX : ℝ) :=
    h2.trans (Real.log_le_log (by linarith) hKX_ge_half)
  have hsqKX : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log (KX : ℝ)) := by
    have h1s := Real.sqrt_le_sqrt hlogKX
    rwa [show Real.log X / 4 = Real.log X / (2 ^ 2) by ring, Real.sqrt_div (Real.log_nonneg hX1),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1s
  have hexp_bd : Real.exp (-c * Real.sqrt (Real.log (KX : ℝ))) ≤
      Real.exp (-a * Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])
  calc |fareyA11Tail KX X|
      ≤ 4 * (16 * C_M + 2) * Real.exp (-c * Real.sqrt (Real.log (KX : ℝ))) / (KX : ℝ) := htail
    _ ≤ 4 * (16 * C_M + 2) * Real.exp (-a * Real.sqrt (Real.log X)) / (R / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) (by linarith) hKX_ge_half
    _ = 8 * (16 * C_M + 2) / Real.sqrt X := by
        dsimp only [R]
        have he_ne : Real.exp (-a * Real.sqrt (Real.log X)) ≠ 0 := (Real.exp_pos _).ne'
        have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [he_ne, hs_ne]; ring

end CasuCasu.FareyA11TailCancellation
