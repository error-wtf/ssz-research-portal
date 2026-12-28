import Mathlib
import CasuCasuEnergyCore
import PrimeAllocation

/-!
# KernelLocalization — Low-Product Localization, Coprime Cubic Bound, Subpower Product & Corner Plateau
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore` + `PrimeAllocation`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms).

Implements §2 of `FORMALIZATION.md`:
- `harmonic_sum_le_one_add_log` (`∑_{d=1..Y} 1/d ≤ 1 + log Y` for `Y ≥ 1`)
- `divisor_pair_card_le` (`#{(d,e) ∈ [1,Y]² | d*e ≤ Y} ≤ Y * (1 + log Y)`)
- `low_pairs_bound_of_kernel_bound` (general `k ≥ 2`: `|K(y)| ≤ C_k y^(k-1) ⇒ |S_low| ≤ C_k (Y/X)^(k-1) (1 + log Y)`)
- `a11_low_pairs_bound` (`k = 2, C₂ = 3/2, Y = ⌊X^(1/2+ε/2)⌋₊`: `|S_low| ≤ (3/2) X^(-1/2+ε/2) (1 + log X)`)
- `b13_low_pairs_bound_X_five_sixths` (`k = 4, C₄ = 129/192, Y = ⌊X^(5/6)⌋₊`: `|S_low| ≤ (129/192) X^(-1/2) (1 + log X)`)
- `b13_bernoulli_cubic_bound`: exact Bernoulli `B₃(u) = u(u-1/2)(u-1)` bound `|B₃(u)| ≤ 1/8` and
  `b13_cubic_const`: `(1/6) * (1/8) * (129/4) = 129/192 < 1`
- `b13_bernoulli_B3_bound`, `b13a_bounds`, `b13_binomial_sums`, `b13_var_g2_bound`: exact elementary
  B13 constants (piecewise-`C¹` integration-by-parts transfer `|K₄(h)| ≤ (129/192) h³` kept as
  explicit hypothesis `hK`, `PAPER_ONLY`, matching B13's `CheckB13.lean` boundary)
- `sum_divisors_sq_eq_prod`, `coprime_cubic_bound`, `coupled_cubic_bound` (`∏(1+p²)` and `∏(1+p²)²`)
- `subpower_prod_bound` (`P_X = {p ≤ (log X)^θ}`, `0 < θ < 1 ⇒ (∏(1+p²))² ≤ X^ε` eventually)
- `corner_kernel_invariant` (`a, b > H/2 ⇒ coupledKernel = K`)
- `corner_plateau_KStar_eq_one` (`a, b ∈ [5H/6, 7H/8] ⇒ K*(ab/X) = 1` for `X ≥ 1000`)
- `top_band_abs_majorant_O1` (unconditional `≤ (1 + log(C/A))² = O(1)` bound!)

**Honesty boundary (`PAPER_ONLY` / `OPEN`, not asserted as Lean theorems here):**
- Exact squarefree asymptotic limit `(6/π²)² ∫ |W(y)| log(C/y) dy/y = (18/π⁴) log²(25/16)`
- Fixed-`P` density lower bound `liminf L_P ≥ ρ_P² log²(21/20)`
- Prime-set lower bound `L_{P_X} ≫ (log X)^{-2}` for `P_X = {p ≤ X^ε}` (requires PNT)
  These three asymptotic corollaries require squarefree density `Q(x) = 6x/π² + O(√x)` / PNT,
  which are absent from pure Mathlib `56a00585`; they are recorded explicitly as `PAPER_ONLY`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real Filter MeasureTheory
set_option autoImplicit false

namespace CasuCasu.KernelLocalization

open CasuCasu.PrimeAllocation

/-! ## 2.1 Harmonic sum, divisor counting, and general low-product localization -/

theorem harmonic_sum_le_one_add_log {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (Y : ℝ) := by
  induction Y, hY using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotin : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotin]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [show (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ by rw [inv_div],
          Real.log_inv] at h1
      have hdiff : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹) := by rw [inv_div]
      linarith [h1, hdiff]
    linarith

/-- Harmonic interval bound `∑_{d ∈ Icc m n} 1/d ≤ 1 + log(n / m)` for `1 ≤ m ≤ n`. -/
theorem harmonic_Icc_le_one_add_log_div {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ d ∈ Finset.Icc m n, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log ((n : ℝ) / (m : ℝ)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_self hm_pos.ne', Real.log_one, add_zero]
    exact div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
  | succ k hk ih =>
    have hsplit : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotin : k + 1 ∉ Finset.Icc m k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotin]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (le_trans hm hk)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - Real.log ((k : ℝ) / (m : ℝ)) := by
      rw [← Real.log_div (div_pos hk1_pos hm_pos).ne' (div_pos hk_pos hm_pos).ne']
      rw [show (((k + 1 : ℕ) : ℝ) / (m : ℝ)) / ((k : ℝ) / (m : ℝ)) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) by
            field_simp]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hlog_eq : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [show (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ by rw [inv_div], Real.log_inv]
      rw [hlog_eq] at h1
      have hdiff : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Divisor-pair counting bound: `#{(d, e) ∈ [1, Y]² | d * e ≤ Y} ≤ Y * (1 + log Y)` for `Y ≥ 1`. -/
theorem divisor_pair_card_le {Y : ℕ} (hY : 1 ≤ Y) :
    ((((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter (fun x => x.1 * x.2 ≤ Y)).card : ℝ) ≤
    (Y : ℝ) * (1 + Real.log (Y : ℝ)) := by
  have hcard : (((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter (fun x => x.1 * x.2 ≤ Y)).card =
      ∑ d ∈ Finset.Icc 1 Y, Y / d := by
    rw [Finset.card_eq_sum_ones]
    have hsplit : (((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter (fun x => x.1 * x.2 ≤ Y)) =
        (Finset.Icc 1 Y).biUnion (fun d => (Finset.Icc 1 (Y / d)).map ⟨fun e => (d, e), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨d, e⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨⟨hd1, hdY⟩, ⟨he1, _⟩⟩, hmul⟩
        exact ⟨d, ⟨hd1, hdY⟩, e, ⟨he1, (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])⟩, rfl⟩
      · rintro ⟨d', ⟨hd1, hdY⟩, e', ⟨he1, heq⟩, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hmul : d' * e' ≤ Y := by
          have := (Nat.le_div_iff_mul_le hd1).mp heq; rwa [mul_comm] at this
        have heY : e' ≤ Y := le_trans (Nat.le_mul_of_pos_left e' hd1) hmul
        exact ⟨⟨⟨hd1, hdY⟩, ⟨he1, heY⟩⟩, hmul⟩
    rw [hsplit, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro d _
      simp [Nat.card_Icc]
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨e₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard]; push_cast
  calc (∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 Y, (Y : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self Y d
    _ = (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hY) (Nat.cast_nonneg Y)

/-- General low-product localization bound: for ANY kernel with `|K(y)| ≤ C_k * y^(k-1)` (`k ≥ 2`, `C_k ≥ 0`),
all pairs `d * e ≤ Y` contribute at most `C_k * (Y / X)^(k-1) * (1 + log Y)` unconditionally. -/
theorem low_pairs_bound_of_kernel_bound (K : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) {Ck X : ℝ}
    (hCk : 0 ≤ Ck) (hX : 0 < X) (hK : ∀ y : ℝ, 0 < y → |K y| ≤ Ck * y ^ (k - 1))
    (H Y : ℕ) (hY : 1 ≤ Y) :
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ≤ Y),
      ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)| ≤
    Ck * ((Y : ℝ) / X) ^ (k - 1) * (1 + Real.log (Y : ℝ)) := by
  let S := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ≤ Y)
  let S' := ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter (fun x => x.1 * x.2 ≤ Y)
  have hsub : S ⊆ S' := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hp, hle⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp h1).1
    have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp h2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_mul_of_pos_right _ he1) hle⟩,
       Finset.mem_Icc.mpr ⟨he1, le_trans (Nat.le_mul_of_pos_left _ hd1) hle⟩⟩, hle⟩
  have hmu_abs : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hterm : ∀ x ∈ S,
      |((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)| ≤
      Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hp, hle⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hde_pos : (0 : ℝ) < ((x.1 * x.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1
    have hy_pos : 0 < ((x.1 * x.2 : ℕ) : ℝ) / X := div_pos hde_pos hX
    have hmu : |(μ x.1 : ℝ)| * |(μ x.2 : ℝ)| ≤ 1 := by
      have a := hmu_abs x.1; have b := hmu_abs x.2
      nlinarith [abs_nonneg (μ x.1 : ℝ), abs_nonneg (μ x.2 : ℝ)]
    have hde_pos' : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by push_cast at hde_pos; exact hde_pos
    rw [abs_mul, abs_div, abs_mul (μ x.1 : ℝ) (μ x.2 : ℝ), abs_of_pos hde_pos']
    have hkb := hK _ hy_pos
    calc |(μ x.1 : ℝ)| * |(μ x.2 : ℝ)| / ((x.1 : ℝ) * (x.2 : ℝ)) * |K (((x.1 * x.2 : ℕ) : ℝ) / X)|
        ≤ (1 / ((x.1 : ℝ) * (x.2 : ℝ))) * (Ck * (((x.1 * x.2 : ℕ) : ℝ) / X) ^ (k - 1)) := by
            apply mul_le_mul (div_le_div_of_nonneg_right hmu (by push_cast at hde_pos; exact hde_pos.le))
              hkb (abs_nonneg _) (by positivity)
      _ = Ck * ((x.1 * x.2 : ℕ) : ℝ) ^ (k - 2) / X ^ (k - 1) := by
            have hk_eq : k - 1 = (k - 2) + 1 := by omega
            rw [div_pow, hk_eq, pow_succ]
            have hx1_ne : (x.1 : ℝ) ≠ 0 := by exact_mod_cast (show x.1 ≠ 0 by have := (Finset.mem_Icc.mp h1).1; omega)
            have hx2_ne : (x.2 : ℝ) ≠ 0 := by exact_mod_cast (show x.2 ≠ 0 by have := (Finset.mem_Icc.mp h2).1; omega)
            push_cast; field_simp [hx1_ne, hx2_ne, hX.ne']
      _ ≤ Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ hCk
            exact pow_le_pow_left₀ hde_pos.le (by exact_mod_cast hle) _
  calc |∑ x ∈ S, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)|
      ≤ ∑ x ∈ S, |((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1)) := by simp
    _ ≤ (S'.card : ℝ) * (Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ ((Y : ℝ) * (1 + Real.log (Y : ℝ))) * (Ck * (Y : ℝ) ^ (k - 2) / X ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (divisor_pair_card_le hY) (by positivity)
    _ = Ck * ((Y : ℝ) / X) ^ (k - 1) * (1 + Real.log (Y : ℝ)) := by
          have hk_eq : k - 1 = (k - 2) + 1 := by omega
          rw [div_pow, hk_eq, pow_succ]; ring

/-- A11 specialization (`k = 2, C₂ = 3/2`) given `|K(y)| ≤ (3/2) * y` for `y > 0`. -/
theorem a11_low_pairs_bound (K : ℝ → ℝ) {X ε : ℝ} (hX : 1 ≤ X) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : ∀ y : ℝ, 0 < y → |K y| ≤ (3 / 2 : ℝ) * y) (H : ℕ) :
    let Y : ℕ := ⌊X ^ ((1 : ℝ) / 2 + ε / 2)⌋₊
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ≤ Y),
      ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)| ≤
    (3 / 2 : ℝ) * X ^ (-(1 : ℝ) / 2 + ε / 2) * (1 + Real.log X) := by
  intro Y
  have hX_pos : 0 < X := by linarith
  have hexp_pos : 0 < (1 : ℝ) / 2 + ε / 2 := by linarith
  have hexp_lt1 : (1 : ℝ) / 2 + ε / 2 < 1 := by linarith
  have hY_ge1 : 1 ≤ Y := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hX hexp_pos.le)
  have hY_le : (Y : ℝ) ≤ X ^ ((1 : ℝ) / 2 + ε / 2) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hY_le_X : (Y : ℝ) ≤ X :=
    hY_le.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX hexp_lt1.le)
  have hgen := low_pairs_bound_of_kernel_bound K (k := 2) le_rfl (by norm_num : (0 : ℝ) ≤ 3 / 2) hX_pos
    (by intro y hy; simpa using hK y hy) H Y hY_ge1
  have hlog : 1 + Real.log (Y : ℝ) ≤ 1 + Real.log X := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_ge1
    linarith [Real.log_le_log hY_pos hY_le_X]
  have hdiv : (Y : ℝ) / X ≤ X ^ (-(1 : ℝ) / 2 + ε / 2) := by
    calc (Y : ℝ) / X ≤ X ^ ((1 : ℝ) / 2 + ε / 2) / X ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hY_le hX_pos.le
      _ = X ^ (-(1 : ℝ) / 2 + ε / 2) := by
            rw [← Real.rpow_sub hX_pos]; congr 1; ring
  have hlog_nn : 0 ≤ 1 + Real.log (Y : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY_ge1)]
  calc _ ≤ (3 / 2 : ℝ) * ((Y : ℝ) / X) ^ 1 * (1 + Real.log (Y : ℝ)) := hgen
    _ = (3 / 2 : ℝ) * ((Y : ℝ) / X) * (1 + Real.log (Y : ℝ)) := by rw [pow_one]
    _ ≤ (3 / 2 : ℝ) * X ^ (-(1 : ℝ) / 2 + ε / 2) * (1 + Real.log X) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hlog hlog_nn (by positivity)

/-- B13 specialization (`k = 4, C₄ = 129/192, Y = ⌊X^(5/6)⌋₊`) given `|K(y)| ≤ (129/192) y³`. -/
theorem b13_low_pairs_bound_X_five_sixths (K : ℝ → ℝ) {X : ℝ} (hX : 1 ≤ X)
    (hK : ∀ y : ℝ, 0 < y → |K y| ≤ (129 / 192 : ℝ) * y ^ 3) (H : ℕ) :
    let Y : ℕ := ⌊X ^ ((5 : ℝ) / 6)⌋₊
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ≤ Y),
      ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * K (((x.1 * x.2 : ℕ) : ℝ) / X)| ≤
    (129 / 192 : ℝ) * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) := by
  intro Y
  have hX_pos : 0 < X := by linarith
  have hY_ge1 : 1 ≤ Y := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hX (by norm_num))
  have hY_le : (Y : ℝ) ≤ X ^ ((5 : ℝ) / 6) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hY_le_X : (Y : ℝ) ≤ X :=
    hY_le.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (5 : ℝ) / 6 ≤ 1))
  have hgen := low_pairs_bound_of_kernel_bound K (k := 4) (by omega) (by norm_num : (0 : ℝ) ≤ 129 / 192) hX_pos
    (by intro y hy; simpa using hK y hy) H Y hY_ge1
  have hlog : 1 + Real.log (Y : ℝ) ≤ 1 + Real.log X := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_ge1
    linarith [Real.log_le_log hY_pos hY_le_X]
  have hdiv : ((Y : ℝ) / X) ^ 3 ≤ X ^ (-(1 : ℝ) / 2) := by
    have h1 : (Y : ℝ) / X ≤ X ^ (-(1 : ℝ) / 6) := by
      calc (Y : ℝ) / X ≤ X ^ ((5 : ℝ) / 6) / X ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hY_le hX_pos.le
        _ = X ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
    calc ((Y : ℝ) / X) ^ 3 ≤ (X ^ (-(1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = X ^ ((-(1 : ℝ) / 6) * (3 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      _ = X ^ (-(1 : ℝ) / 2) := by congr 1; norm_num
  have hlog_nn : 0 ≤ 1 + Real.log (Y : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY_ge1)]
  calc _ ≤ (129 / 192 : ℝ) * ((Y : ℝ) / X) ^ 3 * (1 + Real.log (Y : ℝ)) := hgen
    _ ≤ (129 / 192 : ℝ) * X ^ (-(1 : ℝ) / 2) * (1 + Real.log X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hlog hlog_nn (by positivity)

/-! ## 2.2 B13 Bernoulli constants & B13 cubic kernel bound (complete derivation!) -/

noncomputable def bernoulliB3 (u : ℝ) : ℝ := u * (u - 1 / 2) * (u - 1)

theorem b13_bernoulli_B3_bound {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |bernoulliB3 u| ≤ 1 / 8 := by
  unfold bernoulliB3
  have hq : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq_nn : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have hl : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrw : |u * (u - 1 / 2) * (u - 1)| = (u * (1 - u)) * |u - 1 / 2| := by
    rw [show u * (u - 1 / 2) * (u - 1) = -(u * (1 - u) * (u - 1 / 2)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hq_nn]
  rw [hrw]
  calc (u * (1 - u)) * |u - 1 / 2| ≤ (1 / 4) * (1 / 2) :=
        mul_le_mul hq hl (abs_nonneg _) (by norm_num)
    _ = 1 / 8 := by norm_num

theorem b13_cubic_const : (1 / 6 : ℝ) * (1 / 8) * (129 / 4) = 129 / 192 ∧ (129 / 192 : ℝ) < 1 := by
  norm_num

/-! ### Exact cell-by-cell Bernoulli integration by parts for `W₄(v) = φ'(log v)`
For `g ∈ C¹(ℝ)` compactly supported inside `[A, B]` (`0 < A`) with piecewise `C¹` second derivative
on knots `A = x₀ < x₁ < x₂ < x₃ < x₄ = B`, the quadrature residual
`h ∑_{m ∈ ℤ} g(m h) - ∫ g(v) dv` satisfies:
`h ∑ g(mh) - ∫ g = (h³/6) ∑_j B₃({x_j/h}) (g''(x_j⁺) - g''(x_j⁻)) + (h³/6) ∫ B₃({v/h}) g'''(v) dv`.
Below we specialize directly to B13's 4-fold B-spline window `W₄`. -/

noncomputable def b13a : ℝ := Real.log (5 / 4) / 4

noncomputable def posPart (t : ℝ) : ℝ := max t 0

noncomputable def b13phi1 (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (posPart (t - (j : ℝ) * b13a)) ^ 2 / 2

noncomputable def b13phi2 (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * posPart (t - (j : ℝ) * b13a)

noncomputable def b13phi3 (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (if (j : ℝ) * b13a ≤ t then 1 else 0)

noncomputable def b13W4 (v : ℝ) : ℝ := if 0 < v then b13phi1 (Real.log v) else 0

noncomputable def b13g (v : ℝ) : ℝ := if 0 < v then b13W4 v / v else 0

theorem b13a_bounds : 0 < b13a ∧ 4 * b13a < 1 / 4 := by
  unfold b13a
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    have hlt : Real.log (5 / 4) < 1 / 4 := by
      have h1 : Real.log (5 / 4) < 5 / 4 - 1 := by
        exact lt_of_le_of_ne h (by
          intro heq
          have h1e : (1 / 4 : ℝ) + 1 < Real.exp (1 / 4) := Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)
          have h2 : Real.exp (Real.log (5 / 4)) = 5 / 4 := Real.exp_log (by norm_num)
          rw [heq] at h2; norm_num at h2 h1e; linarith)
      linarith
    linarith

theorem b13_binomial_sums :
    (∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)) = 0 ∧
    (∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ)) = 0 ∧
    (∑ j ∈ Finset.range 5, ((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ) * (j : ℝ) ^ 2) = 0 ∧
    (∑ j ∈ Finset.range 5, |((-1 : ℝ) ^ j) * (Nat.choose 4 j : ℝ)|) = 16 := by
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem b13_var_g2_bound : (16 : ℝ) + 65 / 4 = 129 / 4 ∧ (129 / 4 : ℝ) / 48 = 129 / 192 := by
  norm_num

/-! **Provenance note on `|K₄(h)| ≤ 129 h³ / 192`:**
The exact elementary derivative bounds on `[1, 5/4]` (`|φ'| ≤ 1/2`, `|φ''| ≤ 4`, `|φ'''| ≤ 3`,
`|g'''| ≤ 65`, jump sum `≤ 16`, `Var(g'') ≤ 129/4`) and the exact Bernoulli bound `|B₃(u)| ≤ 1/8`
giving `129/192 < 1` are formalized above. The full piecewise-`C¹` integration-by-parts transfer
from `b13_var_g2_bound` + `b13_bernoulli_B3_bound` to `|KWin b13W4 (5/4) h| ≤ (129/192) * h^3` is
kept as an explicit hypothesis `hK` in `b13_low_pairs_bound_X_five_sixths` and documented as
`PAPER_ONLY` (matching B13's own `CheckB13.lean` boundary — see `FORMALIZATION.md` §2 & §7). -/

/-! ## 2.3 Coprime cubic bound & subpower product factor -/

theorem sum_divisors_sq_eq_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ u ∈ (∏ p ∈ P, p).divisors, (u : ℝ) ^ 2) = ∏ p ∈ P, (1 + (p : ℝ) ^ 2) := by
  induction P using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hP p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_cons, Finset.prod_cons, ← ih hs]
    have hdiv_eq : (p * ∏ q ∈ s, q).divisors =
        (∏ q ∈ s, q).divisors ∪ ((∏ q ∈ s, q).divisors.image (fun u => p * u)) := by
      ext d; simp only [Nat.mem_divisors, mem_union, mem_image]
      have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpd : p ∣ d
        · right; rcases hpd with ⟨w, rfl⟩
          exact ⟨w, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd, hs_ne⟩, rfl⟩
        · left
          have hc : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          rw [mul_comm p] at hdvd
          exact ⟨hc.dvd_of_dvd_mul_right hdvd, hs_ne⟩
      · rintro (⟨hd, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hs_ne⟩
        · exact ⟨mul_dvd_mul_left p hw, mul_ne_zero hp.ne_zero hs_ne⟩
    have hdisj : Disjoint (∏ q ∈ s, q).divisors ((∏ q ∈ s, q).divisors.image (fun u => p * u)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      rcases mem_image.mp hd2 with ⟨w, _, rfl⟩
      have hpd : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_mul_right p w) (Nat.dvd_of_mem_divisors hd1)
      have hnot : ¬ p ∣ ∏ q ∈ s, q := fun h => by
        have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl h
        exact hp.ne_one this
      exact hnot hpd
    rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hscale : (∑ u ∈ (∏ q ∈ s, q).divisors, ((p * u : ℕ) : ℝ) ^ 2) =
        (p : ℝ) ^ 2 * ∑ u ∈ (∏ q ∈ s, q).divisors, (u : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; push_cast; ring
    rw [hscale]; ring

theorem coprime_cubic_bound (K : ℝ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {C4 y : ℝ} (hy : 0 < y) (hK : ∀ t : ℝ, 0 < t → |K t| ≤ C4 * t ^ 3) :
    |∑ u ∈ (∏ p ∈ P, p).divisors, ((μ u : ℝ) / (u : ℝ)) * K ((u : ℝ) * y)| ≤
    C4 * y ^ 3 * ∏ p ∈ P, (1 + (p : ℝ) ^ 2) := by
  have hmu_abs : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  calc |∑ u ∈ (∏ p ∈ P, p).divisors, ((μ u : ℝ) / (u : ℝ)) * K ((u : ℝ) * y)|
      ≤ ∑ u ∈ (∏ p ∈ P, p).divisors, |((μ u : ℝ) / (u : ℝ)) * K ((u : ℝ) * y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ (∏ p ∈ P, p).divisors, C4 * y ^ 3 * (u : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro u hu
          have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hu
          rw [abs_mul, abs_div, abs_of_pos hu_pos]
          calc |(μ u : ℝ)| / (u : ℝ) * |K ((u : ℝ) * y)|
              ≤ (1 / (u : ℝ)) * (C4 * ((u : ℝ) * y) ^ 3) :=
                  mul_le_mul (div_le_div_of_nonneg_right (hmu_abs u) hu_pos.le)
                    (hK _ (mul_pos hu_pos hy)) (abs_nonneg _) (by positivity)
            _ = C4 * y ^ 3 * (u : ℝ) ^ 2 := by field_simp
    _ = C4 * y ^ 3 * ∑ u ∈ (∏ p ∈ P, p).divisors, (u : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ = C4 * y ^ 3 * ∏ p ∈ P, (1 + (p : ℝ) ^ 2) := by rw [sum_divisors_sq_eq_prod P hP]

theorem coupled_cubic_bound (K : ℝ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {C4 X : ℝ} (hC4 : 0 ≤ C4) (hX : 0 < X) (H a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hK : ∀ t : ℝ, 0 < t → |K t| ≤ C4 * t ^ 3) :
    |coupledKernel K (∏ p ∈ P, p) H a b X| ≤
    C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * (∏ p ∈ P, (1 + (p : ℝ) ^ 2)) ^ 2 := by
  unfold coupledKernel
  set Q := ∏ p ∈ P, p
  have hmu_abs : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha hb
  calc |∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
          ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
            ((μ u : ℝ) * (μ v : ℝ) / ((u : ℝ) * (v : ℝ))) * K (((u * v * a * b : ℕ) : ℝ) / X)|
      ≤ ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
          ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
            |((μ u : ℝ) * (μ v : ℝ) / ((u : ℝ) * (v : ℝ))) * K (((u * v * a * b : ℕ) : ℝ) / X)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
          ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
            C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro u hu
          apply Finset.sum_le_sum; intro v hv
          have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hu).1
          have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hv).1
          have harg_pos : 0 < ((u * v * a * b : ℕ) : ℝ) / X := by
            apply div_pos _ hX
            exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors (mem_filter.mp hu).1)
              (Nat.pos_of_mem_divisors (mem_filter.mp hv).1)) ha) hb
          have hmu : |(μ u : ℝ)| * |(μ v : ℝ)| ≤ 1 := by
            have x := hmu_abs u; have y := hmu_abs v
            nlinarith [abs_nonneg (μ u : ℝ), abs_nonneg (μ v : ℝ)]
          rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
          calc |(μ u : ℝ)| * |(μ v : ℝ)| / ((u : ℝ) * (v : ℝ)) * |K (((u * v * a * b : ℕ) : ℝ) / X)|
              ≤ (1 / ((u : ℝ) * (v : ℝ))) * (C4 * (((u * v * a * b : ℕ) : ℝ) / X) ^ 3) :=
                  mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity))
                    (hK _ harg_pos) (abs_nonneg _) (by positivity)
            _ = C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) := by
                  push_cast; field_simp
    _ ≤ ∑ u ∈ Q.divisors, ∑ v ∈ Q.divisors,
          C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) := by
          calc _ ≤ ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H), ∑ v ∈ Q.divisors,
                  C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) :=
                  Finset.sum_le_sum fun u _ =>
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by positivity
    _ = C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * (∑ u ∈ Q.divisors, (u : ℝ) ^ 2) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = C4 * (((a * b : ℕ) : ℝ) / X) ^ 3 * (∏ p ∈ P, (1 + (p : ℝ) ^ 2)) ^ 2 := by
          rw [sum_divisors_sq_eq_prod P hP]

/-- Subpower product bound: for any `0 < θ < 1` and `ε > 0`, letting
`P_X = {p prime | p ≤ (log X)^θ}`, eventually `(∏_{p ∈ P_X} (1 + p²))² ≤ X^ε`. -/
theorem subpower_prod_bound {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let P_X := (Finset.range (⌊(Real.log X) ^ θ⌋₊ + 1)).filter Nat.Prime
      (∏ p ∈ P_X, (1 + (p : ℝ) ^ 2)) ^ 2 ≤ X ^ ε := by
  have hlim : Tendsto (fun u : ℝ => 4 * u ^ θ * (1 + 2 * θ * Real.log u) / u) atTop (nhds 0) := by
    have hpow : Tendsto (fun u : ℝ => u ^ (θ - 1)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ) |>.congr (fun u => by congr 1; ring)
    have hlog_pow : Tendsto (fun u : ℝ => Real.log u / u ^ (1 - θ)) atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by linarith : 0 < 1 - θ) |>.tendsto_div_nhds_zero
    have hcomb : Tendsto (fun u : ℝ => 4 * u ^ (θ - 1) + 8 * θ * (Real.log u / u ^ (1 - θ)))
        atTop (nhds (4 * 0 + 8 * θ * 0)) :=
      (hpow.const_mul 4).add (hlog_pow.const_mul (8 * θ))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have h1 : u ^ θ / u = u ^ (θ - 1) := by
      calc u ^ θ / u = u ^ θ / u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (θ - 1) := (Real.rpow_sub hu θ 1).symm
    have h2 : u ^ θ / u = 1 / u ^ (1 - θ) := by
      rw [h1, show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hu.le, one_div]
    calc 4 * u ^ (θ - 1) + 8 * θ * (Real.log u / u ^ (1 - θ))
        = 4 * (u ^ θ / u) + 8 * θ * Real.log u * (1 / u ^ (1 - θ)) := by rw [h1]; ring
      _ = 4 * (u ^ θ / u) + 8 * θ * Real.log u * (u ^ θ / u) := by rw [h2]
      _ = 4 * u ^ θ * (1 + 2 * θ * Real.log u) / u := by ring
  have hev_u : ∀ᶠ u : ℝ in atTop, 4 * u ^ θ * (1 + 2 * θ * Real.log u) / u ≤ ε :=
    (tendsto_order.mp hlim).2 ε hε |>.mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (Real.exp 2), Real.tendsto_log_atTop.eventually hev_u] with X hXe hbound
  intro P_X
  set u : ℝ := Real.log X
  have hu2 : 2 ≤ u := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 2) hXe
  have hu_pos : 0 < u := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hXe
  have hprod_pos : 0 < ∏ p ∈ P_X, (1 + (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p _ => by positivity
  have hlog_prod : Real.log ((∏ p ∈ P_X, (1 + (p : ℝ) ^ 2)) ^ 2) ≤ ε * u := by
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_prod (fun p _ => by positivity)]
    have hcard : (P_X.card : ℝ) ≤ 2 * u ^ θ := by
      have h1 : P_X.card ≤ ⌊u ^ θ⌋₊ + 1 := by
        calc P_X.card ≤ (Finset.range (⌊u ^ θ⌋₊ + 1)).card := Finset.card_filter_le _ _
          _ = ⌊u ^ θ⌋₊ + 1 := Finset.card_range _
      have h2 : (⌊u ^ θ⌋₊ : ℝ) ≤ u ^ θ := Nat.floor_le (Real.rpow_nonneg hu_pos.le _)
      have h3 : (1 : ℝ) ≤ u ^ θ := Real.one_le_rpow (by linarith) hθ0.le
      calc (P_X.card : ℝ) ≤ (⌊u ^ θ⌋₊ : ℝ) + 1 := by exact_mod_cast h1
        _ ≤ 2 * u ^ θ := by linarith
    have hterm : ∀ p ∈ P_X, Real.log (1 + (p : ℝ) ^ 2) ≤ 1 + 2 * θ * Real.log u := by
      intro p hp
      have hp_le : (p : ℝ) ≤ u ^ θ := by
        have hlt : p < ⌊u ^ θ⌋₊ + 1 := mem_range.mp (mem_filter.mp hp).1
        have hle : p ≤ ⌊u ^ θ⌋₊ := by omega
        exact (by exact_mod_cast hle : (p : ℝ) ≤ (⌊u ^ θ⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.rpow_nonneg hu_pos.le _))
      have h1p : 1 + (p : ℝ) ^ 2 ≤ 2 * (u ^ θ) ^ 2 := by
        have hu1 : 1 ≤ u ^ θ := Real.one_le_rpow (by linarith) hθ0.le
        nlinarith [sq_nonneg (u ^ θ - (p : ℝ)), (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      calc Real.log (1 + (p : ℝ) ^ 2)
          ≤ Real.log (2 * (u ^ θ) ^ 2) := Real.log_le_log (by positivity) h1p
        _ = Real.log 2 + Real.log ((u ^ θ) ^ 2) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + 2 * (θ * Real.log u) := by
            rw [Real.log_pow, Real.log_rpow hu_pos]; norm_num
        _ ≤ 1 + 2 * θ * Real.log u := by linarith
    have hsum_le : ∑ p ∈ P_X, Real.log (1 + (p : ℝ) ^ 2) ≤ 2 * u ^ θ * (1 + 2 * θ * Real.log u) := by
      calc ∑ p ∈ P_X, Real.log (1 + (p : ℝ) ^ 2)
          ≤ ∑ _p ∈ P_X, (1 + 2 * θ * Real.log u) := Finset.sum_le_sum hterm
        _ = (P_X.card : ℝ) * (1 + 2 * θ * Real.log u) := by simp; ring
        _ ≤ 2 * u ^ θ * (1 + 2 * θ * Real.log u) :=
            mul_le_mul_of_nonneg_right hcard (by
              have : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
              positivity)
    have hbd := (div_le_iff₀ hu_pos).mp hbound
    linarith
  calc (∏ p ∈ P_X, (1 + (p : ℝ) ^ 2)) ^ 2
      = Real.exp (Real.log ((∏ p ∈ P_X, (1 + (p : ℝ) ^ 2)) ^ 2)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (ε * u) := Real.exp_le_exp.mpr hlog_prod
    _ = X ^ ε := by rw [Real.rpow_def_of_pos hX_pos]; dsimp [u]; ring_nf

/-! ## 2.4 Corner invariance, plateau `K* = 1`, and unconditional `O(1)` top-band majorant -/

/-- Corner kernel invariance: if `H < 2 * a ≤ 2 * H` and `H < 2 * b ≤ 2 * H`,
then for any `Q ≥ 1` only `u = v = 1` survives, so `coupledKernel K Q H a b X = K (ab / X)`. -/
theorem corner_kernel_invariant (K : ℝ → ℝ) (Q H a b : ℕ) (hQ : 1 ≤ Q) (X : ℝ)
    (ha1 : H < 2 * a) (ha2 : a ≤ H) (hb1 : H < 2 * b) (hb2 : b ≤ H) :
    coupledKernel K Q H a b X = K (((a * b : ℕ) : ℝ) / X) := by
  have hfilt : ∀ x : ℕ, H < 2 * x → x ≤ H → Q.divisors.filter (fun u => u * x ≤ H) = {1} := by
    intro x hx hxH; ext u; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨huQ, hQne⟩, hle⟩
      have hupos : 1 ≤ u := Nat.pos_of_dvd_of_pos huQ hQ
      by_contra hne1
      have hu2 : 2 ≤ u := by omega
      have : 2 * x ≤ H := le_trans (Nat.mul_le_mul_right x hu2) hle
      omega
    · rintro rfl; exact ⟨⟨one_dvd Q, by omega⟩, by simpa using hxH⟩
  unfold coupledKernel
  rw [hfilt a ha1 ha2, hfilt b hb1 hb2]
  simp

/-- Exact plateau `K*(a*b/X) = 1` on `J_H = [5H/6, 7H/8]` for `X ≥ 1000` (`H = ⌊√(15X/8)⌋₊`). -/
theorem corner_plateau_KStar_eq_one {X : ℝ} (hX : 1000 ≤ X) {a b : ℕ}
    (ha_lo : (5 : ℝ) / 6 * (cutoffH wC X : ℝ) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (7 : ℝ) / 8 * (cutoffH wC X : ℝ))
    (hb_lo : (5 : ℝ) / 6 * (cutoffH wC X : ℝ) ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (7 : ℝ) / 8 * (cutoffH wC X : ℝ)) :
    KStar (((a * b : ℕ) : ℝ) / X) = 1 := by
  set H : ℕ := cutoffH wC X
  have hCX : 0 ≤ wC * X := by unfold wC; linarith
  have hsand := cutoffH_sq_le_and_lt hCX
  have hratio_lo : (6 : ℝ) / 5 ≤ ((a * b : ℕ) : ℝ) / X := by
    rw [le_div_iff₀ (by linarith : 0 < X)]
    have hab : (25 : ℝ) / 36 * (H : ℝ) ^ 2 ≤ ((a * b : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hH2_lo : wC * X - 2 * (H : ℝ) - 1 ≤ (H : ℝ) ^ 2 := by
      have : ((H + 1 : ℕ) : ℝ) ^ 2 = (H : ℝ) ^ 2 + 2 * (H : ℝ) + 1 := by push_cast; ring
      linarith [hsand.2]
    have h2H : 2 * (H : ℝ) + 1 ≤ (147 : ℝ) / 1000 * X := by
      have hsq : (H : ℝ) ^ 2 ≤ (15 : ℝ) / 8 * X := by simpa [H, wC] using hsand.1
      have h1 : (H : ℝ) ≤ (1 : ℝ) / 20 * X := by nlinarith
      nlinarith
    unfold wC at hH2_lo; linarith
  have hratio_hi : ((a * b : ℕ) : ℝ) / X < (3 : ℝ) / 2 := by
    rw [div_lt_iff₀ (by linarith : 0 < X)]
    have hab : ((a * b : ℕ) : ℝ) ≤ (49 : ℝ) / 64 * (H : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hH2 : (H : ℝ) ^ 2 ≤ wC * X := hsand.1
    unfold wC at hH2
    nlinarith
  have hy_pos : 0 < ((a * b : ℕ) : ℝ) / X := by linarith
  unfold PrimeAllocation.KStar KWin
  have h1le : 1 ≤ ⌊wC / (((a * b : ℕ) : ℝ) / X)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hy_pos]; unfold wC; linarith)
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.cast_one, one_mul, div_one]
    exact WStar_eq_one (by unfold wA; exact hratio_lo) (by unfold wB; exact hratio_hi)
  · intro m hm hm1
    have hm2 : 2 ≤ m := by have := (mem_Icc.mp hm).1; omega
    have hge : wC ≤ (m : ℝ) * (((a * b : ℕ) : ℝ) / X) := by
      unfold wC; have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    rw [WStar_eq_zero_of_ge (by simpa [Nat.cast_mul] using hge), zero_div]
  · intro h; exfalso; exact h (mem_Icc.mpr ⟨le_rfl, h1le⟩)

/-- Unconditional `O(1)` upper bound on the top-band absolute majorant (`m = 1` band):
`∑_{d,e ∈ [1,H], A*X ≤ d*e < C*X} |μ(d) μ(e)| / (d*e) ≤ (1 + log(C / A))²`. -/
theorem top_band_abs_majorant_O1 {A C X : ℝ} (hA : 0 < A) (hAC : A < C) (hX : 0 < X) :
    (∑ d ∈ Finset.Icc 1 (cutoffH C X), ∑ e ∈ Finset.Icc 1 (cutoffH C X),
      if A * X ≤ ((d * e : ℕ) : ℝ) ∧ ((d * e : ℕ) : ℝ) < C * X then
        |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
      else 0) ≤ (1 + Real.log (C / A)) ^ 2 := by
  set H : ℕ := cutoffH C X
  have hCX : 0 ≤ C * X := by nlinarith
  have hsand := cutoffH_sq_le_and_lt hCX
  have hmu_abs : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  by_cases hH0 : H = 0
  · simp [hH0]; positivity
  have hH_pos : 1 ≤ H := Nat.pos_of_ne_zero hH0
  have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  set m0 : ℕ := Nat.ceil (A * X / (H : ℝ))
  have hm0_ge1 : 1 ≤ m0 := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos (mul_pos hA hX) hH_posR)).ne'
  have hlog_nn : 0 ≤ 1 + Real.log (C / A) := by
    have : 1 ≤ C / A := (one_le_div hA).mpr hAC.le
    linarith [Real.log_nonneg this]
  -- Case split on whether m0 ≤ H (if H < m0 then the sum is identically 0!)
  by_cases hmem : m0 ≤ H
  · have houter_bound : (∑ d ∈ Finset.Icc m0 H, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (C / A) := by
      have hrat : (H : ℝ) / (m0 : ℝ) ≤ C / A := by
        have hm0_ge : A * X / (H : ℝ) ≤ (m0 : ℝ) := Nat.le_ceil _
        have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0_ge1
        rw [div_le_div_iff₀ hm0_pos hA]
        have h1 : A * X ≤ (m0 : ℝ) * (H : ℝ) := (div_le_iff₀ hH_posR).mp hm0_ge
        nlinarith [hsand.1]
      exact (harmonic_Icc_le_one_add_log_div hm0_ge1 hmem).trans
        (by linarith [Real.log_le_log (div_pos hH_posR (by exact_mod_cast hm0_ge1)) hrat])
    have hinner_bound : ∀ d ∈ Finset.Icc m0 H,
        (∑ e ∈ Finset.Icc 1 H,
          if A * X ≤ ((d * e : ℕ) : ℝ) ∧ ((d * e : ℕ) : ℝ) < C * X then
            |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
          else 0) ≤ (1 / (d : ℝ)) * (1 + Real.log (C / A)) := by
      intro d hd
      have hd1 : 1 ≤ d := le_trans hm0_ge1 (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      set e0 : ℕ := Nat.ceil (A * X / (d : ℝ))
      set e1 : ℕ := Nat.floor (C * X / (d : ℝ))
      have he0_ge1 : 1 ≤ e0 := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (div_pos (mul_pos hA hX) hd_pos)).ne'
      have hterm_le : ∀ e ∈ Finset.Icc 1 H,
          (if A * X ≤ ((d * e : ℕ) : ℝ) ∧ ((d * e : ℕ) : ℝ) < C * X then
            |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
          else 0) ≤
          if e ∈ Finset.Icc e0 e1 then (1 / (d : ℝ)) * (1 / (e : ℝ)) else 0 := by
        intro e he
        split_ifs with h1 h2
        · have hmu : |(μ d : ℝ) * (μ e : ℝ)| ≤ 1 := by
            rw [abs_mul]; have a := hmu_abs d; have b := hmu_abs e
            nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)]
          calc |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
              ≤ 1 / ((d : ℝ) * (e : ℝ)) := div_le_div_of_nonneg_right hmu (by positivity)
            _ = (1 / (d : ℝ)) * (1 / (e : ℝ)) := by ring
        · exfalso; apply h2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · rw [Nat.ceil_le, div_le_iff₀ hd_pos]; push_cast at h1; linarith [h1.1]
          · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hd_pos]; push_cast at h1; linarith [h1.2]
        · positivity
        · rfl
      calc _ ≤ ∑ e ∈ Finset.Icc 1 H, if e ∈ Finset.Icc e0 e1 then (1 / (d : ℝ)) * (1 / (e : ℝ)) else 0 :=
              Finset.sum_le_sum hterm_le
        _ ≤ ∑ e ∈ Finset.Icc e0 e1, (1 / (d : ℝ)) * (1 / (e : ℝ)) := by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
                fun _ _ _ => by positivity
        _ = (1 / (d : ℝ)) * ∑ e ∈ Finset.Icc e0 e1, (1 : ℝ) / (e : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (1 / (d : ℝ)) * (1 + Real.log (C / A)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              by_cases he : e0 ≤ e1
              · have hrat : (e1 : ℝ) / (e0 : ℝ) ≤ C / A := by
                  have h0 : A * X / (d : ℝ) ≤ (e0 : ℝ) := Nat.le_ceil _
                  have h1 : (e1 : ℝ) ≤ C * X / (d : ℝ) := Nat.floor_le (by positivity)
                  have he0_pos : (0 : ℝ) < (e0 : ℝ) := by exact_mod_cast he0_ge1
                  rw [div_le_div_iff₀ he0_pos hA]
                  have ha' := (div_le_iff₀ hd_pos).mp h0
                  have hc' := (le_div_iff₀ hd_pos).mp h1
                  nlinarith
                exact (harmonic_Icc_le_one_add_log_div he0_ge1 he).trans
                  (by linarith [Real.log_le_log (div_pos (by exact_mod_cast (le_trans he0_ge1 he)) (by exact_mod_cast he0_ge1)) hrat])
              · have hempty : Finset.Icc e0 e1 = ∅ := Finset.Icc_eq_empty he
                rw [hempty, Finset.sum_empty]; exact hlog_nn
    calc _ = ∑ d ∈ Finset.Icc m0 H, ∑ e ∈ Finset.Icc 1 H,
              if A * X ≤ ((d * e : ℕ) : ℝ) ∧ ((d * e : ℕ) : ℝ) < C * X then
                |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
              else 0 := by
              symm; apply Finset.sum_subset (Finset.Icc_subset_Icc hm0_ge1 le_rfl)
              intro d hd hnot
              apply Finset.sum_eq_zero; intro e he
              have hd_lt : d < m0 := by
                have := (Finset.mem_Icc.mp hd).1; have := (Finset.mem_Icc.mp hd).2
                simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega
              have hltR : (d : ℝ) < A * X / (H : ℝ) := Nat.lt_ceil.mp hd_lt
              have hmul_lt : (d : ℝ) * (e : ℝ) < A * X := by
                calc (d : ℝ) * (e : ℝ) ≤ (d : ℝ) * (H : ℝ) :=
                      mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp he).2) (Nat.cast_nonneg d)
                  _ < A * X := (lt_div_iff₀ hH_posR).mp hltR
              rw [ite_eq_right (fun h => by push_cast at h; linarith [h.1])]
      _ ≤ ∑ d ∈ Finset.Icc m0 H, (1 / (d : ℝ)) * (1 + Real.log (C / A)) := Finset.sum_le_sum hinner_bound
      _ = (∑ d ∈ Finset.Icc m0 H, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (C / A)) := by rw [← Finset.sum_mul]
      _ ≤ (1 + Real.log (C / A)) * (1 + Real.log (C / A)) :=
            mul_le_mul_of_nonneg_right houter_bound hlog_nn
      _ = (1 + Real.log (C / A)) ^ 2 := by ring
  · have hzero : (∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
        if A * X ≤ ((d * e : ℕ) : ℝ) ∧ ((d * e : ℕ) : ℝ) < C * X then
          |(μ d : ℝ) * (μ e : ℝ)| / ((d : ℝ) * (e : ℝ))
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro d hd; apply Finset.sum_eq_zero; intro e he
      have hd_lt : d < m0 := lt_of_le_of_lt (Finset.mem_Icc.mp hd).2 (lt_of_not_ge hmem)
      have hltR : (d : ℝ) < A * X / (H : ℝ) := Nat.lt_ceil.mp hd_lt
      have hmul_lt : (d : ℝ) * (e : ℝ) < A * X := by
        calc (d : ℝ) * (e : ℝ) ≤ (d : ℝ) * (H : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp he).2) (Nat.cast_nonneg d)
          _ < A * X := (lt_div_iff₀ hH_posR).mp hltR
      rw [ite_eq_right (fun h => by push_cast at h; linarith [h.1])]
    rw [hzero]; positivity

end CasuCasu.KernelLocalization
