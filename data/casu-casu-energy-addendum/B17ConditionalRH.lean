import Mathlib
import B17HighFrequencyShield
import A11DirectClosure

/-!
# B17ConditionalRH — Conditional RH Transfer from B17 Reduced Directed Integral

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B17HighFrequencyShield` + `A11DirectClosure`.
Status label: `CONDITIONAL_TRANSFER` (0 `HybridB4` / `PTATGHybrid` / `grh-compact` imports,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 custom axioms).

Connects the unconditional B17.8 reduction
`CasuCasu.B17HighFrequencyShield.elemT_eq_reduced_directed_integral` to the analytic consumer
`RH.A11.Closure.riemannHypothesis_of_elem_producer`, reducing Mathlib's `RiemannHypothesis` to the
one-sided upper bound on the strictly real reduced directed integral:
```lean
∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
  ∀ X : ℝ, 256 ≤ X → reducedDirectedIntegral X ≤ C * X ^ (-(1 : ℝ) / 2 + ε)
```

**Explicit honesty statement:** Proving this upper bound unconditionally (step B17.9) and
obtaining a standalone unconditional proof of `RiemannHypothesis` remain `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B17ConditionalRH

open CasuCasu.B17HighFrequencyShield
open CasuCasu.A11CoprimeReduction
open RH.A11.Elem RH.A11.Dirichlet RH.A11.Arith RH.A11.Closure

/-- Elementary uniform bound `|elemT X| ≤ 2` for all `X ≥ 1`. -/
theorem abs_elemT_le_two {X : ℝ} (hX : 1 ≤ X) : |elemT X| ≤ 2 := by
  have hX_pos : 0 < X := by linarith
  rw [elemT_eq_finset_two_intervals hX_pos]
  let a : ℕ := Nat.ceil (RH.A11.Elem.eA * X)
  let b : ℕ := Nat.ceil (RH.A11.Elem.eB * X)
  let c : ℕ := Nat.ceil (RH.A11.Elem.eC * X)
  let g : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)
  have hab : a ≤ b := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hX_pos.le)
  have hbc : b ≤ c := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX_pos.le)
  have hac : a ≤ c := le_trans hab hbc
  have htri : |(∑ n ∈ Finset.Ico a b, g n) - (∑ n ∈ Finset.Ico b c, g n)| ≤
      ∑ n ∈ Finset.Ico a c, |g n| := by
    calc |(∑ n ∈ Finset.Ico a b, g n) - (∑ n ∈ Finset.Ico b c, g n)|
        ≤ |∑ n ∈ Finset.Ico a b, g n| + |∑ n ∈ Finset.Ico b c, g n| := abs_sub _ _
      _ ≤ (∑ n ∈ Finset.Ico a b, |g n|) + (∑ n ∈ Finset.Ico b c, |g n|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ n ∈ Finset.Ico a c, |g n| := by
          rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
              Finset.Ico_union_Ico_eq_Ico hab hbc]
  have hpt : ∀ n ∈ Finset.Ico a c, |g n| ≤ 1 / (RH.A11.Elem.eA * X) := by
    intro n hn
    have hlo : RH.A11.Elem.eA * X ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    have hA_pos : 0 < RH.A11.Elem.eA * X := mul_pos eA_pos hX_pos
    have hn_ne : n ≠ 0 := by intro h0; subst h0; simp at hlo; linarith
    dsimp [g]
    rw [ite_eq_right hn_ne, abs_div, abs_of_pos (lt_of_lt_of_le hA_pos hlo)]
    have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    calc |((μ n : ℤ) : ℝ)| / (n : ℝ)
        ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hmu (lt_of_lt_of_le hA_pos hlo).le
      _ ≤ 1 / (RH.A11.Elem.eA * X) := one_div_le_one_div_of_le hA_pos hlo
  have hcard : ((Finset.Ico a c).card : ℝ) ≤ (RH.A11.Elem.eC - RH.A11.Elem.eA) * X + 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hac]
    have ha_ge : RH.A11.Elem.eA * X ≤ (a : ℝ) := Nat.le_ceil _
    have hc_lt : (c : ℝ) < RH.A11.Elem.eC * X + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg eC_pos.le hX_pos.le)
    linarith
  have hA_pos : 0 < RH.A11.Elem.eA * X := mul_pos eA_pos hX_pos
  calc |(∑ n ∈ Finset.Ico a b, g n) - (∑ n ∈ Finset.Ico b c, g n)|
      ≤ ∑ n ∈ Finset.Ico a c, |g n| := htri
    _ ≤ ∑ _n ∈ Finset.Ico a c, (1 / (RH.A11.Elem.eA * X)) := Finset.sum_le_sum hpt
    _ = ((Finset.Ico a c).card : ℝ) * (1 / (RH.A11.Elem.eA * X)) := by simp
    _ ≤ ((RH.A11.Elem.eC - RH.A11.Elem.eA) * X + 1) * (1 / (RH.A11.Elem.eA * X)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (RH.A11.Elem.eC - RH.A11.Elem.eA) / RH.A11.Elem.eA + 1 / (RH.A11.Elem.eA * X) := by
        field_simp [eA_pos.ne', hX_pos.ne']
    _ ≤ 2 := by
        have h1 : 1 / (RH.A11.Elem.eA * X) ≤ 1 / RH.A11.Elem.eA :=
          one_div_le_one_div_of_le eA_pos (by nlinarith [eA_pos])
        unfold RH.A11.Elem.eA at h1
        unfold RH.A11.Elem.eA RH.A11.Elem.eC
        linarith

/-- Conditional transfer from a one-sided `O_ε(X^(-1/2 + ε))` upper bound on the strictly real
reduced directed integral `reducedDirectedIntegral X` (for `X ≥ 256`) to Mathlib's
`RiemannHypothesis`.

**Honest status:** The hypothesis (Casu–Casu step B17.9) and standalone `RiemannHypothesis`
remain `STRICTLY OPEN`. -/
theorem riemannHypothesis_of_b17_reduced_producer
    (hprod : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : ℝ, 256 ≤ X → reducedDirectedIntegral X ≤ C * X ^ (-(1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  refine RH.A11.Closure.riemannHypothesis_of_elem_producer fun ε hε0 _hε1 => ?_
  obtain ⟨C_p, hC_p_nn, hC_p⟩ := hprod ε hε0
  obtain ⟨C_err, hC_err_pos, hC_err⟩ := elemT_eq_reduced_directed_integral hε0
  refine ⟨max (C_p + C_err) 32, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hpow_eq : X ^ (-1 / 2 + ε) = X ^ (-(1 : ℝ) / 2 + ε) := by
    congr 1
  rw [hpow_eq]
  have hpow_nn : 0 ≤ X ^ (-(1 : ℝ) / 2 + ε) := Real.rpow_nonneg hX_pos.le _
  by_cases h256 : 256 ≤ X
  · have h1 := hC_p X h256
    have h2 := (abs_le.mp (hC_err X h256)).2
    have h3 : -elemT X ≤ (C_p + C_err) * X ^ (-(1 : ℝ) / 2 + ε) := by linarith
    have h4 : (C_p + C_err) * X ^ (-(1 : ℝ) / 2 + ε) ≤
        max (C_p + C_err) 32 * X ^ (-(1 : ℝ) / 2 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
    linarith
  · push Not at h256
    have htriv : -2 ≤ elemT X := (abs_le.mp (abs_elemT_le_two hX)).1
    have hpow_ge : (1 : ℝ) / 16 ≤ X ^ (-(1 : ℝ) / 2 + ε) := by
      calc (1 : ℝ) / 16 = ((256 : ℝ)) ^ (-(1 : ℝ) / 2) := by
            rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num,
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
            norm_num
        _ ≤ X ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos hX_pos h256.le (by norm_num)
        _ ≤ X ^ (-(1 : ℝ) / 2 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have h32 : 2 ≤ 32 * X ^ (-(1 : ℝ) / 2 + ε) := by linarith
    have hmax : 32 * X ^ (-(1 : ℝ) / 2 + ε) ≤
        max (C_p + C_err) 32 * X ^ (-(1 : ℝ) / 2 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn
    linarith

end CasuCasu.B17ConditionalRH
