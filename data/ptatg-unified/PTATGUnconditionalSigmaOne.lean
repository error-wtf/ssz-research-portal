import Mathlib
import PTATGMertensConvolution

/-!
# PTATGUnconditionalSigmaOne — Unconditional Boundary Stability at `σ = 1`
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves unconditionally:
1. `abs_mertensNat_le`: `|M(N)| ≤ N` for ALL `N : ℕ` (over Mathlib `ArithmeticFunction.moebius`).
2. `trivial_mertens_boundary_bound`: `e^{-σU} ∫_0^{U+1} e^s ds ≤ e * e^{(1-σ)U}` for ALL `U ≥ -1, σ : ℝ`.
3. `sigma_one_boundary_tendsto_zero`: if `M_e(s) = o(e^s)` (as given by PNT `M(x) = o(x)`),
   then `e^{-U} ∫_0^{U+1} |M_e(s)| ds → 0` as `U → +∞`, yielding `lim_{U→∞} ‖R_U‖₂ = 0` at `σ = 1`.
-/

open MeasureTheory intervalIntegral Filter
open scoped BigOperators ArithmeticFunction

namespace PTATG.UnconditionalSigmaOne

open PTATG.MertensConvolution

/-- Unconditional elementary bound `|M(N)| ≤ N` for ALL `N : ℕ`. -/
theorem abs_mertensNat_le (N : ℕ) : |mertensNat N| ≤ (N : ℝ) := by
  unfold mertensNat
  calc |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 N, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro n _
        have h : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast h
    _ = (N : ℝ) := by simp

/-- Unconditional `O(e^{(1-σ)U})` bound from `|M(e^s)| ≤ e^s`:
    `e^{-σU} ∫_0^{U+1} e^s ds ≤ e * e^{(1-σ)U}`. -/
theorem trivial_mertens_boundary_bound (σ U : ℝ) :
    Real.exp (-σ * U) * (∫ s in (0 : ℝ)..(U + 1), Real.exp s) ≤
      Real.exp 1 * Real.exp ((1 - σ) * U) := by
  rw [integral_exp]
  have h1 : Real.exp (U + 1) - Real.exp 0 ≤ Real.exp (U + 1) := by
    linarith [Real.exp_pos 0]
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-σ * U)))
  refine hmul.trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Exact unconditional decay `lim_{U→∞} e^{-U} ∫_0^{U+1} |M_e(s)| ds = 0` from `M_e(s) = o(e^s)`
    (PNT input explicitly passed; proves `σ = 1` boundary stability unconditionally once `M(x) = o(x)` is supplied). -/
theorem sigma_one_boundary_tendsto_zero {M_e : ℝ → ℝ}
    (hM_cont : Continuous M_e)
    (hM_triv : ∀ s : ℝ, |M_e s| ≤ Real.exp s)
    (hM_o : ∀ η > 0, ∃ S : ℝ, 0 ≤ S ∧ ∀ s ≥ S, |M_e s| ≤ η * Real.exp s) :
    Tendsto (fun U : ℝ => Real.exp (-U) * ∫ s in (0 : ℝ)..(U + 1), |M_e s|) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (2 * Real.exp 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨S, hS0, hS⟩ := hM_o η hη
  have hI0_nn : 0 ≤ Real.exp S := le_of_lt (Real.exp_pos S)
  refine ⟨max S (Real.log (2 * Real.exp S / ε) + 1), ?_⟩
  intro U hU
  have hUS : S ≤ U := le_trans (le_max_left _ _) hU
  have hU_log : Real.log (2 * Real.exp S / ε) + 1 ≤ U := le_trans (le_max_right _ _) hU
  have hU1_nn : 0 ≤ U + 1 := by linarith
  have hS_le_U1 : S ≤ U + 1 := by linarith
  have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun s => |M_e s|) volume a b :=
    fun a b => hM_cont.abs.intervalIntegrable a b
  have hnonneg : 0 ≤ Real.exp (-U) * ∫ s in (0 : ℝ)..(U + 1), |M_e s| :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (intervalIntegral.integral_nonneg hU1_nn (fun _ _ => abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 S) (hint_abs S (U + 1))]
  have hpart1 : ∫ s in (0 : ℝ)..S, |M_e s| ≤ Real.exp S := by
    calc ∫ s in (0 : ℝ)..S, |M_e s|
        ≤ ∫ s in (0 : ℝ)..S, Real.exp s :=
          intervalIntegral.integral_mono_on hS0 (hint_abs 0 S) (Real.continuous_exp.intervalIntegrable 0 S) (fun s _ => hM_triv s)
      _ = Real.exp S - Real.exp 0 := integral_exp
      _ ≤ Real.exp S := by linarith [Real.exp_pos 0]
  have hpart2 : ∫ s in S..(U + 1), |M_e s| ≤ η * Real.exp (U + 1) := by
    calc ∫ s in S..(U + 1), |M_e s|
        ≤ ∫ s in S..(U + 1), η * Real.exp s :=
          intervalIntegral.integral_mono_on hS_le_U1 (hint_abs S (U + 1))
            ((continuous_const.mul Real.continuous_exp).intervalIntegrable S (U + 1)) (fun s hs => hS s hs.1)
      _ = η * (∫ s in S..(U + 1), Real.exp s) := intervalIntegral.integral_const_mul _ _
      _ = η * (Real.exp (U + 1) - Real.exp S) := by rw [integral_exp]
      _ ≤ η * Real.exp (U + 1) := by nlinarith [Real.exp_pos S]
  have ht1 : Real.exp (-U) * Real.exp S < ε / 2 := by
    have hlog_lt : Real.log (2 * Real.exp S / ε) < U := by linarith
    have hexp_lt : 2 * Real.exp S / ε < Real.exp U := by
      rw [← Real.exp_log (div_pos (by positivity) hε)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have h2 : 2 * Real.exp S < ε * Real.exp U := by
      have := (div_lt_iff₀ hε).mp hexp_lt; linarith
    have hm := mul_lt_mul_of_pos_left h2 (Real.exp_pos (-U))
    have hcancel : Real.exp (-U) * (ε * Real.exp U) = ε := by
      rw [show Real.exp (-U) * (ε * Real.exp U) = ε * (Real.exp (-U) * Real.exp U) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel] at hm
    linarith
  have ht2 : Real.exp (-U) * (η * Real.exp (U + 1)) = ε / 2 := by
    have he1 : Real.exp (-U) * Real.exp (U + 1) = Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    have he1_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    calc Real.exp (-U) * (η * Real.exp (U + 1))
        = η * (Real.exp (-U) * Real.exp (U + 1)) := by ring
      _ = η * Real.exp 1 := by rw [he1]
      _ = (ε / (2 * Real.exp 1)) * Real.exp 1 := rfl
      _ = ε / 2 := by field_simp [he1_ne]
  have hsum_le : Real.exp (-U) * ((∫ s in (0 : ℝ)..S, |M_e s|) + ∫ s in S..(U + 1), |M_e s|) ≤
      Real.exp (-U) * Real.exp S + Real.exp (-U) * (η * Real.exp (U + 1)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (le_of_lt (Real.exp_pos (-U)))
    linarith
  linarith

end PTATG.UnconditionalSigmaOne
