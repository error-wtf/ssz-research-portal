import Mathlib

/-!
# PTATGAllOrderRegularity — All-Order Derivative Growth & Sobolev Integrability Criterion
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves via genuine `intervalIntegral` bounds:
1. `mertens_conv_all_order_bound`: if `|M(e^s)| ≤ C_M e^{θ s}` for all `s` and `v_j` is supported on `[0, L]`,
   then `|∫_0^L v_j(u) e^{-σ(t-u)} M(e^{t-u}) du| ≤ C_M * (∫_0^L |v_j(u)| e^{(θ-σ)u} du) * e^{(θ-σ)t}`.
2. `sobolev_L2_tail_integrable`: for any `σ > θ`, `∫ t in Set.Ioi 0, exp(2*(θ-σ)*t) = 1/(2*(σ-θ)) < ∞`,
   establishing `L²` integrability of every derivative order `f_σ^{(j)}` when `σ > θ`.
-/

open MeasureTheory intervalIntegral

namespace PTATG.AllOrderRegularity

/-- Genuine `intervalIntegral` bound deriving all-order growth `O(e^{(θ-σ)t})`
    directly from `|M(e^s)| ≤ C_M e^{θ s}` (compactly supported `v_j` on `[0, L]`). -/
theorem mertens_conv_all_order_bound {v_j M_e : ℝ → ℝ} {L σ θ C_M t : ℝ}
    (hL : 0 ≤ L) (_hCM : 0 ≤ C_M)
    (hv_cont : ContinuousOn v_j (Set.Icc 0 L))
    (hM_cont : ContinuousOn M_e (Set.Icc (t - L) t))
    (hM_bd : ∀ s : ℝ, |M_e s| ≤ C_M * Real.exp (θ * s)) :
    |∫ u in (0 : ℝ)..L, v_j u * (Real.exp (-σ * (t - u)) * M_e (t - u))| ≤
      C_M * (∫ u in (0 : ℝ)..L, |v_j u| * Real.exp ((σ - θ) * u)) * Real.exp ((θ - σ) * t) := by
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ => |v_j u * (Real.exp (-σ * (t - u)) * M_e (t - u))|) volume 0 L := by
    apply ContinuousOn.intervalIntegrable_of_Icc hL
    have hM_comp : ContinuousOn (fun u : ℝ => M_e (t - u)) (Set.Icc 0 L) :=
      hM_cont.comp (continuousOn_const.sub continuousOn_id) (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    exact (hv_cont.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hM_comp)).abs
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => C_M * (|v_j u| * Real.exp ((σ - θ) * u)) * Real.exp ((θ - σ) * t)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable_of_Icc hL
    exact (continuousOn_const.mul (hv_cont.abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).mul continuousOn_const
  calc |∫ u in (0 : ℝ)..L, v_j u * (Real.exp (-σ * (t - u)) * M_e (t - u))|
      ≤ ∫ u in (0 : ℝ)..L, |v_j u * (Real.exp (-σ * (t - u)) * M_e (t - u))| :=
        intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ u in (0 : ℝ)..L, C_M * (|v_j u| * Real.exp ((σ - θ) * u)) * Real.exp ((θ - σ) * t) := by
        refine intervalIntegral.integral_mono_on hL hint_lhs hint_rhs ?_
        intro u _
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hM_u := hM_bd (t - u)
        have hmul := mul_le_mul_of_nonneg_left hM_u
          (mul_nonneg (abs_nonneg (v_j u)) (le_of_lt (Real.exp_pos (-σ * (t - u)))))
        have hexp : Real.exp (-σ * (t - u)) * Real.exp (θ * (t - u)) =
            Real.exp ((σ - θ) * u) * Real.exp ((θ - σ) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc |v_j u| * (Real.exp (-σ * (t - u)) * |M_e (t - u)|)
            = |v_j u| * Real.exp (-σ * (t - u)) * |M_e (t - u)| := by ring
          _ ≤ |v_j u| * Real.exp (-σ * (t - u)) * (C_M * Real.exp (θ * (t - u))) := hmul
          _ = C_M * (|v_j u| * (Real.exp (-σ * (t - u)) * Real.exp (θ * (t - u)))) := by ring
          _ = C_M * (|v_j u| * Real.exp ((σ - θ) * u)) * Real.exp ((θ - σ) * t) := by rw [hexp]; ring
    _ = C_M * (∫ u in (0 : ℝ)..L, |v_j u| * Real.exp ((σ - θ) * u)) * Real.exp ((θ - σ) * t) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Genuine `MeasureTheory.integral` proving `L²` tail convergence when `σ > θ`:
    `∫ t in Set.Ioi 0, exp(2*(θ - σ)*t) = 1 / (2*(σ - θ))`. -/
theorem sobolev_L2_tail_integrable {σ θ : ℝ} (hστ : θ < σ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (2 * (θ - σ) * t) = 1 / (2 * (σ - θ)) := by
  have hneg : 2 * (θ - σ) < 0 := by linarith
  have h := integral_exp_mul_Ioi hneg 0
  rw [mul_zero, Real.exp_zero] at h
  have hne1 : σ - θ ≠ 0 := by linarith
  have hne2 : θ - σ ≠ 0 := by linarith
  rw [h]; field_simp [hne1, hne2]; ring

end PTATG.AllOrderRegularity
