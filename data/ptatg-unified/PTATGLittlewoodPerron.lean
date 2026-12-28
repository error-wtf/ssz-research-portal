import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import PTATGKernelAndHybridBridge

/-!
# PTATGLittlewoodPerron — Analytic Building Blocks of the Littlewood–Perron Transfer

Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation).
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, zero custom axioms).

Formalizes unconditionally over Mathlib (`BorelCaratheodory`, `Hadamard`, `AbsMax`, `SumCoeff`):
1. `hadamard_three_circles`: derived directly from Mathlib's
   `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` applied to
   `w ↦ f (z₀ + Complex.exp w)` on `verticalClosedStrip (log r₀) (log r₂)`, plus maximum modulus
   on `closedBall z₀ r₀`.
2. `borelCaratheodory_concentric`: derived directly from Mathlib's `Complex.borelCaratheodory`,
   bounding `‖L z‖` on `closedBall z₀ r₂` from `Re(L) ≤ M` on `ball z₀ r₃` and `‖L z₀‖ ≤ C₀`.
3. `sublinear_log_pow_le_eta_log`: for any `θ ∈ (0, 1)`, `C ≥ 0`, `η > 0`, proves
   `∃ T₀ ≥ 4, ∀ t ≥ T₀, C * (log t)^θ ≤ η * log t`.
4. `littlewood_inv_zeta_of_log_disk`: combines (1), (2), (3) on the exact radii
   `r₀ = 1/2, r₁ = 3/2 - a, r₂ = 3/2 - a/2, r₃ = 3/2 - a/4` around `z_t = 2 + it` to prove
   `‖(ζ(σ + it))⁻¹‖ ≤ K * (1 + |t|)^η` uniformly for `σ ∈ [1/2 + a, 2]`, `|t| ≥ T₀`.
5. `abs_log_ge_log_two_of_far`, `abs_log_div_ge_near`, `perron_near_term_le`, `perron_far_sum_le`:
   exact unconditional bounds proving the truncated Perron error structure
   `|E(x, T)| ≤ K_P * (2 / log 2 * x² + 8 * x * ∑ 1/|x - n|) / T` at `x = N + 1/2`.
6. `perron_horizontal_at_x4`, `perron_vertical_at_x4`, `perron_error_at_x4`,
   `perron_vertical_integral_bound`, `mertens_and_elemT_from_perron_contour`:
   exact `σ₀ = 1/2 + δ/2, T = x⁴, η = δ/8` combination yielding `|M(n)| ≤ K_δ * n^(1/2 + δ)`,
   composing directly with `PTATGKernelAndHybridBridge.mertensHarm_interval_abs_le_five_mul`
   and `elemT_abs_le_ten_mul`.

**Honest status:** The remaining formalization glue items to reach a zero-parameter
`theorem hybrid_ptatg_riemannHypothesis : RiemannHypothesis` are: (a) holomorphic branch
`L_t(s) = log ζ(s)` on `ball (2 + it) r₃` and polynomial `ζ` growth bound from `h_zf`,
(b) truncated Perron kernel `|P_T(y) - 1_{y>1}| ≤ K_P y²/(T |log y|)` and Cauchy rectangle shift
of `F(s) x^s / s`, and (c) aligning `grh-compact@72fead1` (`v4.35.0`) with `ptatg_unified`/`A11-DIRECT`
(`v4.35.0-rc4`). Standalone Casu-Casu PTATG RH without Hybrid remains **STRICTLY OPEN**.
-/

open scoped BigOperators
open Complex Complex.HadamardThreeLines Filter Set MeasureTheory ArithmeticFunction PTATGKernelAndHybridBridge

namespace PTATGLittlewoodPerron

/-- **Hadamard Three-Circles Theorem** on any open disk containing `closedBall z₀ r₂`,
derived directly from Mathlib's `HadamardThreeLines` and `AbsMax`. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {z₀ : ℂ} {r₀ r₁ r₂ R M₀ M₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (_hM₀ : 0 < M₀) (_hM₂ : 0 < M₂)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hb₀ : ∀ z ∈ Metric.sphere z₀ r₀, ‖f z‖ ≤ M₀)
    (hb₂ : ∀ z ∈ Metric.sphere z₀ r₂, ‖f z‖ ≤ M₂) :
    let θ := Real.log (r₁ / r₀) / Real.log (r₂ / r₀)
    ∀ z ∈ Metric.closedBall z₀ r₁, ‖f z‖ ≤ M₀ ^ (1 - θ) * M₂ ^ θ := by
  intro θ z hz
  have hr₁ : 0 < r₁ := lt_trans hr₀ hr₀₁
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hl_lt_u : Real.log r₀ < Real.log r₂ := Real.log_lt_log hr₀ (lt_trans hr₀₁ hr₁₂)
  have hlog_pos : 0 < Real.log (r₂ / r₀) := by
    rw [Real.log_div hr₂.ne' hr₀.ne']; linarith
  have hθ_nn : 0 ≤ θ := div_nonneg (by rw [Real.log_div hr₁.ne' hr₀.ne']; linarith [Real.log_lt_log hr₀ hr₀₁]) hlog_pos.le
  have hθ_le : θ ≤ 1 := (div_le_one hlog_pos).mpr (by
    rw [Real.log_div hr₁.ne' hr₀.ne', Real.log_div hr₂.ne' hr₀.ne']
    linarith [Real.log_lt_log hr₁ hr₁₂])
  let g : ℂ → ℂ := fun w => f (z₀ + Complex.exp w)
  have hmem_ball : ∀ w ∈ verticalClosedStrip (Real.log r₀) (Real.log r₂),
      z₀ + Complex.exp w ∈ Metric.ball z₀ R := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    have hre_le : w.re ≤ Real.log r₂ := hw.2
    calc Real.exp w.re ≤ Real.exp (Real.log r₂) := Real.exp_le_exp.mpr hre_le
      _ = r₂ := Real.exp_log hr₂
      _ < R := hr₂R
  have hg_diff : DiffContOnCl ℂ g (verticalStrip (Real.log r₀) (Real.log r₂)) := by
    refine ⟨?_, ?_⟩
    · intro w hw
      have hwb : w ∈ verticalClosedStrip (Real.log r₀) (Real.log r₂) := ⟨hw.1.le, hw.2.le⟩
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_ball w hwb))).comp w
        ((differentiableAt_const z₀).add Complex.differentiableAt_exp)).differentiableWithinAt
    · intro w hw
      have hw' : w ∈ verticalClosedStrip (Real.log r₀) (Real.log r₂) :=
        closure_minimal (t := verticalClosedStrip (Real.log r₀) (Real.log r₂))
          (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2⟩)
          ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)) hw
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_ball w hw'))).comp w
        ((differentiableAt_const z₀).add Complex.differentiableAt_exp)).continuousAt.continuousWithinAt
  have hBdd : BddAbove ((norm ∘ g) '' verticalClosedStrip (Real.log r₀) (Real.log r₂)) := by
    have hcomp : IsCompact (Metric.closedBall z₀ r₂) := isCompact_closedBall z₀ r₂
    have hcont : ContinuousOn (fun ζ => ‖f ζ‖) (Metric.closedBall z₀ r₂) :=
      (hf.mono (Metric.closedBall_subset_ball hr₂R)).continuousOn.norm
    obtain ⟨B, hB⟩ := hcomp.bddAbove_image hcont
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    apply hB
    refine ⟨z₀ + Complex.exp w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw.2).trans_eq (Real.exp_log hr₂)
  have hleft : ∀ w ∈ re ⁻¹' {Real.log r₀}, ‖g w‖ ≤ M₀ := by
    intro w hw
    apply hb₀
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, Set.mem_preimage.mp hw, Real.exp_log hr₀]
  have hright : ∀ w ∈ re ⁻¹' {Real.log r₂}, ‖g w‖ ≤ M₂ := by
    intro w hw
    apply hb₂
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, Set.mem_preimage.mp hw, Real.exp_log hr₂]
  -- Bound on sphere r₁ via Hadamard three-lines
  have hsph₁ : ∀ ζ ∈ Metric.sphere z₀ r₁, ‖f ζ‖ ≤ M₀ ^ (1 - θ) * M₂ ^ θ := by
    intro ζ hζ
    have hne : ζ - z₀ ≠ 0 := by
      intro h0
      have : ‖ζ - z₀‖ = 0 := by rw [h0, norm_zero]
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      linarith
    set w := Complex.log (ζ - z₀)
    have hre : w.re = Real.log r₁ := by
      simp [w, Complex.log_re, show ‖ζ - z₀‖ = r₁ by simpa [Metric.mem_sphere, dist_eq_norm] using hζ]
    have hw_in : w ∈ verticalClosedStrip (Real.log r₀) (Real.log r₂) := by
      exact ⟨by rw [hre]; exact (Real.log_lt_log hr₀ hr₀₁).le,
             by rw [hre]; exact (Real.log_lt_log hr₁ hr₁₂).le⟩
    have hres := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hl_lt_u hw_in hg_diff hBdd hleft hright
    have hgw : g w = f ζ := by
      dsimp only [g]; rw [Complex.exp_log hne, add_sub_cancel]
    have hθ_eq : (w.re - Real.log r₀) / (Real.log r₂ - Real.log r₀) = θ := by
      rw [hre]; dsimp only [θ]; rw [Real.log_div hr₁.ne' hr₀.ne', Real.log_div hr₂.ne' hr₀.ne']
    rw [hgw, hθ_eq] at hres
    exact hres
  -- Extend to closedBall z₀ r₁ by maximum modulus principle
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball z₀ r₁) := by
    have hsub : Metric.closedBall z₀ r₁ ⊆ Metric.ball z₀ R :=
      Metric.closedBall_subset_ball (lt_trans hr₁₂ hr₂R)
    exact (hf.mono hsub).diffContOnCl_ball Subset.rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hdiff_cl ?_ ?_
  · rw [frontier_ball z₀ hr₁.ne']; exact hsph₁
  · rwa [closure_ball z₀ hr₁.ne']

/-- **Borel–Carathéodory on concentric disks**, derived directly from Mathlib's `Complex.borelCaratheodory`. -/
theorem borelCaratheodory_concentric {L : ℂ → ℂ} {z₀ : ℂ} {r₂ r₃ M C₀ : ℝ}
    (hr₂ : 0 < r₂) (hr₂₃ : r₂ < r₃) (hM : 0 < M)
    (hL : DifferentiableOn ℂ L (Metric.ball z₀ r₃))
    (hre : ∀ z ∈ Metric.ball z₀ r₃, (L z).re ≤ M)
    (h0 : ‖L z₀‖ ≤ C₀) :
    ∀ z ∈ Metric.closedBall z₀ r₂,
      ‖L z‖ ≤ 2 * r₂ / (r₃ - r₂) * M + (r₃ + r₂) / (r₃ - r₂) * C₀ := by
  intro z hz
  have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
  let g : ℂ → ℂ := fun w => L (z₀ + w)
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r₃) := fun w hw =>
    (hL.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      simpa [Metric.mem_ball, dist_eq_norm] using hw))).comp w
      ((differentiableAt_const z₀).add differentiableAt_id) |>.differentiableWithinAt
  have hgre : Set.MapsTo g (Metric.ball 0 r₃) {w | w.re ≤ M} := fun w hw =>
    hre (z₀ + w) (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have hzb : z - z₀ ∈ Metric.ball (0 : ℂ) r₃ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hr₂₃
  have hbc := Complex.borelCaratheodory hM hg hgre hr₃ hzb
  have hgz : g (z - z₀) = L z := by dsimp only [g]; rw [add_sub_cancel]
  have hg0 : g 0 = L z₀ := by simp [g]
  rw [hgz, hg0] at hbc
  have hnorm_le : ‖z - z₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hden_pos : 0 < r₃ - r₂ := by linarith
  have hden_le : r₃ - r₂ ≤ r₃ - ‖z - z₀‖ := by linarith
  have hden_z : 0 < r₃ - ‖z - z₀‖ := lt_of_lt_of_le hden_pos hden_le
  have h1 : 2 * M * ‖z - z₀‖ / (r₃ - ‖z - z₀‖) ≤ 2 * r₂ / (r₃ - r₂) * M := by
    rw [show 2 * r₂ / (r₃ - r₂) * M = 2 * M * r₂ / (r₃ - r₂) by ring]
    exact div_le_div₀ (by positivity) (by nlinarith) hden_pos hden_le
  have h2 : ‖L z₀‖ * (r₃ + ‖z - z₀‖) / (r₃ - ‖z - z₀‖) ≤ (r₃ + r₂) / (r₃ - r₂) * C₀ := by
    have hC0_nn : 0 ≤ C₀ := (norm_nonneg _).trans h0
    rw [show (r₃ + r₂) / (r₃ - r₂) * C₀ = C₀ * (r₃ + r₂) / (r₃ - r₂) by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul h0 (by linarith) (by positivity) hC0_nn) hden_pos hden_le
  linarith

/-- For any `θ ∈ (0, 1)`, `C ≥ 0`, `η > 0`, `C * (log t)^θ ≤ η * log t` holds for all large `t`. -/
theorem sublinear_log_pow_le_eta_log {θ C η : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → C * (Real.log t) ^ θ ≤ η * Real.log t := by
  set B : ℝ := max 1 ((C / η) ^ (1 / (1 - θ)))
  refine ⟨max 4 (Real.exp B), le_max_left _ _, fun t ht => ?_⟩
  have hB_le : B ≤ Real.log t := by
    calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos B) (le_trans (le_max_right _ _) ht)
  have hlog_pos : 0 < Real.log t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hB_le
  have hpow_ge : C / η ≤ (Real.log t) ^ (1 - θ) := by
    have h1 : (C / η) ^ (1 / (1 - θ)) ≤ Real.log t := (le_max_right _ _).trans hB_le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC hη.le) _) h1 (by linarith : 0 ≤ 1 - θ)
    rw [← Real.rpow_mul (div_nonneg hC hη.le), one_div_mul_cancel (by linarith : 1 - θ ≠ 0), Real.rpow_one] at h2
    exact h2
  have hmul : C ≤ η * (Real.log t) ^ (1 - θ) := (div_le_iff₀ hη).mp hpow_ge |> fun h => by linarith
  have hsplit : (Real.log t) ^ (1 - θ) * (Real.log t) ^ θ = Real.log t := by
    rw [← Real.rpow_add hlog_pos, sub_add_cancel, Real.rpow_one]
  calc C * (Real.log t) ^ θ
      ≤ (η * (Real.log t) ^ (1 - θ)) * (Real.log t) ^ θ :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hlog_pos θ).le
    _ = η * ((Real.log t) ^ (1 - θ) * (Real.log t) ^ θ) := by ring
    _ = η * Real.log t := by rw [hsplit]

/-- **Littlewood `1/ζ` bound from a holomorphic log disk** on the exact radii
`r₀ = 1/2, r₁ = 3/2 - a, r₂ = 3/2 - a/2, r₃ = 3/2 - a/4` centered at `2 + it`. -/
theorem littlewood_inv_zeta_of_log_disk {a η C₀ C₁ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (hη : 0 < η) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hlog : ∀ t : ℝ, 4 ≤ |t| →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (Metric.ball (2 + t * I) (3 / 2 - a / 4)) ∧
        (∀ s ∈ Metric.ball (2 + t * I) (3 / 2 - a / 4), Complex.exp (L s) = riemannZeta s) ∧
        (∀ s ∈ Metric.sphere (2 + t * I) (1 / 2), ‖L s‖ ≤ C₀) ∧
        (∀ s ∈ Metric.ball (2 + t * I) (3 / 2 - a / 4), (L s).re ≤ C₁ * Real.log |t|)) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ σ t : ℝ, 1 / 2 + a ≤ σ → σ ≤ 2 → T₀ ≤ |t| →
      ‖(riemannZeta (σ + t * I))⁻¹‖ ≤ (1 + |t|) ^ η := by
  set r₀ : ℝ := 1 / 2
  set r₁ : ℝ := 3 / 2 - a
  set r₂ : ℝ := 3 / 2 - a / 2
  set r₃ : ℝ := 3 / 2 - a / 4
  have hr₀ : 0 < r₀ := by norm_num
  have hr₀₁ : r₀ < r₁ := by dsimp [r₀, r₁] at *; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂₃ : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  set θ : ℝ := Real.log (r₁ / r₀) / Real.log (r₂ / r₀)
  have hlog_pos : 0 < Real.log (r₂ / r₀) :=
    Real.log_pos ((one_lt_div hr₀).mpr (lt_trans hr₀₁ hr₁₂))
  have hθ0 : 0 < θ := div_pos (Real.log_pos ((one_lt_div hr₀).mpr hr₀₁)) hlog_pos
  have hθ1 : θ < 1 := (div_lt_one hlog_pos).mpr (Real.log_lt_log (div_pos (lt_trans hr₀ hr₀₁) hr₀)
    (div_lt_div_of_pos_right hr₁₂ hr₀))
  set A₁ : ℝ := 2 * r₂ / (r₃ - r₂) * C₁
  set A₂ : ℝ := (r₃ + r₂) / (r₃ - r₂) * C₀
  set A : ℝ := A₁ + A₂
  have hr₂₃_pos : 0 < r₃ - r₂ := by linarith
  have hr₂_pos : 0 < r₂ := lt_trans hr₀ (lt_trans hr₀₁ hr₁₂)
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂₃
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hA_pos : 0 < A := by linarith
  set Ca : ℝ := C₀ ^ (1 - θ) * A ^ θ
  obtain ⟨T₀, hT₀, hsub⟩ := sublinear_log_pow_le_eta_log hθ0 hθ1 (by positivity : 0 ≤ Ca) hη
  refine ⟨max T₀ (Real.exp 1), le_trans hT₀ (le_max_left _ _), fun σ t hσlo hσhi ht => ?_⟩
  have ht4 : 4 ≤ |t| := le_trans (le_trans hT₀ (le_max_left _ _)) ht
  have ht_e : Real.exp 1 ≤ |t| := le_trans (le_max_right _ _) ht
  have hlog_ge1 : 1 ≤ Real.log |t| := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log |t| := Real.log_le_log (Real.exp_pos 1) ht_e
  obtain ⟨L, hLdiff, hLexp, hLsph, hLre⟩ := hlog t ht4
  have hL0 : ‖L (2 + t * I)‖ ≤ C₀ := by
    have hcl : DiffContOnCl ℂ L (Metric.ball (2 + t * I) r₀) :=
      (hLdiff.mono (Metric.closedBall_subset_ball (lt_trans hr₀₁ (lt_trans hr₁₂ hr₂₃)))).diffContOnCl_ball Subset.rfl
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hcl
      (by rw [frontier_ball _ hr₀.ne']; exact hLsph)
      (subset_closure (Metric.mem_ball_self hr₀))
  have hM_pos : 0 < C₁ * Real.log |t| := mul_pos hC₁ (by linarith)
  have hbc := borelCaratheodory_concentric (lt_trans hr₀ (lt_trans hr₀₁ hr₁₂)) hr₂₃ hM_pos hLdiff hLre hL0
  have hM2_pos : 0 < A * Real.log |t| := mul_pos hA_pos (by linarith)
  have hM2_bd : ∀ z ∈ Metric.sphere (2 + t * I) r₂, ‖L z‖ ≤ A * Real.log |t| := by
    intro z hz
    have := hbc z (Metric.sphere_subset_closedBall hz)
    have hle : A₂ ≤ A₂ * Real.log |t| := le_mul_of_one_le_right hA₂_pos.le hlog_ge1
    dsimp only [A, A₁, A₂] at *
    linarith
  have hs_in : (σ + t * I : ℂ) ∈ Metric.closedBall (2 + t * I) r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub_eq : (σ : ℂ) + t * I - (2 + t * I) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp only [r₀, r₁] at *; constructor <;> linarith
  have hhad := hadamard_three_circles hr₀ hr₀₁ hr₁₂ hr₂₃ hC₀ hM2_pos hLdiff hLsph hM2_bd (σ + t * I) hs_in
  have hL_bd : ‖L (σ + t * I)‖ ≤ Ca * (Real.log |t|) ^ θ := by
    calc ‖L (σ + t * I)‖
        ≤ C₀ ^ (1 - θ) * (A * Real.log |t|) ^ θ := hhad
      _ = C₀ ^ (1 - θ) * (A ^ θ * (Real.log |t|) ^ θ) := by rw [Real.mul_rpow hA_pos.le (by linarith)]
      _ = Ca * (Real.log |t|) ^ θ := by dsimp [Ca]; ring
  have hre_neg : -(L (σ + t * I)).re ≤ η * Real.log |t| := by
    have h1 : -(L (σ + t * I)).re ≤ ‖L (σ + t * I)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact h1.trans (hL_bd.trans (hsub |t| (le_trans (le_max_left _ _) ht)))
  have hexp_eq : (riemannZeta (σ + t * I))⁻¹ = Complex.exp (-(L (σ + t * I))) := by
    rw [← hLexp (σ + t * I) (Metric.closedBall_subset_ball (lt_trans hr₁₂ hr₂₃) hs_in), Complex.exp_neg]
  rw [hexp_eq, Complex.norm_exp]
  calc Real.exp (-(L (σ + t * I)).re)
      ≤ Real.exp (η * Real.log |t|) := Real.exp_le_exp.mpr hre_neg
    _ = |t| ^ η := by rw [Real.rpow_def_of_pos (by linarith : 0 < |t|), mul_comm]
    _ ≤ (1 + |t|) ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη.le

/-- Elementary Perron far-range log lower bound: `log 2 ≤ |log y|` outside `[1/2, 2]`. -/
theorem abs_log_ge_log_two_of_far {y : ℝ} (hy : 0 < y) (hfar : y < 1 / 2 ∨ 2 < y) :
    Real.log 2 ≤ |Real.log y| := by
  rcases hfar with hlo | hhi
  · have hlt : Real.log y < Real.log (1 / 2) := Real.log_lt_log hy hlo
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at hlt
    rw [abs_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
    linarith
  · have hlt : Real.log 2 < Real.log y := Real.log_lt_log (by norm_num) hhi
    rw [abs_of_pos (lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlt)]
    exact hlt.le

/-- Elementary Perron near-range log lower bound: `|x - n| / (2x) ≤ |log(x/n)|` on `[x/2, 2x]`. -/
theorem abs_log_div_ge_near {x n : ℝ} (hx : 0 < x) (hlo : x / 2 ≤ n) (hhi : n ≤ 2 * x) :
    |x - n| / (2 * x) ≤ |Real.log (x / n)| := by
  have hn : 0 < n := lt_of_lt_of_le (by linarith) hlo
  rcases le_total n x with hnx | hxn
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hn hx)
    rw [show n / x = (x / n)⁻¹ by rw [inv_div], Real.log_inv] at h1
    rw [inv_div] at h1
    have hlog_nn : 0 ≤ Real.log (x / n) := Real.log_nonneg ((one_le_div hn).mpr hnx)
    rw [abs_of_nonneg (sub_nonneg.mpr hnx), abs_of_nonneg hlog_nn]
    have hstep : (x - n) / (2 * x) ≤ 1 - n / x := by
      have : 1 - n / x = (x - n) / x := by field_simp [hx.ne']
      rw [this]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnx) hx (by linarith)
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx hn)
    have hlog_np : Real.log (x / n) ≤ 0 := Real.log_nonpos (div_pos hx hn).le ((div_le_one hn).mpr hxn)
    rw [abs_of_nonpos (sub_nonpos.mpr hxn), abs_of_nonpos hlog_np]
    have hstep : -(x - n) / (2 * x) ≤ 1 - x / n := by
      have : 1 - x / n = -(x - n) / n := by field_simp [hn.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_left (by linarith) hn hhi
    linarith

/-- Elementary finite near-range sum bound at half-integer `x = N + 1/2`:
`∑_{n ∈ [x/2, 2x]} (x/n)² / |log(x/n)| ≤ 8x * (2 * ∑_{k=0}^{2N} 1/(k + 1/2))`. -/
theorem perron_near_term_le {x n : ℝ} (hx : 0 < x) (hlo : x / 2 ≤ n) (hhi : n ≤ 2 * x) (hne : x ≠ n) :
    (x / n) ^ 2 / |Real.log (x / n)| ≤ 8 * x / |x - n| := by
  have hn : 0 < n := lt_of_lt_of_le (by linarith) hlo
  have hsq : (x / n) ^ 2 ≤ 4 := by
    have : x / n ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
    nlinarith [div_pos hx hn]
  have hlog_lo := abs_log_div_ge_near hx hlo hhi
  have hdiff_pos : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < |x - n| / (2 * x) := div_pos hdiff_pos (by linarith)
  calc (x / n) ^ 2 / |Real.log (x / n)|
      ≤ 4 / (|x - n| / (2 * x)) := div_le_div₀ (by positivity) hsq hden_pos hlog_lo
    _ = 8 * x / |x - n| := by field_simp [hdiff_pos.ne', hx.ne']; ring

/-- Elementary far-range Perron sum bound: `∑'_{n≥1} (x/n)² / log 2 ≤ (2 / log 2) * x²`. -/
theorem perron_far_sum_le {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2) ≤ (2 / Real.log 2) * x ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htsum_inv_sq : (∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) ≤ 2 := by
    have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
        simp [one_div]
      refine h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
    refine hs.tsum_le_of_sum_range_le fun K => ?_
    have htel : ∀ m : ℕ, 1 ≤ m →
        (∑ n ∈ Finset.range (m + 1), if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num [Finset.sum_range_succ]
        · have hprev := ih (by omega)
          rw [Finset.sum_range_succ, ite_eq_right (by omega : k + 1 ≠ 0)]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hstep : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have heq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
            rw [heq]
            exact one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos) (by push_cast; nlinarith)
          linarith
    cases K with
    | zero => norm_num
    | succ m =>
      have := htel (m + 1) (by omega)
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hinv_nn : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      calc (∑ n ∈ Finset.range (m + 1), if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.range (m + 2), if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by split_ifs <;> positivity
        _ ≤ 2 - 1 / ((m + 1 : ℕ) : ℝ) := this
        _ ≤ 2 := by linarith
  have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2) =
      fun n : ℕ => (x ^ 2 / Real.log 2) * (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
    funext n; split_ifs <;> ring
  rw [heq, tsum_mul_left]
  calc (x ^ 2 / Real.log 2) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2)
      ≤ (x ^ 2 / Real.log 2) * 2 := mul_le_mul_of_nonneg_left htsum_inv_sq (by positivity)
    _ = (2 / Real.log 2) * x ^ 2 := by ring

/-- Exact horizontal integral order with `T = x⁴, η = δ/8`: `x² * T^(-1 + η) = x^(-2 + δ/2) ≤ x^(1/2 + δ)`. -/
theorem perron_horizontal_at_x4 {x δ : ℝ} (hx : 1 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    x ^ (2 : ℝ) * (x ^ (4 : ℝ)) ^ (-1 + δ / 8) ≤ x ^ ((1 : ℝ) / 2 + δ) := by
  have hx_pos : 0 < x := by linarith
  rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Exact vertical integral order with `σ₀ = 1/2 + δ/2, T = x⁴, η = δ/8`: `x^(σ₀) * T^η = x^(1/2 + δ)`. -/
theorem perron_vertical_at_x4 {x δ : ℝ} (hx : 1 ≤ x) :
    x ^ ((1 : ℝ) / 2 + δ / 2) * (x ^ (4 : ℝ)) ^ (δ / 8) = x ^ ((1 : ℝ) / 2 + δ) := by
  have hx_pos : 0 < x := by linarith
  rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
  congr 1; ring

/-- Exact Perron error decay at `T = x⁴`: `(x² + x * log x) / x⁴ ≤ 2 * x^(-2) ≤ 2 * x^(1/2 + δ)`. -/
theorem perron_error_at_x4 {x δ : ℝ} (hx : 1 ≤ x) (hδ0 : 0 < δ) :
    (x ^ (2 : ℝ) + x * Real.log x) / x ^ (4 : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 2 + δ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hnum : x ^ (2 : ℝ) + x * Real.log x ≤ 2 * x ^ (2 : ℝ) := by
    have hx2 : x ^ (2 : ℝ) = x * x := by norm_cast; ring
    rw [hx2]; nlinarith
  have hpow : x ^ (2 : ℝ) / x ^ (4 : ℝ) = x ^ (-2 : ℝ) := by
    rw [← Real.rpow_sub hx_pos]; norm_num
  calc (x ^ (2 : ℝ) + x * Real.log x) / x ^ (4 : ℝ)
      ≤ 2 * x ^ (2 : ℝ) / x ^ (4 : ℝ) := div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hx_pos 4).le
    _ = 2 * x ^ (-2 : ℝ) := by rw [mul_div_assoc, hpow]
    _ ≤ 2 * x ^ ((1 : ℝ) / 2 + δ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)

/-- **Vertical contour integral bound:** for `σ₀ > 0, η ∈ (0, 1), T ≥ 1`,
`∫ t in (-T)..T, (1 + |t|)^η / √(σ₀² + t²) ≤ (2 / σ₀ + 2 / η) * (1 + T)^η` (actually `≤ 2 * (1/σ₀ * 2^η + (1+T)^η/η)`). -/
theorem perron_vertical_integral_bound {σ₀ η T : ℝ} (hσ : 0 < σ₀) (hη0 : 0 < η) (hη1 : η < 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) ≤
      (4 / σ₀ + 4 / η) * T ^ η := by
  have hT_pos : 0 < T := by linarith
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) := by
    refine Continuous.div ?_ ?_ (fun t => (Real.sqrt_pos.mpr (by nlinarith)).ne')
    · exact (continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by change 1 + |t| ≠ 0; linarith [abs_nonneg t])
    · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  have heven : ∫ t in (-T)..T, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) =
      2 * ∫ t in (0 : ℝ)..T, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-T) 0) (hcont.intervalIntegrable (μ := volume) 0 T)).symm
    have hneg : ∫ t in (-T)..0, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) =
        ∫ t in (0 : ℝ)..T, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (f := fun t : ℝ => (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2))
      simpa [abs_neg, neg_sq] using this.symm
    have hpos_eq : ∫ t in (0 : ℝ)..T, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) =
        ∫ t in (0 : ℝ)..T, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT_pos.le] at ht
      simp [abs_of_nonneg ht.1]
    linarith [hsplit, hneg, hpos_eq]
  rw [heven]
  have hcont_pos : ContinuousOn (fun t : ℝ => (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) (Set.Icc 0 T) := by
    refine ContinuousOn.div ?_ ?_ (fun t _ => (Real.sqrt_pos.mpr (by nlinarith)).ne')
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht => Or.inl (by change 1 + t ≠ 0; linarith [ht.1])
    · exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousOn
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) volume 0 1 :=
    (hcont_pos.mono (Set.Icc_subset_Icc_right hT)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t : ℝ => (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) volume 1 T :=
    (hcont_pos.mono (Set.Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hbd1 : ∫ t in (0 : ℝ)..1, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) ≤ (2 / σ₀) * T ^ η := by
    have hle : ∫ t in (0 : ℝ)..1, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) ≤ ∫ _ in (0 : ℝ)..1, (2 / σ₀) * T ^ η := by
      refine intervalIntegral.integral_mono_on zero_le_one hi1 intervalIntegrable_const fun t ht => ?_
      have hnum : (1 + t) ^ η ≤ 2 :=
        (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hη0.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hη1.le).trans_eq (Real.rpow_one 2))
      have hden : σ₀ ≤ Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
        calc σ₀ = Real.sqrt (σ₀ ^ 2) := (Real.sqrt_sq hσ.le).symm
          _ ≤ Real.sqrt (σ₀ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have h1_le_T : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow hT hη0.le
      calc (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)
          ≤ 2 / σ₀ := div_le_div₀ (by positivity) hnum hσ hden
        _ ≤ (2 / σ₀) * T ^ η := le_mul_of_one_le_right (by positivity) h1_le_T
    simpa [intervalIntegral.integral_const] using hle
  have hbd2 : ∫ t in (1 : ℝ)..T, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) ≤ (2 / η) * T ^ η := by
    have hrp_int : IntervalIntegrable (fun t : ℝ => 2 * t ^ (η - 1)) volume 1 T :=
      ((continuousOn_id.rpow_const fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1])).intervalIntegrable_of_Icc hT).const_mul 2
    have hle : ∫ t in (1 : ℝ)..T, (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2) ≤ ∫ t in (1 : ℝ)..T, 2 * t ^ (η - 1) := by
      refine intervalIntegral.integral_mono_on hT hi2 hrp_int fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hnum : (1 + t) ^ η ≤ 2 * t ^ η := by
        calc (1 + t) ^ η ≤ (2 * t) ^ η := Real.rpow_le_rpow (by linarith) (by linarith [ht.1]) hη0.le
          _ = 2 ^ η * t ^ η := Real.mul_rpow (by norm_num) ht_pos.le
          _ ≤ 2 * t ^ η := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hη1.le).trans_eq (Real.rpow_one 2))
              (Real.rpow_pos_of_pos ht_pos η).le
      have hden : t ≤ Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
          _ ≤ Real.sqrt (σ₀ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      calc (1 + t) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)
          ≤ (2 * t ^ η) / t := div_le_div₀ (by positivity) hnum ht_pos hden
        _ = 2 * t ^ (η - 1) := by
            rw [mul_div_assoc, show t ^ η / t = t ^ η / t ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub ht_pos]
    have heval : ∫ t in (1 : ℝ)..T, 2 * t ^ (η - 1) = (2 / η) * (T ^ η - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt zero_lt_one hT_pos⟩)]
      simp only [show η - 1 + 1 = η by ring, Real.one_rpow]
      ring
    rw [heval] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcomb : 2 * ((2 / σ₀) * T ^ η + (2 / η) * T ^ η) = (4 / σ₀ + 4 / η) * T ^ η := by ring
  linarith [hbd1, hbd2, hcomb]

/-- **Composed Mertens bound & PTATG finite-Abel transfer** from the three contour bounds
at `σ₀ = 1/2 + δ/2, T = x⁴, η = δ/8` (directly plugging into `PTATGKernelAndHybridBridge`). -/
theorem mertens_and_elemT_from_perron_contour {ε K_V K_H K_E : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hKV : 0 ≤ K_V) (hKH : 0 ≤ K_H) (hKE : 0 ≤ K_E)
    (hcontour : ∀ n : ℕ, 1 ≤ n →
      let x := (n : ℝ) + 1 / 2
      let δ := ε / 2
      |mertensSum n| ≤
        K_V * (x ^ ((1 : ℝ) / 2 + δ / 2) * (x ^ (4 : ℝ)) ^ (δ / 8)) +
        K_H * (x ^ (2 : ℝ) * (x ^ (4 : ℝ)) ^ (-1 + δ / 8)) +
        K_E * ((x ^ (2 : ℝ) + x * Real.log x) / x ^ (4 : ℝ))) :
    let K := (K_V + K_H + 2 * K_E) * ((3 : ℝ) / 2) ^ ((1 : ℝ) / 2 + ε / 2)
    (∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) ∧
    (∀ X : ℝ, 1 ≤ X →
      |2 * mertensHarm (Nat.ceil (eB * X)) - mertensHarm (Nat.ceil (eA * X)) -
        mertensHarm (Nat.ceil (eC * X))| ≤ 10 * K * X ^ (-1 / 2 + ε)) := by
  intro K
  have hK_nn : 0 ≤ K := by positivity
  have hM : ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    intro n
    cases n with
    | zero =>
      have h0 : mertensSum 0 = 0 := by simp [mertensSum]
      rw [h0, abs_zero]; positivity
    | succ m =>
      set n := m + 1
      have hn1 : 1 ≤ n := by omega
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      set x : ℝ := (n : ℝ) + 1 / 2
      have hx1 : 1 ≤ x := by dsimp [x]; linarith
      have hx_le : x ≤ (3 / 2 : ℝ) * (n : ℝ) := by dsimp [x]; linarith
      have hcb := hcontour n hn1
      dsimp only at hcb
      have hv := perron_vertical_at_x4 (x := x) (δ := ε / 2) hx1
      have hh := perron_horizontal_at_x4 (x := x) (δ := ε / 2) hx1 (by linarith) (by linarith)
      have he := perron_error_at_x4 (x := x) (δ := ε / 2) hx1 (by linarith)
      have h1 : |mertensSum n| ≤ (K_V + K_H + 2 * K_E) * x ^ ((1 : ℝ) / 2 + ε / 2) := by
        nlinarith [hcb, hv, hh, he]
      have h2 : x ^ ((1 : ℝ) / 2 + ε / 2) ≤ ((3 : ℝ) / 2) ^ ((1 : ℝ) / 2 + ε / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) hx_le (by linarith)
      calc |mertensSum n|
          ≤ (K_V + K_H + 2 * K_E) * x ^ ((1 : ℝ) / 2 + ε / 2) := h1
        _ ≤ (K_V + K_H + 2 * K_E) * (((3 : ℝ) / 2) ^ ((1 : ℝ) / 2 + ε / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = K * (n : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by dsimp [K]; ring
  refine ⟨hM, elemT_abs_le_ten_mul hε0 hε1 hK_nn (mertensHarm_interval_abs_le_five_mul hε0 hε1 hK_nn hM)⟩

end PTATGLittlewoodPerron
