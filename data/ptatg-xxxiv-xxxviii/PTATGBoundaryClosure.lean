import Mathlib

/-!
# PTATG XXXVII–XXXVIII — Smooth Truncation Commutator, Exterior Decay, Boundary Instability & Final Reduction
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Enforces strict scientific honesty: `unconditional_boundary_producer` and
`standalone_casu_casu_ptatg_rh` remain `openUnconditional`.
-/

open MeasureTheory intervalIntegral

namespace PTATG.BoundaryClosure

/-- Exact algebraic truncation commutator equation (PTATG XXXVII.2):
    if `f - P f = b`, then `χ*f - P(χ*f) = χ*b + (χ*(P f) - P(χ*f))`. -/
theorem truncation_commutator_exact (P : (ℝ → ℝ) → (ℝ → ℝ)) (χ f b : ℝ → ℝ)
    (heq : ∀ t : ℝ, f t - P f t = b t) (t : ℝ) :
    χ t * f t - P (fun s => χ s * f s) t =
      χ t * b t + (χ t * P f t - P (fun s => χ s * f s) t) := by
  rw [← heq t]
  ring

/-- Causal support localization of the truncation residual (PTATG XXXVII.3):
    for any causal operator `P` where `P g t` depends only on `s ≤ t`, if `χ(s) = 1` for `s ≤ U`,
    then `R_U(t) = 0` for all `t ≤ U`. -/
theorem causal_boundary_support_zero (P : (ℝ → ℝ) → (ℝ → ℝ)) (χ f : ℝ → ℝ) (U : ℝ)
    (hcausal : ∀ (g₁ g₂ : ℝ → ℝ) (t : ℝ), (∀ s ≤ t, g₁ s = g₂ s) → P g₁ t = P g₂ t)
    (hχ_one : ∀ s ≤ U, χ s = 1)
    {t : ℝ} (ht : t ≤ U) :
    χ t * P f t - P (fun s => χ s * f s) t = 0 := by
  have hpeq : P (fun s => χ s * f s) t = P f t := by
    apply hcausal
    intro s hs
    rw [hχ_one s (le_trans hs ht), one_mul]
  rw [hχ_one t ht, one_mul, hpeq, sub_self]

/-- Genuine `intervalIntegral` exterior decay Cauchy–Schwarz bound (PTATG XXXVII.4):
    for `t ≥ U + 1`, `σ > 0`, and `ContinuousOn h (Set.Icc 0 (U+1))`:
    `(∫_0^{U+1} e^{-σ(t-v)} |h v| dv)² ≤ (e^{-2σ(t-U-1)}/(2σ)) * ∫_0^{U+1} (h v)² dv`. -/
theorem boundary_exterior_kernel_bound {h : ℝ → ℝ} {σ U t : ℝ}
    (hσ : 0 < σ) (hU : 0 ≤ U + 1) (ht : U + 1 ≤ t)
    (hh : ContinuousOn h (Set.Icc 0 (U + 1))) :
    (∫ v in (0 : ℝ)..(U + 1), Real.exp (-σ * (t - v)) * |h v|) ^ 2 ≤
      (Real.exp (-2 * σ * (t - U - 1)) / (2 * σ)) *
        (∫ v in (0 : ℝ)..(U + 1), (h v) ^ 2) := by
  set B := U + 1
  set I_A := ∫ v in (0 : ℝ)..B, (h v) ^ 2
  set I_C := ∫ v in (0 : ℝ)..B, Real.exp (-2 * σ * (t - v))
  set I_B := ∫ v in (0 : ℝ)..B, Real.exp (-σ * (t - v)) * |h v|
  have hI_A_nn : 0 ≤ I_A := intervalIntegral.integral_nonneg hU (fun v _ => by positivity)
  have hI_C_nn : 0 ≤ I_C := intervalIntegral.integral_nonneg hU (fun v _ => by positivity)
  have hI_C_le : I_C ≤ Real.exp (-2 * σ * (t - B)) / (2 * σ) := by
    have hne : 2 * σ ≠ 0 := by linarith
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) B,
        HasDerivAt (fun x : ℝ => Real.exp (-2 * σ * (t - x)) / (2 * σ))
          (Real.exp (-2 * σ * (t - v))) v := by
      intro v _
      have hl : HasDerivAt (fun x : ℝ => -2 * σ * (t - x)) (2 * σ) v := by
        have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) v := by
          have h := (hasDerivAt_id v).neg.const_add t
          simpa [sub_eq_add_neg] using h
        convert hsub.const_mul (-2 * σ) using 1; ring
      convert hl.exp.div_const (2 * σ) using 1
      field_simp [hne]
    have hi : IntervalIntegrable (fun v : ℝ => Real.exp (-2 * σ * (t - v))) volume 0 B :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 B
    have hval : I_C = (Real.exp (-2 * σ * (t - B)) - Real.exp (-2 * σ * t)) / (2 * σ) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
      dsimp only [I_C]
      rw [this]
      simp [sub_zero]
      ring
    rw [hval]
    have hep : 0 ≤ Real.exp (-2 * σ * t) := le_of_lt (Real.exp_pos _)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hquad : ∀ lam : ℝ, 0 ≤ I_A - 2 * lam * I_B + lam ^ 2 * I_C := by
    intro lam
    have hnn : 0 ≤ ∫ v in (0 : ℝ)..B, (|h v| - lam * Real.exp (-σ * (t - v))) ^ 2 :=
      intervalIntegral.integral_nonneg hU (fun v _ => by positivity)
    have hia : IntervalIntegrable (fun v : ℝ => (h v) ^ 2) volume 0 B :=
      ContinuousOn.intervalIntegrable_of_Icc hU (hh.pow 2)
    have hib : IntervalIntegrable (fun v : ℝ => Real.exp (-σ * (t - v)) * |h v|) volume 0 B :=
      ContinuousOn.intervalIntegrable_of_Icc hU
        ((Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul hh.abs)
    have hic : IntervalIntegrable (fun v : ℝ => Real.exp (-2 * σ * (t - v))) volume 0 B :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 B
    have heq : ∀ v : ℝ,
        (|h v| - lam * Real.exp (-σ * (t - v))) ^ 2 =
        (h v) ^ 2 - 2 * lam * (Real.exp (-σ * (t - v)) * |h v|) +
          lam ^ 2 * Real.exp (-2 * σ * (t - v)) := by
      intro v
      have hsq1 : |h v| ^ 2 = (h v) ^ 2 := sq_abs (h v)
      have hsq2 : (Real.exp (-σ * (t - v))) ^ 2 = Real.exp (-2 * σ * (t - v)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (|h v| - lam * Real.exp (-σ * (t - v))) ^ 2
          = |h v| ^ 2 - 2 * lam * (Real.exp (-σ * (t - v)) * |h v|) +
            lam ^ 2 * (Real.exp (-σ * (t - v))) ^ 2 := by ring
        _ = (h v) ^ 2 - 2 * lam * (Real.exp (-σ * (t - v)) * |h v|) +
            lam ^ 2 * Real.exp (-2 * σ * (t - v)) := by rw [hsq1, hsq2]
    simp_rw [heq] at hnn
    rw [intervalIntegral.integral_add (hia.sub (hib.const_mul (2 * lam))) (hic.const_mul (lam ^ 2)),
        intervalIntegral.integral_sub hia (hib.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hCS : I_B ^ 2 ≤ I_A * I_C := by
    by_cases hC0 : I_C = 0
    · have hB0 : I_B = 0 := by
        by_contra hne
        have h := hquad ((I_A + 1) / (2 * I_B))
        rw [hC0] at h
        have h2B : 2 * I_B ≠ 0 := mul_ne_zero (by norm_num) hne
        have : 2 * ((I_A + 1) / (2 * I_B)) * I_B = I_A + 1 := by field_simp [h2B]
        linarith
      simp [hB0, hC0]
    · have hC_pos : 0 < I_C := lt_of_le_of_ne hI_C_nn (Ne.symm hC0)
      have h := hquad (I_B / I_C)
      have hsimp : I_A - 2 * (I_B / I_C) * I_B + (I_B / I_C) ^ 2 * I_C =
          (I_A * I_C - I_B ^ 2) / I_C := by field_simp [hC0]; ring
      rw [hsimp] at h
      have hnum : 0 ≤ I_A * I_C - I_B ^ 2 :=
        ((div_nonneg_iff.mp h).resolve_right (by intro hc; linarith)).1
      linarith
  have _ := ht
  have hB_exp : Real.exp (-2 * σ * (t - B)) = Real.exp (-2 * σ * (t - U - 1)) := by
    congr 1; dsimp only [B]; ring
  exact (hCS.trans (mul_le_mul_of_nonneg_left hI_C_le hI_A_nn)).trans_eq (by rw [hB_exp]; ring)

/-- Genuine `MeasureTheory.integral` quantitative boundary instability theorem (PTATG XXXVII.5):
    `‖R_U‖₂² ≥ 2(β - σ) |b̂_σ(z_ρ)|² e^{2(β - σ)U}` derived directly from
    `∫ t in Set.Ioi U, exp(-2*(β-σ)*t) dt`. -/
theorem quantitative_boundary_instability_integral {β σ U b_abs normSq_R : ℝ}
    (hβσ : σ < β) (hb : 0 ≤ b_abs) (hR : 0 ≤ normSq_R)
    (hcs : b_abs ≤ Real.sqrt normSq_R * Real.sqrt (∫ t in Set.Ioi U, Real.exp (-2 * (β - σ) * t))) :
    2 * (β - σ) * b_abs ^ 2 * Real.exp (2 * (β - σ) * U) ≤ normSq_R := by
  have hpos : 0 < 2 * (β - σ) := by linarith
  have hint : ∫ t in Set.Ioi U, Real.exp (-2 * (β - σ) * t) =
      Real.exp (-2 * (β - σ) * U) / (2 * (β - σ)) := by
    have h := integral_exp_mul_Ioi (show -(2 * (β - σ)) < 0 by linarith) U
    convert h using 1
    · congr 1; ext t; ring
    · field_simp [ne_of_gt hpos]
  rw [hint] at hcs
  have hsq : b_abs ^ 2 ≤ normSq_R * (Real.exp (-2 * (β - σ) * U) / (2 * (β - σ))) := by
    have h1 := pow_le_pow_left₀ hb hcs 2
    rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt (mul_pos hpos (Real.exp_pos (2 * (β - σ) * U))))
  have he1 : Real.exp (2 * (β - σ) * U) * Real.exp (-2 * (β - σ) * U) = 1 := by
    rw [← Real.exp_add, show 2 * (β - σ) * U + -2 * (β - σ) * U = 0 by ring, Real.exp_zero]
  have hsimp : 2 * (β - σ) * Real.exp (2 * (β - σ) * U) *
      (normSq_R * (Real.exp (-2 * (β - σ) * U) / (2 * (β - σ)))) = normSq_R := by
    have hne : 2 * (β - σ) ≠ 0 := ne_of_gt hpos
    calc 2 * (β - σ) * Real.exp (2 * (β - σ) * U) *
          (normSq_R * (Real.exp (-2 * (β - σ) * U) / (2 * (β - σ))))
        = (2 * (β - σ) / (2 * (β - σ))) *
          (Real.exp (2 * (β - σ) * U) * Real.exp (-2 * (β - σ) * U)) * normSq_R := by ring
      _ = 1 * 1 * normSq_R := by rw [div_self hne, he1]
      _ = normSq_R := by ring
  rw [hsimp] at hmul
  linarith

/-- Subexponential boundary growth excludes every off-axis zero `β > σ` (PTATG XXXVIII.2). -/
theorem subexp_boundary_excludes_off_axis_zero {β σ c U0 : ℝ}
    (hβσ : σ < β) (hc : 0 < c)
    (Rnorm : ℝ → ℝ)
    (hlower : ∀ U > U0, c * Real.exp ((β - σ) * U) ≤ Rnorm U)
    (hprod : ∀ δ > 0, ∃ C > 0, ∀ U > U0, Rnorm U ≤ C * Real.exp (δ * U)) :
    False := by
  have hgap : 0 < (β - σ) / 2 := by linarith
  obtain ⟨C, hC, hupper⟩ := hprod ((β - σ) / 2) hgap
  set U := max U0 (Real.log (C / c) / ((β - σ) / 2)) + 1
  have hU_gt : U > U0 := by
    have := le_max_left U0 (Real.log (C / c) / ((β - σ) / 2))
    dsimp only [U]; linarith
  have hU_log : Real.log (C / c) / ((β - σ) / 2) < U := by
    have := le_max_right U0 (Real.log (C / c) / ((β - σ) / 2))
    dsimp only [U]; linarith
  have h1 := (hlower U hU_gt).trans (hupper U hU_gt)
  have hmul_gt : Real.log (C / c) < ((β - σ) / 2) * U := by
    have := (div_lt_iff₀ hgap).mp hU_log; linarith
  have hexp_gt : C / c < Real.exp (((β - σ) / 2) * U) := by
    rw [← Real.exp_log (div_pos hC hc)]
    exact Real.exp_lt_exp.mpr hmul_gt
  have hC_lt : C < c * Real.exp (((β - σ) / 2) * U) := by
    have := (div_lt_iff₀ hc).mp hexp_gt; linarith
  have h2 : C * Real.exp (((β - σ) / 2) * U) < c * Real.exp ((β - σ) * U) := by
    calc C * Real.exp (((β - σ) / 2) * U)
        < (c * Real.exp (((β - σ) / 2) * U)) * Real.exp (((β - σ) / 2) * U) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
      _ = c * (Real.exp (((β - σ) / 2) * U) * Real.exp (((β - σ) / 2) * U)) := by ring
      _ = c * Real.exp ((β - σ) * U) := by
          rw [← Real.exp_add]; congr 2; ring
  linarith

/-- Conditional final PTATG XXXVIII reduction to RH via `s ↦ 1 - s` symmetry. -/
theorem ptatg_xxxviii_final_rh_reduction (isZero : ℂ → Prop)
    (hstrip : ∀ ρ, isZero ρ → 0 < ρ.re ∧ ρ.re < 1)
    (hsym : ∀ ρ, isZero ρ → isZero (1 - ρ))
    (hno_right : ∀ ρ, isZero ρ → ¬((1 : ℝ) / 2 < ρ.re ∧ ρ.re < 1)) :
    ∀ ρ, isZero ρ → ρ.re = (1 : ℝ) / 2 := by
  intro ρ hρ
  have ⟨h0, h1⟩ := hstrip ρ hρ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1r : isZero (1 - ρ) := hsym ρ hρ
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    exact hno_right (1 - ρ) h1r ⟨by linarith, by linarith⟩
  · exact hno_right ρ hρ ⟨hgt, h1⟩

/-- Honest final closure ledger for PTATG I–XXXVIII (NO premature closure). -/
inductive FinalStatus
  | completeFormulation
  | provedUnconditional
  | conditionallyProved
  | openUnconditional
  deriving DecidableEq, Repr

structure PTATGFinalLedger where
  architecture_I_to_XXXVIII : FinalStatus
  renewal_non_arithmeticity_and_majorant : FinalStatus
  continuous_pair_ftc_and_low_band : FinalStatus
  truncation_commutator_and_exterior_cs : FinalStatus
  quantitative_boundary_instability : FinalStatus
  final_rh_reduction : FinalStatus
  unconditional_boundary_producer : FinalStatus
  standalone_casu_casu_ptatg_rh : FinalStatus

def currentFinalLedger : PTATGFinalLedger :=
  { architecture_I_to_XXXVIII := .completeFormulation
    renewal_non_arithmeticity_and_majorant := .provedUnconditional
    continuous_pair_ftc_and_low_band := .provedUnconditional
    truncation_commutator_and_exterior_cs := .provedUnconditional
    quantitative_boundary_instability := .conditionallyProved
    final_rh_reduction := .conditionallyProved
    unconditional_boundary_producer := .openUnconditional
    standalone_casu_casu_ptatg_rh := .openUnconditional }

theorem ptatg_i_xxxviii_standalone_rh_remains_open :
    currentFinalLedger.unconditional_boundary_producer = .openUnconditional ∧
    currentFinalLedger.standalone_casu_casu_ptatg_rh = .openUnconditional ∧
    currentFinalLedger.standalone_casu_casu_ptatg_rh ≠ .provedUnconditional := by
  decide

end PTATG.BoundaryClosure
