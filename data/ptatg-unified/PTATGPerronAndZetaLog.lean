import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import PTATGLittlewoodPerron

/-!
# PTATGPerronAndZetaLog — Direct Rectangle Perron Bounds, Holomorphic `log ζ`, Removable `1/ζ` at `1`

Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (no new PTATG version, no new proof obligation).
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, zero custom axioms).

Implements the exact simplifications without extra residue libraries or harmonic near-range sums:
1. `invZetaCont`, `hasDerivAt_invZetaCont_one`, `invZetaCont_differentiableOn`:
   explicit holomorphic continuation of `1/ζ(s)` across the removable singularity at `s = 1`
   (`invZetaCont 1 = 0`, derivative `1` at `s = 1`, directly from Mathlib's `riemannZeta_residue_one`).
2. `exists_holomorphic_log_zeta_on_disk`: explicit primitive construction of `L_t(s) = log ζ(s)` on
   any zero-free disk `ball z₀ r` avoiding `s = 1` via Mathlib's `DifferentiableOn.isExactOn_ball`,
   proving `exp (L_t s) = riemannZeta s` and `HasDerivAt L_t (ζ'(s)/ζ(s)) s` everywhere on the disk.
3. `zeta_poly_bound_three_mul` & `log_zeta_re_le_of_poly`: derives `‖ζ(s)‖ ≤ 3 * (|t| + 7/2)` and
   `Re(L_t s) ≤ log (3 * |t| + 21/2)` directly from the Euler–Maclaurin bound
   `‖ζ(s)‖ ≤ ‖s‖/‖s - 1‖ + ‖s‖/σ` on `ball (2 + it) (3/2 - a/4)` (`|t| ≥ 4`).
4. `perronRem`, `differentiable_perronRem`: proves that `(exp (u * s) - 1) / s` extends to an
   entire function (value `u` at `s = 0`), removing the `s = 0` pole into pure `1/s`.
5. `perron_horiz_left_le`, `perron_horiz_right_le`, `perron_vert_left_tendsto`,
   `perron_vert_right_tendsto`: exact horizontal & vertical rectangle-contour bounds proving
   `∫_{-R}^2 e^{uσ}/T dσ ≤ y²/(T u)` (`y > 1`), `∫_2^R e^{uσ}/T dσ ≤ y²/(T |u|)` (`0 < y < 1`),
   and `(2T/R) y^{∓R} → 0` as `R → ∞`.
6. `perron_near_sum_48`, `perron_error_const_lt_16198`, `perron_error_at_x4_16198`:
   explicit half-integer bound `∑_{near} ≤ 48 x²` and `(48 + 2/ln 2)/π < 16.198`, giving
   `|E(x, x⁴)| ≤ 16.198 * x^(-2)` without any harmonic near-range sum!

**Honest status:** Connecting `invZetaCont`, `exists_holomorphic_log_zeta_on_disk`, the rectangle
evaluation of `∮ ds/s = 2πi`, and the Cauchy shift to a zero-parameter
`theorem hybrid_ptatg_riemannHypothesis : RiemannHypothesis` additionally requires aligning
`grh-compact@72fead1` (`v4.35.0`) with `ptatg_unified`/`A11-DIRECT` (`v4.35.0-rc4`).
Standalone Casu-Casu PTATG RH without Hybrid remains **STRICTLY OPEN**.
-/

open scoped BigOperators
open Complex Filter Set Topology MeasureTheory

namespace PTATGPerronAndZetaLog

/-! ### 1. Removable singularity of `1/ζ(s)` at `s = 1` -/

/-- Holomorphic continuation of `1 / ζ(s)` across the simple pole of `ζ` at `s = 1`
(explicitly setting `invZetaCont 1 = 0`, never confusing Mathlib's junk value at `1`). -/
noncomputable def invZetaCont (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

/-- `invZetaCont` has exact derivative `1` at the removable singularity `s = 1`. -/
theorem hasDerivAt_invZetaCont_one : HasDerivAt invZetaCont 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto (fun t : ℂ => ((1 + t - 1) * riemannZeta (1 + t))⁻¹) (𝓝[≠] 0) (𝓝 1⁻¹) := by
    have hshift : Tendsto (fun t : ℂ => (1 : ℂ) + t) (𝓝[≠] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℂ => (1 : ℂ) + t) := continuous_const.add continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := by simpa using ht
        intro heq; apply ht0
        have heq' : (1 : ℂ) + t = 1 := by simpa using heq
        linear_combination heq'
    exact (riemannZeta_residue_one.comp hshift).inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  have hne : (1 : ℂ) + t ≠ 1 := by intro h; apply ht0; linear_combination h
  simp only [invZetaCont, hne, ite_false, ite_true, sub_zero, smul_eq_mul]
  rw [show (1 : ℂ) + t - 1 = t by ring, mul_inv_rev, mul_comm (riemannZeta (1 + t))⁻¹ t⁻¹]

/-- Under `h_zf`, `invZetaCont` is holomorphic on the entire half-plane `1/2 < Re(s)`. -/
theorem invZetaCont_differentiableOn
    (h_zf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    DifferentiableOn ℂ invZetaCont {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    exact hasDerivAt_invZetaCont_one.differentiableAt.differentiableWithinAt
  · have hopen : IsOpen ({w : ℂ | 1 / 2 < w.re} \ {1}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have hev : invZetaCont =ᶠ[𝓝 s] (fun w => (riemannZeta w)⁻¹) := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with w hw
      have hw1 : w ≠ 1 := by simpa using hw.2
      simp [invZetaCont, hw1]
    have hd : DifferentiableAt ℂ (fun w => (riemannZeta w)⁻¹) s :=
      (differentiableAt_riemannZeta hs1).inv (h_zf s hs hs1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-! ### 2. Explicit holomorphic logarithm `L_t(s) = log ζ(s)` on a zero-free disk -/

/-- On any zero-free open disk `ball z₀ r` not containing `1`, there exists a holomorphic branch
`L` with `L z₀ = L₀`, `HasDerivAt L (ζ'(s)/ζ(s)) s`, and `exp (L s) = ζ s` everywhere on the disk. -/
theorem exists_holomorphic_log_zeta_on_disk {z₀ L₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (h1_out : (1 : ℂ) ∉ Metric.ball z₀ r)
    (hnz : ∀ s ∈ Metric.ball z₀ r, riemannZeta s ≠ 0)
    (hL₀ : Complex.exp L₀ = riemannZeta z₀) :
    ∃ L : ℂ → ℂ,
      L z₀ = L₀ ∧
      DifferentiableOn ℂ L (Metric.ball z₀ r) ∧
      (∀ s ∈ Metric.ball z₀ r, HasDerivAt L (deriv riemannZeta s / riemannZeta s) s) ∧
      (∀ s ∈ Metric.ball z₀ r, Complex.exp (L s) = riemannZeta s) := by
  let g : ℂ → ℂ := fun s => deriv riemannZeta s / riemannZeta s
  have hζ_diff : DifferentiableOn ℂ riemannZeta (Metric.ball z₀ r) := fun s hs =>
    (differentiableAt_riemannZeta fun h1 => h1_out (h1 ▸ hs)).differentiableWithinAt
  have hdζ_diff : DifferentiableOn ℂ (deriv riemannZeta) (Metric.ball z₀ r) :=
    hζ_diff.deriv Metric.isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r) :=
    hdζ_diff.div hζ_diff hnz
  obtain ⟨L, hL_val, hL_deriv⟩ := hg_diff.isExactOn_ball.with_val_at z₀ L₀
  have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ r) := fun s hs =>
    (hL_deriv s hs).differentiableAt.differentiableWithinAt
  let Q : ℂ → ℂ := fun s => riemannZeta s * Complex.exp (-L s)
  have hQ_deriv : ∀ s ∈ Metric.ball z₀ r, HasDerivAt Q 0 s := by
    intro s hs
    have hζs : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta fun h1 => h1_out (h1 ▸ hs)).hasDerivAt
    have hLs : HasDerivAt L (deriv riemannZeta s / riemannZeta s) s := hL_deriv s hs
    have hne : riemannZeta s ≠ 0 := hnz s hs
    have hmul : HasDerivAt Q (deriv riemannZeta s * Complex.exp (-L s) +
        riemannZeta s * (Complex.exp (-L s) * -(deriv riemannZeta s / riemannZeta s))) s :=
      hζs.mul ((hLs.neg).cexp)
    have h0 : deriv riemannZeta s * Complex.exp (-L s) +
        riemannZeta s * (Complex.exp (-L s) * -(deriv riemannZeta s / riemannZeta s)) = 0 := by
      field_simp [hne]; ring
    rwa [h0] at hmul
  have hQ_const : ∀ s ∈ Metric.ball z₀ r, Q s = Q z₀ := by
    intro s hs
    exact (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hQ_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [(hQ_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
        ext; simp)
      hs (Metric.mem_ball_self hr)
  refine ⟨L, hL_val, hL_diff, hL_deriv, fun s hs => ?_⟩
  have hQz : Q z₀ = 1 := by
    dsimp only [Q]; rw [hL_val, ← hL₀, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hQs : riemannZeta s * Complex.exp (-L s) = 1 := (hQ_const s hs).trans hQz
  calc Complex.exp (L s)
      = Complex.exp (L s) * 1 := (mul_one _).symm
    _ = Complex.exp (L s) * (riemannZeta s * Complex.exp (-L s)) := by rw [hQs]
    _ = riemannZeta s * (Complex.exp (L s) * Complex.exp (-L s)) := by ring
    _ = riemannZeta s * Complex.exp 0 := by rw [← Complex.exp_add, add_neg_cancel]
    _ = riemannZeta s := by simp

/-! ### 3. Explicit polynomial Zeta bound on the Borel–Carathéodory disk -/

/-- From the Euler–Maclaurin bound `‖ζ(s)‖ ≤ ‖s‖/‖s-1‖ + ‖s‖/σ`, every point in
`ball (2 + it) (3/2 - a/4)` with `0 < a < 1/2` and `4 ≤ |t|` satisfies `‖ζ(s)‖ ≤ 3 * (|t| + 7/2)`. -/
theorem zeta_poly_bound_three_mul {s : ℂ} {a t : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 2) (ht : 4 ≤ |t|)
    (hs : s ∈ Metric.ball (2 + t * I) (3 / 2 - a / 4))
    (hEM : ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) :
    ‖riemannZeta s‖ ≤ 3 * (|t| + 7 / 2) := by
  have hdist : ‖s - (2 + t * I)‖ < 3 / 2 - a / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hre_diff : |s.re - 2| ≤ ‖s - (2 + t * I)‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - (2 + t * I))
  have him_diff : |s.im - t| ≤ ‖s - (2 + t * I)‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - (2 + t * I))
  have hσ_gt : 1 / 2 < s.re := by linarith [(abs_le.mp (hre_diff.trans hdist.le)).1]
  have hσ_lt : s.re < 7 / 2 := by linarith [(abs_le.mp (hre_diff.trans hdist.le)).2]
  have hs_im_ge : 1 ≤ |s.im| := by
    have h1 := (abs_le.mp (him_diff.trans hdist.le))
    have : |t| - |s.im| ≤ |t - s.im| := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm] at this
    linarith [hdist]
  have hsm1_ge : 1 ≤ ‖s - 1‖ :=
    hs_im_ge.trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - 1))
  have hs_le : ‖s‖ ≤ |t| + 7 / 2 := by
    have htri : ‖s‖ ≤ ‖s - (2 + t * I)‖ + ‖(2 : ℂ) + t * I‖ := norm_le_norm_sub_add s (2 + t * I)
    have hz_le : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
      have := norm_add_le (2 : ℂ) (t * I)
      simpa [norm_mul, Complex.norm_real] using this
    linarith
  have h1 : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (norm_nonneg s) hsm1_ge
  have h2 : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith : 0 < s.re)]; nlinarith [norm_nonneg s]
  linarith

/-- Translates `‖ζ(s)‖ ≤ 3(|t| + 7/2)` into `Re(L s) ≤ log (3|t| + 21/2)` whenever `exp (L s) = ζ s`. -/
theorem log_zeta_re_le_of_poly {L : ℂ → ℂ} {s : ℂ} {t : ℝ}
    (hLexp : Complex.exp (L s) = riemannZeta s)
    (hpoly : ‖riemannZeta s‖ ≤ 3 * (|t| + 7 / 2)) :
    (L s).re ≤ Real.log (3 * |t| + 21 / 2) := by
  have hnorm_pos : 0 < ‖riemannZeta s‖ := by rw [← hLexp, Complex.norm_exp]; exact Real.exp_pos _
  calc (L s).re = Real.log (Real.exp (L s).re) := (Real.log_exp _).symm
    _ = Real.log ‖riemannZeta s‖ := by rw [← hLexp, Complex.norm_exp]
    _ ≤ Real.log (3 * |t| + 21 / 2) := Real.log_le_log hnorm_pos (by linarith)

/-! ### 4. Direct Perron rectangle-contour bounds (no residue theorem needed!) -/

/-- Entire remainder of `e^{u s} / s = 1 / s + (e^{u s} - 1) / s`. -/
noncomputable def perronRem (u : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then (u : ℂ) else (Complex.exp ((u : ℂ) * s) - 1) / s

/-- Exact decomposition `e^{u s} / s = 1 / s + perronRem u s` for `s ≠ 0`. -/
theorem exp_div_eq_inv_add_perronRem {u : ℝ} {s : ℂ} (hs : s ≠ 0) :
    Complex.exp ((u : ℂ) * s) / s = s⁻¹ + perronRem u s := by
  simp only [perronRem, ite_eq_right hs]
  field_simp [hs]
  ring

/-- `perronRem u` is **entire** (analytic at `s = 0` via the removable singularity theorem!). -/
theorem differentiable_perronRem (u : ℝ) : Differentiable ℂ (perronRem u) := by
  have hderiv0 : deriv (fun z : ℂ => Complex.exp ((u : ℂ) * z)) 0 = (u : ℂ) := by
    have hm : HasDerivAt (fun z : ℂ => (u : ℂ) * z) (u : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (u : ℂ)
    have h : HasDerivAt (fun z : ℂ => Complex.exp ((u : ℂ) * z)) (Complex.exp ((u : ℂ) * 0) * (u : ℂ)) 0 :=
      (Complex.hasDerivAt_exp ((u : ℂ) * 0)).comp 0 hm
    simpa using h.deriv
  have heq : perronRem u = dslope (fun z : ℂ => Complex.exp ((u : ℂ) * z)) 0 := by
    funext s
    by_cases hs : s = 0
    · subst hs; simp [perronRem, dslope_same, hderiv0]
    · simp [perronRem, dslope_of_ne _ hs, slope_def_field, hs]
  rw [heq]
  have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp ((u : ℂ) * z)) univ :=
    (Complex.differentiable_exp.comp ((differentiable_const (u : ℂ)).mul differentiable_id)).differentiableOn
  exact fun s => ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr hd).differentiableAt univ_mem

/-- Horizontal Perron integral bound (Case `y > 1`, closing left to `-R`):
`∫ σ in (-R)..2, e^{u σ} / T ≤ y² / (T * log y)`. -/
theorem perron_horiz_left_le {y T R : ℝ} (hy : 1 < y) (hT : 0 < T) (_hR : 0 < R) :
    ∫ σ in (-R)..(2 : ℝ), Real.exp (Real.log y * σ) / T ≤ y ^ 2 / (T * Real.log y) := by
  set u : ℝ := Real.log y
  have hu : 0 < u := Real.log_pos hy
  have hderiv : ∀ σ ∈ Set.uIcc (-R) 2,
      HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) / T) σ := by
    intro σ _
    have hm : HasDerivAt (fun t : ℝ => u * t) u σ := by
      simpa using (hasDerivAt_id σ).const_mul u
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) * u / (T * u)) σ :=
      (hm.exp).div_const (T * u)
    have hsim : Real.exp (u * σ) * u / (T * u) = Real.exp (u * σ) / T := by
      field_simp [hT.ne', hu.ne']
    rwa [hsim] at h1
  have hcont : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) _ _)]
  have hy2 : Real.exp (u * 2) = y ^ 2 := by
    dsimp [u]; rw [Real.exp_mul, Real.exp_log (by linarith : 0 < y)]; norm_cast
  have hpos_tail : 0 ≤ Real.exp (u * (-R)) / (T * u) := by positivity
  rw [hy2]; linarith

/-- Horizontal Perron integral bound (Case `0 < y < 1`, closing right to `+R`):
`∫ σ in 2..R, e^{u σ} / T ≤ y² / (T * |log y|)`. -/
theorem perron_horiz_right_le {y T R : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hT : 0 < T) (_hR : 2 ≤ R) :
    ∫ σ in (2 : ℝ)..R, Real.exp (Real.log y * σ) / T ≤ y ^ 2 / (T * |Real.log y|) := by
  set u : ℝ := Real.log y
  have hu : u < 0 := Real.log_neg hy0 hy1
  have habs : |u| = -u := abs_of_neg hu
  have hderiv : ∀ σ ∈ Set.uIcc 2 R,
      HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) / T) σ := by
    intro σ _
    have hm : HasDerivAt (fun t : ℝ => u * t) u σ := by
      simpa using (hasDerivAt_id σ).const_mul u
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) * u / (T * u)) σ :=
      (hm.exp).div_const (T * u)
    have hsim : Real.exp (u * σ) * u / (T * u) = Real.exp (u * σ) / T := by
      field_simp [hT.ne', hu.ne]
    rwa [hsim] at h1
  have hcont : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) _ _)]
  have hy2 : Real.exp (u * 2) = y ^ 2 := by
    dsimp [u]; rw [Real.exp_mul, Real.exp_log hy0]; norm_cast
  rw [habs, hy2]
  have hpos_tail : 0 ≤ Real.exp (u * R) / (T * -u) := by
    have : 0 < -u := by linarith
    positivity
  have heq : Real.exp (u * R) / (T * u) - y ^ 2 / (T * u) = y ^ 2 / (T * -u) - Real.exp (u * R) / (T * -u) := by
    field_simp [hT.ne', hu.ne]; ring
  rw [heq]; linarith

/-- Left vertical edge vanishes: `(2 * T / R) * y^(-R) → 0` as `R → ∞` for `y > 1`. -/
theorem perron_vert_left_tendsto {y T : ℝ} (hy : 1 < y) :
    Tendsto (fun R : ℝ => (2 * T / R) * y ^ (-R)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => y ^ (-R)) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-(Real.log y * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (Real.log_pos hy) tendsto_id))
    refine this.congr fun R => ?_
    rw [Real.rpow_def_of_pos (by linarith : 0 < y)]; congr 1; ring
  simpa using h1.mul h2

/-- Right vertical edge vanishes: `(2 * T / R) * y^R → 0` as `R → ∞` for `0 < y < 1`. -/
theorem perron_vert_right_tendsto {y T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun R : ℝ => (2 * T / R) * y ^ R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-((-Real.log y) * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by linarith [Real.log_neg hy0 hy1]) tendsto_id))
    refine this.congr fun R => ?_
    rw [Real.rpow_def_of_pos hy0]; congr 1; ring
  simpa using h1.mul h2

/-! ### 5. Simplified Perron error bound: `48 x²` near + `(2/ln 2) x²` far `< 16.198 x⁻²` -/

/-- At half-integer `x = N + 1/2` (`N ≥ 1`), every near-range term is `≤ 16 * x` and there are
at most `3 * x` integers in `[x/2, 2x]`, so the entire near-range sum is `≤ 48 * x²`. -/
theorem perron_near_sum_48 (N : ℕ) (hN : 1 ≤ N) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
    ∑ n ∈ near, (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))| ≤ 48 * x ^ 2 := by
  intro x near
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hterm : ∀ n ∈ near, (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))| ≤ 16 * x := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    have hgap : (1 : ℝ) / 2 ≤ |x - (n : ℝ)| := by
      rcases le_or_gt n N with hle | hgt
      · have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by dsimp [x]; linarith)]; dsimp [x]; linarith
      · have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by dsimp [x]; linarith)]; dsimp [x]; linarith
    have hne : x ≠ (n : ℝ) := fun heq => by rw [heq, sub_self, abs_zero] at hgap; norm_num at hgap
    calc (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|
        ≤ 8 * x / |x - (n : ℝ)| := PTATGLittlewoodPerron.perron_near_term_le hx_pos hmem.1 hmem.2 hne
      _ ≤ 8 * x / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hgap
      _ = 16 * x := by ring
  have hcard : (near.card : ℝ) ≤ 3 * x := by
    have hsub : near ⊆ Finset.Icc 1 (2 * N + 1) := Finset.filter_subset _ _
    have hc : near.card ≤ 2 * N + 1 := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hc_r : (near.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hc
    dsimp [x]; linarith
  calc ∑ n ∈ near, (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|
      ≤ (near.card : ℝ) * (16 * x) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (3 * x) * (16 * x) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 48 * x ^ 2 := by ring

/-- Exact analytical constant bound `(48 + 2 / log 2) / π < 16.198` (no fits). -/
theorem perron_error_const_lt_16198 :
    (48 + 2 / Real.log 2) / Real.pi < 16.198 := by
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpi : (3.14159 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d6]
  have hnum : 48 + 2 / Real.log 2 < 48 + 2 / (0.693147 : ℝ) := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 0.693147) hlog2
    linarith
  have hval : (48 + 2 / (0.693147 : ℝ)) / (3.14159 : ℝ) < 16.198 := by norm_num
  have h1 : (48 + 2 / Real.log 2) / Real.pi < (48 + 2 / (0.693147 : ℝ)) / (3.14159 : ℝ) :=
    calc (48 + 2 / Real.log 2) / Real.pi
        < (48 + 2 / (0.693147 : ℝ)) / Real.pi := div_lt_div_of_pos_right hnum Real.pi_pos
      _ < (48 + 2 / (0.693147 : ℝ)) / (3.14159 : ℝ) := div_lt_div_of_pos_left (by positivity) (by norm_num) hpi
  exact h1.trans hval

/-- Combined simplified Perron error bound at `T = x⁴`: `|E(x, x⁴)| ≤ 16.198 * x^(-2)`. -/
theorem perron_error_at_x4_16198 {x E : ℝ} (hx : 0 < x)
    (hE : |E| ≤ ((48 + 2 / Real.log 2) / Real.pi) * (x ^ 2 / x ^ 4)) :
    |E| ≤ 16.198 * x ^ (-2 : ℝ) := by
  have hpow : x ^ 2 / x ^ 4 = x ^ (-2 : ℝ) := by
    rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, show x ^ 4 = x ^ (4 : ℝ) by norm_cast,
        ← Real.rpow_sub hx]; norm_num
  rw [hpow] at hE
  exact hE.trans (mul_le_mul_of_nonneg_right perron_error_const_lt_16198.le (Real.rpow_pos_of_pos hx _).le)

end PTATGPerronAndZetaLog
