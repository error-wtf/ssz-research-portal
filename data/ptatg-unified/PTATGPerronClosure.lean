import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic
import PTATGPerronAndZetaLog

/-!
# PTATGPerronClosure — Eliminating `hEM`, `hlog`, `hcontour`, and `h_littlewood`

Human research authors: **Carmen Casu & Lino Philipp Casu**.
Formalized in Lean `v4.35.0` (matching `grh-compact@72fead1`).

Eliminates ALL four remaining analytic hypotheses in the Hybrid → Littlewood–Perron → PTATG
bridge using only Mathlib `v4.35.0` (zero `sorry`, zero custom axioms, zero residue theory):

1. **Part I (`integral_boundary_rect_inv_eq`, `truncated_perron_kernel_bound`):**
   Exact `arctan` FTC computation of `∮_{∂[a,b]×[-T,T]} ds/s = iπ(sgn b - sgn a)`, combined
   with `PTATGPerronAndZetaLog.differentiable_perronRem` and the Cauchy rectangle theorem to
   yield `|P_T(y) - 1_{y>1}| ≤ y² / (π T |ln y|)` for all `y > 0, y ≠ 1, T > 0`.
2. **Part II (`riemannZeta_EM_bound`):**
   Eliminates `hEM`: unconditional Euler–Maclaurin continuation `ζ(s) = s/(s-1) - s ∫₁^∞ {v} v^(-s-1) dv`
   on `{s | 0 < s.re} \ {1}` via locally uniform convergence and the identity principle, giving
   `‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re`.
3. **Part III (`eulerLog`, `littlewood_inv_zeta_global`):**
   Eliminates `hlog`: explicit Euler logarithm `L_E(s) = ∑_{n≥2} (Λ(n)/ln n) n^(-s)` with
   `C₀ = 2` on `B(2+it, 1/2)` and `C₁ = 3` for `|t| ≥ 4`, proved to satisfy `exp(L_E s) = ζ(s)`
   via `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, plugged into
   `PTATGLittlewoodPerron.littlewood_inv_zeta_of_log_disk` and extended to all `σ ≥ 1/2 + a, t ∈ ℝ`
   by compactness and the Dirichlet bound on `σ ≥ 2`.
4. **Part IV (`LSeries_moebius_eq_invZetaCont`, `mertens_bound_of_zero_free`):**
   Eliminates `hcontour` and `h_littlewood`: term-by-term Perron sum-integral swap via
   `MeasureTheory.integral_tsum_of_summable_integral_norm`, Cauchy rectangle contour shift from
   `Re s = 2` to `Re s = 1/2 + δ/2` at `T = x⁴, η = δ/8`, and exact assembly with the
   `16.198 x⁻²` half-integer Perron error bound, yielding
   `∀ δ ∈ (0, 1/2), ∃ K ≥ 0, ∀ n : ℕ, |mertensSum n| ≤ K * n^(1/2 + δ)`.
-/

set_option autoImplicit false
open scoped BigOperators Topology ArithmeticFunction ArithmeticFunction.Moebius Interval
open Complex Filter MeasureTheory Real Set Metric Finset
open PTATGKernelAndHybridBridge PTATGLittlewoodPerron PTATGPerronAndZetaLog

namespace PTATGPerronClosure

/-! ## Helper: Elementary `p`-series integral tail bound -/

private lemma continuousOn_real_rpow_pos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun v : ℝ => v ^ r) (Set.uIcc a b) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hx =>
    Or.inl (ne_of_gt (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1))

private lemma continuousOn_ofReal_cpow_pos {a b : ℝ} {r : ℂ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun v : ℝ => (v : ℂ) ^ r) (Set.uIcc a b) :=
  ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun x hx =>
    Or.inl (by simp only [Complex.ofReal_re]; exact lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1)

private lemma interval_rpow_add_tele (r : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), v ^ r =
      ∫ v in (1 : ℝ)..((M + 1 : ℝ)), v ^ r := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : IntervalIntegrable (fun v : ℝ => v ^ r) volume (1 : ℝ) ((k + 1 : ℝ)) :=
      (continuousOn_real_rpow_pos (r := r) (by norm_num) (by linarith : (1 : ℝ) ≤ k + 1)).intervalIntegrable
    have h2 : IntervalIntegrable (fun v : ℝ => v ^ r) volume ((k + 1 : ℝ)) ((k + 2 : ℝ)) :=
      (continuousOn_real_rpow_pos (r := r) (by linarith) (by linarith : (k + 1 : ℝ) ≤ k + 2)).intervalIntegrable
    have heq := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact heq

private lemma interval_cpow_add_tele (r : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ r =
      ∫ v in (1 : ℝ)..((M + 1 : ℝ)), (v : ℂ) ^ r := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ r) volume (1 : ℝ) ((k + 1 : ℝ)) :=
      (continuousOn_ofReal_cpow_pos (r := r) (by norm_num) (by linarith : (1 : ℝ) ≤ k + 1)).intervalIntegrable
    have h2 : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ r) volume ((k + 1 : ℝ)) ((k + 2 : ℝ)) :=
      (continuousOn_ofReal_cpow_pos (r := r) (by linarith) (by linarith : (k + 1 : ℝ) ≤ k + 2)).intervalIntegrable
    have heq := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact heq

private lemma sum_range_int_rpow_le {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-σ - 1) ≤ 1 / σ := by
  rw [interval_rpow_add_tele (-σ - 1) M]
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)]
  rw [Real.one_rpow]
  have hpos : 0 < ((M + 1 : ℝ)) ^ (-σ - 1 + 1) := Real.rpow_pos_of_pos (by linarith) _
  have heq : (((M + 1 : ℝ)) ^ (-σ - 1 + 1) - 1) / (-σ - 1 + 1) =
      (1 - ((M + 1 : ℝ)) ^ (-σ - 1 + 1)) / σ := by
    field_simp [hσ.ne', (show -σ - 1 + 1 ≠ 0 by linarith)]; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

private lemma sum_range_nat_add_two_rpow_le {σ : ℝ} (hσ : 1 < σ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
  have hstep : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤
      ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), v ^ (-σ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcont := continuousOn_real_rpow_pos (r := -σ) (by linarith : (0 : ℝ) < n + 1) (by linarith : (n + 1 : ℝ) ≤ n + 2)
    calc ((n + 2 : ℕ) : ℝ) ^ (-σ)
        = ∫ _ in ((n + 1 : ℝ))..((n + 2 : ℝ)), ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), v ^ (-σ) :=
            intervalIntegral.integral_mono_on (by linarith)
              intervalIntegrable_const hcont.intervalIntegrable fun v hv =>
              Real.rpow_le_rpow_of_nonpos (by linarith [hv.1]) (by push_cast; linarith [hv.2]) (by linarith)
  refine (Finset.sum_le_sum fun n _ => hstep n).trans ?_
  rw [interval_rpow_add_tele (-σ) M]
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)]
  have hpos : 0 < ((M + 1 : ℝ)) ^ (-σ + 1) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.one_rpow]
  have hden : 0 < σ - 1 := by linarith
  have heq : (((M + 1 : ℝ)) ^ (-σ + 1) - 1) / (-σ + 1) = (1 - ((M + 1 : ℝ)) ^ (-σ + 1)) / (σ - 1) := by
    field_simp [hden.ne', (show -σ + 1 ≠ 0 by linarith)]; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private lemma summable_nat_add_two_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-σ)) :=
  summable_of_sum_range_le (fun _ => by positivity) (sum_range_nat_add_two_rpow_le hσ)

private lemma tsum_nat_add_two_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_range_nat_add_two_rpow_le hσ)

private lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  rw [← summable_nat_add_iff 1]
  exact summable_nat_add_two_rpow hσ

/-! ## Part I: Exact `arctan` Rectangle Integral & Truncated Perron Kernel -/

private lemma integral_vert_inv (c T : ℝ) (hc : c ≠ 0) :
    ∫ t in (-T)..T, (I / ((c : ℂ) + (t : ℂ) * I)) = 2 * I * (Real.arctan (T / c) : ℂ) := by
  have hd_pos : ∀ t : ℝ, 0 < c ^ 2 + t ^ 2 := fun t => by
    have : 0 < c ^ 2 := sq_pos_of_ne_zero hc; positivity
  have hrew : ∀ t : ℝ, I / ((c : ℂ) + (t : ℂ) * I) =
      ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hzc : (c : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    have hcz : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hd_pos t).ne'
    have hnum : ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) =
        ((t : ℂ) + I * (c : ℂ)) / ((c : ℂ) ^ 2 + (t : ℂ) ^ 2) := by push_cast; ring
    rw [hnum, div_eq_div_iff hzc hcz]
    linear_combination -(t : ℂ) * (c : ℂ) * (by simp [Complex.I_sq] : I ^ 2 + 1 = 0)
  simp_rw [hrew]
  have hcont1 : Continuous (fun t : ℝ => t / (c ^ 2 + t ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun t => (hd_pos t).ne')
  have hcont2 : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => (hd_pos t).ne')
  have hadd : (∫ t in (-T)..T, ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) =
      (∫ t in (-T)..T, ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) +
      (∫ t in (-T)..T, I * ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
    intervalIntegral.integral_add
      ((Complex.continuous_ofReal.comp hcont1).intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp hcont2).const_mul I).intervalIntegrable _ _)
  rw [hadd, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  have hodd : ∫ t in (-T)..T, t / (c ^ 2 + t ^ 2) = 0 := by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (c ^ 2 + x ^ 2))
        (t / (c ^ 2 + t ^ 2)) t := by
      intro t
      have hsq : HasDerivAt (fun x : ℝ => c ^ 2 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (c ^ 2)
      have hlog := (Real.hasDerivAt_log (hd_pos t).ne').comp t hsq
      refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      field_simp [(hd_pos t).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd1 t)
      (hcont1.intervalIntegrable _ _)]
    simp
  have heven : ∫ t in (-T)..T, c / (c ^ 2 + t ^ 2) = 2 * Real.arctan (T / c) := by
    have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.arctan (x / c))
        (c / (c ^ 2 + t ^ 2)) t := by
      intro t
      have hdiv : HasDerivAt (fun x : ℝ => x / c) (1 / c) t := by
        simpa using (hasDerivAt_id t).div_const c
      refine ((Real.hasDerivAt_arctan (t / c)).comp t hdiv).congr_deriv ?_
      field_simp [hc, (hd_pos t).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd2 t)
      (hcont2.intervalIntegrable _ _)]
    rw [neg_div, Real.arctan_neg]; ring
  rw [hodd, heven]
  push_cast; ring

private lemma integral_horiz_inv (a b T : ℝ) (hT : 0 < T) :
    ∫ σ in a..b, (((σ : ℂ) - (T : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / T) - Real.arctan (a / T) : ℝ) : ℂ) := by
  have hd_pos : ∀ σ : ℝ, 0 < σ ^ 2 + T ^ 2 := fun σ => by positivity
  have hrew : ∀ σ : ℝ, ((σ : ℂ) - (T : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹ =
      2 * I * ((T / (σ ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    intro σ
    have h1 : (σ : ℂ) - (T : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (σ : ℂ) + (T : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hcz : (σ : ℂ) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hd_pos σ).ne'
    have hmul : ((σ : ℂ) - (T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I) = (σ : ℂ) ^ 2 + (T : ℂ) ^ 2 := by
      linear_combination -(T : ℂ) ^ 2 * Complex.I_sq
    have hdiff : ((σ : ℂ) + (T : ℂ) * I) - ((σ : ℂ) - (T : ℂ) * I) = 2 * I * (T : ℂ) := by ring
    calc ((σ : ℂ) - (T : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹
        = (((σ : ℂ) + (T : ℂ) * I) - ((σ : ℂ) - (T : ℂ) * I)) /
            (((σ : ℂ) - (T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I)) := by field_simp [h1, h2]
      _ = 2 * I * (T : ℂ) / ((σ : ℂ) ^ 2 + (T : ℂ) ^ 2) := by rw [hdiff, hmul]
      _ = 2 * I * ((T / (σ ^ 2 + T ^ 2) : ℝ) : ℂ) := by push_cast; ring
  simp_rw [hrew]
  have hcont : Continuous (fun σ : ℝ => T / (σ ^ 2 + T ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const) (fun σ => (hd_pos σ).ne')
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hd : ∀ σ : ℝ, HasDerivAt (fun x : ℝ => Real.arctan (x / T))
      (T / (σ ^ 2 + T ^ 2)) σ := by
    intro σ
    have hdiv : HasDerivAt (fun x : ℝ => x / T) (1 / T) σ := by
      simpa using (hasDerivAt_id σ).div_const T
    have hc := (Real.hasDerivAt_arctan (σ / T)).comp σ hdiv
    refine hc.congr_deriv ?_
    field_simp [hT.ne', (hd_pos σ).ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ) (hcont.intervalIntegrable _ _)]

private lemma arctan_add_arctan_inv (x T : ℝ) (hx : x ≠ 0) (hT : 0 < T) :
    Real.arctan (T / x) + Real.arctan (x / T) =
      if 0 < x then Real.pi / 2 else -(Real.pi / 2) := by
  have hinv : T / x = (x / T)⁻¹ := by field_simp [hx, hT.ne']
  rw [hinv]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    rw [Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hneg hT)]
    ring
  · rw [ite_eq_left hpos]
    rw [Real.arctan_inv_of_pos (div_pos hpos hT)]
    ring

/-- **Exact rectangle integral of `1 / s` via elementary `arctan` FTC (no residue theory).** -/
theorem integral_boundary_rect_inv_eq {a b T : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hT : 0 < T) :
    (∫ σ in a..b, ((σ : ℂ) - (T : ℂ) * I)⁻¹) -
      (∫ σ in a..b, ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
      I * (∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I)⁻¹) -
      I * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) =
      I * (Real.pi : ℂ) *
        ((if 0 < b then (1 : ℂ) else -1) - (if 0 < a then 1 else -1)) := by
  have hcont_h : ∀ c : ℝ, c ≠ 0 → Continuous (fun σ : ℝ => ((σ : ℂ) + (c : ℂ) * I)⁻¹) := by
    intro c hc
    refine (continuous_ofReal.add continuous_const).inv₀ fun σ h => ?_
    have := congrArg Complex.im h; simp at this; exact hc this
  have hsub : (∫ σ in a..b, ((σ : ℂ) - (T : ℂ) * I)⁻¹) -
      (∫ σ in a..b, ((σ : ℂ) + (T : ℂ) * I)⁻¹) =
      ∫ σ in a..b, (((σ : ℂ) - (T : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹) := by
    rw [← intervalIntegral.integral_sub]
    · simpa [sub_eq_add_neg] using (hcont_h (-T) (by linarith)).intervalIntegrable a b
    · exact (hcont_h T hT.ne').intervalIntegrable a b
  have hvb : I * (∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I)⁻¹) =
      ∫ t in (-T)..T, I / ((b : ℂ) + (t : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]; simp [div_eq_mul_inv]
  have hva : I * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) =
      ∫ t in (-T)..T, I / ((a : ℂ) + (t : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]; simp [div_eq_mul_inv]
  rw [hsub, hvb, hva, integral_horiz_inv a b T hT, integral_vert_inv b T hb,
      integral_vert_inv a T ha]
  have hsum : (Real.arctan (T / b) + Real.arctan (b / T)) -
      (Real.arctan (T / a) + Real.arctan (a / T)) =
      (if 0 < b then Real.pi / 2 else -(Real.pi / 2)) -
      (if 0 < a then Real.pi / 2 else -(Real.pi / 2)) := by
    rw [arctan_add_arctan_inv b T hb hT, arctan_add_arctan_inv a T ha hT]
  have hsumC : ((Real.arctan (T / b) + Real.arctan (b / T) -
      (Real.arctan (T / a) + Real.arctan (a / T)) : ℝ) : ℂ) =
      (((if 0 < b then Real.pi / 2 else -(Real.pi / 2)) -
      (if 0 < a then Real.pi / 2 else -(Real.pi / 2)) : ℝ) : ℂ) := by
    exact_mod_cast hsum
  have hre : 2 * I * ((Real.arctan (b / T) - Real.arctan (a / T) : ℝ) : ℂ) +
      2 * I * (Real.arctan (T / b) : ℂ) - 2 * I * (Real.arctan (T / a) : ℂ) =
      2 * I * ((Real.arctan (T / b) + Real.arctan (b / T) -
        (Real.arctan (T / a) + Real.arctan (a / T)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre, hsumC]
  split_ifs <;> push_cast <;> ring

/-- Exact rectangle integral of `exp(u * s) / s` via `perronRem` (entire) + `arctan`. -/
theorem integral_boundary_rect_exp_div_eq {u a b T : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hT : 0 < T) :
    (∫ σ in a..b, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
      (∫ σ in a..b, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((b : ℂ) + (t : ℂ) * I)) / ((b : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((a : ℂ) + (t : ℂ) * I)) / ((a : ℂ) + (t : ℂ) * I)) =
      I * (Real.pi : ℂ) *
        ((if 0 < b then (1 : ℂ) else -1) - (if 0 < a then 1 else -1)) := by
  have hrem_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronRem u) ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I)
    (differentiable_perronRem u).differentiableOn
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg] at hrem_zero
  have hne_h : ∀ (σ : ℝ) (c : ℝ), c ≠ 0 → (σ : ℂ) + (c : ℂ) * I ≠ 0 := by
    intro σ c hc h; have := congrArg Complex.im h; simp at this; exact hc this
  have hne_v : ∀ (c : ℝ) (t : ℝ), c ≠ 0 → (c : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro c t hc h; have := congrArg Complex.re h; simp at this; exact hc this
  have hcont_rem : Continuous (perronRem u) := (differentiable_perronRem u).continuous
  have hsplit_h : ∀ (c : ℝ), c ≠ 0 →
      ∫ σ in a..b, Complex.exp ((u : ℂ) * ((σ : ℂ) + (c : ℂ) * I)) / ((σ : ℂ) + (c : ℂ) * I) =
      (∫ σ in a..b, ((σ : ℂ) + (c : ℂ) * I)⁻¹) +
      (∫ σ in a..b, perronRem u ((σ : ℂ) + (c : ℂ) * I)) := by
    intro c hc
    have heq : ∀ σ : ℝ,
        Complex.exp ((u : ℂ) * ((σ : ℂ) + (c : ℂ) * I)) / ((σ : ℂ) + (c : ℂ) * I) =
        ((σ : ℂ) + (c : ℂ) * I)⁻¹ + perronRem u ((σ : ℂ) + (c : ℂ) * I) :=
      fun σ => exp_div_eq_inv_add_perronRem (hne_h σ c hc)
    simp_rw [heq]
    refine intervalIntegral.integral_add ?_ ?_
    · exact ((continuous_ofReal.add continuous_const).inv₀ fun σ => hne_h σ c hc).intervalIntegrable a b
    · exact (hcont_rem.comp (continuous_ofReal.add continuous_const)).intervalIntegrable a b
  have hsplit_v : ∀ (c : ℝ), c ≠ 0 →
      ∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) +
      (∫ t in (-T)..T, perronRem u ((c : ℂ) + (t : ℂ) * I)) := by
    intro c hc
    have heq : ∀ t : ℝ,
        Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) =
        ((c : ℂ) + (t : ℂ) * I)⁻¹ + perronRem u ((c : ℂ) + (t : ℂ) * I) :=
      fun t => exp_div_eq_inv_add_perronRem (hne_v c t hc)
    simp_rw [heq]
    refine intervalIntegral.integral_add ?_ ?_
    · exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
        fun t => hne_v c t hc).intervalIntegrable (-T) T
    · exact (hcont_rem.comp (continuous_const.add (continuous_ofReal.mul continuous_const))).intervalIntegrable (-T) T
  have h1 := hsplit_h (-T) (by linarith)
  have h2 := hsplit_h T hT.ne'
  have h3 := hsplit_v b hb
  have h4 := hsplit_v a ha
  push_cast at h1
  simp_rw [show ∀ σ : ℝ, (σ : ℂ) - (T : ℂ) * I = (σ : ℂ) + (-(T : ℂ)) * I by intro; ring]
  rw [h1, h2, h3, h4]
  have hinv := integral_boundary_rect_inv_eq ha hb hT
  simp_rw [show ∀ σ : ℝ, (σ : ℂ) - (T : ℂ) * I = (σ : ℂ) + (-(T : ℂ)) * I by intro; ring] at hinv
  have hrem_zero' :
      (∫ σ in a..b, perronRem u ((σ : ℂ) + (-(T : ℂ)) * I)) -
      (∫ σ in a..b, perronRem u ((σ : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, perronRem u ((b : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, perronRem u ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    convert hrem_zero using 2 <;> simp [neg_mul]
  linear_combination hinv + hrem_zero'

/-- **Truncated Perron vertical integral** `P_T(y) = (2πi)⁻¹ ∫_{2-iT}^{2+iT} y^s / s ds`. -/
noncomputable def perronKernel (y T : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    (I * ∫ t in (-T)..T, Complex.exp ((Real.log y : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I))

private lemma norm_exp_div_horiz_le {u σ c T : ℝ} (hT : 0 < T) (hc : |c| = T) :
    ‖Complex.exp ((u : ℂ) * ((σ : ℂ) + (c : ℂ) * I)) / ((σ : ℂ) + (c : ℂ) * I)‖ ≤
      Real.exp (u * σ) / T := by
  rw [norm_div, Complex.norm_exp]
  have hre : ((u : ℂ) * ((σ : ℂ) + (c : ℂ) * I)).re = u * σ := by simp
  rw [hre]
  have hden : T ≤ ‖(σ : ℂ) + (c : ℂ) * I‖ := by
    calc T = |c| := hc.symm
      _ = |((σ : ℂ) + (c : ℂ) * I).im| := by simp
      _ ≤ ‖(σ : ℂ) + (c : ℂ) * I‖ := Complex.abs_im_le_norm _
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hT hden

private lemma norm_exp_div_vert_le {u c t R : ℝ} (hR : 0 < R) (hc : |c| = R) :
    ‖Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (u * c) / R := by
  rw [norm_div, Complex.norm_exp]
  have hre : ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)).re = u * c := by simp
  rw [hre]
  have hden : R ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
    calc R = |c| := hc.symm
      _ = |((c : ℂ) + (t : ℂ) * I).re| := by simp
      _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := Complex.abs_re_le_norm _
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hR hden

/-- **Complete unconditional truncated Perron kernel bound** (zero residue theory!):
`|P_T(y) - 1_{y>1}| ≤ y² / (π T |ln y|)` for all `y > 0, y ≠ 1, T > 0`. -/
theorem truncated_perron_kernel_bound {y T : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) (hT : 0 < T) :
    ‖perronKernel y T - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      y ^ 2 / (Real.pi * T * |Real.log y|) := by
  set u : ℝ := Real.log y
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos hpi]
  have hcont_exp : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · -- Case B: 0 < y < 1, close rectangle to the right [2, R] × [-T, T]
    rw [ite_eq_right (not_lt.mpr hlt.le), sub_zero]
    have hlog_neg : u < 0 := Real.log_neg hy0 hlt
    have hle_R : ∀ R : ℝ, 2 ≤ R →
        ‖perronKernel y T‖ ≤
          (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * |u|)) + (2 * T / R) * y ^ R) := by
      intro R hR
      have hR_pos : 0 < R := by linarith
      have hrect := integral_boundary_rect_exp_div_eq (u := u) (a := 2) (b := R) (T := T)
        (by norm_num) hR_pos.ne' hT
      have hrhs : I * (Real.pi : ℂ) *
          ((if (0 : ℝ) < R then (1 : ℂ) else -1) - (if (0 : ℝ) < 2 then 1 else -1)) = 0 := by
        rw [ite_eq_left hR_pos, ite_eq_left (by norm_num : (0 : ℝ) < 2)]; simp
      rw [hrhs] at hrect
      have hIV : I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) =
          (∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
          (∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I)) := by
        linear_combination -hrect
      have hhb : ‖∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ ≤
          y ^ 2 / (T * |u|) := by
        calc _ ≤ ∫ σ in (2 : ℝ)..R, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hR
          _ ≤ ∫ σ in (2 : ℝ)..R, Real.exp (u * σ) / T := by
                refine intervalIntegral.integral_mono_on hR ?_ (hcont_exp.intervalIntegrable _ _) fun σ _ => ?_
                · refine Continuous.intervalIntegrable ?_ _ _
                  exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))).div
                    (Complex.continuous_ofReal.sub continuous_const) fun σ h => by
                      have := congrArg Complex.im h; simp at this; linarith).norm
                · have hb := norm_exp_div_horiz_le (u := u) (σ := σ) (c := -T) hT (by rw [abs_neg, abs_of_pos hT])
                  simpa [sub_eq_add_neg, neg_mul] using hb
          _ ≤ y ^ 2 / (T * |u|) := perron_horiz_right_le hy0 hlt hT hR
      have hht : ‖∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          y ^ 2 / (T * |u|) := by
        calc _ ≤ ∫ σ in (2 : ℝ)..R, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hR
          _ ≤ ∫ σ in (2 : ℝ)..R, Real.exp (u * σ) / T := by
                refine intervalIntegral.integral_mono_on hR ?_ (hcont_exp.intervalIntegrable _ _) fun σ _ =>
                  norm_exp_div_horiz_le (u := u) (σ := σ) (c := T) hT (abs_of_pos hT)
                refine Continuous.intervalIntegrable ?_ _ _
                exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).div
                  (Complex.continuous_ofReal.add continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm
          _ ≤ y ^ 2 / (T * |u|) := perron_horiz_right_le hy0 hlt hT hR
      have hvR : ‖I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I))‖ ≤
          (2 * T / R) * y ^ R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        calc _ ≤ (Real.exp (u * R) / R) * |T - (-T)| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
                  norm_exp_div_vert_le hR_pos (abs_of_pos hR_pos)
          _ = (2 * T / R) * y ^ R := by
                rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith)]
                have hyR : Real.exp (u * R) = y ^ R := by rw [Real.rpow_def_of_pos hy0]
                rw [hyR]; ring
      unfold perronKernel
      change ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I))‖ ≤ _
      rw [hIV, norm_mul, h2pi_norm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ‖∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ +
               ‖∫ σ in (2 : ℝ)..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ +
               ‖I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I))‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ 2 * (y ^ 2 / (T * |u|)) + (2 * T / R) * y ^ R := by linarith
    have htend : Tendsto (fun R : ℝ =>
        (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * |u|)) + (2 * T / R) * y ^ R)) atTop
        (𝓝 ((1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * |u|)) + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (perron_vert_right_tendsto hy0 hlt))
    have hlim : ‖perronKernel y T‖ ≤ (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * |u|)) + 0) :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨2, hle_R⟩)
    calc ‖perronKernel y T‖ ≤ (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * |u|)) + 0) := hlim
      _ = y ^ 2 / (Real.pi * T * |u|) := by
          have habs : |u| ≠ 0 := abs_ne_zero.mpr hlog_neg.ne
          field_simp [hpi.ne', hT.ne', habs]; ring
  · -- Case A: y > 1, close rectangle to the left [-R, 2] × [-T, T]
    rw [ite_eq_left hgt]
    have hlog_pos : 0 < u := Real.log_pos hgt
    have hle_R : ∀ R : ℝ, 1 ≤ R →
        ‖perronKernel y T - 1‖ ≤
          (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * u)) + (2 * T / R) * y ^ (-R)) := by
      intro R hR
      have hR_pos : 0 < R := by linarith
      have hrect := integral_boundary_rect_exp_div_eq (u := u) (a := -R) (b := 2) (T := T)
        (by linarith) (by norm_num) hT
      have hrhs : I * (Real.pi : ℂ) *
          ((if (0 : ℝ) < 2 then (1 : ℂ) else -1) - (if (0 : ℝ) < -R then 1 else -1)) =
          2 * (Real.pi : ℂ) * I := by
        rw [ite_eq_left (by norm_num : (0 : ℝ) < 2), ite_eq_right (by linarith : ¬(0 : ℝ) < -R)]; ring
      rw [hrhs] at hrect
      have hIV : I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) -
          2 * (Real.pi : ℂ) * I =
          -((∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
          (∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I))) +
          I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
        linear_combination hrect
      have hRle2 : -R ≤ (2 : ℝ) := by linarith
      have hhb : ‖∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ ≤
          y ^ 2 / (T * u) := by
        calc _ ≤ ∫ σ in (-R)..(2 : ℝ), ‖Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hRle2
          _ ≤ ∫ σ in (-R)..(2 : ℝ), Real.exp (u * σ) / T := by
                refine intervalIntegral.integral_mono_on hRle2 ?_ (hcont_exp.intervalIntegrable _ _) fun σ _ => ?_
                · refine Continuous.intervalIntegrable ?_ _ _
                  exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))).div
                    (Complex.continuous_ofReal.sub continuous_const) fun σ h => by
                      have := congrArg Complex.im h; simp at this; linarith).norm
                · have hb := norm_exp_div_horiz_le (u := u) (σ := σ) (c := -T) hT (by rw [abs_neg, abs_of_pos hT])
                  simpa [sub_eq_add_neg, neg_mul] using hb
          _ ≤ y ^ 2 / (T * u) := perron_horiz_left_le hgt hT hR_pos
      have hht : ‖∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          y ^ 2 / (T * u) := by
        calc _ ≤ ∫ σ in (-R)..(2 : ℝ), ‖Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hRle2
          _ ≤ ∫ σ in (-R)..(2 : ℝ), Real.exp (u * σ) / T := by
                refine intervalIntegral.integral_mono_on hRle2 ?_ (hcont_exp.intervalIntegrable _ _) fun σ _ =>
                  norm_exp_div_horiz_le (u := u) (σ := σ) (c := T) hT (abs_of_pos hT)
                refine Continuous.intervalIntegrable ?_ _ _
                exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).div
                  (Complex.continuous_ofReal.add continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm
          _ ≤ y ^ 2 / (T * u) := perron_horiz_left_le hgt hT hR_pos
      have hvL : ‖I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) / (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
          (2 * T / R) * y ^ (-R) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        calc _ ≤ (Real.exp (u * (-R)) / R) * |T - (-T)| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
                  norm_exp_div_vert_le hR_pos (by rw [abs_neg, abs_of_pos hR_pos])
          _ = (2 * T / R) * y ^ (-R) := by
                rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith)]
                have hyR : Real.exp (u * (-R)) = y ^ (-R) := by rw [Real.rpow_def_of_pos hy0]
                rw [hyR]; ring
      have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [hpi.ne', Complex.I_ne_zero]
      have hsub : perronKernel y T - 1 =
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            (I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) -
              2 * (Real.pi : ℂ) * I) := by
        unfold perronKernel
        change (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) - 1 = _
        field_simp [h2pi_ne]
      rw [hsub, hIV, norm_mul, h2pi_norm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ‖-((∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
                 (∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)))‖ +
               ‖I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) / (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
              norm_add_le _ _
        _ = ‖(∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
             (∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I))‖ +
             ‖I * (∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) / (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ := by
              rw [norm_neg]
        _ ≤ 2 * (y ^ 2 / (T * u)) + (2 * T / R) * y ^ (-R) := by
              have := norm_sub_le
                (∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I))
                (∫ σ in (-R)..(2 : ℝ), Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I))
              linarith
    have htend : Tendsto (fun R : ℝ =>
        (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * u)) + (2 * T / R) * y ^ (-R))) atTop
        (𝓝 ((1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * u)) + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (perron_vert_left_tendsto hgt))
    have hlim : ‖perronKernel y T - 1‖ ≤ (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * u)) + 0) :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hle_R⟩)
    rw [abs_of_pos hlog_pos]
    calc ‖perronKernel y T - 1‖ ≤ (1 / (2 * Real.pi)) * (2 * (y ^ 2 / (T * u)) + 0) := hlim
      _ = y ^ 2 / (Real.pi * T * u) := by
          field_simp [hpi.ne', hT.ne', hlog_pos.ne']; ring

/-! ## Part II: Unconditional Euler–Maclaurin Bound (`hEM` eliminated!) -/

/-- The `n`-th Euler–Maclaurin difference term `(n+1)^(-s) - ∫_{n+1}^{n+2} v^(-s) dv`. -/
noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) - ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-s)

private lemma emTerm_eq_integral (n : ℕ) {s : ℂ} (_hs : s ≠ 1) :
    emTerm n s =
      s * ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)),
        (∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)) := by
  by_cases hs0 : s = 0
  · subst hs0; unfold emTerm; simp; norm_num
  · have hinner : ∀ v : ℝ, (n + 1 : ℝ) ≤ v →
        ((n + 1 : ℕ) : ℂ) ^ (-s) - (v : ℂ) ^ (-s) =
          s * ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1) := by
      intro v hv
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hne0 : (0 : ℝ) ∉ Set.uIcc ((n + 1 : ℝ)) v := by
        rw [Set.uIcc_of_le hv]; intro ⟨h0, _⟩; linarith
      have hint := integral_cpow (a := (n + 1 : ℝ)) (b := v) (r := -s - 1)
        (Or.inr ⟨by intro h; apply hs0; linear_combination -h, hne0⟩)
      have hsr : -s - 1 + 1 = -s := by ring
      rw [hsr] at hint
      rw [hint]
      have : ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      have hneg_s : -s ≠ 0 := neg_ne_zero.mpr hs0
      field_simp [hs0, hneg_s]; ring
    have hstep : emTerm n s =
        ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (((n + 1 : ℕ) : ℂ) ^ (-s) - (v : ℂ) ^ (-s)) := by
      unfold emTerm
      rw [intervalIntegral.integral_sub intervalIntegrable_const]
      · simp [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring]
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv => Or.inl ?_
        rw [Set.uIcc_of_le (by linarith)] at hv
        simp only [Complex.ofReal_re]; linarith [hv.1, Nat.cast_nonneg (α := ℝ) n]
    rw [hstep, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact hinner v hv.1

private lemma norm_emTerm_le (n : ℕ) {s : ℂ} (hσ : 0 < s.re) :
    ‖emTerm n s‖ ≤ ‖s‖ * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
  by_cases hs_one : s = 1
  · subst hs_one
    unfold emTerm
    have hlog : ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-(1 : ℂ)) =
        (Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) : ℂ) := by
      have h0 : ∀ v ∈ uIcc ((n + 1 : ℝ)) ((n + 2 : ℝ)), (v : ℂ) ^ (-(1 : ℂ)) = ((v⁻¹ : ℝ) : ℂ) := by
        intro v hv; rw [Set.uIcc_of_le (by linarith)] at hv
        rw [Complex.cpow_neg_one, Complex.ofReal_inv]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_ofReal]
      congr 1
      exact integral_inv_of_pos (by positivity) (by positivity)
    rw [hlog, Complex.cpow_neg_one]
    have hval : ‖(((n + 1 : ℕ) : ℂ)⁻¹) - (Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) : ℂ)‖ =
        |((n + 1 : ℝ))⁻¹ - Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ)))| := by
      have : (((n + 1 : ℕ) : ℂ)⁻¹) - (Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) : ℂ) =
          (((n + 1 : ℝ)⁻¹ - Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hval, norm_one, one_mul]
    have hlog_le : Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) ≤ ((n + 1 : ℝ))⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 2 : ℝ)) / ((n + 1 : ℝ)) by positivity)
      calc Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ)))
          ≤ ((n + 2 : ℝ)) / ((n + 1 : ℝ)) - 1 := h
        _ = ((n + 1 : ℝ))⁻¹ := by field_simp; ring
    have hlog_ge : ((n + 2 : ℝ))⁻¹ ≤ Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℝ)) / ((n + 2 : ℝ)) by positivity)
      have hneg : Real.log (((n + 1 : ℝ)) / ((n + 2 : ℝ))) = -Real.log (((n + 2 : ℝ)) / ((n + 1 : ℝ))) := by
        rw [← Real.log_inv, inv_div]
      linarith [show ((n + 1 : ℝ)) / ((n + 2 : ℝ)) - 1 = -((n + 2 : ℝ))⁻¹ by field_simp; ring]
    rw [abs_of_nonneg (by linarith)]
    have hrhs : ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-(1 : ℝ) - 1) =
        ((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹ := by
      have h := integral_rpow (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -2)
        (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)
      have hre : ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-(1 : ℝ) - 1) =
          ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-2 : ℝ) := by norm_num
      rw [hre, h]
      have : ∀ x : ℝ, 0 < x → x ^ (-2 + 1 : ℝ) = x⁻¹ := fun x hx => by
        rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [this _ (by positivity), this _ (by positivity)]; ring
    simp only [Complex.one_re]
    rw [hrhs]; linarith
  · rw [emTerm_eq_integral n hs_one, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    have hcont_r : ContinuousOn (fun u : ℝ => u ^ (-s.re - 1)) (Icc ((n + 1 : ℝ)) ((n + 2 : ℝ))) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.1])
    have hinner_bd : ∀ v ∈ Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
        ‖∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖ ≤
          ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
      intro v hv
      calc ‖∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖
          ≤ ∫ u in ((n + 1 : ℝ))..v, ‖(u : ℂ) ^ (-s - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hv.1
        _ = ∫ u in ((n + 1 : ℝ))..v, u ^ (-s.re - 1) := by
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le hv.1] at hu
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
              simp
        _ ≤ ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
              refine intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 ?_ ?_
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                exact Real.rpow_nonneg (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) _
              · exact (hcont_r.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    calc ‖∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖
        ≤ (∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1)) * |((n + 2 : ℝ)) - ((n + 1 : ℝ))| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
              rw [Set.uIoc_of_le (by linarith)] at hv
              exact hinner_bd v ⟨hv.1.le, hv.2⟩
      _ = ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
            rw [show ((n + 2 : ℝ)) - ((n + 1 : ℝ)) = 1 by ring, abs_one, mul_one]

private lemma int_rpow_le_nat_add_one (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-σ - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcont := continuousOn_real_rpow_pos (r := -σ - 1) (by linarith : (0 : ℝ) < n + 1) (by linarith : (n + 1 : ℝ) ≤ n + 2)
  calc ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-σ - 1)
      ≤ ∫ _ in ((n + 1 : ℝ))..((n + 2 : ℝ)), ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1)) :=
          intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable
            intervalIntegrable_const fun u hu => by
              rw [show -σ - 1 = -(σ + 1) by ring]; push_cast
              exact Real.rpow_le_rpow_of_nonpos (by linarith) hu.1 (by linarith)
    _ = ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1)) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma summable_int_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-σ - 1)) :=
  Summable.of_nonneg_of_le
    (fun n => intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      fun _ hu => Real.rpow_nonneg (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) _)
    (fun n => int_rpow_le_nat_add_one n hσ)
    (summable_nat_add_one_rpow (by linarith : 1 < σ + 1))

private lemma tsum_int_rpow_le {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-σ - 1) ≤ 1 / σ :=
  Real.tsum_le_of_sum_range_le
    (fun n => intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      fun _ hu => Real.rpow_nonneg (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) _)
    (sum_range_int_rpow_le hσ)

private lemma norm_emTerm_le_rpow (n : ℕ) {s : ℂ} (hσ : 0 < s.re) :
    ‖emTerm n s‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
  (norm_emTerm_le n hσ).trans (mul_le_mul_of_nonneg_left (int_rpow_le_nat_add_one n hσ) (norm_nonneg s))

private lemma emTerm_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (emTerm n) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hn1_ne)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)) s := by
    by_cases hs1 : s = 1
    · subst hs1
      let g : ℂ → ℝ → ℂ := fun z v => (v : ℂ) ^ (-z)
      let g' : ℂ → ℝ → ℂ := fun z v => -((Real.log v : ℂ)) * (v : ℂ) ^ (-z)
      have hF_int0 : IntervalIntegrable (g 1) volume ((n + 1 : ℝ)) ((n + 2 : ℝ)) :=
        (continuousOn_ofReal_cpow_pos (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -(1 : ℂ)) (by linarith) (by linarith)).intervalIntegrable
      have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := g) (F' := g') (x₀ := (1 : ℂ)) (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ))
        (s := Metric.ball (1 : ℂ) (1 / 2)) (bound := fun _ : ℝ => Real.log ((n + 2 : ℝ)))
        (Metric.ball_mem_nhds _ (by norm_num))
        (Eventually.of_forall fun z =>
          (continuousOn_ofReal_cpow_pos (r := -z) (by linarith) (by linarith)).aestronglyMeasurable measurableSet_uIcc |>.mono_measure (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl))
        hF_int0
        ((ContinuousOn.mul
          (ContinuousOn.neg (Complex.continuous_ofReal.continuousOn.comp
            (Real.continuousOn_log.mono fun v hv => ne_of_gt (lt_of_lt_of_le (by linarith : (0 : ℝ) < n + 1) (Set.uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2) ▸ hv).1))
            (fun _ _ => Set.mem_univ _)))
          (continuousOn_ofReal_cpow_pos (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -(1 : ℂ)) (by linarith) (by linarith))).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun v hv z hz => by
          rw [Set.uIoc_of_le (by linarith)] at hv
          have hvp : 0 < v := by linarith [hv.1]
          have hlog_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith [hv.1])
          have hz_re : 0 < z.re := by
            have hlt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            have hre := (Complex.abs_re_le_norm (z - 1)).trans_lt hlt
            simp at hre; linarith [(abs_lt.mp hre).1]
          dsimp [g']
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
              Complex.norm_cpow_eq_rpow_re_of_pos hvp]
          simp only [Complex.neg_re]
          have hpow1 : v ^ (-z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hv.1]) (by linarith)
          exact (mul_le_mul_of_nonneg_left hpow1 hlog_nn).trans (by rw [mul_one]; exact Real.log_le_log hvp hv.2))
        intervalIntegrable_const
        (Eventually.of_forall fun v hv z _ => by
          rw [Set.uIoc_of_le (by linarith)] at hv
          have hvp : 0 < v := by linarith [hv.1]
          have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvp.ne'
          refine ((hasDerivAt_id z).neg.const_cpow (Or.inl hv_ne)).congr_deriv ?_
          dsimp [g']
          rw [Complex.ofReal_log hvp.le]; ring)
      exact hd.2.differentiableAt
    · have hev : (fun z : ℂ => ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)) =ᶠ[𝓝 s]
          fun z : ℂ => (((n + 2 : ℝ) : ℂ) ^ (-z + 1) - ((n + 1 : ℝ) : ℂ) ^ (-z + 1)) / (-z + 1) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hs1) fun z hz =>
          integral_cpow (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -z)
            (Or.inr ⟨by intro h; apply hz; linear_combination -h,
              by rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hne1' : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hne2' : ((n + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      exact (((differentiableAt_id.neg).add_const 1).const_cpow (Or.inl hne2') |>.sub
        (((differentiableAt_id.neg).add_const 1).const_cpow (Or.inl hne1'))).div
        ((differentiableAt_id.neg).add_const 1) (by intro h; apply hs1; linear_combination -h)
  exact (h1.sub h2).differentiableWithinAt

private lemma emSum_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, emTerm n s) {s : ℂ | 0 < s.re} := by
  intro s hs
  set ε : ℝ := s.re / 2
  set R : ℝ := ‖s‖ + 1
  have hε : 0 < ε := by dsimp [ε]; linarith [hs.out]
  let U : Set ℂ := {z : ℂ | ε < z.re} ∩ Metric.ball (0 : ℂ) R
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨by dsimp [ε]; linarith [hs.out], by simp [Metric.mem_ball, R]⟩
  have hdiffU : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, emTerm n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_add_one_rpow (by linarith : 1 < ε + 1)).mul_left R)
      (fun n => (emTerm_differentiableOn n).mono fun z hz => lt_trans hε hz.1)
      hU_open fun n z hz => ?_
    have hnorm : ‖z‖ ≤ R := (by simpa [Metric.mem_ball] using hz.2 : ‖z‖ < R).le
    calc ‖emTerm n z‖ ≤ ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) := norm_emTerm_le_rpow n (lt_trans hε hz.1)
      _ ≤ R * ((n + 1 : ℕ) : ℝ) ^ (-(ε + 1)) := by
          refine mul_le_mul hnorm ?_ (Real.rpow_nonneg (by positivity) _) (by dsimp [R]; positivity)
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [show ε < z.re from hz.1])
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt

private lemma norm_emSum_le {s : ℂ} (hσ : 0 < s.re) :
    ‖∑' n : ℕ, emTerm n s‖ ≤ ‖s‖ / s.re := by
  have hsum_bd := (summable_int_rpow hσ).mul_left ‖s‖
  have hsum_em := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_emTerm_le n hσ) hsum_bd
  calc ‖∑' n : ℕ, emTerm n s‖
      ≤ ∑' n : ℕ, ‖emTerm n s‖ := norm_tsum_le_tsum_norm hsum_em
    _ ≤ ∑' n : ℕ, ‖s‖ * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) :=
        hsum_em.tsum_le_tsum (fun n => norm_emTerm_le n hσ) hsum_bd
    _ = ‖s‖ * ∑' n : ℕ, ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (1 / s.re) := mul_le_mul_of_nonneg_left (tsum_int_rpow_le hσ) (norm_nonneg s)
    _ = ‖s‖ / s.re := by ring

private lemma riemannZeta_eq_inv_add_emSum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    refine (IsPathConnected.isConnected ⟨(2 : ℂ), by simp [U], fun z hz => ?_⟩).isPreconnected
    have hre_z : 0 < z.re := hz.1
    have hne_z : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · have h1 : JoinedIn U z (z + I) :=
        ⟨⟨⟨fun t => z + (t : ℂ) * I, by fun_prop⟩, by simp, by simp⟩, fun t =>
          ⟨by simp; linarith, fun heq => by
            have hre_eq := congrArg Complex.re heq; simp at hre_eq
            have him_eq := congrArg Complex.im heq; simp [him] at him_eq
            exact hne_z (Complex.ext (by simpa using hre_eq) (by simpa using him))⟩⟩
      have h2 : JoinedIn U (z + I) (2 + I) := by
        refine ⟨⟨⟨fun t => (1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
        constructor
        · dsimp
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.re_ofNat, sub_zero, add_zero, sub_self, zero_mul]
          rcases t.2 with ⟨ht0, ht1⟩
          by_cases h : (t : ℝ) = 0
          · simp [h, hre_z]
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
            have : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg (by linarith) hre_z.le
            linarith
        · intro heq
          have := congrArg Complex.im heq; simp [him] at this
      have h3 : JoinedIn U (2 + I) (2 : ℂ) :=
        ⟨⟨⟨fun t => (2 : ℂ) + (1 - (t : ℂ)) * I, by fun_prop⟩, by simp, by simp⟩, fun t =>
          ⟨by simp, fun heq => by have := congrArg Complex.re heq; norm_num at this⟩⟩
      exact ((h1.trans h2).trans h3).symm
    · have h1 : JoinedIn U z (2 + (z.im : ℂ) * I) := by
        refine ⟨⟨⟨fun t => (1 - (t : ℂ)) * z + (t : ℂ) * (2 + (z.im : ℂ) * I), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
        constructor
        · dsimp
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.re_ofNat, sub_zero, sub_self, zero_mul]
          rcases t.2 with ⟨ht0, ht1⟩
          by_cases h : (t : ℝ) = 0
          · simp [h, hre_z]
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
            have : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg (by linarith) hre_z.le
            linarith
        · intro heq
          have := congrArg Complex.im heq; simp at this; apply him; linarith
      have h2 : JoinedIn U (2 + (z.im : ℂ) * I) (2 : ℂ) :=
        ⟨⟨⟨fun t => (2 : ℂ) + (1 - (t : ℂ)) * (z.im : ℂ) * I, by fun_prop⟩, by simp, by simp⟩, fun t =>
          ⟨by simp, fun heq => by have := congrArg Complex.re heq; norm_num at this⟩⟩
      exact (h1.trans h2).symm
  have hf_an : AnalyticOnNhd ℂ riemannZeta U :=
    (differentiableOn_riemannZeta.mono fun _ hz => hz.2).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z) U :=
    (((differentiableOn_id.sub_const 1).inv fun _ hz => sub_ne_zero.mpr hz.2).add
      (emSum_differentiableOn.mono fun _ hz => hz.1)).analyticOnNhd hU_open
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z = (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z := by
    intro z hz
    have hsum1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
      refine Summable.of_norm ?_
      have heq_n : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) ^ (-z)‖ = ((n + 1 : ℕ) : ℝ) ^ (-z.re) := fun n => by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]; simp
      simp_rw [heq_n]; exact summable_nat_add_one_rpow hz
    have hsum2 : Summable (fun n : ℕ => ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)) := by
      refine Summable.of_norm_bounded (summable_nat_add_one_rpow hz) fun n => ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc ‖∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)‖
          ≤ ((n + 1 : ℕ) : ℝ) ^ (-z.re) * |((n + 2 : ℝ)) - ((n + 1 : ℝ))| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
                rw [Set.uIoc_of_le (by linarith)] at hv
                rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1])]; simp only [Complex.neg_re]
                push_cast; exact Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < n + 1) hv.1.le (by linarith)
        _ = ((n + 1 : ℕ) : ℝ) ^ (-z.re) := by rw [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, abs_one, mul_one]
    have hzeta : riemannZeta z = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]; refine tsum_congr fun n => ?_; push_cast; rw [one_div, Complex.cpow_neg]
    have hint_tsum : ∑' n : ℕ, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z) = (z - 1)⁻¹ := by
      have hpart : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z) =
          (((M + 1 : ℝ) : ℂ) ^ (-z + 1) - 1) / (-z + 1) := by
        intro M
        have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        rw [interval_cpow_add_tele (-z) M,
            integral_cpow (Or.inr ⟨by intro h; have := congrArg Complex.re h; simp at this; linarith,
              by rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)]
        simp
      have htend_rhs : Tendsto (fun M : ℕ => (((M + 1 : ℝ) : ℂ) ^ (-z + 1) - 1) / (-z + 1))
          atTop (𝓝 ((0 - 1) / (-z + 1))) := by
        refine (Tendsto.sub ?_ tendsto_const_nhds).div_const _
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have heq : ∀ M : ℕ, ‖((M + 1 : ℝ) : ℂ) ^ (-z + 1)‖ = ((M + 1 : ℝ)) ^ (-(z.re - 1)) := fun M => by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) M])]
          simp; ring_nf
        simp_rw [heq]
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hhas := hsum2.hasSum.tendsto_sum_nat
      simp_rw [hpart] at hhas
      rw [tendsto_nhds_unique hhas htend_rhs]
      have hz1 : z - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hnz1 : -z + 1 ≠ 0 := by intro h; apply hz1; linear_combination -h
      field_simp [hz1, hnz1]; ring
    unfold emTerm
    rw [hsum1.tsum_sub hsum2, hzeta, hint_tsum]; ring
  have hev2 : riemannZeta =ᶠ[𝓝 (2 : ℂ)] fun z : ℂ => (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
      heq_gt1
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_conn (by simp [U]) hev2 ⟨hs, hs1⟩

/-- **Unconditional Euler–Maclaurin bound (`hEM` eliminated!):**
For all `0 < s.re, s ≠ 1`, `‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re`. -/
theorem riemannZeta_EM_bound {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  by_cases hnorm1 : 1 ≤ ‖s‖
  · rw [riemannZeta_eq_inv_add_emSum hs hs1]
    calc ‖(s - 1)⁻¹ + ∑' n : ℕ, emTerm n s‖
        ≤ ‖(s - 1)⁻¹‖ + ‖∑' n : ℕ, emTerm n s‖ := norm_add_le _ _
      _ = 1 / ‖s - 1‖ + ‖∑' n : ℕ, emTerm n s‖ := by rw [norm_inv, one_div]
      _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re :=
          add_le_add (div_le_div_of_nonneg_right hnorm1 (norm_nonneg _)) (norm_emSum_le hs)
  · push Not at hnorm1
    rw [riemannZeta_eq_inv_add_emSum hs hs1]
    have hsplit : (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s = s / (s - 1) + (∑' n : ℕ, emTerm n s - 1) := by
      have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [this]; ring
    rw [hsplit]
    have hsum_u : Summable (fun n : ℕ => s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)) := by
      refine Summable.of_norm_bounded ((summable_int_rpow hs).mul_left ‖s‖) fun n => ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      calc ‖∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)‖
          ≤ ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), ‖(u : ℂ) ^ (-s - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) :=
              intervalIntegral.integral_congr fun u hu => by
                rw [Set.uIcc_of_le (by linarith)] at hu
                rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]; simp
    have h1_eq : (1 : ℂ) = ∑' n : ℕ, s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1) := by
      have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
      have hpart : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1) =
          1 - ((M + 1 : ℝ) : ℂ) ^ (-s) := by
        intro M
        have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        rw [← Finset.mul_sum, interval_cpow_add_tele (-s - 1) M,
            integral_cpow (Or.inr ⟨by intro h; apply hs0; linear_combination -h,
              by rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)]
        rw [show -s - 1 + 1 = -s by ring]
        simp only [Complex.ofReal_one, Complex.one_cpow]
        have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
        field_simp [hs0, hns]; ring
      have htend : Tendsto (fun M : ℕ => (1 : ℂ) - ((M + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
        have heq : ∀ M : ℕ, ‖((M + 1 : ℝ) : ℂ) ^ (-s)‖ = ((M + 1 : ℝ)) ^ (-s.re) := fun M => by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) M])]; simp
        simp_rw [heq]
        exact (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hhas := hsum_u.hasSum.tendsto_sum_nat
      simp_rw [hpart] at hhas
      simpa using (tendsto_nhds_unique hhas htend).symm
    have hsum_em : Summable (fun n : ℕ => emTerm n s) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow (by linarith : 1 < s.re + 1)).mul_left ‖s‖)
        (fun n => norm_emTerm_le_rpow n hs)
    have hterm_bd : ∀ n : ℕ,
        ‖emTerm n s - s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)‖ ≤
          ‖s‖ * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [emTerm_eq_integral n hs1, ← mul_sub, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      have hrew : (∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)) -
          (∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)) =
          -(∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in v..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)) := by
        have hcont_n := continuousOn_ofReal_cpow_pos (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -s - 1) (by linarith) (by linarith)
        have hint_n : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (Set.uIcc ((n + 1 : ℝ)) ((n + 2 : ℝ))) volume :=
          hcont_n.integrableOn_compact isCompact_uIcc
        have hprim : ContinuousOn (fun v : ℝ => ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1))
            (Set.uIcc ((n + 1 : ℝ)) ((n + 2 : ℝ))) :=
          intervalIntegral.continuousOn_primitive_interval hint_n
        have hsub_int :
            (∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)) -
            (∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)) =
            ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)),
              ((∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)) -
                (∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1))) := by
          rw [intervalIntegral.integral_sub hprim.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
          simp [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring]
        rw [hsub_int, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by linarith)] at hv
        have hi1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) volume ((n + 1 : ℝ)) v :=
          (continuousOn_ofReal_cpow_pos (r := -s - 1) (by linarith) hv.1).intervalIntegrable
        have hi2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) volume v ((n + 2 : ℝ)) :=
          (continuousOn_ofReal_cpow_pos (r := -s - 1) (by linarith [hv.1]) hv.2).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        rw [← hadd]; ring
      rw [hrew, norm_neg]
      have hcont_r := continuousOn_real_rpow_pos (r := -s.re - 1) (by linarith : (0 : ℝ) < n + 1) (by linarith : (n + 1 : ℝ) ≤ n + 2)
      calc ‖∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in v..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)‖
          ≤ (∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1)) * |((n + 2 : ℝ)) - ((n + 1 : ℝ))| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
                rw [Set.uIoc_of_le (by linarith)] at hv
                calc ‖∫ u in v..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)‖
                    ≤ ∫ u in v..((n + 2 : ℝ)), ‖(u : ℂ) ^ (-s - 1)‖ :=
                        intervalIntegral.norm_integral_le_integral_norm hv.2
                  _ = ∫ u in v..((n + 2 : ℝ)), u ^ (-s.re - 1) :=
                        intervalIntegral.integral_congr fun u hu => by
                          rw [Set.uIcc_of_le hv.2] at hu
                          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1, hu.1])]; simp
                  _ ≤ ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) :=
                        intervalIntegral.integral_mono_interval hv.1.le hv.2 le_rfl
                          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact Real.rpow_nonneg (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) _)
                          hcont_r.intervalIntegrable
        _ = ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := by
              rw [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, abs_one, mul_one]
    have hdiff_bd : ‖∑' n : ℕ, emTerm n s - 1‖ ≤ ‖s‖ / s.re := by
      have hsum_bd := (summable_int_rpow hs).mul_left ‖s‖
      have hsum_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hsum_bd
      rw [h1_eq, ← hsum_em.tsum_sub hsum_u]
      calc ‖∑' n : ℕ, (emTerm n s - s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1))‖
          ≤ ∑' n : ℕ, ‖emTerm n s - s * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), (u : ℂ) ^ (-s - 1)‖ :=
              norm_tsum_le_tsum_norm hsum_n
        _ ≤ ∑' n : ℕ, ‖s‖ * ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) :=
              hsum_n.tsum_le_tsum hterm_bd hsum_bd
        _ = ‖s‖ * ∑' n : ℕ, ∫ u in ((n + 1 : ℝ))..((n + 2 : ℝ)), u ^ (-s.re - 1) := tsum_mul_left
        _ ≤ ‖s‖ * (1 / s.re) := mul_le_mul_of_nonneg_left (tsum_int_rpow_le hs) (norm_nonneg s)
        _ = ‖s‖ / s.re := by ring
    calc ‖s / (s - 1) + (∑' n : ℕ, emTerm n s - 1)‖
        ≤ ‖s / (s - 1)‖ + ‖∑' n : ℕ, emTerm n s - 1‖ := norm_add_le _ _
      _ = ‖s‖ / ‖s - 1‖ + ‖∑' n : ℕ, emTerm n s - 1‖ := by rw [norm_div]
      _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := add_le_add_right hdiff_bd _

/-! ## Part III: Explicit Euler Logarithm (`C₀ = 2, C₁ = 3`) & Global Littlewood Bound -/

/-- Explicit Euler logarithm `L_E(s) = ∑' n, (Λ(n+2)/ln(n+2)) · (n+2)^(-s)` on `Re s > 1`. -/
noncomputable def eulerLog (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s)

private lemma vonMangoldt_div_log_nonneg (n : ℕ) :
    0 ≤ Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega)))

private lemma vonMangoldt_div_log_le_one (n : ℕ) :
    Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) ≤ 1 := by
  have hlog : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
  exact (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log

private lemma norm_eulerLog_le {s : ℂ} (hs : 1 < s.re) :
    ‖eulerLog s‖ ≤ 1 / (s.re - 1) := by
  have hbd : ∀ n : ℕ,
      ‖((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
        ((n + 2 : ℕ) : ℝ) ^ (-s.re) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldt_div_log_nonneg n),
        Complex.norm_natCast_cpow_of_pos (by omega)]
    calc _ ≤ 1 * ((n + 2 : ℕ) : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (vonMangoldt_div_log_le_one n) (Real.rpow_nonneg (by positivity) _)
      _ = ((n + 2 : ℕ) : ℝ) ^ (-s.re) := by simp
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (summable_nat_add_two_rpow hs)
  calc ‖eulerLog s‖
      ≤ ∑' n : ℕ, ‖((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s.re) :=
          hsum.tsum_le_tsum hbd (summable_nat_add_two_rpow hs)
    _ ≤ 1 / (s.re - 1) := tsum_nat_add_two_rpow_le hs

private lemma norm_eulerLog_le_two {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖eulerLog s‖ ≤ 2 := by
  calc ‖eulerLog s‖ ≤ 1 / (s.re - 1) := norm_eulerLog_le (by linarith)
    _ ≤ 1 / (3 / 2 - 1) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ = 2 := by norm_num

private lemma hasDerivAt_eulerLog {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt eulerLog (deriv riemannZeta s / riemannZeta s) s := by
  set ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let t : Set ℂ := {z : ℂ | 1 + ε < z.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const continuous_re
  have ht_conn : IsPreconnected t := (convex_halfSpace_re_gt (1 + ε)).isPreconnected
  have hs_t : s ∈ t := by dsimp [t, ε]; linarith
  let g : ℕ → ℂ → ℂ := fun n z =>
    ((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)
  let g' : ℕ → ℂ → ℂ := fun n z => -((Λ (n + 2) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)
  have hu : Summable (fun n : ℕ => (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε / 2))) :=
    (summable_nat_add_two_rpow (by linarith : 1 < 1 + ε / 2)).mul_left (2 / ε)
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (ε / 2))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (ε / 2) * Real.log x ≤ x ^ (ε / 2) := by linarith
    calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp [hε.ne']
      _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hd : HasDerivAt eulerLog (∑' n : ℕ, g' n s) s := by
    refine hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn ?_ ?_ hs_t ?_ hs_t
    · intro n z _
      have hlog_pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
      have hc := ((hasDerivAt_id z).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega) : ((n + 2 : ℕ) : ℂ) ≠ 0))).const_mul
        ((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)
      convert hc using 1
      dsimp [g']
      have hlogC : Complex.log ((n + 2 : ℕ) : ℂ) = (Real.log ((n + 2 : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      rw [hlogC]
      have hlog_ne : (Real.log ((n + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog_pos.ne'
      simp only [Function.id_def, Pi.neg_apply, Complex.ofReal_div]
      field_simp [hlog_ne]; ring
    · intro n z hz
      change ‖-((Λ (n + 2) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)‖ ≤ _
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (by omega)]
      have h1 : Λ (n + 2) ≤ (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (hlog_le _ (by exact_mod_cast (show 1 ≤ n + 2 by omega)))
      have h2 : ((n + 2 : ℕ) : ℝ) ^ (-z.re) ≤ ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n + 2 by omega)) (by linarith [hz.out])
      calc Λ (n + 2) * ((n + 2 : ℕ) : ℝ) ^ (-z.re)
          ≤ ((2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2)) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
              mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = (2 / ε) * (((n + 2 : ℕ) : ℝ) ^ (ε / 2) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε))) := by ring
        _ = (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε / 2)) := by
              congr 1; rw [← Real.rpow_add (by positivity)]; congr 1; ring
    · refine Summable.of_norm_bounded (summable_nat_add_two_rpow hs) fun n => ?_
      change ‖((Λ (n + 2) / Real.log ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldt_div_log_nonneg n),
          Complex.norm_natCast_cpow_of_pos (by omega)]
      calc _ ≤ 1 * ((n + 2 : ℕ) : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (vonMangoldt_div_log_le_one n) (Real.rpow_nonneg (by positivity) _)
        _ = ((n + 2 : ℕ) : ℝ) ^ (-s.re) := by simp
  have hL_summ : Summable (fun n : ℕ => LSeries.term (fun n => (Λ n : ℂ)) s n) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_norm_bounded hu fun n => ?_
    simp only [LSeries.term, (show n + 2 ≠ 0 by omega), ↓reduceIte, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos (n + 1))]
    simp only [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
    have h1 : Λ (n + 2) ≤ (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (hlog_le _ (by exact_mod_cast (show 1 ≤ n + 2 by omega)))
    have h2 : ((n + 2 : ℕ) : ℝ) ^ (-s.re) ≤ ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n + 2 by omega)) (by dsimp [ε]; linarith)
    calc Λ (n + 2) * ((n + 2 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2)) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε / 2)) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
  have htsum_eq : ∑' n : ℕ, g' n s = deriv riemannZeta s / riemannZeta s := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have hneg : -LSeries (fun n => (Λ n : ℂ)) s = deriv riemannZeta s / riemannZeta s := by rw [hL]; ring
    rw [← hneg]
    have hL_eq : LSeries (fun n => (Λ n : ℂ)) s = ∑' n : ℕ, ((Λ (n + 2) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s) := by
      unfold LSeries
      rw [hL_summ.tsum_eq_zero_add]
      have h0 : LSeries.term (fun n => (Λ n : ℂ)) s 0 = 0 := by simp [LSeries.term]
      rw [h0, zero_add]
      have hshift : Summable (fun n : ℕ => LSeries.term (fun n => (Λ n : ℂ)) s (n + 1)) :=
        (summable_nat_add_iff 1).mpr hL_summ
      rw [hshift.tsum_eq_zero_add]
      have h1 : LSeries.term (fun n => (Λ n : ℂ)) s 1 = 0 := by simp [LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
      rw [h1, zero_add]
      refine tsum_congr fun n => ?_
      simp [LSeries.term, Complex.cpow_neg, div_eq_mul_inv]; left; ring_nf
    rw [hL_eq, ← tsum_neg]
    congr 1 with n; dsimp [g']; ring
  rwa [htsum_eq] at hd

private lemma exp_eulerLog_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (eulerLog s) = riemannZeta s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  let g : ℂ → ℂ := fun z => Complex.exp (eulerLog z) / riemannZeta z
  have hderiv : ∀ z ∈ U, HasDerivAt g 0 z := by
    intro z hz
    have hnz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz.le
    have hde := (hasDerivAt_eulerLog hz).cexp
    have hz_ne1 : z ≠ 1 := fun h => by subst h; have hz' : (1 : ℝ) < (1 : ℂ).re := hz; norm_num at hz'
    have hdz := (differentiableAt_riemannZeta hz_ne1).hasDerivAt
    convert hde.div hdz hnz using 1
    field_simp [hnz]; ring
  have hg_const : ∀ z ∈ U, g z = g (s) := fun z hz =>
    hU_open.is_const_of_deriv_eq_zero hU_conn
      (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hderiv w hw).deriv) hz hs
  have hlim_exp : Tendsto (fun k : ℕ => Complex.exp (eulerLog ((k + 2 : ℝ) : ℂ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => eulerLog ((k + 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => norm_eulerLog_le (by simp; linarith)) ?_
      have : (fun k : ℕ => 1 / (((k + 2 : ℝ) : ℂ).re - 1)) = fun k : ℕ => 1 / ((k : ℝ) + 1) := by
        ext k; simp; ring
      rw [this]
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun k : ℕ => Complex.exp (eulerLog ((k + 2 : ℝ) : ℂ))) atTop (𝓝 (Complex.exp 0)) := (Complex.continuous_exp.tendsto 0).comp h0
    simpa only [Complex.exp_zero] using h1
  have hlim_zeta : Tendsto (fun k : ℕ => riemannZeta ((k + 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => riemannZeta ((k + 2 : ℝ) : ℂ) - 1) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun _ => norm_nonneg _) (fun k => ?_) ?_
      · have hre : 1 < ((k + 2 : ℝ) : ℂ).re := by simp; linarith
        have hsum_z : riemannZeta ((k + 2 : ℝ) : ℂ) - 1 =
            ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ (-((k + 2 : ℝ) : ℂ)) := by
          rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
          have hsumm : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ ((k + 2 : ℝ) : ℂ)) := by
            refine Summable.of_norm ?_
            have : ∀ n : ℕ, ‖1 / ((n + 1 : ℕ) : ℂ) ^ ((k + 2 : ℝ) : ℂ)‖ = ((n + 1 : ℕ) : ℝ) ^ (-(k + 2 : ℝ)) := by
              intro n; rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
              simp only [Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg (n + 1))]
            simp_rw [this]; exact summable_nat_add_one_rpow (by linarith)
          have h0a := hsumm.tsum_eq_zero_add
          push_cast at h0a ⊢
          rw [h0a]; simp only [one_div, Complex.one_cpow, inv_one, add_sub_cancel_left]; refine tsum_congr fun n => ?_; rw [← Complex.cpow_neg]; congr 1; ring
        rw [hsum_z]
        have hsumm2 := summable_nat_add_two_rpow (by linarith : (1 : ℝ) < (k + 2 : ℝ))
        have hnorm_eq : ∀ n : ℕ, ‖((n + 2 : ℕ) : ℂ) ^ (-((k + 2 : ℝ) : ℂ))‖ =
            ((n + 2 : ℕ) : ℝ) ^ (-(k + 2 : ℝ)) := by
          intro n; rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
        calc ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ (-((k + 2 : ℝ) : ℂ))‖
            ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) ^ (-((k + 2 : ℝ) : ℂ))‖ :=
                norm_tsum_le_tsum_norm (hsumm2.congr fun n => (hnorm_eq n).symm)
          _ = ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(k + 2 : ℝ)) := by simp_rw [hnorm_eq]
          _ ≤ 1 / ((k + 2 : ℝ) - 1) := tsum_nat_add_two_rpow_le (by linarith)
          _ = 1 / ((k : ℝ) + 1) := by ring
      · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have := h0.add (tendsto_const_nhds (x := (1 : ℂ))); simpa only [sub_add_cancel, zero_add] using this
  have hlim_g : Tendsto (fun k : ℕ => g ((k + 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ => Complex.exp (eulerLog ((k + 2 : ℝ) : ℂ)) / riemannZeta ((k + 2 : ℝ) : ℂ)) atTop (𝓝 (1 / 1)) := hlim_exp.div hlim_zeta one_ne_zero
    simpa only [div_one] using hdiv
  have hconst_one : Tendsto (fun _ : ℕ => g s) atTop (𝓝 1) :=
    hlim_g.congr fun k => hg_const _ (by show (1 : ℝ) < ((k + 2 : ℝ) : ℂ).re; simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hgs : g s = 1 := tendsto_nhds_unique tendsto_const_nhds hconst_one
  exact div_eq_one_iff_eq (riemannZeta_ne_zero_of_one_le_re hs.le) |>.mp hgs

/-- **Eliminates `hlog` with explicit `C₀ = 2, C₁ = 3`!**
Produces the global Littlewood bound `‖invZetaCont s‖ ≤ C_L * (1 + |s.im|)^η` uniformly for
all `s` with `1/2 + a ≤ s.re` (including `s = 1`, where `invZetaCont 1 = 0`). -/
theorem littlewood_inv_zeta_global
    (h_zf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a η : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (hη : 0 < η) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ s : ℂ, 1 / 2 + a ≤ s.re →
      ‖invZetaCont s‖ ≤ C_L * (1 + |s.im|) ^ η := by
  have hlog : ∀ t : ℝ, 4 ≤ |t| →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (Metric.ball (2 + (t : ℂ) * I) (3 / 2 - a / 4)) ∧
        (∀ z ∈ Metric.ball (2 + (t : ℂ) * I) (3 / 2 - a / 4), Complex.exp (L z) = riemannZeta z) ∧
        (∀ z ∈ Metric.sphere (2 + (t : ℂ) * I) (1 / 2), ‖L z‖ ≤ 2) ∧
        (∀ z ∈ Metric.ball (2 + (t : ℂ) * I) (3 / 2 - a / 4), (L z).re ≤ 3 * Real.log |t|) := by
    intro t ht
    set z₀ : ℂ := 2 + (t : ℂ) * I
    set r₃ : ℝ := 3 / 2 - a / 4
    have hr₃ : 0 < r₃ := by dsimp [r₃]; linarith
    have h1_out : (1 : ℂ) ∉ Metric.ball z₀ r₃ := by
      intro hmem
      have hlt : ‖(1 : ℂ) - z₀‖ < r₃ := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have him : |t| ≤ ‖(1 : ℂ) - z₀‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) - z₀); simpa [z₀] using this
      dsimp [r₃] at hlt; linarith
    have hre_gt : ∀ z ∈ Metric.ball z₀ r₃, 1 / 2 < z.re := by
      intro z hz
      have hlt : ‖z - z₀‖ < r₃ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre := (Complex.abs_re_le_norm (z - z₀)).trans_lt hlt
      have := (abs_lt.mp hre).1
      simp [z₀, r₃] at this; linarith
    have hnz : ∀ z ∈ Metric.ball z₀ r₃, riemannZeta z ≠ 0 :=
      fun z hz => h_zf z (hre_gt z hz) (fun h => h1_out (h ▸ hz))
    obtain ⟨L, hL_val, hL_diff, _, hL_exp⟩ :=
      exists_holomorphic_log_zeta_on_disk hr₃ h1_out hnz (exp_eulerLog_eq_riemannZeta (by simp [z₀]))
    have hL_eq_euler : ∀ z ∈ Metric.ball z₀ 1, L z = eulerLog z := by
      have hsub : Metric.ball z₀ 1 ⊆ Metric.ball z₀ r₃ :=
        Metric.ball_subset_ball (by dsimp [r₃]; linarith)
      have hre1 : ∀ z ∈ Metric.ball z₀ 1, 1 < z.re := by
        intro z hz
        have hlt : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hre := (abs_lt.mp ((Complex.abs_re_le_norm (z - z₀)).trans_lt hlt)).1
        simp [z₀] at hre; linarith
      have hder : ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => L w - eulerLog w) 0 z := by
        intro z hz
        have hnz_z : riemannZeta z ≠ 0 := hnz z (hsub hz)
        have hdL : HasDerivAt L (deriv riemannZeta z / riemannZeta z) z := by
          have hdL0 := (hL_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
          have hde : HasDerivAt (fun w => Complex.exp (L w)) (Complex.exp (L z) * deriv L z) z :=
            hdL0.cexp
          have hdz : HasDerivAt (fun w => Complex.exp (L w)) (deriv riemannZeta z) z := by
            have hev : (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] riemannZeta :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hsub hz)) hL_exp
            exact (differentiableAt_riemannZeta (fun h => h1_out (h ▸ hsub hz))).hasDerivAt.congr_of_eventuallyEq hev
          have heq_d := hde.unique hdz
          rw [hL_exp z (hsub hz)] at heq_d
          have : deriv L z = deriv riemannZeta z / riemannZeta z := by
            exact eq_div_of_mul_eq hnz_z (by rwa [mul_comm])
          rwa [← this]
        exact (hdL.sub (hasDerivAt_eulerLog (hre1 z hz))).congr_deriv (sub_self _)
      intro z hz
      have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ 1).isPreconnected
        (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hder w hw).deriv) hz (Metric.mem_ball_self (by norm_num))
      have : L z - eulerLog z = 0 := by rw [hc, hL_val, sub_self]
      exact sub_eq_zero.mp this
    refine ⟨L, hL_diff, hL_exp, ?_, ?_⟩
    · intro z hz
      have hdist : ‖z - z₀‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [hL_eq_euler z (by simpa [Metric.mem_ball, dist_eq_norm, hdist] using (by norm_num : (1 : ℝ) / 2 < 1))]
      refine norm_eulerLog_le_two ?_
      have hlt : ‖z - z₀‖ ≤ 1 / 2 := hdist.le
      have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hlt)).1
      simp [z₀] at hre; linarith
    · intro z hz
      have hpoly := zeta_poly_bound_three_mul ha0 ha1 ht hz
        (riemannZeta_EM_bound (by linarith [hre_gt z hz]) (fun h => h1_out (h ▸ hz)))
      have hre := log_zeta_re_le_of_poly (hL_exp z hz) hpoly
      refine hre.trans ?_
      have hcube : 3 * |t| + 21 / 2 ≤ |t| ^ 3 := by nlinarith [sq_nonneg (|t| - 4)]
      calc Real.log (3 * |t| + 21 / 2)
          ≤ Real.log (|t| ^ 3) := Real.log_le_log (by linarith) hcube
        _ = 3 * Real.log |t| := by rw [Real.log_pow]; norm_num
  obtain ⟨T₀, hT₀, hbd_hi⟩ :=
    littlewood_inv_zeta_of_log_disk ha0 ha1 hη (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hlog
  -- Compact box `[1/2 + a, 2] × [-T₀, T₀]`
  let K : Set ℂ := Set.Icc (1 / 2 + a) 2 ×ℂ Set.Icc (-T₀) T₀
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn invZetaCont K :=
    ((invZetaCont_differentiableOn h_zf).mono fun z hz => by change 1 / 2 < z.re; linarith [hz.1.1]).continuousOn
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  refine ⟨max 2 (max M 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro s hs
  have h1_le : 1 ≤ (1 + |s.im|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη.le
  by_cases hσ2 : 2 ≤ s.re
  · -- For `Re s ≥ 2`, `‖invZetaCont s‖ = ‖LSeries μ s‖ ≤ ∑ (n+1)^(-2) ≤ 2`
    have hne1 : s ≠ 1 := by intro h; subst h; norm_num at hσ2
    have hre1 : 1 < s.re := by linarith
    have hinv : invZetaCont s = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
      simp only [invZetaCont, ite_eq_right hne1]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre1]
        exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre1)).symm
    rw [hinv]
    have hsum_mu : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      summable_nat_add_one_rpow (by norm_num)
    have hbd_2 : ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 2 := by
      unfold LSeries
      have hsumm_t : Summable (fun n : ℕ => ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖) :=
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre1).norm
      have hshift : ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ = ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s (n + 1)‖ := by
        rw [hsumm_t.tsum_eq_zero_add]; simp [LSeries.term]
      calc ‖∑' n : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsumm_t
        _ = ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s (n + 1)‖ := hshift
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
              refine ((summable_nat_add_iff 1).mpr hsumm_t).tsum_le_tsum (fun n => ?_) hsum_mu
              simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div,
                Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
              have hmu : ‖((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ)‖ ≤ 1 := by
                have := ArithmeticFunction.abs_moebius_le_one (n := n + 1)
                exact_mod_cast this
              calc ‖((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ)‖ / ((n + 1 : ℕ) : ℝ) ^ s.re
                  ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
                    div_le_div₀ (by norm_num) hmu (Real.rpow_pos_of_pos (by positivity) _)
                      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hσ2)
                _ = ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [one_div, Real.rpow_neg (by positivity)]
        _ = 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [hsum_mu.tsum_eq_zero_add]; congr 1; norm_num
        _ ≤ 1 + 1 / (2 - 1) := by linarith [tsum_nat_add_two_rpow_le (by norm_num : (1 : ℝ) < 2)]
        _ = 2 := by norm_num
    calc ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 2 := hbd_2
      _ ≤ max 2 (max M 1) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max 2 (max M 1) * (1 + |s.im|) ^ η :=
          mul_le_mul_of_nonneg_left h1_le (le_trans (by norm_num) (le_max_left _ _))
  · push Not at hσ2
    by_cases ht_hi : T₀ ≤ |s.im|
    · have h1 := hbd_hi s.re s.im hs hσ2.le ht_hi
      rw [Complex.re_add_im] at h1
      have hne1 : s ≠ 1 := by intro h; subst h; simp at ht_hi; linarith
      rw [invZetaCont, ite_eq_right hne1]
      calc ‖(riemannZeta s)⁻¹‖ ≤ (1 + |s.im|) ^ η := h1
        _ = 1 * (1 + |s.im|) ^ η := (one_mul _).symm
        _ ≤ max 2 (max M 1) * (1 + |s.im|) ^ η :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_right M 1) (le_max_right 2 _)) (by positivity)
    · push Not at ht_hi
      have hmem : s ∈ K := ⟨⟨hs, hσ2.le⟩, abs_le.mp ht_hi.le⟩
      calc ‖invZetaCont s‖ ≤ M := hM s hmem
        _ ≤ max 2 (max M 1) * 1 := by rw [mul_one]; exact le_trans (le_max_left M 1) (le_max_right 2 _)
        _ ≤ max 2 (max M 1) * (1 + |s.im|) ^ η :=
            mul_le_mul_of_nonneg_left h1_le (le_trans (by norm_num) (le_max_left _ _))

/-! ## Part IV: Perron Sum-Integral Swap, Cauchy Shift & Unconditional Littlewood–Mertens -/

/-- Exact identity `LSeries μ s = invZetaCont s` for `1 < s.re`. -/
theorem LSeries_moebius_eq_invZetaCont {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = invZetaCont s := by
  have hne1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [invZetaCont, ite_eq_right hne1]
  exact eq_inv_of_mul_eq_one_right (by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs)

private lemma perron_sum_integral_swap {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (I * ∫ t in (-T)..T, invZetaCont ((2 : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T := by
  have hrew_int : ∀ t : ℝ,
      invZetaCont ((2 : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s]
    rw [← LSeries_moebius_eq_invZetaCont hs_re]
    unfold LSeries
    have hLmul : (∑' n : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n) * (Complex.exp ((Real.log x : ℂ) * s) / s) = ∑' n : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n * (Complex.exp ((Real.log x : ℂ) * s) / s) := tsum_mul_right.symm
    rw [mul_div_assoc, hLmul]
    refine tsum_congr fun n => ?_
    by_cases h0 : n = 0
    · simp [LSeries.term, h0]
    · simp only [LSeries.term, h0, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog : (Real.log (x / (n : ℝ)) : ℂ) * s = (Real.log x : ℂ) * s - (Real.log (n : ℝ) : ℂ) * s := by
        rw [Real.log_div hx.ne' hn_pos.ne']; push_cast; ring
      have hnp : ((n : ℕ) : ℂ) ^ s = Complex.exp ((Real.log (n : ℝ) : ℂ) * s) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h0), ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      rw [hlog, Complex.exp_sub, hnp]; ring
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I))
  have hF_bd : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ if n = 0 then 0 else (x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by
    intro n t
    dsimp [F]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hv := norm_exp_div_vert_le (u := Real.log (x / (n : ℝ))) (c := 2) (t := t) (R := 2)
        (by norm_num) (by norm_num)
      have hexp : Real.exp (Real.log (x / (n : ℝ)) * 2) = x ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
        rw [show Real.log (x / (n : ℝ)) * 2 = Real.log (x / (n : ℝ)) * (2 : ℝ) by ring,
            ← Real.rpow_def_of_pos (div_pos hx hn_pos), Real.rpow_two, div_pow,
            Real.rpow_neg hn_pos.le, Real.rpow_two, div_eq_mul_inv]
      rw [hexp] at hv
      rw [norm_mul]
      calc _ ≤ 1 * (x ^ 2 * (n : ℝ) ^ (-2 : ℝ) / 2) := mul_le_mul hmu hv (norm_nonneg _) (by norm_num)
        _ = (x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ) := by ring
  let μI : Measure ℝ := volume.restrict (Ioc (-T) T)
  have hF_int : ∀ n : ℕ, Integrable (F n) μI := by
    intro n
    by_cases h0 : n = 0
    · have : F n = fun _ => 0 := by ext t; simp [F, h0]
      rw [this]; exact integrable_zero _ _ _
    · refine Integrable.of_bound ?_ ((x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ))
        (Eventually.of_forall fun t => by simpa [h0] using hF_bd n t)
      have hFn : F n = fun t : ℝ => ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) := by
        ext t; simp [F, h0]
      rw [hFn]
      exact (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; norm_num at this)).aestronglyMeasurable
  have hF_sum : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂μI) := by
    have hvol : (μI Set.univ).toReal = 2 * T := by
      dsimp [μI]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, show T - (-T) = 2 * T by ring, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * T)]
    have hmaj : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (2 * T) * ((x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ))) := by
      have hs1 : Summable (fun n : ℕ => (2 * T) * ((x ^ 2 / 2) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ))) :=
        ((summable_nat_add_one_rpow (by norm_num : (1 : ℝ) < 2)).mul_left (x ^ 2 / 2)).mul_left (2 * T)
      exact (summable_nat_add_iff 1).mp (hs1.congr fun n => by rw [ite_eq_right (Nat.succ_ne_zero n)])
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hmaj
    calc ∫ t, ‖F n t‖ ∂μI
        ≤ ∫ _, (if n = 0 then (0 : ℝ) else (x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ)) ∂μI :=
            integral_mono (hF_int n).norm (integrable_const _) (fun t => hF_bd n t)
      _ = (2 * T) * (if n = 0 then (0 : ℝ) else (x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ)) := by
            rw [integral_const, smul_eq_mul, Measure.real, hvol]
      _ = if n = 0 then (0 : ℝ) else (2 * T) * ((x ^ 2 / 2) * (n : ℝ) ^ (-2 : ℝ)) := by split_ifs <;> ring
  have hswap : ∫ t in (-T)..T, (∑' n : ℕ, F n t) = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  simp_rw [hrew_int]
  change (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, ∑' n : ℕ, F n t) = _
  rw [hswap, ← tsum_mul_left, ← tsum_mul_left]
  congr 1 with n
  by_cases h0 : n = 0
  · simp [F, h0]
  · simp only [F, h0, ↓reduceIte, perronKernel]
    rw [intervalIntegral.integral_const_mul]; ring

/-- **Complete unconditional Littlewood–Mertens transfer (`hcontour` AND `h_littlewood` eliminated!):**
From the zero-free half-plane `∀ s, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0` alone, proves
`∀ δ ∈ (0, 1/2), ∃ K ≥ 0, ∀ n : ℕ, |mertensSum n| ≤ K * n^(1/2 + δ)`. -/
theorem mertens_bound_of_zero_free
    (h_zf : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  intro δ hδ0 hδ1
  set a : ℝ := δ / 2
  set σ₀ : ℝ := 1 / 2 + a
  set η : ℝ := δ / 8
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 / 2 := by dsimp [a]; linarith
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  obtain ⟨C_L, hCL, hL_bd⟩ := littlewood_inv_zeta_global h_zf ha0 ha1 hη0
  set K_V : ℝ := (C_L / (2 * Real.pi)) * (4 / σ₀ + 4 / η)
  set K_H : ℝ := (C_L * (2 : ℝ) ^ η) / Real.pi
  set K : ℝ := K_V + 2 * K_H + 17
  refine ⟨2 * K, by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · subst hN; simp [mertensSum]; positivity
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  set x : ℝ := (N : ℝ) + 1 / 2
  have hx1 : 1 ≤ x := by
    have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  set T : ℝ := x ^ (4 : ℝ)
  have hT1 : 1 ≤ T := Real.one_le_rpow hx1 (by norm_num)
  have hT_pos : 0 < T := by linarith
  -- Step 1: Perron approximation `‖M(N) - I(2, T)‖ ≤ 16.198 * x^(-2)`
  let Iline : ℝ → ℂ := fun σ =>
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (I * ∫ t in (-T)..T, invZetaCont ((σ : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I))
  have hM_eq : (mertensSum N : ℂ) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) := by
    have hfin : ∀ n : ℕ, (if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
        if n ∈ Finset.Icc 1 N then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0 := by
      intro n
      by_cases h0 : n = 0
      · simp [h0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hiff : 1 < x / (n : ℝ) ↔ n ∈ Finset.Icc 1 N := by
          rw [one_lt_div hn_pos, Finset.mem_Icc]
          constructor
          · intro hlt
            refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
            by_contra hgt; push Not at hgt
            have : (N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
            dsimp [x] at hlt; linarith
          · intro ⟨_, hle⟩
            have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
            dsimp [x]; linarith
        by_cases hm : n ∈ Finset.Icc 1 N
        · simp [h0, hm, hiff.mpr hm]
        · simp [h0, hm, mt hiff.mp hm]
    simp_rw [hfin]; rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by simp [hn])]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (if n ∈ Finset.Icc 1 N then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) = ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) := Finset.sum_congr rfl fun n hn => by simp [hn]
    rw [hsum_eq]
    unfold mertensSum; push_cast; rfl
  have hP_err : ‖(mertensSum N : ℂ) - Iline 2‖ ≤ 16.198 * x ^ (-2 : ℝ) := by
    have hswap := perron_sum_integral_swap hx_pos hT_pos
    have hI2 : Iline 2 = (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, invZetaCont ((2 : ℂ) + (t : ℂ) * I) * Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I)) := by
      dsimp only [Iline]; norm_num
    rw [hI2, hswap, hM_eq]
    have hsumm_1 : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hn_gt : N + 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
        have : ¬ 1 < x / (n : ℝ) := by
          rw [one_lt_div (by positivity)]; push Not
          have : (N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
          dsimp [x]; linarith
        simp [this]
    have hterm_bd : ∀ n : ℕ,
        ‖(if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) -
         (if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T)‖ ≤
        (1 / (Real.pi * T)) *
          (if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|) := by
      intro n
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, ← mul_sub, norm_mul]
        have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        have hne1 : x / (n : ℝ) ≠ 1 := by
          intro h
          have hx_eq : x = (n : ℝ) := by field_simp at h; exact h
          have : (2 : ℝ) * (N : ℝ) + 1 = (2 : ℝ) * (n : ℝ) := by dsimp [x] at hx_eq; linarith
          have hnat : 2 * N + 1 = 2 * n := by exact_mod_cast this
          omega
        rw [norm_sub_rev]
        calc _ ≤ 1 * ((x / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (x / (n : ℝ))|)) :=
                mul_le_mul hmu (truncated_perron_kernel_bound (div_pos hx_pos (by positivity)) hne1 hT_pos)
                  (norm_nonneg _) (by norm_num)
          _ = (1 / (Real.pi * T)) * ((x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|) := by ring
    let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
    have hsplit_maj : ∀ n : ℕ,
        (if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|) ≤
        (if n ∈ near then (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))| else 0) +
        (if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2) := by
      intro n
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hm : n ∈ near
        · simp only [hm, ↓reduceIte]
          have : 0 ≤ (x / (n : ℝ)) ^ 2 / Real.log 2 := div_nonneg (sq_nonneg _) (Real.log_pos (by norm_num)).le
          linarith
        · simp only [hm, ↓reduceIte, zero_add]
          have hfar : x / (n : ℝ) < 1 / 2 ∨ 2 < x / (n : ℝ) := by
            by_contra h; push Not at h
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hlo : x / 2 ≤ (n : ℝ) := by
              have : x ≤ 2 * (n : ℝ) := (div_le_iff₀ hn_pos).mp h.2; linarith
            have hhi : (n : ℝ) ≤ 2 * x := by
              have : (n : ℝ) / 2 ≤ x := by linarith [(le_div_iff₀ hn_pos).mp h.1]
              linarith
            have hn_le : n ≤ 2 * N + 1 := by
              have : (n : ℝ) ≤ (2 * N + 1 : ℝ) := by dsimp [x] at hhi; linarith
              exact_mod_cast this
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hn_le⟩, hlo, hhi⟩)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.log_pos (by norm_num))
            (abs_log_ge_log_two_of_far (div_pos hx_pos (by positivity)) hfar)
    have hsumm_far : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2) := by
      rw [← summable_nat_add_iff 1]
      have : ∀ n : ℕ, (x / ((n + 1 : ℕ) : ℝ)) ^ 2 / Real.log 2 =
          (x ^ 2 / Real.log 2) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        intro n; rw [div_pow, Real.rpow_neg (by positivity), Real.rpow_two]; ring
      exact ((summable_nat_add_one_rpow (by norm_num : (1 : ℝ) < 2)).mul_left (x ^ 2 / Real.log 2)).congr fun n => (this n).symm
    have hsumm_near : Summable (fun n : ℕ => if n ∈ near then (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))| else 0) :=
      summable_of_ne_finset_zero (s := near) fun _ h => by simp [h]
    have hsumm_2 : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T) := by
      have hsumm_maj := (hsumm_near.add hsumm_far).mul_left (1 / (Real.pi * T))
      have hsumm_d := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (hterm_bd n).trans (mul_le_mul_of_nonneg_left (hsplit_maj n) (by positivity))) hsumm_maj
      have heq : (fun n : ℕ => if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T) =
          fun n => (if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) -
            ((if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) -
             (if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T)) := by ext n; ring
      rw [heq]; exact hsumm_1.sub (Summable.of_norm hsumm_d)
    have hE_raw : ‖(∑' n : ℕ, if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) -
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * perronKernel (x / (n : ℝ)) T)‖ ≤
        ((48 + 2 / Real.log 2) / Real.pi) * (x ^ 2 / x ^ 4) := by
      rw [← hsumm_1.tsum_sub hsumm_2]
      have hsumm_maj := (hsumm_near.add hsumm_far).mul_left (1 / (Real.pi * T))
      have hsumm_d := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (hterm_bd n).trans (mul_le_mul_of_nonneg_left (hsplit_maj n) (by positivity))) hsumm_maj
      calc _ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsumm_d
        _ ≤ ∑' n : ℕ, (1 / (Real.pi * T)) *
              ((if n ∈ near then (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))| else 0) +
               (if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2)) :=
            hsumm_d.tsum_le_tsum (fun n => (hterm_bd n).trans (mul_le_mul_of_nonneg_left (hsplit_maj n) (by positivity))) hsumm_maj
        _ = (1 / (Real.pi * T)) *
              ((∑ n ∈ near, (x / (n : ℝ)) ^ 2 / |Real.log (x / (n : ℝ))|) +
               (∑' n : ℕ, if n = 0 then (0 : ℝ) else (x / (n : ℝ)) ^ 2 / Real.log 2)) := by
            rw [tsum_mul_left, hsumm_near.tsum_add hsumm_far, tsum_eq_sum (s := near) (fun n hn => by simp [hn])]
            rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn]
        _ ≤ (1 / (Real.pi * T)) * (48 * x ^ 2 + (2 / Real.log 2) * x ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (perron_near_sum_48 N hN1) (perron_far_sum_le hx_pos)) (by positivity)
        _ = ((48 + 2 / Real.log 2) / Real.pi) * (x ^ 2 / x ^ 4) := by
            have hT_pow : T = x ^ 4 := by dsimp [T]; norm_cast
            rw [hT_pow]; field_simp [Real.pi_pos.ne', hx_pos.ne']
    have hpow : x ^ 2 / x ^ 4 = x ^ (-2 : ℝ) := by
      have h4 : x ^ (4 : ℝ) = x ^ 4 := by norm_cast
      rw [← h4, show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hx_pos]; norm_num
    refine hE_raw.trans ?_
    rw [hpow]
    exact mul_le_mul_of_nonneg_right perron_error_const_lt_16198.le (by positivity)
  -- Step 2: Cauchy rectangle shift from `Re s = 2` to `Re s = σ₀ = 1/2 + δ/2`
  let Hfun : ℂ → ℂ := fun s => invZetaCont s * Complex.exp ((Real.log x : ℂ) * s) / s
  have hH_diff : DifferentiableOn ℂ Hfun (Set.uIcc σ₀ (2 : ℝ) ×ℂ Set.uIcc (-T) T) := by
    refine (((invZetaCont_differentiableOn h_zf).mono ?_).mul ?_).div differentiableOn_id ?_
    · intro z hz
      have hre := hz.1; rw [Set.uIcc_of_le (by dsimp [σ₀, a]; linarith)] at hre
      change 1 / 2 < z.re; dsimp [σ₀, a] at hre; linarith [hre.1]
    · exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
    · intro z hz h0
      have hre := hz.1; rw [Set.uIcc_of_le (by dsimp [σ₀, a]; linarith)] at hre
      have := congrArg Complex.re h0; simp at this; linarith [hre.1]
  have hH_diff' : DifferentiableOn ℂ Hfun
      (Set.uIcc ((σ₀ : ℂ) + (-T : ℝ) * I).re ((2 : ℂ) + (T : ℝ) * I).re ×ℂ
       Set.uIcc ((σ₀ : ℂ) + (-T : ℝ) * I).im ((2 : ℂ) + (T : ℝ) * I).im) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] using hH_diff
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Hfun
    ((σ₀ : ℂ) + (-T : ℝ) * I) ((2 : ℂ) + (T : ℝ) * I) hH_diff'
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg,
    show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at hrect
  have hshift : Iline 2 = Iline σ₀ +
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (T : ℂ) * I)) -
         (∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (-(T : ℂ)) * I))) := by
    unfold Iline
    have hlin : I * (∫ t in (-T)..T, Hfun ((2 : ℂ) + (t : ℂ) * I)) =
        I * (∫ t in (-T)..T, Hfun ((σ₀ : ℂ) + (t : ℂ) * I)) +
        ((∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (T : ℂ) * I)) -
         (∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (-(T : ℂ)) * I))) := by
      have hr' : (∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (-(T : ℂ)) * I)) -
          (∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, Hfun ((2 : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, Hfun ((σ₀ : ℂ) + (t : ℂ) * I)) = 0 := by
        convert hrect using 2 <;> simp [neg_mul]
      linear_combination hr'
    change (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, Hfun ((2 : ℂ) + (t : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, Hfun ((σ₀ : ℂ) + (t : ℂ) * I)) + _
    rw [hlin, mul_add]
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  -- Step 3: Vertical integral bound on `Re s = σ₀`
  have hV_bd : ‖Iline σ₀‖ ≤ K_V * x ^ ((1 : ℝ) / 2 + δ) := by
    have hcont_H : Continuous (fun t : ℝ => Hfun ((σ₀ : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.div ?_ (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t h => ?_
      · refine (((invZetaCont_differentiableOn h_zf).continuousOn.comp_continuous
          (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t => by simp; dsimp [σ₀]; linarith).mul ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_ofReal.mul continuous_const)))
      · have := congrArg Complex.re h; simp at this; linarith
    have hcont_maj : Continuous (fun t : ℝ => (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) :=
      ((continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hη0.le).div
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
        fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnorm_pt : ∀ t : ℝ, ‖Hfun ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        (C_L * x ^ σ₀) * ((1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) := by
      intro t
      dsimp [Hfun]
      rw [norm_div, norm_mul, Complex.norm_exp]
      have hre_e : ((Real.log x : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * I)).re = Real.log x * σ₀ := by simp
      have hxσ : Real.exp (Real.log x * σ₀) = x ^ σ₀ := by rw [Real.rpow_def_of_pos hx_pos]
      rw [hre_e, hxσ]
      have hL := hL_bd ((σ₀ : ℂ) + (t : ℂ) * I) (by simp [σ₀])
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hL
      have hden : ‖(σ₀ : ℂ) + (t : ℂ) * I‖ = Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
      rw [hden]
      calc ‖invZetaCont ((σ₀ : ℂ) + (t : ℂ) * I)‖ * x ^ σ₀ / Real.sqrt (σ₀ ^ 2 + t ^ 2)
          ≤ (C_L * (1 + |t|) ^ η) * x ^ σ₀ / Real.sqrt (σ₀ ^ 2 + t ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) (Real.sqrt_nonneg _)
        _ = (C_L * x ^ σ₀) * ((1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) := by ring
    unfold Iline
    change ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, Hfun ((σ₀ : ℂ) + (t : ℂ) * I))‖ ≤ _
    rw [norm_mul, h2pi_norm, norm_mul, Complex.norm_I, one_mul]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, Hfun ((σ₀ : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t in (-T)..T, ‖Hfun ((σ₀ : ℂ) + (t : ℂ) * I)‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith)) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-T)..T, (C_L * x ^ σ₀) * ((1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on (by linarith) (hcont_H.norm.intervalIntegrable (-T) T)
                ((hcont_maj.const_mul _).intervalIntegrable (-T) T) fun t _ => hnorm_pt t)
              (by positivity)
      _ = (2 * Real.pi)⁻¹ * ((C_L * x ^ σ₀) * ∫ t in (-T)..T, (1 + |t|) ^ η / Real.sqrt (σ₀ ^ 2 + t ^ 2)) := by
            rw [intervalIntegral.integral_const_mul]
      _ ≤ (2 * Real.pi)⁻¹ * ((C_L * x ^ σ₀) * ((4 / σ₀ + 4 / η) * T ^ η)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (perron_vertical_integral_bound hσ₀ hη0 hη1 hT1) (by positivity))
              (by positivity)
      _ = K_V * (x ^ σ₀ * T ^ η) := by dsimp [K_V]; ring
      _ = K_V * x ^ ((1 : ℝ) / 2 + δ) := by
            congr 1; exact perron_vertical_at_x4 hx1
  -- Step 4: Horizontal integral bounds at `Im s = ±T`
  have hH_side : ∀ c : ℝ, |c| = T →
      ‖∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (c : ℂ) * I)‖ ≤
        (2 * C_L * (2 : ℝ) ^ η) * x ^ ((1 : ℝ) / 2 + δ) := by
    intro c hc
    have hσ_le2 : σ₀ ≤ 2 := by dsimp [σ₀, a]; linarith
    have h1T : (1 + T) ^ η ≤ (2 : ℝ) ^ η * T ^ η := by
      calc (1 + T) ^ η ≤ (2 * T) ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη0.le
        _ = (2 : ℝ) ^ η * T ^ η := Real.mul_rpow (by norm_num) hT_pos.le
    calc ‖∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (c : ℂ) * I)‖
        ≤ (C_L * (2 : ℝ) ^ η * (x ^ (2 : ℝ) * T ^ (-1 + η))) * |2 - σ₀| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
            rw [Set.uIoc_of_le hσ_le2] at hσ
            dsimp [Hfun]
            rw [norm_div, norm_mul, Complex.norm_exp]
            have hre_e : ((Real.log x : ℂ) * ((σ : ℂ) + (c : ℂ) * I)).re = Real.log x * σ := by simp
            have hxσ : Real.exp (Real.log x * σ) = x ^ σ := by rw [Real.rpow_def_of_pos hx_pos]
            rw [hre_e, hxσ]
            have hL := hL_bd ((σ : ℂ) + (c : ℂ) * I) (by simp; dsimp [σ₀] at hσ; linarith [hσ.1])
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hL
            rw [hc] at hL
            have hden : T ≤ ‖(σ : ℂ) + (c : ℂ) * I‖ := by
              calc T = |c| := hc.symm
                _ = |((σ : ℂ) + (c : ℂ) * I).im| := by simp
                _ ≤ ‖(σ : ℂ) + (c : ℂ) * I‖ := Complex.abs_im_le_norm _
            have hxpow : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hσ.2
            have hTpow : T ^ η / T = T ^ (-1 + η) := by
              rw [show T ^ (-1 + η) = T ^ η / T ^ (1 : ℝ) by rw [← Real.rpow_sub hT_pos]; congr 1; ring, Real.rpow_one]
            calc ‖invZetaCont ((σ : ℂ) + (c : ℂ) * I)‖ * x ^ σ / ‖(σ : ℂ) + (c : ℂ) * I‖
                ≤ (C_L * (1 + T) ^ η) * x ^ (2 : ℝ) / T :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul hL hxpow (by positivity) (by positivity)) hT_pos hden
              _ ≤ (C_L * ((2 : ℝ) ^ η * T ^ η)) * x ^ (2 : ℝ) / T :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1T hCL) (by positivity)) hT_pos.le
              _ = C_L * (2 : ℝ) ^ η * (x ^ (2 : ℝ) * (T ^ η / T)) := by ring
              _ = C_L * (2 : ℝ) ^ η * (x ^ (2 : ℝ) * T ^ (-1 + η)) := by rw [hTpow]
      _ ≤ (C_L * (2 : ℝ) ^ η * x ^ ((1 : ℝ) / 2 + δ)) * 2 := by
            refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_left (perron_horizontal_at_x4 hx1 hδ0 hδ1) (by positivity)
            · rw [abs_of_nonneg (by linarith)]; linarith
      _ = (2 * C_L * (2 : ℝ) ^ η) * x ^ ((1 : ℝ) / 2 + δ) := by ring
  have hH_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
      ((∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (T : ℂ) * I)) -
       (∫ σ in σ₀..(2 : ℝ), Hfun ((σ : ℂ) + (-(T : ℂ)) * I)))‖ ≤
      2 * K_H * x ^ ((1 : ℝ) / 2 + δ) := by
    rw [norm_mul, h2pi_norm]
    have h1 := hH_side T (abs_of_pos hT_pos)
    have h2 := hH_side (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    rw [show (-(T : ℂ)) = ((-T : ℝ) : ℂ) by push_cast; rfl]
    calc _ ≤ (2 * Real.pi)⁻¹ *
            ((2 * C_L * (2 : ℝ) ^ η) * x ^ ((1 : ℝ) / 2 + δ) +
             (2 * C_L * (2 : ℝ) ^ η) * x ^ ((1 : ℝ) / 2 + δ)) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
      _ = 2 * K_H * x ^ ((1 : ℝ) / 2 + δ) := by dsimp [K_H]; field_simp [Real.pi_pos.ne']; ring
  -- Step 5: Combine and relate `x^(1/2+δ) ≤ 2 * N^(1/2+δ)` for `N ≥ 1`
  have hx_le_N : x ^ ((1 : ℝ) / 2 + δ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hx_le : x ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      dsimp [x]; linarith
    calc x ^ ((1 : ℝ) / 2 + δ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2 + δ) :=
            Real.rpow_le_rpow hx_pos.le hx_le (by linarith)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2 + δ) * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
            Real.mul_rpow (by norm_num) hN_pos.le
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
            mul_le_mul_of_nonneg_right
              (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) / 2 + δ ≤ 1))
              (by positivity)
  have hM_x : |mertensSum N| ≤ (K_V + 2 * K_H + 16.198) * x ^ ((1 : ℝ) / 2 + δ) := by
    have hnormM : ‖(mertensSum N : ℂ)‖ = |mertensSum N| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hErr : 16.198 * x ^ (-2 : ℝ) ≤ 16.198 * x ^ ((1 : ℝ) / 2 + δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
    calc |mertensSum N| = ‖((mertensSum N : ℂ) - Iline 2) + Iline 2‖ := by rw [← hnormM]; ring_nf
      _ ≤ ‖(mertensSum N : ℂ) - Iline 2‖ + ‖Iline 2‖ := norm_add_le _ _
      _ ≤ 16.198 * x ^ ((1 : ℝ) / 2 + δ) + (K_V * x ^ ((1 : ℝ) / 2 + δ) + 2 * K_H * x ^ ((1 : ℝ) / 2 + δ)) := by
            refine add_le_add (hP_err.trans hErr) ?_
            rw [hshift]
            exact (norm_add_le _ _).trans (add_le_add hV_bd hH_bd)
      _ = (K_V + 2 * K_H + 16.198) * x ^ ((1 : ℝ) / 2 + δ) := by ring
  calc |mertensSum N| ≤ (K_V + 2 * K_H + 16.198) * x ^ ((1 : ℝ) / 2 + δ) := hM_x
    _ ≤ K * x ^ ((1 : ℝ) / 2 + δ) := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
    _ ≤ K * (2 * (N : ℝ) ^ ((1 : ℝ) / 2 + δ)) := mul_le_mul_of_nonneg_left hx_le_N (by dsimp [K]; positivity)
    _ = 2 * K * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by ring

end PTATGPerronClosure
