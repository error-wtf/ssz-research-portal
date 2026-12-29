import Mathlib
import FareyA11TailCancellation
import MertensTailEnergy

/-!
# ClassicalMertensDVP — Unconditional de la Vallée Poussin Zero-Free Region, Mertens Bound & PNT Interval

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyA11TailCancellation` + `MertensTailEnergy`.
Status label: `UNCONDITIONAL` (0 `HybridB4` / `PTATG*` / `grh-compact` imports,
0 `RiemannHypothesis`, 0 `sorry`, 0 custom axioms).

Proves unconditionally from first principles (adapting the pure-Mathlib Euler–Maclaurin,
`arctan` rectangle-integral, and Borel–Carathéodory building blocks):
1. `dvp_zero_free_region`:
   `∃ c₀ > 0, c₀ ≤ 1/4 ∧ ∀ s : ℂ, 1 - c₀ / log(|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0`
   via Blaschke–Landau zero factoring + Borel–Carathéodory + the 3–4–1 trigonometric inequality.
2. `dvp_logDeriv_bound`, `dvp_inv_zeta_bound`, `dvp_logDerivSubPole_bound`:
   `‖ζ'(s)/ζ(s)‖ ≪ log(|t| + 4)` (for `|t| ≥ 4`), `‖invZetaCont s‖ ≪ log(|t| + 4)`, and
   `‖-ζ'(s)/ζ(s) - 1/(s-1)‖ ≪ log(|t| + 4)` in `Re(s) ≥ 1 - c₁ / log(|s.im| + 4)`.
3. `exists_mertens_exp_bound`:
   `∃ C_M c : ℝ, CasuCasu.FareyA11TailCancellation.MertensExpBound C_M c`
   (i.e. `|M(y)| ≤ C_M * y * exp(-c * √(log y))` for all `y ≥ 1`), via truncated Perron
   at `Re(s) = 1 + 1 / log x` with `T = exp(√(log x))` shifted to `Re(s) = 1 - c₁ / log(T + 4)`.
4. `elemT_reduced_cutoff_uncond`: eliminates the `MertensExpBound` parameter from
   `CasuCasu.FareyA11TailCancellation.elemT_reduced_cutoff_decomp`.
5. `mertens_energy_tendsto_uncond`: unconditional `N → ∞` limit of
   `CasuCasu.MertensTailEnergy.finiteMertensEnergy H N` (closing `PAPER_ONLY` #5).
6. `psi_dvp_bound` & `chebyshev_prime_interval_lower`:
   `|ψ(x) - x| ≤ C_ψ * x * exp(-c_ψ * √(log x))` and
   `#{p prime : 5H/6 < p ≤ 7H/8} ≥ c * H / log H` for all sufficiently large `H`
   (closing the PNT ingredient for `PAPER_ONLY` #4).

**Honesty note:** Classical de la Vallée Poussin bounds give `exp(-c √(log x))` savings,
not power savings and not RH. Standalone Casu–Casu RH remains `STRICTLY OPEN`.
-/

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open Complex Filter Set Topology MeasureTheory

set_option autoImplicit false

namespace CasuCasu.ClassicalMertensDVP

/-! ## Section 1: Elementary Series, `perronRem`, `arctan` Rectangles & Borel–Carathéodory -/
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


/-! ## Section 2: Euler–Maclaurin Bound & Removable Singularities -/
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


/-! ## Section 2b: `invZetaCont`, `logDerivZetaSubPole`, `LSeries Λ`, and the 3–4–1 Inequality -/

/-- Exact identity `LSeries μ s = invZetaCont s` for `1 < s.re`. -/
theorem LSeries_moebius_eq_invZetaCont {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = invZetaCont s := by
  have hne1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [invZetaCont, ite_eq_right hne1]
  exact eq_inv_of_mul_eq_one_right (by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs)

/-- `invZetaCont` is holomorphic on any open set where `ζ` has no zeros away from `1`. -/
theorem invZetaCont_differentiableOn_of_ne_zero {U : Set ℂ} (hU : IsOpen U)
    (hnz : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0) :
    DifferentiableOn ℂ invZetaCont U := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    exact hasDerivAt_invZetaCont_one.differentiableAt.differentiableWithinAt
  · have hopen : IsOpen (U \ {1}) := hU.sdiff isClosed_singleton
    have hev : invZetaCont =ᶠ[𝓝 s] (fun w => (riemannZeta w)⁻¹) := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with w hw
      have hw1 : w ≠ 1 := by simpa using hw.2
      simp [invZetaCont, hw1]
    have hd : DifferentiableAt ℂ (fun w => (riemannZeta w)⁻¹) s :=
      (differentiableAt_riemannZeta hs1).inv (hnz s hs hs1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Elementary bound `‖invZetaCont s‖ ≤ 1 + 1 / (s.re - 1)` for `1 < s.re`. -/
theorem norm_invZetaCont_le_of_re_gt_one {s : ℂ} (hs : 1 < s.re) :
    ‖invZetaCont s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [← LSeries_moebius_eq_invZetaCont hs]
  unfold LSeries
  have hsumm_t : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).norm
  have hshift : ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ =
      ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s (n + 1)‖ := by
    rw [hsumm_t.tsum_eq_zero_add]; simp [LSeries.term]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) :=
    summable_nat_add_one_rpow hs
  calc ‖∑' n : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsumm_t
    _ = ∑' n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s (n + 1)‖ :=
        hshift
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
        refine ((summable_nat_add_iff 1).mpr hsumm_t).tsum_le_tsum (fun n => ?_) hsum_r
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
        have hmu : ‖((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ)‖ ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
        calc ‖((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ)‖ / ((n + 1 : ℕ) : ℝ) ^ s.re
            ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re :=
              div_le_div_of_nonneg_right hmu (Real.rpow_pos_of_pos (by positivity) _).le
          _ = ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
              rw [one_div, Real.rpow_neg (by positivity)]
    _ = 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s.re) := by
        rw [hsum_r.tsum_eq_zero_add]; congr 1; norm_num
    _ ≤ 1 + 1 / (s.re - 1) := by linarith [tsum_nat_add_two_rpow_le hs]

/-- For `2 ≤ s.re`, `‖invZetaCont s‖ ≤ 2`. -/
theorem norm_invZetaCont_le_two_of_re_ge_two {s : ℂ} (hs : 2 ≤ s.re) :
    ‖invZetaCont s‖ ≤ 2 := by
  calc ‖invZetaCont s‖ ≤ 1 + 1 / (s.re - 1) := norm_invZetaCont_le_of_re_gt_one (by linarith)
    _ ≤ 1 + 1 / (2 - 1) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2 - 1)
          (by linarith : 2 - 1 ≤ s.re - 1)
        linarith
    _ = 2 := by norm_num

/-- Entirely removable continuation of `(s - 1) * ζ(s)` on `Re s > 0` (`zetaMulSubOne 1 = 1`). -/
private noncomputable def zetaMulSubOne (s : ℂ) : ℂ :=
  1 + (s - 1) * ∑' n : ℕ, emTerm n s

private lemma zetaMulSubOne_eq_mul {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_add_emSum hs hs1]
  unfold zetaMulSubOne
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hne]

private lemma zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  simp [zetaMulSubOne]

private lemma zetaMulSubOne_differentiableOn :
    DifferentiableOn ℂ zetaMulSubOne {s : ℂ | 0 < s.re} := by
  unfold zetaMulSubOne
  exact (differentiableOn_const 1).add
    ((differentiableOn_id.sub (differentiableOn_const 1)).mul emSum_differentiableOn)

private lemma zetaMulSubOne_ne_zero_iff {s : ℂ} (hs : 0 < s.re) :
    zetaMulSubOne s ≠ 0 ↔ (s ≠ 1 → riemannZeta s ≠ 0) := by
  by_cases hs1 : s = 1
  · subst hs1; simp [zetaMulSubOne_one]
  · rw [zetaMulSubOne_eq_mul hs hs1, mul_ne_zero_iff]
    constructor
    · rintro ⟨_, hζ⟩ _; exact hζ
    · intro h; exact ⟨sub_ne_zero.mpr hs1, h hs1⟩

/-- Holomorphic continuation of `-ζ'(s)/ζ(s) - 1/(s-1)` across `s = 1`. -/
noncomputable def logDerivZetaSubPole (s : ℂ) : ℂ :=
  -deriv zetaMulSubOne s / zetaMulSubOne s

theorem logDerivZetaSubPole_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDerivZetaSubPole s = -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹ := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaMulSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with w hw
    exact zetaMulSubOne_eq_mul hw.1 (by simpa using hw.2)
  have hd : HasDerivAt (fun w => (w - 1) * riemannZeta w)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
  have hderiv : deriv zetaMulSubOne s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    have := (hd.congr_of_eventuallyEq hev).deriv; simpa using this
  unfold logDerivZetaSubPole
  rw [hderiv, zetaMulSubOne_eq_mul hs hs1]
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hne, hζ]; ring

theorem logDerivZetaSubPole_differentiableOn_of_ne_zero {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ s ∈ U, 0 < s.re) (hnz : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0) :
    DifferentiableOn ℂ logDerivZetaSubPole U := by
  have hZ : DifferentiableOn ℂ zetaMulSubOne U := zetaMulSubOne_differentiableOn.mono hre
  have hdZ : DifferentiableOn ℂ (deriv zetaMulSubOne) U := hZ.deriv hU
  have hZnz : ∀ s ∈ U, zetaMulSubOne s ≠ 0 := fun s hs =>
    (zetaMulSubOne_ne_zero_iff (hre s hs)).mpr (hnz s hs)
  exact hdZ.neg.div hZ hZnz

/-- On `(1, 2]`, `-ζ'(σ)/ζ(σ) - 1/(σ-1)` is uniformly bounded. -/
private lemma exists_real_logDeriv_pole_const :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_p := by
  let K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (0 : ℝ) 0
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ (s ≠ 1 → riemannZeta s ≠ 0)}
  have hU_open : IsOpen U := by
    have hZ_cont : ContinuousOn zetaMulSubOne {s : ℂ | 0 < s.re} :=
      zetaMulSubOne_differentiableOn.continuousOn
    have hU_eq : U = {s : ℂ | 0 < s.re} ∩ zetaMulSubOne ⁻¹' {0}ᶜ := by
      ext s; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (zetaMulSubOne_ne_zero_iff h1).mpr h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (zetaMulSubOne_ne_zero_iff h1).mp h2⟩⟩
    rw [hU_eq]
    exact hZ_cont.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_re)
      isOpen_compl_singleton
  have hKU : K ⊆ U := by
    intro s hs
    refine ⟨by linarith [hs.1.1], fun _ => riemannZeta_ne_zero_of_one_le_re hs.1.1⟩
  have hcont : ContinuousOn logDerivZetaSubPole K :=
    ((logDerivZetaSubPole_differentiableOn_of_ne_zero hU_open (fun _ h => h.1) (fun _ h => h.2)).mono hKU).continuousOn
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun σ hσ1 hσ2 => ?_⟩
  have hmem : (σ : ℂ) ∈ K := ⟨⟨hσ1.le, hσ2⟩, ⟨le_rfl, le_rfl⟩⟩
  have hne1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hζ : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hσ1.le])
  have heq := logDerivZetaSubPole_eq (s := (σ : ℂ)) (by simp; linarith) hne1 hζ
  have hbd : ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - ((σ : ℂ) - 1)⁻¹‖ ≤ max M 0 := by
    rw [← heq]; exact (hM (σ : ℂ) hmem).trans (le_max_left _ _)
  have hre_bd := (Complex.abs_re_le_norm _).trans hbd
  have hre_val : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - ((σ : ℂ) - 1)⁻¹).re =
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re - 1 / (σ - 1) := by
    rw [Complex.sub_re]
    have : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
      have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [this]
  rw [hre_val] at hre_bd
  linarith [(abs_le.mp hre_bd).2]

/-- Summability of the von Mangoldt Dirichlet series term for `1 < s.re`. -/
private lemma summable_vonMangoldt_term_norm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) s n‖) := by
  set ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (ε / 2))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (ε / 2) * Real.log x ≤ x ^ (ε / 2) := by linarith
    calc Real.log x = (2 / ε) * ((ε / 2) * Real.log x) := by field_simp [hε.ne']
      _ ≤ (2 / ε) * x ^ (ε / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_nat_add_two_rpow (by linarith : 1 < 1 + ε / 2)).mul_left (2 / ε))
  simp only [LSeries.term, (show n + 2 ≠ 0 by omega), ↓reduceIte, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos (n + 1))]
  rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
  have h1 : Λ (n + 2) ≤ (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (hlog_le _ (by exact_mod_cast (show 1 ≤ n + 2 by omega)))
  have h2 : ((n + 2 : ℕ) : ℝ) ^ (-s.re) ≤ ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n + 2 by omega)) (by dsimp [ε]; linarith)
  calc Λ (n + 2) * ((n + 2 : ℕ) : ℝ) ^ (-s.re)
      ≤ ((2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (ε / 2)) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (2 / ε) * ((n + 2 : ℕ) : ℝ) ^ (-(1 + ε / 2)) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring

private lemma summable_vonMangoldt_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => LSeries.term (fun n => (Λ n : ℂ)) s n) :=
  (summable_vonMangoldt_term_norm hs).of_norm

private lemma re_vonMangoldt_term {σ t : ℝ} (n : ℕ) :
    (LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n).re =
      if n = 0 then 0 else Λ n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)) := by
  by_cases h0 : n = 0
  · simp [LSeries.term, h0]
  · simp only [LSeries.term, h0, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : ((n : ℕ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
        Complex.exp (((σ * Real.log n : ℝ) : ℂ) + ((t * Real.log n : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h0), ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hn_pos.le]
      congr 1; push_cast; ring
    set r : ℝ := Real.log (n : ℝ)
    rw [div_eq_mul_inv, hpow, ← Complex.exp_neg,
        show -(((σ * r : ℝ) : ℂ) + ((t * r : ℝ) : ℂ) * I) = ((-σ * r : ℝ) : ℂ) + ((-(t * r) : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_re, show (((-σ * r : ℝ) : ℂ) + ((-(t * r) : ℝ) : ℂ) * I).re = -σ * r by simp,
        show (((-σ * r : ℝ) : ℂ) + ((-(t * r) : ℝ) : ℂ) * I).im = -(t * r) by simp,
        Real.cos_neg, show -σ * r = r * (-σ) by ring, ← Real.rpow_def_of_pos hn_pos, mul_assoc]

private lemma neg_re_logDeriv_eq_tsum {σ t : ℝ} (hσ : 1 < σ) :
    (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)) := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
  unfold LSeries
  rw [Complex.re_tsum (summable_vonMangoldt_term hre)]
  exact tsum_congr (re_vonMangoldt_term (σ := σ) (t := t))

/-- Classical 3–4–1 trigonometric inequality for `-Re(ζ'/ζ)` on `Re s > 1`. -/
private lemma three_four_one_logDeriv {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
          riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have hsum : ∀ u : ℝ, Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) * Real.cos (u * Real.log (n : ℝ))) := fun u => by
    have hre : 1 < ((σ : ℂ) + (u : ℂ) * I).re := by simp [hσ]
    refine (Complex.reCLM.summable (summable_vonMangoldt_term hre)).congr fun n => ?_
    exact re_vonMangoldt_term (σ := σ) (t := u) n
  have h0 : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) * Real.cos (0 * Real.log (n : ℝ)) := by
    have := neg_re_logDeriv_eq_tsum (σ := σ) (t := 0) hσ
    simpa using this
  rw [h0, neg_re_logDeriv_eq_tsum hσ, neg_re_logDeriv_eq_tsum hσ,
      ← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum 0).mul_left 3).tsum_add ((hsum t).mul_left 4),
      ← (((hsum 0).mul_left 3).add ((hsum t).mul_left 4)).tsum_add (hsum (2 * t))]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    set θ : ℝ := t * Real.log (n : ℝ)
    have h2 : 2 * t * Real.log (n : ℝ) = 2 * θ := by ring
    rw [h2, Real.cos_two_mul]
    have hnn : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have htrig : 0 ≤ 3 + 4 * Real.cos θ + (2 * Real.cos θ ^ 2 - 1) := by
      nlinarith [sq_nonneg (1 + Real.cos θ)]
    nlinarith

/-- For `σ > 1`, `‖ζ'(σ + it) / ζ(σ + it)‖ ≤ Re(-ζ'(σ) / ζ(σ))`. -/
private lemma norm_logDeriv_le_real {σ t : ℝ} (hσ : 1 < σ) :
    ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ]
  have hnorm_eq :
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ =
      ‖LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + (t : ℂ) * I)‖ := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, norm_neg]
  rw [hnorm_eq]
  have h0 : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) := by
    have := neg_re_logDeriv_eq_tsum (σ := σ) (t := 0) hσ
    simpa using this
  rw [h0]
  have hsum_r : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ)) := by
    have hre0 : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simp [hσ]
    refine (Complex.reCLM.summable (summable_vonMangoldt_term hre0)).congr fun n => ?_
    simpa using re_vonMangoldt_term (σ := σ) (t := 0) n
  unfold LSeries
  calc ‖∑' n : ℕ, LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm (summable_vonMangoldt_term_norm hre)
    _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) := by
        refine (summable_vonMangoldt_term_norm hre).tsum_le_tsum (fun n => ?_) hsum_r
        by_cases h0n : n = 0
        · simp [LSeries.term, h0n]
        · simp only [LSeries.term, h0n, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0n)]
          have : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
          rw [this, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]

/-- `Re(-ζ'(σ)/ζ(σ))` is antitone on `(1, ∞)`. -/
private lemma neg_re_logDeriv_antitone {σ₁ σ₂ : ℝ} (h1 : 1 < σ₁) (hle : σ₁ ≤ σ₂) :
    (-deriv riemannZeta (σ₂ : ℂ) / riemannZeta (σ₂ : ℂ)).re ≤
      (-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ)).re := by
  have h2 : 1 < σ₂ := lt_of_lt_of_le h1 hle
  have hrew : ∀ σ : ℝ, 1 < σ → (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ) := fun σ hσ => by
    simpa using neg_re_logDeriv_eq_tsum (σ := σ) (t := 0) hσ
  have hsum : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-σ)) :=
    fun σ hσ => by
      have hre0 : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simp [hσ]
      refine (Complex.reCLM.summable (summable_vonMangoldt_term hre0)).congr fun n => ?_
      simpa using re_vonMangoldt_term (σ := σ) (t := 0) n
  rw [hrew σ₁ h1, hrew σ₂ h2]
  refine (hsum σ₂ h2).tsum_le_tsum (fun n => ?_) (hsum σ₁ h1)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith))
      ArithmeticFunction.vonMangoldt_nonneg

/-! ## Section 3: Blaschke–Landau Zero Factoring & Logarithmic Derivative Bounds -/

/-- Blaschke factor for the disk `ball s₀ R` vanishing at `ρ`. -/
private noncomputable def blaschke (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  ((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

private lemma blaschke_den_ne_zero {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h
  have hn := congrArg (‖·‖) heq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
    Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R * R := by
    calc ‖ρ - s₀‖ * ‖z - s₀‖ ≤ ‖ρ - s₀‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < R * R := mul_lt_mul_of_pos_right hρ hR
  nlinarith

private lemma norm_blaschke_on_sphere {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ = R) :
    ‖blaschke s₀ R ρ z‖ = 1 := by
  unfold blaschke
  have hden_ne := blaschke_den_ne_zero hR hρ hz.le
  rw [norm_div]
  have hw_sq : (z - s₀) * starRingEnd ℂ (z - s₀) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; ring
  have hfac : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) =
      (z - s₀) * starRingEnd ℂ (z - ρ) := by
    rw [← hw_sq, map_sub, map_sub, map_sub]; ring
  have hnorm_eq : ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ = ‖(R : ℂ) * (z - ρ)‖ := by
    rw [hfac, norm_mul, Complex.norm_conj, norm_mul, hz, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
  have hnum_ne : ‖(R : ℂ) * (z - ρ)‖ ≠ 0 := by
    intro h0; apply hden_ne; rw [← norm_eq_zero, hnorm_eq, h0]
  rw [hnorm_eq, div_self hnum_ne]

private lemma norm_blaschke_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschke s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  unfold blaschke
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [show ‖s₀ - ρ‖ = ‖ρ - s₀‖ by rw [← norm_neg]; congr 1; ring]
  field_simp [hR.ne']

private lemma differentiableAt_blaschke {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    DifferentiableAt ℂ (blaschke s₀ R ρ) z := by
  unfold blaschke
  refine ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).div
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      (differentiableAt_id.sub (differentiableAt_const _))))
    (blaschke_den_ne_zero hR hρ hz)

private lemma hasDerivAt_blaschke_logDeriv {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) (hzρ : z ≠ ρ) :
    deriv (blaschke s₀ R ρ) z / blaschke s₀ R ρ z =
      (z - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) := by
  set a : ℂ := starRingEnd ℂ (ρ - s₀)
  set D : ℂ := (R : ℂ) ^ 2 - a * (z - s₀)
  have hD : D ≠ 0 := blaschke_den_ne_zero hR hρ hz
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd_num : HasDerivAt (fun w : ℂ => (R : ℂ) * (w - ρ)) (R : ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const ρ).const_mul (R : ℂ)
  have hd_den : HasDerivAt (fun w : ℂ => (R : ℂ) ^ 2 - a * (w - s₀)) (-a) z := by
    have h1 : HasDerivAt (fun w : ℂ => a * (w - s₀)) a z := by
      simpa using ((hasDerivAt_id z).sub_const s₀).const_mul a
    convert (hasDerivAt_const z ((R : ℂ) ^ 2)).sub h1 using 1; ring
  have hd : HasDerivAt (blaschke s₀ R ρ) (((R : ℂ) * D - (R : ℂ) * (z - ρ) * (-a)) / D ^ 2) z :=
    hd_num.div hd_den hD
  rw [hd.deriv]
  change (((R : ℂ) * D - (R : ℂ) * (z - ρ) * (-a)) / D ^ 2) / (((R : ℂ) * (z - ρ)) / D) =
    (z - ρ)⁻¹ + a / D
  field_simp [hR', hD, hzρ']
  ring

private lemma norm_blaschke_rem_le {s₀ ρ z : ℂ} {R r₁ : ℝ} (hR : 0 < R) (hr₁ : r₁ < R)
    (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ r₁) :
    ‖starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))‖ ≤ 1 / (R - r₁) := by
  rw [norm_div, Complex.norm_conj]
  have hden_ge : R * (R - r₁) ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ := by
    have h1 : ‖(R : ℂ) ^ 2‖ - ‖starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ≤
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ := norm_sub_norm_le _ _
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
      Complex.norm_conj] at h1
    have h2 : ‖ρ - s₀‖ * ‖z - s₀‖ ≤ R * r₁ :=
      mul_le_mul hρ.le hz (norm_nonneg _) hR.le
    nlinarith
  have hpos : 0 < R * (R - r₁) := mul_pos hR (by linarith)
  calc ‖ρ - s₀‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖
      ≤ R / (R * (R - r₁)) := div_le_div₀ hR.le hρ.le hpos hden_ge
    _ = 1 / (R - r₁) := by field_simp [hR.ne', (show R - r₁ ≠ 0 by linarith)]

/-- **Inductive Blaschke zero factoring (no `analyticOrderAt` or finiteness boilerplate!).** -/
private lemma blaschke_factorization {s₀ : ℂ} {r_z R R' M : ℝ}
    (hrz : 0 < r_z) (hrR : r_z < R) (hRR' : R < R') (_hM : 0 ≤ M) :
    ∀ (k : ℕ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball s₀ R') →
      (∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M) →
      f s₀ ≠ 0 →
      M < (R / r_z) ^ k * ‖f s₀‖ →
      ∃ (Zs : List ℂ) (g : ℂ → ℂ),
        Zs.length < k ∧
        (∀ ρ ∈ Zs, ρ ∈ Metric.closedBall s₀ r_z ∧ f ρ = 0) ∧
        DifferentiableOn ℂ g (Metric.ball s₀ R') ∧
        (∀ z ∈ Metric.closedBall s₀ r_z, g z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = (Zs.map (fun ρ => blaschke s₀ R ρ z)).prod * g z) := by
  have hR : 0 < R := lt_trans hrz hrR
  intro k
  induction k with
  | zero =>
    intro f _ hfM _ hlt
    have h0 : ‖f s₀‖ ≤ M := hfM s₀ (Metric.mem_closedBall_self hR.le)
    simp at hlt; linarith
  | succ k ih =>
    intro f hf hfM hfs0 hlt
    by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r_z, f z ≠ 0
    · refine ⟨[], f, Nat.zero_lt_succ k, by simp, hf, hnz, hfM, by simp⟩
    · push Not at hnz
      obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
      have hρ_le : ‖ρ - s₀‖ ≤ r_z := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
      have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_le hrR
      have hρ_ball : ρ ∈ Metric.ball s₀ R' := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_trans hρ_lt hRR'
      have hρ_ne : ρ ≠ s₀ := fun h => hfs0 (h ▸ hρ_zero)
      have hρ_pos : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
      let f₁ : ℂ → ℂ := fun z =>
        (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
      have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball s₀ R') := by
        have hd : DifferentiableOn ℂ (dslope f ρ) (Metric.ball s₀ R') :=
          (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hρ_ball)).mpr hf
        exact (((differentiableOn_const _).sub ((differentiableOn_const _).mul
          (differentiableOn_id.sub (differentiableOn_const _)))).div_const _).mul hd
      have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = blaschke s₀ R ρ z * f₁ z := by
        intro z hz
        have hz_le : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hD_ne := blaschke_den_ne_zero hR hρ_lt hz_le
        have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        by_cases hzρ : z = ρ
        · subst hzρ; simp [blaschke, hρ_zero]
        · dsimp only [blaschke, f₁]
          rw [dslope_of_ne _ hzρ, slope_def_field, hρ_zero, sub_zero]
          have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
          field_simp [hR_ne, hD_ne, hzρ']
      have hf₁_sphere : ∀ z ∈ frontier (Metric.ball s₀ R), ‖f₁ z‖ ≤ M := by
        intro z hz
        rw [frontier_ball s₀ hR.ne'] at hz
        have hz_eq : ‖z - s₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hz_cb : z ∈ Metric.closedBall s₀ R := by
          simp [Metric.mem_closedBall, dist_eq_norm, hz_eq]
        have hb := norm_blaschke_on_sphere hR hρ_lt hz_eq
        have heq := congrArg (‖·‖) (hfac z hz_cb)
        rw [norm_mul, hb, one_mul] at heq
        rw [← heq]; exact hfM z hz_cb
      have hf₁_M : ∀ z ∈ Metric.closedBall s₀ R, ‖f₁ z‖ ≤ M := by
        have hcl : closure (Metric.ball s₀ R) = Metric.closedBall s₀ R := closure_ball s₀ hR.ne'
        have hsub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R' :=
          Metric.closedBall_subset_ball hRR'
        have hdc : DiffContOnCl ℂ f₁ (Metric.ball s₀ R) :=
          (hf₁_diff.mono hsub).diffContOnCl_ball subset_rfl
        have hbd_ball : ∀ z ∈ Metric.ball s₀ R, ‖f₁ z‖ ≤ M := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hf₁_sphere
            (by rw [hcl]; exact Metric.ball_subset_closedBall hz)
        intro z hz
        by_cases hzs : z ∈ Metric.ball s₀ R
        · exact hbd_ball z hzs
        · exact hf₁_sphere z (by
            rw [frontier_ball s₀ hR.ne']
            have hle : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hge : R ≤ ‖z - s₀‖ := by
              by_contra hlt'; apply hzs
              simpa [Metric.mem_ball, dist_eq_norm] using hlt'
            simpa [Metric.mem_sphere, dist_eq_norm] using le_antisymm hle hge)
      have hf₁_s0_norm : ‖f₁ s₀‖ = (R / ‖ρ - s₀‖) * ‖f s₀‖ := by
        have heq := congrArg (‖·‖) (hfac s₀ (Metric.mem_closedBall_self hR.le))
        rw [norm_mul, norm_blaschke_center hR] at heq
        field_simp [hR.ne', hρ_pos.ne'] at heq ⊢
        linarith
      have hf₁_s0_ge : (R / r_z) * ‖f s₀‖ ≤ ‖f₁ s₀‖ := by
        rw [hf₁_s0_norm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le hρ_pos hρ_le) (norm_nonneg _)
      have hf₁_s0_ne : f₁ s₀ ≠ 0 := by
        rw [← norm_pos_iff]
        exact lt_of_lt_of_le (mul_pos (div_pos hR hrz) (norm_pos_iff.mpr hfs0)) hf₁_s0_ge
      have hlt' : M < (R / r_z) ^ k * ‖f₁ s₀‖ := by
        have h1 : (R / r_z) ^ (k + 1) * ‖f s₀‖ = (R / r_z) ^ k * ((R / r_z) * ‖f s₀‖) := by ring
        have h2 : (R / r_z) ^ k * ((R / r_z) * ‖f s₀‖) ≤ (R / r_z) ^ k * ‖f₁ s₀‖ :=
          mul_le_mul_of_nonneg_left hf₁_s0_ge (by positivity)
        linarith
      obtain ⟨Zs, g, hlen, hZs_mem, hg_diff, hg_nz, hg_M, hprod⟩ :=
        ih f₁ hf₁_diff hf₁_M hf₁_s0_ne hlt'
      refine ⟨ρ :: Zs, g, Nat.succ_lt_succ hlen, ?_, hg_diff, hg_nz, hg_M, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨hρ_mem, hρ_zero⟩
        · obtain ⟨hw_cb, hw_f1⟩ := hZs_mem w hw'
          refine ⟨hw_cb, ?_⟩
          have hw_R : w ∈ Metric.closedBall s₀ R :=
            Metric.closedBall_subset_closedBall hrR.le hw_cb
          rw [hfac w hw_R, hw_f1, mul_zero]
      · intro z hz
        simp only [List.map_cons, List.prod_cons]
        rw [hfac z hz, hprod z hz, mul_assoc]

/-- Generic holomorphic logarithm on a zero-free open disk with `h z₀ = 1` and `L z₀ = 0`. -/
private lemma exists_holomorphic_log_on_disk {h : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball z₀ r))
    (hh_nz : ∀ z ∈ Metric.ball z₀ r, h z ≠ 0)
    (hh_one : h z₀ = 1) :
    ∃ L : ℂ → ℂ,
      L z₀ = 0 ∧
      DifferentiableOn ℂ L (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball z₀ r, Complex.exp (L z) = h z) := by
  let g : ℂ → ℂ := fun s => deriv h s / h s
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r) :=
    (hh_diff.deriv Metric.isOpen_ball).div hh_diff hh_nz
  obtain ⟨L, hL_val, hL_deriv⟩ := hg_diff.isExactOn_ball.with_val_at z₀ 0
  have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ r) := fun s hs =>
    (hL_deriv s hs).differentiableAt.differentiableWithinAt
  let Q : ℂ → ℂ := fun s => h s * Complex.exp (-L s)
  have hQ_deriv : ∀ s ∈ Metric.ball z₀ r, HasDerivAt Q 0 s := by
    intro s hs
    have hhs : HasDerivAt h (deriv h s) s :=
      (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
    have hLs : HasDerivAt L (deriv h s / h s) s := hL_deriv s hs
    have hne : h s ≠ 0 := hh_nz s hs
    have hmul : HasDerivAt Q (deriv h s * Complex.exp (-L s) +
        h s * (Complex.exp (-L s) * -(deriv h s / h s))) s :=
      hhs.mul (hLs.neg.cexp)
    have h0 : deriv h s * Complex.exp (-L s) +
        h s * (Complex.exp (-L s) * -(deriv h s / h s)) = 0 := by
      field_simp [hne]; ring
    rwa [h0] at hmul
  have hQ_const : ∀ s ∈ Metric.ball z₀ r, Q s = Q z₀ := fun s hs =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun w hw => (hQ_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hQ_deriv w hw).deriv) hs (Metric.mem_ball_self hr)
  refine ⟨L, hL_val, hL_diff, hL_deriv, fun s hs => ?_⟩
  have hQz : Q z₀ = 1 := by simp [Q, hh_one, hL_val]
  have hQs : h s * Complex.exp (-L s) = 1 := (hQ_const s hs).trans hQz
  calc Complex.exp (L s)
      = Complex.exp (L s) * (h s * Complex.exp (-L s)) := by rw [hQs, mul_one]
    _ = h s * (Complex.exp (L s) * Complex.exp (-L s)) := by ring
    _ = h s := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Logarithmic derivative of a product of Blaschke factors times `g`. -/
private lemma logDeriv_blaschke_prod_mul {s₀ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ‖z - s₀‖ ≤ R) :
    ∀ (Zs : List ℂ) (g : ℂ → ℂ),
      (∀ ρ ∈ Zs, ‖ρ - s₀‖ < R ∧ z ≠ ρ) →
      DifferentiableAt ℂ g z → g z ≠ 0 →
      deriv (fun w => (Zs.map (fun ρ => blaschke s₀ R ρ w)).prod * g w) z /
        ((Zs.map (fun ρ => blaschke s₀ R ρ z)).prod * g z) =
      deriv g z / g z +
        (Zs.map (fun ρ => (z - ρ)⁻¹ +
          starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum := by
  intro Zs
  induction Zs with
  | nil =>
    intro g _ _ _
    simp
  | cons ρ Zs ih =>
    intro g hZs hg hgz
    have hρ_lt : ‖ρ - s₀‖ < R := (hZs ρ (List.mem_cons_self ..)).1
    have hzρ : z ≠ ρ := (hZs ρ (List.mem_cons_self ..)).2
    have hb_diff : DifferentiableAt ℂ (blaschke s₀ R ρ) z :=
      differentiableAt_blaschke hR hρ_lt hz
    have hb_ne : blaschke s₀ R ρ z ≠ 0 := by
      unfold blaschke
      exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne') (sub_ne_zero.mpr hzρ))
        (blaschke_den_ne_zero hR hρ_lt hz)
    let f₂ : ℂ → ℂ := fun w => (Zs.map (fun ρ' => blaschke s₀ R ρ' w)).prod * g w
    have hf₂_diff : DifferentiableAt ℂ f₂ z := by
      have hp_diff : ∀ L : List ℂ, (∀ ρ' ∈ L, ‖ρ' - s₀‖ < R) →
          DifferentiableAt ℂ (fun w => (L.map (fun ρ' => blaschke s₀ R ρ' w)).prod) z := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ihr =>
          intro hL
          simp only [List.map_cons, List.prod_cons]
          exact (differentiableAt_blaschke hR (hL r (List.mem_cons_self ..)) hz).mul
            (ihr fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact (hp_diff Zs fun x hx => (hZs x (List.mem_cons_of_mem _ hx)).1).mul hg
    have hf₂_ne : f₂ z ≠ 0 := by
      have hp_ne : ∀ L : List ℂ, (∀ ρ' ∈ L, ‖ρ' - s₀‖ < R ∧ z ≠ ρ') →
          (L.map (fun ρ' => blaschke s₀ R ρ' z)).prod ≠ 0 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ihr =>
          intro hL
          simp only [List.map_cons, List.prod_cons]
          refine mul_ne_zero ?_ (ihr fun x hx => hL x (List.mem_cons_of_mem _ hx))
          unfold blaschke
          exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne')
            (sub_ne_zero.mpr (hL r (List.mem_cons_self ..)).2))
            (blaschke_den_ne_zero hR (hL r (List.mem_cons_self ..)).1 hz)
      exact mul_ne_zero (hp_ne Zs fun x hx => hZs x (List.mem_cons_of_mem _ hx)) hgz
    have hfun : (fun w => ((ρ :: Zs).map (fun ρ' => blaschke s₀ R ρ' w)).prod * g w) =
        fun w => blaschke s₀ R ρ w * f₂ w := by
      ext w; simp only [List.map_cons, List.prod_cons, f₂]; ring
    have hd : deriv (fun w => blaschke s₀ R ρ w * f₂ w) z =
        deriv (blaschke s₀ R ρ) z * f₂ z + blaschke s₀ R ρ z * deriv f₂ z :=
      (hb_diff.hasDerivAt.mul hf₂_diff.hasDerivAt).deriv
    rw [hfun, hd]
    have hsplit : (deriv (blaschke s₀ R ρ) z * f₂ z + blaschke s₀ R ρ z * deriv f₂ z) /
        (blaschke s₀ R ρ z * f₂ z) =
        deriv (blaschke s₀ R ρ) z / blaschke s₀ R ρ z + deriv f₂ z / f₂ z := by
      field_simp [hb_ne, hf₂_ne]
    have hden_eq : ((ρ :: Zs).map (fun ρ' => blaschke s₀ R ρ' z)).prod * g z =
        blaschke s₀ R ρ z * f₂ z := by simp only [List.map_cons, List.prod_cons, f₂]; ring
    rw [hden_eq]
    rw [hsplit, hasDerivAt_blaschke_logDeriv hR hρ_lt hz hzρ,
        ih g (fun x hx => hZs x (List.mem_cons_of_mem _ hx)) hg hgz]
    simp only [List.map_cons, List.sum_cons]; ring

/-- **Landau's logarithmic derivative representation on `closedBall (2 + it) (9/8)` for `|t| ≥ 4`.** -/
private lemma landau_logDeriv_repr {t : ℝ} (ht : 4 ≤ |t|) :
    let s₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
    ∃ (Zs : List ℂ) (E : ℂ → ℂ),
      (Zs.length : ℝ) ≤ 36 * Real.log |t| ∧
      (∀ ρ ∈ Zs, ρ ∈ Metric.closedBall s₀ (11 / 8) ∧ riemannZeta ρ = 0) ∧
      (∀ ρ : ℂ, ρ ∈ Metric.closedBall s₀ (11 / 8) → riemannZeta ρ = 0 → ρ ∈ Zs) ∧
      (∀ z ∈ Metric.closedBall s₀ (9 / 8), ‖E z‖ ≤ 1056 * Real.log |t|) ∧
      (∀ z ∈ Metric.closedBall s₀ (9 / 8), riemannZeta z ≠ 0 →
        deriv riemannZeta z / riemannZeta z = E z + (Zs.map (fun ρ => (z - ρ)⁻¹)).sum) := by
  intro s₀
  set r₁ : ℝ := 9 / 8
  set r₂ : ℝ := 5 / 4
  set r_z : ℝ := 11 / 8
  set R : ℝ := 3 / 2
  set R' : ℝ := 7 / 4
  set M : ℝ := 6 * |t|
  set M' : ℝ := Real.log (12 * |t|)
  have hlogt_pos : 0 < Real.log |t| := Real.log_pos (by linarith)
  have hM'_pos : 0 < M' := Real.log_pos (by linarith)
  have hM'_le : M' ≤ 3 * Real.log |t| := by
    have hcube : 12 * |t| ≤ |t| ^ 3 := by nlinarith [sq_nonneg (|t| - 4)]
    calc Real.log (12 * |t|) ≤ Real.log (|t| ^ 3) := Real.log_le_log (by linarith) hcube
      _ = 3 * Real.log |t| := by rw [Real.log_pow]; norm_num
  have hζ_diff : DifferentiableOn ℂ riemannZeta (Metric.ball s₀ R') := by
    intro z hz
    have hlt : ‖z - s₀‖ < R' := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : z ≠ 1 := by
      intro h; subst h
      have him := Complex.abs_im_le_norm ((1 : ℂ) - s₀)
      simp [s₀] at him; dsimp [R'] at hlt; linarith
    exact (differentiableAt_riemannZeta h1).differentiableWithinAt
  have hζ_M : ∀ z ∈ Metric.closedBall s₀ R, ‖riemannZeta z‖ ≤ M := by
    intro z hz
    have hle : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre_diff : |z.re - 2| ≤ R := by
      simpa [s₀, Complex.sub_re] using (Complex.abs_re_le_norm (z - s₀)).trans hle
    have him_diff : |z.im - t| ≤ R := by
      simpa [s₀, Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans hle
    have hσ_ge : 1 / 2 ≤ z.re := by dsimp [R] at hre_diff; linarith [(abs_le.mp hre_diff).1]
    have hσ_pos : 0 < z.re := by linarith
    have him_ge : 5 / 2 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub t z.im; rw [abs_sub_comm] at this
      dsimp [R] at him_diff; linarith [(abs_le.mp him_diff).2]
    have hz1 : z ≠ 1 := by intro h; subst h; simp at him_ge; norm_num at him_ge
    have hzm1 : 1 ≤ ‖z - 1‖ := by
      calc (1 : ℝ) ≤ |z.im| := by linarith
        _ = |(z - 1).im| := by simp
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have hz_norm : ‖z‖ ≤ |t| + 7 / 2 := by
      have h1 := norm_le_norm_sub_add z s₀
      have h2 : ‖s₀‖ ≤ 2 + |t| := by
        simpa [s₀, norm_mul, Complex.norm_real] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
      dsimp [R] at hle; linarith
    have hEM := riemannZeta_EM_bound hσ_pos hz1
    have ht1 : ‖z‖ / ‖z - 1‖ ≤ ‖z‖ := div_le_self (norm_nonneg z) hzm1
    have ht2 : ‖z‖ / z.re ≤ 2 * ‖z‖ := by
      rw [div_le_iff₀ hσ_pos]; nlinarith [norm_nonneg z]
    dsimp [M]; linarith
  have hζ_s0_ge : (1 : ℝ) / 2 ≤ ‖riemannZeta s₀‖ := by
    have hs0_re : (2 : ℝ) ≤ s₀.re := by simp [s₀]
    have hs0_ne1 : s₀ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s₀] at this
    have hinv := norm_invZetaCont_le_two_of_re_ge_two hs0_re
    rw [invZetaCont, ite_eq_right hs0_ne1, norm_inv] at hinv
    have hpos : 0 < ‖riemannZeta s₀‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by linarith))
    have := (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).mp hinv
    linarith
  have hζ_s0_ne : riemannZeta s₀ ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [s₀])
  have hlog_ratio : (1 : ℝ) / 12 ≤ Real.log (R / r_z) := by
    have heq : R / r_z = 12 / 11 := by dsimp [R, r_z]; norm_num
    rw [heq]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
    have hneg : Real.log (11 / 12 : ℝ) = -Real.log (12 / 11 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  set k : ℕ := ⌊M' / Real.log (R / r_z)⌋₊ + 1
  have hk_lt : M < (R / r_z) ^ k * ‖riemannZeta s₀‖ := by
    have hk_gt : M' / Real.log (R / r_z) < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_pos : 0 < Real.log (R / r_z) := by linarith
    have hexp_lt : M' < (k : ℝ) * Real.log (R / r_z) := (div_lt_iff₀ hlog_pos).mp hk_gt
    have hpow : 12 * |t| < (R / r_z) ^ k := by
      rw [← Real.exp_log (by linarith : 0 < 12 * |t|)]
      have h1 := Real.exp_lt_exp.mpr hexp_lt
      have h2 : Real.exp ((k : ℝ) * Real.log (R / r_z)) = (R / r_z) ^ k := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by dsimp [R, r_z]; norm_num), Real.rpow_natCast]
      linarith
    dsimp [M]; nlinarith
  obtain ⟨Zs, g, hlen, hZs_mem, hg_diff, hg_nz, hg_M, hprod⟩ :=
    blaschke_factorization (by dsimp [r_z]; norm_num) (by dsimp [r_z, R]; norm_num)
      (by dsimp [R, R']; norm_num) (by dsimp [M]; linarith) k riemannZeta hζ_diff hζ_M hζ_s0_ne hk_lt
  have hZs_len : (Zs.length : ℝ) ≤ 12 * M' := by
    have hle_fl : Zs.length ≤ ⌊M' / Real.log (R / r_z)⌋₊ := Nat.lt_succ_iff.mp hlen
    have h1 : (Zs.length : ℝ) ≤ M' / Real.log (R / r_z) :=
      (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (div_nonneg hM'_pos.le (by linarith)))
    have h2 : M' / Real.log (R / r_z) ≤ M' / (1 / 12) :=
      div_le_div_of_nonneg_left hM'_pos.le (by norm_num) hlog_ratio
    linarith
  have hg_s0_ge : ‖riemannZeta s₀‖ ≤ ‖g s₀‖ := by
    have hpb : ‖(Zs.map (fun ρ => blaschke s₀ R ρ s₀)).prod‖ ≤ 1 := by
      clear hprod hlen hg_diff hg_nz hg_M
      have haux : ∀ L : List ℂ, (∀ ρ ∈ L, ‖ρ - s₀‖ < R) →
          ‖(L.map (fun ρ => blaschke s₀ R ρ s₀)).prod‖ ≤ 1 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hL
          simp only [List.map_cons, List.prod_cons, norm_mul]
          have hr : ‖blaschke s₀ R r s₀‖ ≤ 1 := by
            rw [norm_blaschke_center (by dsimp [R]; norm_num)]
            exact (div_le_one (by dsimp [R]; norm_num)).mpr (hL r (List.mem_cons_self ..)).le
          exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (by rw [one_mul]; exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact haux Zs fun ρ hρ => by
        have hle : ‖ρ - s₀‖ ≤ r_z := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZs_mem ρ hρ).1
        dsimp [r_z, R] at hle ⊢; linarith
    have heq := congrArg (‖·‖) (hprod s₀ (Metric.mem_closedBall_self (by dsimp [R]; norm_num)))
    rw [norm_mul] at heq
    rw [heq]
    calc ‖(Zs.map (fun ρ => blaschke s₀ R ρ s₀)).prod‖ * ‖g s₀‖
        ≤ 1 * ‖g s₀‖ := mul_le_mul_of_nonneg_right hpb (norm_nonneg _)
      _ = ‖g s₀‖ := one_mul _
  have hg_s0_ne : g s₀ ≠ 0 := hg_nz s₀ (Metric.mem_closedBall_self (by dsimp [r_z]; norm_num))
  let h : ℂ → ℂ := fun z => g z / g s₀
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r_z) :=
    (hg_diff.mono (Metric.ball_subset_ball (by dsimp [r_z, R']; norm_num))).div_const _
  have hh_nz : ∀ z ∈ Metric.ball s₀ r_z, h z ≠ 0 := fun z hz =>
    div_ne_zero (hg_nz z (Metric.ball_subset_closedBall hz)) hg_s0_ne
  have hh_one : h s₀ = 1 := div_self hg_s0_ne
  obtain ⟨L, hL0, hL_diff, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_on_disk (by dsimp [r_z]; norm_num) hh_diff hh_nz hh_one
  have hL_re : ∀ z ∈ Metric.ball s₀ r_z, (L z).re ≤ M' := by
    intro z hz
    have hhz_le : ‖h z‖ ≤ 12 * |t| := by
      dsimp only [h]; rw [norm_div]
      have hz_R : z ∈ Metric.closedBall s₀ R :=
        Metric.closedBall_subset_closedBall (by dsimp [r_z, R]; norm_num) (Metric.ball_subset_closedBall hz)
      have h1 : ‖g z‖ ≤ M := hg_M z hz_R
      have h2 : (1 : ℝ) / 2 ≤ ‖g s₀‖ := hζ_s0_ge.trans hg_s0_ge
      calc ‖g z‖ / ‖g s₀‖ ≤ M / (1 / 2) := div_le_div₀ (by dsimp [M]; linarith) h1 (by norm_num) h2
        _ = 12 * |t| := by dsimp [M]; ring
    have hpos : 0 < ‖h z‖ := by rw [← hL_exp z hz, Complex.norm_exp]; exact Real.exp_pos _
    calc (L z).re = Real.log (Real.exp (L z).re) := (Real.log_exp _).symm
      _ = Real.log ‖h z‖ := by rw [← hL_exp z hz, Complex.norm_exp]
      _ ≤ Real.log (12 * |t|) := Real.log_le_log hpos hhz_le
  have hL_bc : ∀ z ∈ Metric.closedBall s₀ r₂, ‖L z‖ ≤ 20 * M' := by
    intro z hz
    have h := borelCaratheodory_concentric (by dsimp [r₂]; norm_num) (by dsimp [r₂, r_z]; norm_num)
      hM'_pos hL_diff hL_re (by rw [hL0, norm_zero]) z hz
    have hcoeff : 2 * r₂ / (r_z - r₂) * M' + (r_z + r₂) / (r_z - r₂) * 0 = 20 * M' := by
      dsimp [r₂, r_z]; ring
    linarith
  have hdL_bd : ∀ z ∈ Metric.closedBall s₀ r₁, ‖deriv L z‖ ≤ 320 * M' := by
    intro z hz
    have hsub : Metric.ball z (1 / 8) ⊆ Metric.closedBall s₀ r₂ := by
      intro w hw
      have h1 : ‖w - z‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h2 : ‖z - s₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have htri : ‖w - s₀‖ ≤ ‖w - z‖ + ‖z - s₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - s₀)
      simpa [Metric.mem_closedBall, dist_eq_norm] using (by dsimp [r₁, r₂] at h2 ⊢; linarith : ‖w - s₀‖ ≤ r₂)
    have hL_sub : DifferentiableOn ℂ L (Metric.ball z (1 / 8)) :=
      hL_diff.mono (hsub.trans (Metric.closedBall_subset_ball (by dsimp [r₂, r_z]; norm_num)))
    have hm : Set.MapsTo L (Metric.ball z (1 / 8)) (Metric.closedBall (L z) (40 * M')) := by
      intro w hw; rw [Metric.mem_closedBall, dist_eq_norm]
      have hw_bd := hL_bc w (hsub hw)
      have hz_bd := hL_bc z (Metric.closedBall_subset_closedBall (by dsimp [r₁, r₂]; norm_num) hz)
      linarith [norm_sub_le (L w) (L z)]
    have hbd := Complex.norm_deriv_le_div_of_mapsTo_ball hL_sub hm (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  let rem : ℂ → ℂ := fun z =>
    (Zs.map (fun ρ => starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum
  let E : ℂ → ℂ := fun z => deriv L z + rem z
  refine ⟨Zs, E, by linarith, hZs_mem, ?_, ?_, ?_⟩
  · -- Every zero of ζ in closedBall s₀ r_z appears in Zs
    intro ρ hρ_cb hρ_zero
    have hρ_R : ρ ∈ Metric.closedBall s₀ R :=
      Metric.closedBall_subset_closedBall (by dsimp [r_z, R]; norm_num) hρ_cb
    have heq := hprod ρ hρ_R
    rw [hρ_zero] at heq
    have hp0 : (Zs.map (fun w => blaschke s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp heq.symm).resolve_right (hg_nz ρ hρ_cb)
    have h0mem : (0 : ℂ) ∈ Zs.map (fun w => blaschke s₀ R w ρ) := List.prod_eq_zero_iff.mp hp0
    obtain ⟨w, hw_Zs, hx0⟩ := List.mem_map.mp h0mem
    have hw_le : ‖w - s₀‖ ≤ r_z := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZs_mem w hw_Zs).1
    have hw_lt : ‖w - s₀‖ < R := by dsimp [r_z, R] at hw_le ⊢; linarith
    have hρ_le : ‖ρ - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_R
    unfold blaschke at hx0
    have hnum0 := (div_eq_zero_iff.mp hx0).resolve_right
      (blaschke_den_ne_zero (by dsimp [R]; norm_num) hw_lt hρ_le)
    have hsub0 := (mul_eq_zero.mp hnum0).resolve_left (by dsimp [R]; norm_num)
    have hρw : ρ = w := sub_eq_zero.mp hsub0
    rwa [hρw]
  · -- Norm bound on E z
    intro z hz
    have hz_le : ‖z - s₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hrem_bd : ‖rem z‖ ≤ (Zs.length : ℝ) * (8 / 3) := by
      dsimp only [rem]
      have haux : ∀ L : List ℂ, (∀ ρ ∈ L, ‖ρ - s₀‖ < R) →
          ‖(L.map (fun ρ => starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum‖ ≤
            (L.length : ℝ) * (8 / 3) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hb := norm_blaschke_rem_le (by dsimp [R]; norm_num) (by dsimp [r₁, R]; norm_num)
            (hL r (List.mem_cons_self ..)) hz_le
          have hb' : ‖starRingEnd ℂ (r - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (r - s₀) * (z - s₀))‖ ≤ 8 / 3 := by
            have : 1 / (R - r₁) = 8 / 3 := by dsimp [R, r₁]; norm_num
            linarith
          have ihr := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ 8 / 3 + (rs.length : ℝ) * (8 / 3) := add_le_add hb' ihr
            _ = ((rs.length : ℝ) + 1) * (8 / 3) := by ring
      exact haux Zs fun ρ hρ => by
        have hle : ‖ρ - s₀‖ ≤ r_z := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZs_mem ρ hρ).1
        dsimp [r_z, R] at hle ⊢; linarith
    have h1 := hdL_bd z hz
    calc ‖deriv L z + rem z‖ ≤ ‖deriv L z‖ + ‖rem z‖ := norm_add_le _ _
      _ ≤ 320 * M' + (Zs.length : ℝ) * (8 / 3) := add_le_add h1 hrem_bd
      _ ≤ 320 * M' + (12 * M') * (8 / 3) := by linarith
      _ = 352 * M' := by ring
      _ ≤ 1056 * Real.log |t| := by linarith
  · -- Exact logarithmic derivative identity
    intro z hz hζnz
    have hz_le : ‖z - s₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_R : ‖z - s₀‖ ≤ R := by dsimp [r₁, R] at hz_le ⊢; linarith
    have hz_ballR : z ∈ Metric.ball s₀ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using (by dsimp [r₁, R] at hz_le ⊢; linarith : ‖z - s₀‖ < R)
    have hz_ballrz : z ∈ Metric.ball s₀ r_z := by
      simpa [Metric.mem_ball, dist_eq_norm] using (by dsimp [r₁, r_z] at hz_le ⊢; linarith : ‖z - s₀‖ < r_z)
    have hev : riemannZeta =ᶠ[𝓝 z] fun w => (Zs.map (fun ρ => blaschke s₀ R ρ w)).prod * g w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_ballR) fun w hw =>
        hprod w (Metric.ball_subset_closedBall hw)
    have hd_eq : deriv riemannZeta z =
        deriv (fun w => (Zs.map (fun ρ => blaschke s₀ R ρ w)).prod * g w) z :=
      hev.deriv_eq
    have hval_eq : riemannZeta z = (Zs.map (fun ρ => blaschke s₀ R ρ z)).prod * g z :=
      hprod z (Metric.ball_subset_closedBall hz_ballR)
    have hg_d : DifferentiableAt ℂ g z :=
      hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by dsimp [R, R']; norm_num) hz_ballR))
    have hgnz : g z ≠ 0 := hg_nz z (Metric.ball_subset_closedBall hz_ballrz)
    have hZs_ok : ∀ ρ ∈ Zs, ‖ρ - s₀‖ < R ∧ z ≠ ρ := fun ρ hρ => by
      have hle : ‖ρ - s₀‖ ≤ r_z := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hZs_mem ρ hρ).1
      exact ⟨by dsimp [r_z, R] at hle ⊢; linarith, fun h => hζnz (h ▸ (hZs_mem ρ hρ).2)⟩
    rw [hd_eq, hval_eq, logDeriv_blaschke_prod_mul (by dsimp [R]; norm_num) hz_R Zs g hZs_ok hg_d hgnz]
    have hdL_eq : deriv L z = deriv g z / g z := by
      have h1 := (hL_deriv z hz_ballrz).deriv
      have hd_h : deriv h z = deriv g z / g s₀ := by
        change deriv (fun w => g w / g s₀) z = _
        exact (hg_d.hasDerivAt.div_const (g s₀)).deriv
      rw [h1, hd_h]; dsimp only [h]; field_simp [hg_s0_ne, hgnz]
    have hsum_split :
        (Zs.map (fun ρ => (z - ρ)⁻¹ +
          starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum =
        (Zs.map (fun ρ => (z - ρ)⁻¹)).sum + rem z := by
      dsimp only [rem]
      have haux : ∀ L : List ℂ,
          (L.map (fun ρ => (z - ρ)⁻¹ +
            starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum =
          (L.map (fun ρ => (z - ρ)⁻¹)).sum +
          (L.map (fun ρ => starRingEnd ℂ (ρ - s₀) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))).sum := by
        intro L; induction L with
        | nil => simp
        | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact haux Zs
    rw [hsum_split, ← hdL_eq]; dsimp only [E]; ring

private lemma re_inv_sub_nonneg {s ρ : ℂ} (h : ρ.re ≤ s.re) : 0 ≤ ((s - ρ)⁻¹).re := by
  have h1 : ((s - ρ)⁻¹).re = (s - ρ).re / Complex.normSq (s - ρ) := Complex.inv_re (s - ρ)
  rw [h1, Complex.sub_re]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

private lemma list_sum_re_map {α : Type*} (L : List α) (f : α → ℂ) :
    ((L.map f).sum).re = (L.map (fun a => (f a).re)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma list_mem_le_sum_of_nonneg (L : List ℂ) (f : ℂ → ℝ)
    (hnn : ∀ x ∈ L, 0 ≤ f x) {a : ℂ} (ha : a ∈ L) :
    f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest : 0 ≤ (xs.map f).sum := by
        refine List.sum_nonneg ?_
        intro r hr; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        exact hnn y (List.mem_cons_of_mem _ hy)
      linarith
    · have := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hxs
      linarith [hnn x (List.mem_cons_self ..)]

private lemma neg_re_logDeriv_zeta_bounds {σ t : ℝ} (ht : 4 ≤ |t|) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1056 * Real.log |t| ∧
    (∀ β : ℝ, 7 / 8 < β → β ≤ 1 → riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0 →
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        1056 * Real.log |t| - 1 / (σ - β)) := by
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  obtain ⟨Zs, E, _, hZs_mem, hZs_all, hE_bd, hrepr⟩ := landau_logDeriv_repr ht
  have hs_cb : s ∈ Metric.closedBall s₀ (9 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : s - s₀ = ((σ - 2 : ℝ) : ℂ) := by dsimp [s, s₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  have hs_nz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s]; linarith)
  have heq := hrepr s hs_cb hs_nz
  have hre_eq : (-deriv riemannZeta s / riemannZeta s).re =
      -(E s).re - (Zs.map (fun ρ => ((s - ρ)⁻¹).re)).sum := by
    rw [neg_div, heq, Complex.neg_re, Complex.add_re, list_sum_re_map]; ring
  have hE_re : -(E s).re ≤ 1056 * Real.log |t| := by
    have := (Complex.abs_re_le_norm (E s)).trans (hE_bd s hs_cb)
    linarith [(abs_le.mp this).1]
  have hterm_nn : ∀ ρ ∈ Zs, 0 ≤ ((s - ρ)⁻¹).re := fun ρ hρ => by
    refine re_inv_sub_nonneg ?_
    have hρ_le1 : ρ.re ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact riemannZeta_ne_zero_of_one_le_re hgt.le (hZs_mem ρ hρ).2
    simp [s]; linarith
  have hsum_nn : 0 ≤ (Zs.map (fun ρ => ((s - ρ)⁻¹).re)).sum := by
    refine List.sum_nonneg ?_
    intro r hr; obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
    exact hterm_nn ρ hρ
  refine ⟨by linarith, fun β hβ1 hβ2 hzero => ?_⟩
  set ρ₀ : ℂ := (β : ℂ) + (t : ℂ) * I
  have hρ₀_cb : ρ₀ ∈ Metric.closedBall s₀ (11 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : ρ₀ - s₀ = ((β - 2 : ℝ) : ℂ) := by dsimp [ρ₀, s₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  have hρ₀_mem : ρ₀ ∈ Zs := hZs_all ρ₀ hρ₀_cb hzero
  have hsingle : ((s - ρ₀)⁻¹).re ≤ (Zs.map (fun ρ => ((s - ρ)⁻¹).re)).sum :=
    list_mem_le_sum_of_nonneg Zs (fun ρ => ((s - ρ)⁻¹).re) hterm_nn hρ₀_mem
  have hval : ((s - ρ₀)⁻¹).re = 1 / (σ - β) := by
    have : s - ρ₀ = ((σ - β : ℝ) : ℂ) := by dsimp [s, ρ₀]; push_cast; ring
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hval] at hsingle
  linarith

/-! ## Section 4: Unconditional de la Vallée Poussin Zero-Free Region & Bounds on `ζ'/ζ`, `1/ζ` -/

/-- **Classical unconditional de la Vallée Poussin zero-free region.** -/

private lemma isOpen_dvp_region (c₁ : ℝ) :
    IsOpen {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re} :=
  isOpen_lt (continuous_const.sub (continuous_const.div
    (Real.continuousOn_log.comp_continuous (Complex.continuous_im.abs.add continuous_const)
      fun s => ne_of_gt (by linarith [abs_nonneg s.im]))
    fun s => (Real.log_pos (by linarith [abs_nonneg s.im])).ne')) Complex.continuous_re

private lemma dvp_region_re_pos {c₁ : ℝ} (hc₁_le : c₁ ≤ 1 / 16)
    {s : ℂ} (hs : 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re) : 0 < s.re := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 4 * c₁ / Real.log (|s.im| + 2) ≤ (1 / 4) / Real.log 2 :=
    div_le_div₀ (by norm_num) (by linarith) (by linarith)
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have h2 : (1 / 4 : ℝ) / Real.log 2 < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

private lemma dvp_width_mono {c₁ t : ℝ} (hc₁_pos : 0 < c₁) (ht : 0 ≤ |t|) :
    c₁ / Real.log (|t| + 4) ≤ 4 * c₁ / Real.log (|t| + 2) := by
  have ht2_pos : 1 < |t| + 2 := by linarith
  have hlog2_pos : 0 < Real.log (|t| + 2) := Real.log_pos ht2_pos
  have hlog_cmp : Real.log (|t| + 2) ≤ Real.log (|t| + 4) :=
    Real.log_le_log (by linarith) (by linarith)
  exact (div_le_div_of_nonneg_left hc₁_pos.le hlog2_pos hlog_cmp).trans
    (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

theorem dvp_zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ s : ℂ, 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  obtain ⟨C_p, hCp, hpole⟩ := exists_real_logDeriv_pole_const
  -- Large |t| ≥ 4: 3-4-1 + Blaschke–Landau
  set B : ℝ := 3 * C_p + 6336
  have hB_ge : (6336 : ℝ) ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hlarge : ∀ s : ℂ, 4 ≤ |s.im| → 1 - (1 / (14 * B)) / Real.log (|s.im| + 2) ≤ s.re →
      riemannZeta s ≠ 0 := by
    intro s ht hre hzero
    set β : ℝ := s.re
    set t : ℝ := s.im
    have hs_eq : (β : ℂ) + (t : ℂ) * I = s := Complex.re_add_im s
    have hβ_lt1 : β < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hzero
    have hlogt_ge1 : 1 ≤ Real.log |t| := by
      have h1 : Real.log 2 > 0.693147 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h3 : Real.log 4 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
      linarith
    have hlogt_pos : 0 < Real.log |t| := by linarith
    have hlogt2_ge : Real.log |t| ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogt2_ge1 : 1 ≤ Real.log (|t| + 2) := hlogt_ge1.trans hlogt2_ge
    have hβ_gt : 7 / 8 < β := by
      have hsub : (1 / (14 * B)) / Real.log (|t| + 2) < 1 / 8 := by
        have h1 : (1 / (14 * B)) / Real.log (|t| + 2) ≤ 1 / (14 * B) :=
          div_le_self (by positivity) hlogt2_ge1
        have h2 : 1 / (14 * B) < 1 / 8 := by
          rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
        linarith
      linarith
    set σ : ℝ := 1 + 1 / (2 * B * Real.log |t|)
    have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / (2 * B * Real.log |t|) by positivity]
    have hσ2 : σ ≤ 2 := by
      dsimp [σ]
      have : 1 / (2 * B * Real.log |t|) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    have h341 := three_four_one_logDeriv (σ := σ) (t := t) hσ1
    have h1_bd := hpole σ hσ1 hσ2
    have h2_bd := (neg_re_logDeriv_zeta_bounds ht hσ1 hσ2).2 β hβ_gt hβ_lt1.le (by rwa [hs_eq])
    have h2t : 4 ≤ |2 * t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h3_bd := (neg_re_logDeriv_zeta_bounds h2t hσ1 hσ2).1
    have hlog2t : Real.log |2 * t| ≤ 2 * Real.log |t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_mul (by norm_num) (by linarith)]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hineq : 0 ≤ 3 / (σ - 1) + B * Real.log |t| - 4 / (σ - β) := by
      have hterm1 : 3 * C_p ≤ 3 * C_p * Real.log |t| := by nlinarith [hCp, hlogt_ge1]
      have hterm2 : 1056 * Real.log |2 * t| ≤ 2112 * Real.log |t| := by linarith [hlog2t]
      have hB_eq : B * Real.log |t| = 3 * C_p * Real.log |t| + 6336 * Real.log |t| := by dsimp [B]; ring
      have hsp1 : 3 * (1 / (σ - 1) + C_p) = 3 / (σ - 1) + 3 * C_p := by ring
      have hsp2 : 4 * (1056 * Real.log |t| - 1 / (σ - β)) = 4224 * Real.log |t| - 4 / (σ - β) := by ring
      linarith [h341, h1_bd, h2_bd, h3_bd]
    have hσ_sub1 : σ - 1 = 1 / (2 * B * Real.log |t|) := by dsimp [σ]; ring
    have hdiv1 : 3 / (σ - 1) = 6 * B * Real.log |t| := by
      rw [hσ_sub1]; field_simp [hB_pos.ne', hlogt_pos.ne']; ring
    rw [hdiv1] at hineq
    have h4_le : 4 / (σ - β) ≤ 7 * B * Real.log |t| := by linarith
    have hσβ_pos : 0 < σ - β := by have : β < 1 := hβ_lt1; dsimp [σ]; linarith [show (0 : ℝ) < 1 / (2 * B * Real.log |t|) by positivity]
    have hσβ_ge : 4 / (7 * B * Real.log |t|) ≤ σ - β := by
      have h1 := (div_le_iff₀ hσβ_pos).mp h4_le
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hgap : 1 / (14 * B * Real.log |t|) ≤ 1 - β := by
      have h1 : 1 - β = (σ - β) - 1 / (2 * B * Real.log |t|) := by dsimp [σ]; ring
      rw [h1]
      have h2 : 4 / (7 * B * Real.log |t|) - 1 / (2 * B * Real.log |t|) =
          1 / (14 * B * Real.log |t|) := by
        field_simp [hB_pos.ne', hlogt_pos.ne']; ring
      linarith
    have hgap2 : (1 / (14 * B)) / Real.log (|t| + 2) ≤ 1 / (14 * B * Real.log |t|) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hlogt2_ge (by positivity))
    have hgap_lt : (1 / (14 * B)) / Real.log (|t| + 2) < 1 - β := by
      have hstrict : (1 / (14 * B)) / Real.log (|t| + 2) < 1 / (14 * B * Real.log |t|) := by
        rw [div_div]
        refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
        exact mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) (by positivity)
      linarith
    linarith
  -- Small |t| ≤ 4: compactness on [1/2, 1] × [-4, 4]
  have hsmall : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 1 → |s.im| ≤ 4 → s ≠ 1 → riemannZeta s ≠ 0 := by
    by_contra hno; push Not at hno
    have hex : ∀ n : ℕ, ∃ s : ℂ,
        1 - 1 / ((n : ℝ) + 4) ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 4 ∧ zetaMulSubOne s = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨s, h1, h2, h3, hne, hz⟩ := hno (1 / ((n : ℝ) + 4)) hpos hle
      refine ⟨s, h1, h2, h3, ?_⟩
      rw [zetaMulSubOne_eq_mul (by linarith) hne, hz, mul_zero]
    choose seq hseq_lo hseq_hi hseq_im hseq_zero using hex
    let K : Set ℂ := Set.Icc (1 / 2 : ℝ) 1 ×ℂ Set.Icc (-4 : ℝ) 4
    have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hseq_mem : ∀ n : ℕ, seq n ∈ K := fun n => by
      have h1 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨⟨by linarith [hseq_lo n], hseq_hi n⟩, abs_le.mp (hseq_im n)⟩
    obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hseq_mem
    have hre_lim : Tendsto (fun k => (seq (φ k)).re) atTop (𝓝 w.re) :=
      (Complex.continuous_re.tendsto w).comp hφ_lim
    have hlo_lim : Tendsto (fun k => 1 - 1 / ((φ k : ℝ) + 4)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 4 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      simpa using tendsto_const_nhds.sub h1
    have hw_re_ge : 1 ≤ w.re :=
      le_of_tendsto_of_tendsto hlo_lim hre_lim (Eventually.of_forall fun k => hseq_lo (φ k))
    have hw_pos : 0 < w.re := by linarith
    have hZ_cont : ContinuousAt zetaMulSubOne w :=
      zetaMulSubOne_differentiableOn.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_pos)
    have hZ_lim : Tendsto (fun k => zetaMulSubOne (seq (φ k))) atTop (𝓝 (zetaMulSubOne w)) :=
      hZ_cont.tendsto.comp hφ_lim
    have hZ_zero : zetaMulSubOne w = 0 :=
      tendsto_nhds_unique hZ_lim (by simp [hseq_zero])
    have hZ_ne : zetaMulSubOne w ≠ 0 :=
      (zetaMulSubOne_ne_zero_iff hw_pos).mpr fun _ => riemannZeta_ne_zero_of_one_le_re hw_re_ge
    exact hZ_ne hZ_zero
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hsmall_nz⟩ := hsmall
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₀ : ℝ := min (1 / (14 * B)) (δ₀ * Real.log 2)
  refine ⟨c₀, lt_min (by positivity) (mul_pos hδ₀_pos hl2_pos), ?_, ?_⟩
  · exact (min_le_left _ _).trans (by
      have : 1 / (14 * B) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      exact this)
  · intro s hre hs1
    by_cases hre1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re hre1
    · push Not at hre1
      by_cases ht4 : 4 ≤ |s.im|
      · refine hlarge s ht4 ?_
        have h1 : c₀ / Real.log (|s.im| + 2) ≤ (1 / (14 * B)) / Real.log (|s.im| + 2) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (Real.log_pos (by linarith [abs_nonneg s.im])).le
        linarith
      · push Not at ht4
        refine hsmall_nz s ?_ hre1.le ht4.le hs1
        have hlog_ge : Real.log 2 ≤ Real.log (|s.im| + 2) :=
          Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
        have h1 : c₀ / Real.log (|s.im| + 2) ≤ (δ₀ * Real.log 2) / Real.log 2 :=
          div_le_div₀ (by positivity) (min_le_right _ _) hl2_pos hlog_ge
        rw [mul_div_cancel_right₀ _ hl2_pos.ne'] at h1
        linarith

set_option maxHeartbeats 800000 in
/-- **Classical de la Vallée Poussin bounds on `ζ'/ζ`, `1/ζ`, and `-ζ'/ζ - 1/(s-1)`.** -/
theorem dvp_analytic_bounds :
    ∃ c₁ C_ld C_inv C_sub : ℝ,
      0 < c₁ ∧ c₁ ≤ 1 / 16 ∧ 0 ≤ C_ld ∧ 0 ≤ C_inv ∧ 0 ≤ C_sub ∧
      (∀ s : ℂ, 1 - 4 * c₁ / Real.log (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
      (∀ s : ℂ, 4 ≤ |s.im| → 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re →
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ C_ld * Real.log (|s.im| + 4)) ∧
      (∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re →
        ‖invZetaCont s‖ ≤ C_inv * Real.log (|s.im| + 4)) ∧
      (∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re →
        ‖logDerivZetaSubPole s‖ ≤ C_sub * Real.log (|s.im| + 4)) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le, hzf⟩ := dvp_zero_free_region
  obtain ⟨C_p, hCp, hpole⟩ := exists_real_logDeriv_pole_const
  set c₁ : ℝ := c₀ / 4
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₁_le : c₁ ≤ 1 / 16 := by dsimp [c₁]; linarith
  have hzf' : ∀ s : ℂ, 1 - 4 * c₁ / Real.log (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1; apply hzf s _ hs1; have heq : 4 * c₁ = c₀ := by dsimp [c₁]; ring
    rwa [heq] at hs
  -- Bound on ‖ζ'/ζ(s)‖ for |t| ≥ 4, σ ≥ 1 - c₁ / log(|t| + 4)
  set C_ld : ℝ := 3168 + 36 * (c₀ / 2) + 2 / c₁ + 2 * C_p
  have hC_ld_nn : 0 ≤ C_ld := by dsimp [C_ld]; positivity
  have hld_bd : ∀ s : ℂ, 4 ≤ |s.im| → 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C_ld * Real.log (|s.im| + 4) := by
    intro s ht hσ_lo
    set σ : ℝ := s.re
    set t : ℝ := s.im
    have hs_eq : (σ : ℂ) + (t : ℂ) * I = s := Complex.re_add_im s
    have hlog4_ge2 : 2 ≤ Real.log (|t| + 4) := by
      have h1 : Real.log 2 > 0.693147 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have h3 : Real.log 8 ≤ Real.log (|t| + 4) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog_pos : 0 < Real.log (|t| + 4) := by linarith
    have hlogt_le : Real.log |t| ≤ Real.log (|t| + 4) := Real.log_le_log (by linarith) (by linarith)
    set σ₁ : ℝ := 1 + c₁ / Real.log (|t| + 4)
    have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [div_pos hc₁_pos hlog_pos]
    have hσ₁_le2 : σ₁ ≤ 2 := by
      dsimp [σ₁]
      have : c₁ / Real.log (|t| + 4) ≤ 1 := by
        rw [div_le_one hlog_pos]; linarith [hc₁_le]
      linarith
    have hreal_bd : (-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ)).re ≤
        (1 / c₁ + C_p) * Real.log (|t| + 4) := by
      have hp := hpole σ₁ hσ₁_gt1 hσ₁_le2
      have hsub : 1 / (σ₁ - 1) = (1 / c₁) * Real.log (|t| + 4) := by
        dsimp [σ₁]; field_simp [hc₁_pos.ne', hlog_pos.ne']; ring
      rw [hsub] at hp
      nlinarith [hlog4_ge2, hCp]
    by_cases hhi : σ₁ ≤ σ
    · rw [← hs_eq]
      calc ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re :=
            norm_logDeriv_le_real (lt_of_lt_of_le hσ₁_gt1 hhi)
        _ ≤ (-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ)).re :=
            neg_re_logDeriv_antitone hσ₁_gt1 hhi
        _ ≤ (1 / c₁ + C_p) * Real.log (|t| + 4) := hreal_bd
        _ ≤ C_ld * Real.log (|t| + 4) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            dsimp [C_ld]; linarith [hCp, hc₀_pos, show (0 : ℝ) < 1 / c₁ by positivity, show 2 / c₁ = 2 * (1 / c₁) by ring]
    · push Not at hhi
      set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
      set s₁ : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      obtain ⟨Zs, E, hlen, hZs_mem, _, hE_bd, hrepr⟩ := landau_logDeriv_repr ht
      have hs_cb : s ∈ Metric.closedBall s₀ (9 / 8) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have : s - s₀ = ((σ - 2 : ℝ) : ℂ) := by rw [← hs_eq]; dsimp [s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        have h1 : c₁ / Real.log (|t| + 4) ≤ 1 / 32 := by
          calc c₁ / Real.log (|t| + 4) ≤ (1 / 16) / 2 :=
                div_le_div₀ (by norm_num) hc₁_le (by norm_num) hlog4_ge2
            _ = 1 / 32 := by norm_num
        rw [abs_of_nonpos (by linarith)]; linarith
      have hs₁_cb : s₁ ∈ Metric.closedBall s₀ (9 / 8) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have : s₁ - s₀ = ((σ₁ - 2 : ℝ) : ℂ) := by dsimp [s₁, s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
      have hs_ne1 : s ≠ 1 := by intro h; subst h; simp [t] at ht; norm_num at ht
      have hs_nz : riemannZeta s ≠ 0 := by
        apply hzf' s _ hs_ne1
        have hlog_cmp : Real.log (|t| + 2) ≤ Real.log (|t| + 4) :=
          Real.log_le_log (by linarith) (by linarith)
        have h1 : c₁ / Real.log (|t| + 4) ≤ 4 * c₁ / Real.log (|t| + 2) := by
          calc c₁ / Real.log (|t| + 4)
              ≤ c₁ / Real.log (|t| + 2) := div_le_div_of_nonneg_left hc₁_pos.le
                (Real.log_pos (by linarith)) hlog_cmp
            _ ≤ 4 * c₁ / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by linarith)).le
        linarith
      have hs₁_nz : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₁]; linarith)
      have heq_s := hrepr s hs_cb hs_nz
      have heq_s₁ := hrepr s₁ hs₁_cb hs₁_nz
      have hld_s₁ : ‖deriv riemannZeta s₁ / riemannZeta s₁‖ ≤
          (1 / c₁ + C_p) * Real.log (|t| + 4) :=
        (norm_logDeriv_le_real hσ₁_gt1).trans hreal_bd
      have hsum_s₁ : (Zs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum ≤
          (1056 + 1 / c₁ + C_p) * Real.log (|t| + 4) := by
        have hre_s₁ : (Zs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum =
            (deriv riemannZeta s₁ / riemannZeta s₁).re - (E s₁).re := by
          rw [heq_s₁, Complex.add_re, list_sum_re_map]; ring
        have h1 : (deriv riemannZeta s₁ / riemannZeta s₁).re ≤
            ‖deriv riemannZeta s₁ / riemannZeta s₁‖ := (abs_le.mp (Complex.abs_re_le_norm _)).2
        have h2 : -(E s₁).re ≤ 1056 * Real.log |t| := by
          have := (Complex.abs_re_le_norm (E s₁)).trans (hE_bd s₁ hs₁_cb)
          linarith [(abs_le.mp this).1]
        linarith
      have hdiff_eq : deriv riemannZeta s / riemannZeta s =
          deriv riemannZeta s₁ / riemannZeta s₁ + (E s - E s₁) +
          (Zs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum := by
        have hsub : ∀ L : List ℂ, (L.map (fun ρ => (s - ρ)⁻¹)).sum - (L.map (fun ρ => (s₁ - ρ)⁻¹)).sum =
            (L.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum := by
          intro L; induction L with
          | nil => simp
          | cons r rs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
        have hsub' := hsub Zs
        rw [heq_s, heq_s₁, ← hsub']; ring
      have hdiff_norm : ‖(Zs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖ ≤
          (Zs.length : ℝ) * (c₀ / 2) + (Zs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum := by
        have hgap_σ : σ₁ - σ ≤ c₀ / (2 * Real.log (|t| + 4)) := by
          have h1 : σ₁ - σ ≤ 2 * c₁ / Real.log (|t| + 4) := by dsimp [σ₁]; linarith [show 2 * c₁ / Real.log (|t| + 4) = c₁ / Real.log (|t| + 4) + c₁ / Real.log (|t| + 4) by ring]
          have h2 : 2 * c₁ / Real.log (|t| + 4) = c₀ / (2 * Real.log (|t| + 4)) := by
            dsimp [c₁]; ring
          linarith
        have hterm : ∀ ρ ∈ Zs, ‖(s - ρ)⁻¹ - (s₁ - ρ)⁻¹‖ ≤
            c₀ / 2 + ((s₁ - ρ)⁻¹).re := by
          intro ρ hρ
          have hρ_zero := (hZs_mem ρ hρ).2
          have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr fun h => hs_nz (h ▸ hρ_zero)
          have hs₁ρ : s₁ - ρ ≠ 0 := sub_ne_zero.mpr fun h => hs₁_nz (h ▸ hρ_zero)
          have hsub_eq : (s - ρ)⁻¹ - (s₁ - ρ)⁻¹ = ((σ₁ - σ : ℝ) : ℂ) / ((s - ρ) * (s₁ - ρ)) := by
            have hdiff_s : s₁ - s = ((σ₁ - σ : ℝ) : ℂ) := by
              rw [← hs_eq]; dsimp [s₁]; push_cast; ring
            field_simp [hsρ, hs₁ρ]
            rw [← hdiff_s]; ring
          rw [hsub_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith)]
          have hre1_nn : 0 ≤ ((s₁ - ρ)⁻¹).re := by
            refine re_inv_sub_nonneg ?_
            have hρ_le1 : ρ.re ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact riemannZeta_ne_zero_of_one_le_re hgt.le hρ_zero
            simp [s₁]; linarith
          by_cases hfar : 1 ≤ |ρ.im - t|
          · have hns : 1 ≤ ‖s - ρ‖ := hfar.trans (by
              have : |ρ.im - t| = |(s - ρ).im| := by rw [← hs_eq]; simp [abs_sub_comm]
              rw [this]; exact Complex.abs_im_le_norm _)
            have hns₁ : 1 ≤ ‖s₁ - ρ‖ := hfar.trans (by
              have : |ρ.im - t| = |(s₁ - ρ).im| := by dsimp [s₁]; simp [abs_sub_comm]
              rw [this]; exact Complex.abs_im_le_norm _)
            have hprod_ge : 1 ≤ ‖s - ρ‖ * ‖s₁ - ρ‖ := by nlinarith
            have h1 : (σ₁ - σ) / (‖s - ρ‖ * ‖s₁ - ρ‖) ≤ σ₁ - σ :=
              div_le_self (by linarith) hprod_ge
            have h2 : c₀ / (2 * Real.log (|t| + 4)) ≤ c₀ / 2 := by
              refine div_le_div_of_nonneg_left hc₀_pos.le (by norm_num) (by linarith)
            linarith
          · push Not at hfar
            have hlog_ρ : Real.log (|ρ.im| + 2) ≤ Real.log (|t| + 4) := by
              have h1 : |ρ.im| ≤ |t| + 1 := by
                have := abs_sub_abs_le_abs_sub ρ.im t; linarith
              exact Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
            have hρ_lt : ρ.re < 1 - c₀ / Real.log (|t| + 4) := by
              by_contra hge; push Not at hge
              have hρ_ne1 : ρ ≠ 1 := by
                intro h; subst h; simp at hfar; linarith
              refine hzf ρ ?_ hρ_ne1 hρ_zero
              have : c₀ / Real.log (|t| + 4) ≤ c₀ / Real.log (|ρ.im| + 2) :=
                div_le_div_of_nonneg_left hc₀_pos.le
                  (Real.log_pos (by linarith [abs_nonneg ρ.im])) hlog_ρ
              linarith
            have hσρ_gt : (3 / 4) * c₀ / Real.log (|t| + 4) < σ - ρ.re := by
              have : c₁ = c₀ / 4 := rfl
              rw [this] at hσ_lo
              have : 1 - c₀ / 4 / Real.log (|t| + 4) - (1 - c₀ / Real.log (|t| + 4)) =
                  (3 / 4) * c₀ / Real.log (|t| + 4) := by ring
              linarith
            have hσ₁ρ_gt : (5 / 4) * c₀ / Real.log (|t| + 4) < σ₁ - ρ.re := by
              have h1 : σ₁ - 1 = c₀ / 4 / Real.log (|t| + 4) := by dsimp [σ₁, c₁]; ring
              have h2 : c₀ / 4 / Real.log (|t| + 4) + c₀ / Real.log (|t| + 4) = (5 / 4) * c₀ / Real.log (|t| + 4) := by ring
              linarith
            have hgap_1 : σ₁ - σ ≤ (2 / 5) * (σ₁ - ρ.re) := by
              have : c₀ / (2 * Real.log (|t| + 4)) = (2 / 5) * ((5 / 4) * c₀ / Real.log (|t| + 4)) := by
                ring
              linarith
            have hgap_2 : σ₁ - σ ≤ (2 / 3) * (σ - ρ.re) := by
              have : c₀ / (2 * Real.log (|t| + 4)) = (2 / 3) * ((3 / 4) * c₀ / Real.log (|t| + 4)) := by
                ring
              linarith
            have hσρ_le : σ - ρ.re ≤ ‖s - ρ‖ := by
              have : σ - ρ.re = (s - ρ).re := by simp [σ]
              rw [this]; exact (abs_le.mp (Complex.abs_re_le_norm _)).2
            have hns_cmp : ‖s₁ - ρ‖ ≤ (5 / 3) * ‖s - ρ‖ := by
              have htri : ‖s₁ - ρ‖ ≤ ‖s₁ - s‖ + ‖s - ρ‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (s₁ - s) (s - ρ)
              have hdiff_n : ‖s₁ - s‖ = σ₁ - σ := by
                have : s₁ - s = ((σ₁ - σ : ℝ) : ℂ) := by rw [← hs_eq]; dsimp [s₁]; push_cast; ring
                rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
              linarith
            have hre_inv : ((s₁ - ρ)⁻¹).re = (σ₁ - ρ.re) / ‖s₁ - ρ‖ ^ 2 := by
              rw [Complex.inv_re, Complex.normSq_eq_norm_sq]; simp [s₁]
            have hns₁_pos : 0 < ‖s₁ - ρ‖ := norm_pos_iff.mpr hs₁ρ
            have hns_pos : 0 < ‖s - ρ‖ := norm_pos_iff.mpr hsρ
            have hbound_mid : (σ₁ - σ) / (‖s - ρ‖ * ‖s₁ - ρ‖) ≤
                (2 / 3) * ((σ₁ - ρ.re) / ‖s₁ - ρ‖ ^ 2) := by
              rw [div_le_iff₀ (mul_pos hns_pos hns₁_pos)]
              have h1 : (2 / 3) * ((σ₁ - ρ.re) / ‖s₁ - ρ‖ ^ 2) * (‖s - ρ‖ * ‖s₁ - ρ‖) =
                  ((2 / 3) * ‖s - ρ‖ / ‖s₁ - ρ‖) * (σ₁ - ρ.re) := by
                field_simp [hns₁_pos.ne']
              rw [h1]
              have h2 : (2 / 5 : ℝ) ≤ (2 / 3) * ‖s - ρ‖ / ‖s₁ - ρ‖ := by
                rw [le_div_iff₀ hns₁_pos]; linarith
              nlinarith
            rw [← hre_inv] at hbound_mid
            linarith
        have haux : ∀ L : List ℂ, (∀ ρ ∈ L, ‖(s - ρ)⁻¹ - (s₁ - ρ)⁻¹‖ ≤ c₀ / 2 + ((s₁ - ρ)⁻¹).re) →
            ‖(L.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖ ≤
              (L.length : ℝ) * (c₀ / 2) + (L.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons r rs ih =>
            intro hL
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hL r (List.mem_cons_self ..)
            have h2 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
            calc ‖((s - r)⁻¹ - (s₁ - r)⁻¹) + (rs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖
                ≤ ‖(s - r)⁻¹ - (s₁ - r)⁻¹‖ + ‖(rs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖ :=
                  norm_add_le _ _
              _ ≤ (c₀ / 2 + ((s₁ - r)⁻¹).re) +
                  ((rs.length : ℝ) * (c₀ / 2) + (rs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum) :=
                  add_le_add h1 h2
              _ = ((rs.length : ℝ) + 1) * (c₀ / 2) +
                  (((s₁ - r)⁻¹).re + (rs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum) := by ring
        exact haux Zs hterm
      rw [hdiff_eq]
      have hEs := hE_bd s hs_cb
      have hEs₁ := hE_bd s₁ hs₁_cb
      calc ‖deriv riemannZeta s₁ / riemannZeta s₁ + (E s - E s₁) +
              (Zs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖
          ≤ ‖deriv riemannZeta s₁ / riemannZeta s₁‖ + ‖E s‖ + ‖E s₁‖ +
              ‖(Zs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum‖ := by
            have h1 := norm_add_le (deriv riemannZeta s₁ / riemannZeta s₁ + (E s - E s₁))
              ((Zs.map (fun ρ => (s - ρ)⁻¹ - (s₁ - ρ)⁻¹)).sum)
            have h2 := norm_add_le (deriv riemannZeta s₁ / riemannZeta s₁) (E s - E s₁)
            have h3 := norm_sub_le (E s) (E s₁)
            linarith
        _ ≤ (1 / c₁ + C_p) * Real.log (|t| + 4) + 1056 * Real.log |t| + 1056 * Real.log |t| +
              ((Zs.length : ℝ) * (c₀ / 2) + (Zs.map (fun ρ => ((s₁ - ρ)⁻¹).re)).sum) := by
            linarith
        _ ≤ C_ld * Real.log (|t| + 4) := by
            have hc₀_nn : 0 ≤ c₀ / 2 := by linarith
            have h1 : (Zs.length : ℝ) * (c₀ / 2) ≤ 36 * (c₀ / 2) * Real.log |t| := by
              calc (Zs.length : ℝ) * (c₀ / 2) ≤ (36 * Real.log |t|) * (c₀ / 2) :=
                    mul_le_mul_of_nonneg_right hlen hc₀_nn
                _ = 36 * (c₀ / 2) * Real.log |t| := by ring
            have htermA : 3168 * Real.log |t| ≤ 3168 * Real.log (|t| + 4) := by linarith [hlogt_le]
            have htermB : 36 * (c₀ / 2) * Real.log |t| ≤ 36 * (c₀ / 2) * Real.log (|t| + 4) :=
              mul_le_mul_of_nonneg_left hlogt_le (by linarith)
            have hCld_eq : C_ld * Real.log (|t| + 4) =
                3168 * Real.log (|t| + 4) + 36 * (c₀ / 2) * Real.log (|t| + 4) +
                (2 / c₁ + 2 * C_p) * Real.log (|t| + 4) := by dsimp [C_ld]; ring
            have h3_sum : 2 * ((1 / c₁ + C_p) * Real.log (|t| + 4)) =
                (2 / c₁ + 2 * C_p) * Real.log (|t| + 4) := by ring
            linarith [hld_s₁, hEs, hEs₁, hsum_s₁, h1, htermA, htermB, hCld_eq, h3_sum]
  -- Bound on ‖invZetaCont s‖
  let K : Set ℂ := Set.Icc (1 - c₁ / Real.log 4) 2 ×ℂ Set.Icc (-4 : ℝ) 4
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let U : Set ℂ := {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re}
  have hU_open : IsOpen U := isOpen_dvp_region c₁
  have hU_re_pos : ∀ s ∈ U, 0 < s.re := fun s hs => by
    have hlog2 : 0.693147 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : 4 * c₁ / Real.log (|s.im| + 2) ≤ (1 / 4) / Real.log 2 :=
      div_le_div₀ (by norm_num) (by linarith) (by linarith)
        (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
    have h2 : (1 / 4 : ℝ) / Real.log 2 < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have : 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re := hs
    linarith
  have hU_nz : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0 := fun s hs hs1 =>
    hzf' s (le_of_lt hs) hs1
  have hKU : K ⊆ U := by
    intro s hs
    have him : |s.im| ≤ 4 := abs_le.mpr hs.2
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog6 : Real.log (|s.im| + 2) ≤ Real.log 6 :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have h6_lt_256 : Real.log 6 < 4 * Real.log 4 := by
      have h : (6 : ℝ) < 4 ^ 4 := by norm_num
      have := Real.log_lt_log (by norm_num) h
      rwa [Real.log_pow] at this
    have hstrict : c₁ / Real.log 4 < 4 * c₁ / Real.log (|s.im| + 2) := by
      rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (Real.log_pos (by linarith [abs_nonneg s.im]))]
      nlinarith
    show 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re
    linarith [hs.1.1]
  obtain ⟨M_inv, hM_inv⟩ := hK_comp.exists_bound_of_continuousOn
    ((invZetaCont_differentiableOn_of_ne_zero hU_open hU_nz).mono hKU).continuousOn
  obtain ⟨M_sub, hM_sub⟩ := hK_comp.exists_bound_of_continuousOn
    ((logDerivZetaSubPole_differentiableOn_of_ne_zero hU_open hU_re_pos hU_nz).mono hKU).continuousOn
  set C_inv : ℝ := max (max M_inv 2) (Real.exp (2 * c₁ * C_ld) * (1 + 1 / c₁))
  set C_sub : ℝ := max (max M_sub (C_ld + 1)) ((-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re + 1)
  have hlog_ge1 : ∀ t : ℝ, 1 ≤ Real.log (|t| + 4) := fun t => by
    have h1 : Real.log 4 ≤ Real.log (|t| + 4) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  refine ⟨c₁, C_ld, C_inv, C_sub, hc₁_pos, hc₁_le, hC_ld_nn,
    le_trans (by norm_num) (le_trans (le_max_right M_inv 2) (le_max_left _ _)),
    le_trans (add_nonneg hC_ld_nn (by norm_num)) (le_trans (le_max_right M_sub (C_ld + 1)) (le_max_left _ _)),
    hzf', hld_bd, ?_, ?_⟩
  · -- invZetaCont bound
    intro s hs
    have hlg := hlog_ge1 s.im
    by_cases h2 : 2 ≤ s.re
    · calc ‖invZetaCont s‖ ≤ 2 := norm_invZetaCont_le_two_of_re_ge_two h2
        _ ≤ max M_inv 2 * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ C_inv * Real.log (|s.im| + 4) :=
            mul_le_mul (le_max_left _ _) hlg (by norm_num)
              (le_trans (by norm_num) (le_trans (le_max_right M_inv 2) (le_max_left _ _)))
    · push Not at h2
      by_cases ht4 : 4 ≤ |s.im|
      · set σ₁ : ℝ := 1 + c₁ / Real.log (|s.im| + 4)
        have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [div_pos hc₁_pos (by linarith : 0 < Real.log (|s.im| + 4))]
        by_cases hhi : σ₁ ≤ s.re
        · have hne1 : s ≠ 1 := by intro h; subst h; simp at ht4; norm_num at ht4
          have h1 := norm_invZetaCont_le_of_re_gt_one (lt_of_lt_of_le hσ₁_gt1 hhi)
          have h2' : 1 / (s.re - 1) ≤ (1 / c₁) * Real.log (|s.im| + 4) := by
            have hd : c₁ / Real.log (|s.im| + 4) ≤ s.re - 1 := by dsimp [σ₁] at hhi; linarith
            calc 1 / (s.re - 1) ≤ 1 / (c₁ / Real.log (|s.im| + 4)) :=
                  div_le_div_of_nonneg_left (by norm_num) (div_pos hc₁_pos (by linarith)) hd
              _ = (1 / c₁) * Real.log (|s.im| + 4) := by field_simp [hc₁_pos.ne', (by linarith : Real.log (|s.im| + 4) ≠ 0)]
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * c₁ * C_ld) :=
            Real.one_le_exp (by positivity)
          have h1c : 0 ≤ 1 + 1 / c₁ := by positivity
          have hlog_nn : 0 ≤ Real.log (|s.im| + 4) := by linarith
          calc ‖invZetaCont s‖ ≤ 1 + (1 / c₁) * Real.log (|s.im| + 4) := by linarith
            _ ≤ Real.log (|s.im| + 4) + (1 / c₁) * Real.log (|s.im| + 4) := by linarith
            _ = (1 + 1 / c₁) * Real.log (|s.im| + 4) := by ring
            _ = 1 * ((1 + 1 / c₁) * Real.log (|s.im| + 4)) := (one_mul _).symm
            _ ≤ Real.exp (2 * c₁ * C_ld) * ((1 + 1 / c₁) * Real.log (|s.im| + 4)) :=
                mul_le_mul_of_nonneg_right hexp_ge1 (mul_nonneg h1c hlog_nn)
            _ = Real.exp (2 * c₁ * C_ld) * (1 + 1 / c₁) * Real.log (|s.im| + 4) := by ring
            _ ≤ C_inv * Real.log (|s.im| + 4) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn
        · push Not at hhi
          set t : ℝ := s.im
          set σ : ℝ := s.re
          have hnz_u : ∀ u ∈ Set.Icc σ σ₁, riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 := by
            intro u hu
            have hne1 : (u : ℂ) + (t : ℂ) * I ≠ 1 := by
              intro h; have him := congrArg Complex.im h; simp at him
              have ht0 : t = 0 := him; rw [ht0] at ht4; norm_num at ht4
            apply hzf' _ _ hne1
            have h1 : c₁ / Real.log (|t| + 4) ≤ 4 * c₁ / Real.log (|t| + 2) :=
              dvp_width_mono hc₁_pos (abs_nonneg t)
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add, Complex.add_im,
              Complex.mul_im]
            linarith [hu.1, hs, h1]
          let φ : ℝ → ℝ := fun u => Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖
          have hφ_deriv : ∀ u ∈ Set.Icc σ σ₁,
              HasDerivAt φ ((deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) /
                riemannZeta ((u : ℂ) + (t : ℂ) * I)).re) u := by
            intro u hu
            set z : ℂ := (u : ℂ) + (t : ℂ) * I
            have hne1 : z ≠ 1 := by
              intro h; have him := congrArg Complex.im h; simp [z] at him; rw [him] at ht4; norm_num at ht4
            have hnz : riemannZeta z ≠ 0 := hnz_u u hu
            have hd_z : HasDerivAt (fun x : ℝ => riemannZeta ((x : ℂ) + (t : ℂ) * I))
                (deriv riemannZeta z) u := by
              have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (t : ℂ) * I) (1 : ℂ) u := by
                have := (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t : ℂ) * I)
                simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, one_apply_eq_self] using this
              have hf : HasFDerivAt riemannZeta (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv riemannZeta z)) z :=
                (differentiableAt_riemannZeta hne1).hasDerivAt.hasFDerivAt
              have hcomp := (hf.restrictScalars ℝ).comp_hasDerivAt u h1
              simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
                ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using hcomp
            have hd_sq : HasDerivAt (fun x : ℝ => (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ^ 2 +
                (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im ^ 2)
                (2 * (riemannZeta z).re * (deriv riemannZeta z).re +
                  2 * (riemannZeta z).im * (deriv riemannZeta z).im) u := by
              have hre_d : HasDerivAt (fun x : ℝ => (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re)
                  (deriv riemannZeta z).re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd_z
              have him_d : HasDerivAt (fun x : ℝ => (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im)
                  (deriv riemannZeta z).im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd_z
              have h := (hre_d.pow 2).add (him_d.pow 2)
              convert h using 1; ring
            have hsq_pos : 0 < (riemannZeta z).re ^ 2 + (riemannZeta z).im ^ 2 := by
              have : (riemannZeta z).re ^ 2 + (riemannZeta z).im ^ 2 = Complex.normSq (riemannZeta z) := by
                rw [Complex.normSq_apply]; ring
              rw [this]; exact Complex.normSq_pos.mpr hnz
            have hφ_eq : φ = fun x : ℝ => (1 / 2) * Real.log ((riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ^ 2 +
                (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im ^ 2) := by
              funext x; dsimp only [φ]
              have hx : (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ^ 2 +
                  (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im ^ 2 =
                  ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [hx, Real.log_pow]; ring
            rw [hφ_eq]
            have hlog_d := (hd_sq.log hsq_pos.ne').const_mul (1 / 2)
            convert hlog_d using 1
            have hdiv : (deriv riemannZeta z / riemannZeta z).re =
                ((deriv riemannZeta z).re * (riemannZeta z).re +
                  (deriv riemannZeta z).im * (riemannZeta z).im) /
                ((riemannZeta z).re ^ 2 + (riemannZeta z).im ^ 2) := by
              rw [Complex.div_re, Complex.normSq_apply]; ring
            rw [hdiv]; ring
          have hcont_d : ContinuousOn (fun u : ℝ => (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) /
              riemannZeta ((u : ℂ) + (t : ℂ) * I)).re) (Set.Icc σ σ₁) := by
            intro u hu
            have hne1 : (u : ℂ) + (t : ℂ) * I ≠ 1 := by
              intro h; have him := congrArg Complex.im h; simp at him; rw [him] at ht4; norm_num at ht4
            have hdiff_z : DifferentiableAt ℂ (fun w => deriv riemannZeta w / riemannZeta w)
                ((u : ℂ) + (t : ℂ) * I) := by
              have hopen : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
              have hz_diff : DifferentiableOn ℂ riemannZeta ({1}ᶜ) := fun w hw =>
                (differentiableAt_riemannZeta hw).differentiableWithinAt
              have hd_diff : DifferentiableAt ℂ (deriv riemannZeta) ((u : ℂ) + (t : ℂ) * I) :=
                (hz_diff.deriv hopen).differentiableAt (hopen.mem_nhds hne1)
              exact hd_diff.div (differentiableAt_riemannZeta hne1) (hnz_u u hu)
            have haff : ContinuousAt (fun x : ℝ => (x : ℂ) + (t : ℂ) * I) u :=
              (Complex.continuous_ofReal.add continuous_const).continuousAt
            have hcomp : ContinuousAt (fun x : ℝ => deriv riemannZeta ((x : ℂ) + (t : ℂ) * I) /
                riemannZeta ((x : ℂ) + (t : ℂ) * I)) u :=
              hdiff_z.continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * I) haff
            exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => hφ_deriv u (by rwa [Set.uIcc_of_le hhi.le] at hu))
            (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhi.le]; exact hcont_d.integrableOn_Icc)
          have hle_int : ∫ u in σ..σ₁,
              (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) /
                riemannZeta ((u : ℂ) + (t : ℂ) * I)).re ≤ 2 * c₁ * C_ld := by
            have hpt : ∀ u ∈ Set.Icc σ σ₁,
                (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) /
                  riemannZeta ((u : ℂ) + (t : ℂ) * I)).re ≤ C_ld * Real.log (|t| + 4) := by
              intro u hu
              have him_z : ((u : ℂ) + (t : ℂ) * I).im = t := by simp
              have hre_z : ((u : ℂ) + (t : ℂ) * I).re = u := by simp
              have hld := hld_bd ((u : ℂ) + (t : ℂ) * I) (by rw [him_z]; exact ht4) (by rw [him_z, hre_z]; exact le_trans hs hu.1)
              rw [him_z] at hld
              have hre_bd := (Complex.abs_re_le_norm _).trans hld
              exact (abs_le.mp hre_bd).2
            have hci_d : IntervalIntegrable (fun u : ℝ => (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) /
                riemannZeta ((u : ℂ) + (t : ℂ) * I)).re) volume σ σ₁ := hcont_d.intervalIntegrable_of_Icc hhi.le
            have hmono := intervalIntegral.integral_mono_on hhi.le hci_d intervalIntegrable_const hpt
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            have hlen_le : σ₁ - σ ≤ 2 * c₁ / Real.log (|t| + 4) := by
              dsimp [σ₁, t] at hs ⊢
              have h2d : 2 * c₁ / Real.log (|s.im| + 4) = c₁ / Real.log (|s.im| + 4) + c₁ / Real.log (|s.im| + 4) := by ring
              linarith [hs, h2d]
            have hprod_le : (σ₁ - σ) * (C_ld * Real.log (|t| + 4)) ≤ 2 * c₁ * C_ld := by
              calc (σ₁ - σ) * (C_ld * Real.log (|t| + 4))
                  ≤ (2 * c₁ / Real.log (|t| + 4)) * (C_ld * Real.log (|t| + 4)) :=
                    mul_le_mul_of_nonneg_right hlen_le (by positivity)
                _ = 2 * c₁ * C_ld := by field_simp [(by linarith : Real.log (|t| + 4) ≠ 0)]
            linarith
          have hlog_cmp : φ σ₁ - φ σ ≤ 2 * c₁ * C_ld := by rw [← hftc]; exact hle_int
          have hinv_cmp : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹ ≤
              Real.exp (2 * c₁ * C_ld) * ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖⁻¹ := by
            have hp0 : 0 < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ :=
              norm_pos_iff.mpr (hnz_u σ ⟨le_rfl, hhi.le⟩)
            have hp1 : 0 < ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖ :=
              norm_pos_iff.mpr (hnz_u σ₁ ⟨hhi.le, le_rfl⟩)
            have h1 : Real.log (‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹) ≤
                2 * c₁ * C_ld + Real.log (‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖⁻¹) := by
              rw [Real.log_inv, Real.log_inv]; dsimp only [φ] at hlog_cmp; linarith [hlog_cmp]
            have h2 := Real.exp_le_exp.mpr h1
            rwa [Real.exp_log (inv_pos.mpr hp0), Real.exp_add, Real.exp_log (inv_pos.mpr hp1)] at h2
          have hinv_s1 : ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖⁻¹ ≤
              (1 + 1 / c₁) * Real.log (|t| + 4) := by
            have hs1_ne1 : (σ₁ : ℂ) + (t : ℂ) * I ≠ 1 := by
              intro h; have him := congrArg Complex.im h; simp at him; rw [him] at ht4; norm_num at ht4
            have h1 := norm_invZetaCont_le_of_re_gt_one (s := (σ₁ : ℂ) + (t : ℂ) * I) (by simp [hσ₁_gt1])
            rw [invZetaCont, ite_eq_right hs1_ne1, norm_inv] at h1
            have hsub : 1 / (((σ₁ : ℂ) + (t : ℂ) * I).re - 1) = (1 / c₁) * Real.log (|t| + 4) := by
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
              dsimp [σ₁, t]; field_simp [hc₁_pos.ne', (by linarith : Real.log (|s.im| + 4) ≠ 0)]; ring
            rw [hsub] at h1; have hlog_ge : 1 ≤ Real.log (|t| + 4) := hlog_ge1 t; nlinarith
          have hs_eq' : (σ : ℂ) + (t : ℂ) * I = s := Complex.re_add_im s
          have hs_ne1 : s ≠ 1 := by
            intro h; have him : t = 0 := by change s.im = 0; rw [h]; simp
            rw [him] at ht4; norm_num at ht4
          change ‖invZetaCont s‖ ≤ _
          unfold invZetaCont; rw [ite_eq_right hs_ne1, norm_inv, ← hs_eq']
          calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹
              ≤ Real.exp (2 * c₁ * C_ld) * ((1 + 1 / c₁) * Real.log (|t| + 4)) :=
                hinv_cmp.trans (mul_le_mul_of_nonneg_left hinv_s1 (Real.exp_pos _).le)
            _ = Real.exp (2 * c₁ * C_ld) * (1 + 1 / c₁) * Real.log (|t| + 4) := by ring
            _ ≤ C_inv * Real.log (|t| + 4) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      · push Not at ht4
        have hmem : s ∈ K := by
          refine ⟨⟨?_, h2.le⟩, abs_le.mp ht4.le⟩
          have : c₁ / Real.log (|s.im| + 4) ≤ c₁ / Real.log 4 :=
            div_le_div_of_nonneg_left hc₁_pos.le (Real.log_pos (by norm_num))
              (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
          linarith
        calc ‖invZetaCont s‖ ≤ M_inv := hM_inv s hmem
          _ ≤ max M_inv 2 * 1 := by rw [mul_one]; exact le_max_left _ _
          _ ≤ C_inv * Real.log (|s.im| + 4) :=
              mul_le_mul (le_max_left _ _) hlg (by norm_num)
                (le_trans (by norm_num) (le_trans (le_max_right M_inv 2) (le_max_left _ _)))
  · -- logDerivZetaSubPole bound
    intro s hs
    have hlg := hlog_ge1 s.im
    by_cases h2 : 2 ≤ s.re
    · have hs1 : s ≠ 1 := by intro h; subst h; norm_num at h2
      have hre_pos : 0 < s.re := by linarith
      rw [logDerivZetaSubPole_eq hre_pos hs1 (riemannZeta_ne_zero_of_one_le_re (by linarith))]
      have h1 : ‖-deriv riemannZeta s / riemannZeta s‖ ≤
          (-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re := by
        rw [neg_div, norm_neg, show s = (s.re : ℂ) + (s.im : ℂ) * I from (Complex.re_add_im s).symm]
        exact (norm_logDeriv_le_real (by linarith)).trans (neg_re_logDeriv_antitone (by norm_num) h2)
      have h2' : ‖(s - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have : 1 ≤ ‖s - 1‖ := by
          calc (1 : ℝ) ≤ s.re - 1 := by linarith
            _ = (s - 1).re := by simp
            _ ≤ ‖s - 1‖ := (abs_le.mp (Complex.abs_re_le_norm _)).2
        exact inv_le_one_of_one_le₀ this
      have hnn : 0 ≤ (-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re + 1 := by
        have := norm_nonneg (-deriv riemannZeta s / riemannZeta s); linarith
      calc ‖-deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹‖
          ≤ ‖-deriv riemannZeta s / riemannZeta s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
        _ ≤ ((-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re + 1) * 1 := by linarith
        _ ≤ C_sub * Real.log (|s.im| + 4) :=
            mul_le_mul (le_max_right _ _) hlg (by norm_num)
              (le_trans (by linarith) (le_trans (le_max_right M_sub (C_ld + 1)) (le_max_left _ _)))
    · push Not at h2
      by_cases ht4 : 4 ≤ |s.im|
      · have hs1 : s ≠ 1 := by intro h; subst h; simp at ht4; norm_num at ht4
        have hre_pos : 0 < s.re := by
          have : c₁ / Real.log (|s.im| + 4) ≤ 1 / 16 := div_le_self hc₁_pos.le hlg |>.trans hc₁_le
          linarith
        have hnz : riemannZeta s ≠ 0 := by
          apply hzf' s _ hs1
          have h1 : c₁ / Real.log (|s.im| + 4) ≤ 4 * c₁ / Real.log (|s.im| + 2) := by
            calc c₁ / Real.log (|s.im| + 4) ≤ c₁ / Real.log (|s.im| + 2) :=
                  div_le_div_of_nonneg_left hc₁_pos.le (Real.log_pos (by linarith))
                    (Real.log_le_log (by linarith) (by linarith))
              _ ≤ 4 * c₁ / Real.log (|s.im| + 2) :=
                  div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by linarith)).le
          linarith
        rw [logDerivZetaSubPole_eq hre_pos hs1 hnz]
        have h1 := hld_bd s ht4 hs
        have h2' : ‖(s - 1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have : 1 ≤ ‖s - 1‖ := by
            calc (1 : ℝ) ≤ |s.im| := by linarith
              _ = |(s - 1).im| := by simp
              _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
          exact inv_le_one_of_one_le₀ this
        calc ‖-deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹‖
            ≤ ‖-deriv riemannZeta s / riemannZeta s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
          _ ≤ C_ld * Real.log (|s.im| + 4) + 1 := by rw [neg_div, norm_neg]; linarith
          _ ≤ (C_ld + 1) * Real.log (|s.im| + 4) := by nlinarith
          _ ≤ C_sub * Real.log (|s.im| + 4) :=
              mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith)
      · push Not at ht4
        have hmem : s ∈ K := by
          refine ⟨⟨?_, h2.le⟩, abs_le.mp ht4.le⟩
          have : c₁ / Real.log (|s.im| + 4) ≤ c₁ / Real.log 4 :=
            div_le_div_of_nonneg_left hc₁_pos.le (Real.log_pos (by norm_num))
              (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
          linarith
        calc ‖logDerivZetaSubPole s‖ ≤ M_sub := hM_sub s hmem
          _ ≤ max M_sub (C_ld + 1) * 1 := by rw [mul_one]; exact le_max_left _ _
          _ ≤ C_sub * Real.log (|s.im| + 4) :=
              mul_le_mul (le_max_left _ _) hlg (by norm_num)
                (le_trans (by linarith) (le_trans (le_max_right M_sub (C_ld + 1)) (le_max_left _ _)))
/-! ## Section 5: Truncated Perron at `Re s = c`, Contour Shift & `exists_mertens_exp_bound` -/

/-- General truncated Perron kernel along `Re s = c`:
`P_{c,T}(y) = (1 / (2πi)) ∫_{c - iT}^{c + iT} y^s / s ds`. -/
noncomputable def perronKernelC (c y T : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    (I * ∫ t in (-T)..T,
      Complex.exp ((Real.log y : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))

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

private lemma perron_horiz_left_c {c y T R : ℝ} (hy : 1 < y) (hT : 0 < T) :
    ∫ σ in (-R)..c, Real.exp (Real.log y * σ) / T ≤ y ^ c / (T * Real.log y) := by
  set u : ℝ := Real.log y
  have hu : 0 < u := Real.log_pos hy
  have hderiv : ∀ σ ∈ Set.uIcc (-R) c,
      HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) / T) σ := by
    intro σ _
    have h1 := (((hasDerivAt_id σ).const_mul u).exp).div_const (T * u)
    have hder : Real.exp (u * σ) * (u * 1) / (T * u) = Real.exp (u * σ) / T := by
      field_simp [hT.ne', hu.ne]
    exact h1.congr_deriv hder
  have hcont : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hyc : Real.exp (u * c) = y ^ c := (Real.rpow_def_of_pos (by linarith) c).symm
  rw [hyc]
  have : 0 ≤ Real.exp (u * (-R)) / (T * u) := by positivity
  linarith

private lemma perron_horiz_right_c {c y T R : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hT : 0 < T) :
    ∫ σ in c..R, Real.exp (Real.log y * σ) / T ≤ y ^ c / (T * |Real.log y|) := by
  set u : ℝ := Real.log y
  have hu : u < 0 := Real.log_neg hy0 hy1
  have habs : |u| = -u := abs_of_neg hu
  have hderiv : ∀ σ ∈ Set.uIcc c R,
      HasDerivAt (fun t : ℝ => Real.exp (u * t) / (T * u)) (Real.exp (u * σ) / T) σ := by
    intro σ _
    have h1 := (((hasDerivAt_id σ).const_mul u).exp).div_const (T * u)
    have hder : Real.exp (u * σ) * (u * 1) / (T * u) = Real.exp (u * σ) / T := by
      field_simp [hT.ne', hu.ne]
    exact h1.congr_deriv hder
  have hcont : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hyc : Real.exp (u * c) = y ^ c := (Real.rpow_def_of_pos hy0 c).symm
  rw [habs, hyc]
  have : 0 ≤ Real.exp (u * R) / (T * -u) := div_nonneg (Real.exp_pos _).le (mul_nonneg hT.le (by linarith))
  have heq : Real.exp (u * R) / (T * u) - y ^ c / (T * u) =
      y ^ c / (T * -u) - Real.exp (u * R) / (T * -u) := by
    field_simp [hT.ne', hu.ne]; ring
  rw [heq]; linarith

private lemma perron_vert_left_tendsto {y T : ℝ} (hy : 1 < y) :
    Tendsto (fun R : ℝ => (2 * T / R) * y ^ (-R)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => y ^ (-R)) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-(Real.log y * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (Real.log_pos hy) tendsto_id))
    exact this.congr fun R => by rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  simpa using h1.mul h2

private lemma perron_vert_right_tendsto {y T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun R : ℝ => (2 * T / R) * y ^ R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => 2 * T / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-((-Real.log y) * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by linarith [Real.log_neg hy0 hy1]) tendsto_id))
    exact this.congr fun R => by rw [Real.rpow_def_of_pos hy0]; congr 1; ring
  simpa using h1.mul h2

/-- **Truncated Perron kernel bound along any line `Re s = c > 0`.** -/
theorem truncated_perron_kernel_bound_c {c y T : ℝ} (hc : 0 < c) (hy0 : 0 < y) (hy1 : y ≠ 1)
    (hT : 0 < T) :
    ‖perronKernelC c y T - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      y ^ c / (Real.pi * T * |Real.log y|) := by
  set u : ℝ := Real.log y
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos hpi]
  have hcont_exp : Continuous (fun σ : ℝ => Real.exp (u * σ) / T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), sub_zero]
    have hlog_neg : u < 0 := Real.log_neg hy0 hlt
    have hle_R : ∀ R : ℝ, c ≤ R →
        ‖perronKernelC c y T‖ ≤
          (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * |u|)) + (2 * T / R) * y ^ R) := by
      intro R hR
      have hR_pos : 0 < R := lt_of_lt_of_le hc hR
      have hrect := integral_boundary_rect_exp_div_eq (u := u) (a := c) (b := R) (T := T)
        hc.ne' hR_pos.ne' hT
      have hrhs : I * (Real.pi : ℂ) *
          ((if (0 : ℝ) < R then (1 : ℂ) else -1) - (if (0 : ℝ) < c then 1 else -1)) = 0 := by
        rw [ite_eq_left hR_pos, ite_eq_left hc]; simp
      rw [hrhs] at hrect
      have hvc : I * ∫ t in (-T)..T,
          Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) =
          (∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
          (∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)) +
          I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I) := by
        linear_combination -hrect
      have hb_bot : ‖∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ ≤
          y ^ c / (T * |u|) := by
        calc _ ≤ ∫ σ in c..R, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hR
          _ ≤ ∫ σ in c..R, Real.exp (u * σ) / T :=
              intervalIntegral.integral_mono_on hR
                (((Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.sub continuous_const))).div
                  (Complex.continuous_ofReal.sub continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm.intervalIntegrable _ _)
                (hcont_exp.intervalIntegrable _ _)
                fun σ _ => by
                  simpa [sub_eq_add_neg] using
                    norm_exp_div_horiz_le (u := u) (σ := σ) (c := -T) hT (by rw [abs_neg, abs_of_pos hT])
          _ ≤ y ^ c / (T * |u|) := perron_horiz_right_c hy0 hlt hT
      have hb_top : ‖∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          y ^ c / (T * |u|) := by
        calc _ ≤ ∫ σ in c..R, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hR
          _ ≤ ∫ σ in c..R, Real.exp (u * σ) / T :=
              intervalIntegral.integral_mono_on hR
                (((Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.add continuous_const))).div
                  (Complex.continuous_ofReal.add continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm.intervalIntegrable _ _)
                (hcont_exp.intervalIntegrable _ _)
                fun σ _ => norm_exp_div_horiz_le (u := u) (σ := σ) (c := T) hT (abs_of_pos hT)
          _ ≤ y ^ c / (T * |u|) := perron_horiz_right_c hy0 hlt hT
      have hb_vert : ‖I * ∫ t in (-T)..T,
          Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * T / R) * y ^ R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        calc _ ≤ (Real.exp (u * R) / R) * |T - (-T)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
                norm_exp_div_vert_le (u := u) (c := R) (t := t) hR_pos (abs_of_pos hR_pos)
          _ = (2 * T / R) * y ^ R := by
              rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith),
                  show Real.exp (u * R) = y ^ R from (Real.rpow_def_of_pos hy0 R).symm]; ring
      unfold perronKernelC
      rw [hvc, norm_mul, h2pi_norm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have htri1 := norm_add_le
        ((∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) -
         (∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)))
        (I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * ((R : ℂ) + (t : ℂ) * I)) / ((R : ℂ) + (t : ℂ) * I))
      have htri2 := norm_sub_le
        (∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I))
        (∫ σ in c..R, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I))
      linarith
    have hlim : Tendsto (fun R : ℝ =>
        (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * |u|)) + (2 * T / R) * y ^ R))
        atTop (𝓝 ((1 / (2 * Real.pi)) * (2 * (y ^ c / (T * |u|)) + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (perron_vert_right_tendsto hy0 hlt))
    have hle := ge_of_tendsto hlim (eventually_atTop.mpr ⟨c, hle_R⟩)
    have hsimp : (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * |u|)) + 0) =
        y ^ c / (Real.pi * T * |u|) := by
      have habs_ne : |u| ≠ 0 := abs_ne_zero.mpr hlog_neg.ne
      field_simp [hpi.ne', hT.ne', habs_ne]; ring
    rwa [hsimp] at hle
  · rw [ite_eq_left hgt]
    have hlog_pos : 0 < u := Real.log_pos hgt
    have hle_R : ∀ R : ℝ, 0 < R →
        ‖perronKernelC c y T - 1‖ ≤
          (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * u)) + (2 * T / R) * y ^ (-R)) := by
      intro R hR
      have hrect := integral_boundary_rect_exp_div_eq (u := u) (a := -R) (b := c) (T := T)
        (by linarith) hc.ne' hT
      have hrhs : I * (Real.pi : ℂ) *
          ((if (0 : ℝ) < c then (1 : ℂ) else -1) - (if (0 : ℝ) < -R then 1 else -1)) =
          2 * (Real.pi : ℂ) * I := by
        rw [ite_eq_left hc, ite_eq_right (by linarith)]; ring
      rw [hrhs] at hrect
      have hvc : I * (∫ t in (-T)..T,
          Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
          2 * (Real.pi : ℂ) * I =
          (∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)) +
          I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) /
            (((-R : ℝ) : ℂ) + (t : ℂ) * I) := by
        linear_combination hrect
      have hsub_eq : perronKernelC c y T - 1 = (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((I * ∫ t in (-T)..T,
            Complex.exp ((u : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
            2 * (Real.pi : ℂ) * I) := by
        unfold perronKernelC
        have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
          simp [Real.pi_ne_zero, I_ne_zero]
        field_simp [hne]; ring
      have hb_bot : ‖∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ ≤
          y ^ c / (T * u) := by
        calc _ ≤ ∫ σ in (-R)..c, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ σ in (-R)..c, Real.exp (u * σ) / T :=
              intervalIntegral.integral_mono_on (by linarith)
                (((Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.sub continuous_const))).div
                  (Complex.continuous_ofReal.sub continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm.intervalIntegrable _ _)
                (hcont_exp.intervalIntegrable _ _)
                fun σ _ => by
                  simpa [sub_eq_add_neg] using
                    norm_exp_div_horiz_le (u := u) (σ := σ) (c := -T) hT (by rw [abs_neg, abs_of_pos hT])
          _ ≤ y ^ c / (T * u) := perron_horiz_left_c hgt hT
      have hb_top : ‖∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          y ^ c / (T * u) := by
        calc _ ≤ ∫ σ in (-R)..c, ‖Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ σ in (-R)..c, Real.exp (u * σ) / T :=
              intervalIntegral.integral_mono_on (by linarith)
                (((Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.add continuous_const))).div
                  (Complex.continuous_ofReal.add continuous_const) fun σ h => by
                    have := congrArg Complex.im h; simp at this; linarith).norm.intervalIntegrable _ _)
                (hcont_exp.intervalIntegrable _ _)
                fun σ _ => norm_exp_div_horiz_le (u := u) (σ := σ) (c := T) hT (abs_of_pos hT)
          _ ≤ y ^ c / (T * u) := perron_horiz_left_c hgt hT
      have hb_vert : ‖I * ∫ t in (-T)..T,
          Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * T / R) * y ^ (-R) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        calc _ ≤ (Real.exp (u * (-R)) / R) * |T - (-T)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
                norm_exp_div_vert_le (u := u) (c := -R) (t := t) hR (by rw [abs_neg, abs_of_pos hR])
          _ = (2 * T / R) * y ^ (-R) := by
              rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith),
                  show Real.exp (u * (-R)) = y ^ (-R) from (Real.rpow_def_of_pos hy0 (-R)).symm]; ring
      rw [hsub_eq, hvc, norm_mul, h2pi_norm, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have htri1 := norm_add_le
        ((∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I)) -
         (∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I)))
        (I * ∫ t in (-T)..T, Complex.exp ((u : ℂ) * (((-R : ℝ) : ℂ) + (t : ℂ) * I)) /
          (((-R : ℝ) : ℂ) + (t : ℂ) * I))
      have htri2 := norm_sub_le
        (∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + (T : ℂ) * I)) / ((σ : ℂ) + (T : ℂ) * I))
        (∫ σ in (-R)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) - (T : ℂ) * I)) / ((σ : ℂ) - (T : ℂ) * I))
      linarith
    have hlim : Tendsto (fun R : ℝ =>
        (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * u)) + (2 * T / R) * y ^ (-R)))
        atTop (𝓝 ((1 / (2 * Real.pi)) * (2 * (y ^ c / (T * u)) + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (perron_vert_left_tendsto hgt))
    have hle := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun R hR => hle_R R (by linarith)⟩)
    have hsimp : (1 / (2 * Real.pi)) * (2 * (y ^ c / (T * u)) + 0) =
        y ^ c / (Real.pi * T * |u|) := by
      rw [abs_of_pos hlog_pos]
      field_simp [hpi.ne', hT.ne', hlog_pos.ne']; ring
    rwa [hsimp] at hle

/-- Elementary harmonic sum bound `∑_{j=1}^M 1/j ≤ 1 + log M` (`M ≥ 1`). -/
private lemma harmonic_sum_le_one_add_log : ∀ M : ℕ, 1 ≤ M →
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsplit : ∑ j ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) + 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        ring
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
        rw [Real.log_div hk_pos.ne' (by positivity)] at h
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      rw [hsplit]
      linarith [ih hk1]

private lemma abs_log_ge_log_two_of_far {y : ℝ} (hy : 0 < y) (hfar : y < 1 / 2 ∨ 2 < y) :
    Real.log 2 ≤ |Real.log y| := by
  rcases hfar with hlo | hhi
  · rw [abs_of_neg (Real.log_neg hy (by linarith))]
    have : Real.log y ≤ Real.log (1 / 2) := Real.log_le_log hy hlo.le
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at this; linarith
  · rw [abs_of_pos (Real.log_pos (by linarith))]
    exact Real.log_le_log (by norm_num) hhi.le

private lemma abs_log_div_ge_near {x n : ℝ} (hx : 0 < x) (hlo : x / 2 ≤ n) (hhi : n ≤ 2 * x) :
    |x - n| / (2 * x) ≤ |Real.log (x / n)| := by
  have hn : 0 < n := by linarith
  rcases le_or_gt n x with hle | hgt
  · have h1 : 1 ≤ x / n := (one_le_div hn).mpr hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (Real.log_nonneg h1)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn hx)
    nth_rw 1 [show n / x = (x / n)⁻¹ by field_simp] at hlog
    rw [Real.log_inv] at hlog
    have hstep : (x - n) / x ≤ Real.log (x / n) := by
      have heq : 1 - n / x = (x - n) / x := by field_simp [hx.ne']
      rw [← heq]; linarith [hlog]
    calc (x - n) / (2 * x) ≤ (x - n) / x :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hx (by linarith)
      _ ≤ Real.log (x / n) := hstep
  · have h1 : x / n < 1 := (div_lt_one hn).mpr hgt
    rw [abs_of_neg (sub_neg.mpr hgt), abs_of_neg (Real.log_neg (div_pos hx hn) h1)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hn)
    have hstep : (n - x) / n ≤ -Real.log (x / n) := by
      have : 1 - x / n = (n - x) / n := by field_simp [hn.ne']
      linarith
    calc -(x - n) / (2 * x) = (n - x) / (2 * x) := by ring
      _ ≤ (n - x) / n := div_le_div_of_nonneg_left (by linarith) hn hhi
      _ ≤ -Real.log (x / n) := hstep

/-- Near-range sum bound for `x = N + 1/2` (`N ≥ 1`), `1 < c ≤ 2`:
`∑_{x/2 ≤ n ≤ 2x} (x/n)^c / |log(x/n)| ≤ 96 * x * (1 + log x)`. -/
private lemma perron_near_sum_log_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
    ∑ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| ≤ 96 * x * (1 + Real.log x) := by
  intro x near
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_ge : (3 : ℝ) / 2 ≤ x := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [x]; linarith
  have hterm : ∀ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| ≤ 8 * x / |x - (n : ℝ)| := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [hmem.1]
    have hgap_pos : 0 < |x - (n : ℝ)| := by
      rcases le_or_gt n N with hle | hgt
      · have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by dsimp [x]; linarith)]; dsimp [x]; linarith
      · have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by dsimp [x]; linarith)]; dsimp [x]; linarith
    have hpow : (x / (n : ℝ)) ^ c ≤ 4 := by
      have hdiv_le2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith [hmem.1])
      calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
            Real.rpow_le_rpow (div_pos hx_pos hn_pos).le hdiv_le2 (by linarith)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
        _ = 4 := by norm_num
    have hlog := abs_log_div_ge_near hx_pos hmem.1 hmem.2
    calc (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))|
        ≤ 4 / (|x - (n : ℝ)| / (2 * x)) :=
          div_le_div₀ (by norm_num) hpow (div_pos hgap_pos (by positivity)) hlog
      _ = 8 * x / |x - (n : ℝ)| := by field_simp [hx_pos.ne', hgap_pos.ne']; ring
  have hlow : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 / ((N + 1 - n : ℕ) : ℝ) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have h1 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      rw [abs_of_nonneg (by dsimp [x]; linarith)]
      have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hden : ((N : ℝ) + 1 - (n : ℝ)) / 2 ≤ x - (n : ℝ) := by dsimp [x]; linarith
      calc (1 : ℝ) / (x - (n : ℝ)) ≤ 1 / (((N : ℝ) + 1 - (n : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
        _ = 2 / ((N : ℝ) + 1 - (n : ℝ)) := by field_simp
    have hbij : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N + 1 - n : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) :=
      Finset.sum_nbij' (fun n => N + 1 - n) (fun j => N + 1 - j)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun n hn => by simp only [Finset.mem_Icc] at hn; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
        (fun _ _ => rfl)
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 N, 2 / ((N + 1 - n : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N + 1 - n : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by rw [hbij]
      _ ≤ 2 * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log N hN) (by norm_num)
      _ ≤ 2 * (1 + Real.log x) := by
          have : Real.log (N : ℝ) ≤ Real.log x :=
            Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
          linarith
  have hhigh : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 4 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 2 / ((n - N : ℕ) : ℝ) := by
      intro n hn
      have hnlo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnlo
      rw [abs_of_nonpos (by dsimp [x]; linarith)]
      have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hcast]
      have hden : ((n : ℝ) - (N : ℝ)) / 2 ≤ -(x - (n : ℝ)) := by dsimp [x]; linarith
      calc (1 : ℝ) / -(x - (n : ℝ)) ≤ 1 / (((n : ℝ) - (N : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
        _ = 2 / ((n : ℝ) - (N : ℝ)) := by field_simp
    have hbij : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / ((n - N : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (j : ℝ) :=
      Finset.sum_nbij' (fun n => n - N) (fun j => j + N)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun n hn => by simp only [Finset.mem_Icc] at hn; omega)
        (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
        (fun _ _ => rfl)
    have hlog_N1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 1 + Real.log x := by
      have : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; dsimp [x]; linarith
      calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) :=
            Real.log_le_log (by positivity) this
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
        _ ≤ 1 + Real.log x := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), 2 / ((n - N : ℕ) : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) / ((n - N : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * ∑ j ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (j : ℝ) := by rw [hbij]
      _ ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log (N + 1) (by omega)) (by norm_num)
      _ ≤ 4 * (1 + Real.log x) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have hsum_all : ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| ≤ 6 * (1 + Real.log x) := by
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hun : Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) = Finset.Icc 1 (2 * N + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hun, Finset.sum_union hdisj]; linarith
  calc ∑ n ∈ near, (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))|
      ≤ ∑ n ∈ near, 8 * x / |x - (n : ℝ)| := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N + 1), 8 * x / |x - (n : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = 8 * x * ∑ n ∈ Finset.Icc 1 (2 * N + 1), (1 : ℝ) / |x - (n : ℝ)| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 8 * x * (6 * (1 + Real.log x)) := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ ≤ 96 * x * (1 + Real.log x) := by
        have : 0 ≤ x * (1 + Real.log x) := mul_nonneg hx_pos.le (by linarith [Real.log_nonneg (by linarith : 1 ≤ x)])
        linarith

/-- Generic vertical integral bound `∫_{-T}^T dt / ‖σ₀ + it‖ ≤ 2 / σ₀ + 2 * log T`. -/
private lemma perron_vert_log_integral_le {σ₀ T : ℝ} (hσ : 0 < σ₀) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 2 / σ₀ + 2 * Real.log T := by
  have hcont : Continuous (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun t h => by
      rw [norm_eq_zero] at h
      have := congrArg Complex.re h; simp at this; exact hσ.ne' this)
  have hpos_int : ∫ t in (0 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 1 / σ₀ + Real.log T := by
    have h01 : IntervalIntegrable (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) MeasureTheory.volume (0 : ℝ) 1 :=
      hcont.intervalIntegrable _ _
    have h1T : IntervalIntegrable (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) MeasureTheory.volume (1 : ℝ) T :=
      hcont.intervalIntegrable _ _
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals h01 h1T).symm
    rw [hsplit]
    have h1 : ∫ t in (0 : ℝ)..1, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 1 / σ₀ := by
      calc ∫ t in (0 : ℝ)..1, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹
          ≤ ∫ _ in (0 : ℝ)..1, σ₀⁻¹ :=
            intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ =>
              inv_anti₀ hσ (by
                calc σ₀ = |((σ₀ : ℂ) + (t : ℂ) * I).re| := by simp [abs_of_pos hσ]
                  _ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := Complex.abs_re_le_norm _)
        _ = 1 / σ₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]; simp [one_div]
    have h2 : ∫ t in (1 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ ≤ Real.log T := by
      have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 T) := by
        refine continuousOn_inv₀.mono fun t ht => ?_
        rw [Set.uIcc_of_le hT] at ht; exact ne_of_gt (by linarith [ht.1])
      calc ∫ t in (1 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹
          ≤ ∫ t in (1 : ℝ)..T, t⁻¹ :=
            intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
              hinv_cont.intervalIntegrable fun t ht =>
              inv_anti₀ (by linarith [ht.1]) (by
                have ht0 : 0 ≤ t := by linarith [ht.1]
                calc t = |((σ₀ : ℂ) + (t : ℂ) * I).im| := by simp [abs_of_nonneg ht0]
                  _ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := Complex.abs_im_le_norm _)
        _ = Real.log T := by rw [integral_inv_of_pos (by norm_num) (by linarith), div_one]
    linarith
  have heven : ∫ t in (-T)..(0 : ℝ), ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ =
      ∫ t in (0 : ℝ)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    have : (σ₀ : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((σ₀ : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_conj]
  have hmT0 : IntervalIntegrable (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) MeasureTheory.volume (-T) 0 :=
    hcont.intervalIntegrable _ _
  have h0T : IntervalIntegrable (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) MeasureTheory.volume 0 T :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hmT0 h0T, heven]
  have h2σ : 2 / σ₀ = 2 * (1 / σ₀) := by ring
  linarith [hpos_int, h2σ]

/-- Generic sum-integral swap along `Re s = c > 1` for any arithmetic sequence `a : ℕ → ℝ`
with `Summable (fun n => if n = 0 then 0 else |a n| * n^(-c))`. -/
private lemma perron_sum_integral_swap_c {a : ℕ → ℝ} {c x T : ℝ}
    (hc : 1 < c) (hx : 0 < x) (hT : 0 < T)
    (hsumm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |a n| * (n : ℝ) ^ (-c))) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (I * ∫ t in (-T)..T, LSeries (fun n => (a n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else (a n : ℂ) * perronKernelC c (x / (n : ℝ)) T := by
  have hc_pos : 0 < c := by linarith
  have hrew : ∀ t : ℝ,
      LSeries (fun n => (a n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        (a n : ℂ) * (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * I)) /
          ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    unfold LSeries
    rw [mul_div_assoc, tsum_mul_right.symm]
    refine tsum_congr fun n => ?_
    by_cases h0 : n = 0
    · simp [LSeries.term, h0]
    · simp only [LSeries.term, h0, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog : (Real.log (x / (n : ℝ)) : ℂ) * s = (Real.log x : ℂ) * s - (Real.log (n : ℝ) : ℂ) * s := by
        rw [Real.log_div hx.ne' hn_pos.ne']; push_cast; ring
      have hnp : ((n : ℕ) : ℂ) ^ s = Complex.exp ((Real.log (n : ℝ) : ℂ) * s) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h0), ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le]
      rw [hlog, Complex.exp_sub, hnp]; ring
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      (a n : ℂ) * (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * I)) /
        ((c : ℂ) + (t : ℂ) * I))
  have hF_bd : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ ≤ if n = 0 then 0 else (x ^ c / c) * (|a n| * (n : ℝ) ^ (-c)) := by
    intro n t; dsimp only [F]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hv := norm_exp_div_vert_le (u := Real.log (x / (n : ℝ))) (c := c) (t := t) hc_pos
        (abs_of_pos hc_pos)
      have hexp : Real.exp (Real.log (x / (n : ℝ)) * c) = x ^ c * (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_def_of_pos (div_pos hx hn_pos), Real.div_rpow hx.le hn_pos.le,
            Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      rw [hexp] at hv
      calc |a n| * ‖_‖ ≤ |a n| * (x ^ c * (n : ℝ) ^ (-c) / c) :=
            mul_le_mul_of_nonneg_left hv (abs_nonneg _)
        _ = (x ^ c / c) * (|a n| * (n : ℝ) ^ (-c)) := by ring
  let μI : Measure ℝ := volume.restrict (Ioc (-T) T)
  have hF_int : ∀ n : ℕ, Integrable (F n) μI := by
    intro n
    by_cases h0 : n = 0
    · have : F n = fun _ => 0 := by ext t; simp [F, h0]
      rw [this]; exact integrable_zero _ _ _
    · refine Integrable.of_bound ?_ ((x ^ c / c) * (|a n| * (n : ℝ) ^ (-c)))
        (Eventually.of_forall fun t => by simpa [h0] using hF_bd n t)
      have hFn : F n = fun t : ℝ => (a n : ℂ) *
          (Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((c : ℂ) + (t : ℂ) * I)) /
            ((c : ℂ) + (t : ℂ) * I)) := by ext t; simp [F, h0]
      rw [hFn]
      exact (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; simp at this; exact hc_pos.ne' this)).aestronglyMeasurable
  have hF_sum : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂μI) := by
    have hvol : (μI Set.univ).toReal = 2 * T := by
      dsimp [μI]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, show T - (-T) = 2 * T by ring,
          ENNReal.toReal_ofReal (by linarith)]
    have hmaj : Summable (fun n : ℕ => (2 * T * (x ^ c / c)) *
        (if n = 0 then (0 : ℝ) else |a n| * (n : ℝ) ^ (-c))) := hsumm.mul_left _
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hmaj
    calc ∫ t, ‖F n t‖ ∂μI
        ≤ ∫ _, (if n = 0 then (0 : ℝ) else (x ^ c / c) * (|a n| * (n : ℝ) ^ (-c))) ∂μI :=
          integral_mono (hF_int n).norm (integrable_const _) (fun t => hF_bd n t)
      _ = (2 * T) * (if n = 0 then (0 : ℝ) else (x ^ c / c) * (|a n| * (n : ℝ) ^ (-c))) := by
          rw [integral_const, smul_eq_mul, Measure.real, hvol]
      _ = (2 * T * (x ^ c / c)) * (if n = 0 then (0 : ℝ) else |a n| * (n : ℝ) ^ (-c)) := by
          split_ifs <;> ring
  have hswap : ∫ t in (-T)..T, (∑' n : ℕ, F n t) = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  simp_rw [hrew]
  change (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, ∑' n : ℕ, F n t) = _
  rw [hswap, ← tsum_mul_left, ← tsum_mul_left]
  congr 1 with n
  by_cases h0 : n = 0
  · simp [F, h0]
  · simp only [F, h0, ↓reduceIte, perronKernelC]
    rw [intervalIntegral.integral_const_mul]; ring

/-- Elementary inequality `u^2 * exp(-c * u) ≤ 2 / c^2` for `u ≥ 0, c > 0`. -/
private lemma sq_mul_exp_neg_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-c * u) ≤ 2 / c ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hu) 3
  have hterm : (c * u) ^ 2 / 2 ≤ Real.exp (c * u) := by
    have : ∑ i ∈ Finset.range 3, (c * u) ^ i / (i.factorial : ℝ) =
        1 + c * u + (c * u) ^ 2 / 2 := by norm_num [Finset.sum_range_succ]
    rw [this] at hsum; nlinarith
  have h1 : Real.exp (-c * u) = (Real.exp (c * u))⁻¹ := by
    rw [show -c * u = -(c * u) by ring, Real.exp_neg]
  rw [h1, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc)]
  nlinarith

/-- Generic `c = 1 + 1/log x`, `T = exp(√(log x))` Perron contour error bound for a function `G`
holomorphic on `1 - 4 c₁ / log(|Im s| + 2) < Re s` with `‖G s‖ ≤ C_G * log(|Im s| + 4)`. -/
private lemma rect_contour_exp_bound {G : ℂ → ℂ} {c₁ C_G : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1 / 16) (hCG : 0 ≤ C_G)
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re})
    (hG_bd : ∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re → ‖G s‖ ≤ C_G * Real.log (|s.im| + 4))
    {x : ℝ} (hx_pos : 0 < x) (hlogx : 1 ≤ Real.log x) :
    let c : ℝ := 1 + 1 / Real.log x
    let T : ℝ := Real.exp (Real.sqrt (Real.log x))
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
      (I * ∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log x : ℂ) * ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))‖ ≤
      10 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
  intro c T
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx
  have hT_ge_e : 2 ≤ T := by
    dsimp [T]
    have h1 := Real.add_one_le_exp (Real.sqrt (Real.log x))
    linarith
  have hT_pos : 0 < T := by linarith
  have hlogT4 : Real.log (T + 4) ≤ 3 * Real.sqrt (Real.log x) := by
    have h1 : T + 4 ≤ 5 * T := by linarith
    have h2 : Real.log (T + 4) ≤ Real.log (5 * T) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) hT_pos.ne', show Real.log T = Real.sqrt (Real.log x) from Real.log_exp _] at h2
    have hlog5 : Real.log 5 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      have hl4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hl2 : Real.log 2 ≤ 0.7 := by
        have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1)
        have h2 : Real.exp (0.7 : ℝ) > 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 5
          norm_num [Finset.sum_range_succ] at this; linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2.le
      linarith
    linarith
  have hlogT4_pos : 0 < Real.log (T + 4) := Real.log_pos (by linarith)
  set σ₀ : ℝ := 1 - c₁ / Real.log (T + 4)
  have hσ₀_ge : 3 / 4 ≤ σ₀ := by
    dsimp [σ₀]
    have h1 : c₁ / Real.log (T + 4) ≤ c₁ := div_le_self hc₁_pos.le (by
      have := Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ T + 4)
      have hl4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9])
    linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hσ₀_lt_c : σ₀ < c := by
    dsimp [σ₀, c]
    have : 0 < c₁ / Real.log (T + 4) := div_pos hc₁_pos hlogT4_pos
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc_le2 : c ≤ 2 := by dsimp [c]; linarith [div_le_one_of_le₀ hlogx (by linarith)]
  have hxc : x ^ c = Real.exp 1 * x := by
    dsimp [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
        mul_one_div, div_self (by linarith : Real.log x ≠ 0), mul_comm]
  have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  let F : ℂ → ℂ := fun s => G s * Complex.exp ((Real.log x : ℂ) * s) / s
  have hrect_zero :
      (∫ σ in σ₀..c, F ((σ : ℂ) + (-T : ℝ) * I)) -
      (∫ σ in σ₀..c, F ((σ : ℂ) + (T : ℝ) * I)) +
      I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) = 0 := by
    have hdiff : DifferentiableOn ℂ F (Set.uIcc ((σ₀ : ℂ) + (-T : ℝ) * I).re ((c : ℂ) + (T : ℝ) * I).re ×ℂ
        Set.uIcc ((σ₀ : ℂ) + (-T : ℝ) * I).im ((c : ℂ) + (T : ℝ) * I).im) := by
      intro s hs
      have hs_re : σ₀ ≤ s.re ∧ s.re ≤ c := by simpa [Set.uIcc_of_le hσ₀_lt_c.le] using hs.1
      have hs_im : -T ≤ s.im ∧ s.im ≤ T := by simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hs.2
      have hopen : IsOpen {w : ℂ | 1 - 4 * c₁ / Real.log (|w.im| + 2) < w.re ∧ w ≠ 0} :=
        (isOpen_dvp_region c₁).inter isClosed_singleton.isOpen_compl
      have hmem : s ∈ {w : ℂ | 1 - 4 * c₁ / Real.log (|w.im| + 2) < w.re ∧ w ≠ 0} := by
        refine ⟨?_, fun h => by subst h; simp at hs_re; linarith⟩
        have him_le : |s.im| + 2 ≤ T + 4 := by linarith [abs_le.mpr hs_im]
        have hlog_cmp : Real.log (|s.im| + 2) ≤ Real.log (T + 4) :=
          Real.log_le_log (by linarith [abs_nonneg s.im]) him_le
        have hlt : c₁ / Real.log (T + 4) < 4 * c₁ / Real.log (|s.im| + 2) := by
          calc c₁ / Real.log (T + 4) < 4 * c₁ / Real.log (T + 4) :=
                div_lt_div_of_pos_right (by linarith [hc₁_pos]) hlogT4_pos
            _ ≤ 4 * c₁ / Real.log (|s.im| + 2) :=
                div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith [abs_nonneg s.im])) hlog_cmp
        linarith
      have hGd : DifferentiableAt ℂ G s :=
        hG_diff.differentiableAt ((isOpen_dvp_region c₁).mem_nhds hmem.1)
      have hFd : DifferentiableAt ℂ F s :=
        (hGd.mul (Complex.differentiableAt_exp.comp s ((differentiableAt_const _).mul differentiableAt_id))).div
          differentiableAt_id hmem.2
      exact hFd.differentiableWithinAt
    simpa [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        ((σ₀ : ℂ) + (-T : ℝ) * I) ((c : ℂ) + (T : ℝ) * I) hdiff
  have hrearr :
      I * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) +
      (∫ σ in σ₀..c, F ((σ : ℂ) + (T : ℝ) * I)) -
      (∫ σ in σ₀..c, F ((σ : ℂ) + (-T : ℝ) * I)) := by
    linear_combination hrect_zero
  have hG_rect : ∀ σ t : ℝ, σ₀ ≤ σ → |t| ≤ T →
      ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_G * Real.log (T + 4) := by
    intro σ t hσ ht
    have hlog_cmp : Real.log (|t| + 4) ≤ Real.log (T + 4) :=
      Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
    have hlo : 1 - c₁ / Real.log (|t| + 4) ≤ σ := by
      have : c₁ / Real.log (T + 4) ≤ c₁ / Real.log (|t| + 4) :=
        div_le_div_of_nonneg_left hc₁_pos.le (Real.log_pos (by linarith [abs_nonneg t])) hlog_cmp
      linarith
    exact (hG_bd ((σ : ℂ) + (t : ℂ) * I) (by simpa using hlo)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hlog_cmp) hCG)
  have hhoriz : ∀ sgn : ℝ, |sgn| = T →
      ‖∫ σ in σ₀..c, F ((σ : ℂ) + (sgn : ℂ) * I)‖ ≤
        6 * C_G * Real.log (T + 4) * x / T := by
    intro sgn hsgn
    calc ‖∫ σ in σ₀..c, F ((σ : ℂ) + (sgn : ℂ) * I)‖
        ≤ (C_G * Real.log (T + 4) * (3 * x / T)) * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => by
            rw [Set.uIoc_of_le hσ₀_lt_c.le] at hσ
            dsimp only [F]; rw [mul_div_assoc, norm_mul]
            have h1 := hG_rect σ sgn hσ.1.le (by rw [hsgn])
            have h2 := norm_exp_div_horiz_le (u := Real.log x) (σ := σ) (c := sgn) hT_pos hsgn
            have h3 : Real.exp (Real.log x * σ) ≤ 3 * x := by
              rw [← Real.rpow_def_of_pos hx_pos]
              have hx_ge1 : 1 ≤ x := by
                have := Real.exp_le_exp.mpr hlogx; rw [Real.exp_log hx_pos] at this
                linarith [Real.add_one_le_exp (1 : ℝ)]
              calc x ^ σ ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx_ge1 hσ.2
                _ = Real.exp 1 * x := hxc
                _ ≤ 3 * x := mul_le_mul_of_nonneg_right he_le3 hx_pos.le
            have h2' : Real.exp (Real.log x * σ) / T ≤ 3 * x / T :=
              div_le_div_of_nonneg_right h3 hT_pos.le
            exact mul_le_mul h1 (h2.trans h2') (norm_nonneg _) (by positivity)
      _ ≤ (C_G * Real.log (T + 4) * (3 * x / T)) * 2 := by
          rw [abs_of_pos (by linarith)]
          have hcs : c - σ₀ ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 6 * C_G * Real.log (T + 4) * x / T := by ring
  have hvert : ‖I * ∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      C_G * Real.log (T + 4) * x ^ σ₀ * (2 / σ₀ + 2 * Real.log T) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpt : ∀ t ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
          (C_G * Real.log (T + 4) * x ^ σ₀) * ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ := by
      intro t ht
      dsimp only [F]; rw [norm_div, norm_mul, Complex.norm_exp]
      have h1 := hG_rect σ₀ t le_rfl (abs_le.mpr ht)
      have hre : ((Real.log x : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * I)).re = Real.log x * σ₀ := by simp
      rw [hre, ← Real.rpow_def_of_pos hx_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hx_pos _).le)
        (inv_nonneg.mpr (norm_nonneg _))
    have hF_cont : ContinuousOn (fun t : ℝ => ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖) (Set.Icc (-T) T) := by
      intro t ht
      have hs_mem : (σ₀ : ℂ) + (t : ℂ) * I ∈
          {w : ℂ | 1 - 4 * c₁ / Real.log (|w.im| + 2) < w.re} := by
        show 1 - 4 * c₁ / Real.log (|((σ₀ : ℂ) + (t : ℂ) * I).im| + 2) <
          ((σ₀ : ℂ) + (t : ℂ) * I).re
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, add_zero]
        have hlt : c₁ / Real.log (T + 4) < 4 * c₁ / Real.log (|t| + 2) := by
          calc c₁ / Real.log (T + 4) < 4 * c₁ / Real.log (T + 4) :=
                div_lt_div_of_pos_right (by linarith) hlogT4_pos
            _ ≤ 4 * c₁ / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_left (by linarith)
                  (Real.log_pos (by linarith [abs_nonneg t]))
                  (Real.log_le_log (by linarith [abs_nonneg t]) (by linarith [abs_le.mpr ht]))
        rw [zero_add]; exact sub_lt_sub_left hlt 1
      have hGd : DifferentiableAt ℂ G ((σ₀ : ℂ) + (t : ℂ) * I) :=
        hG_diff.differentiableAt ((isOpen_dvp_region c₁).mem_nhds hs_mem)
      have hne0 : (σ₀ : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; exact hσ₀_pos.ne' this
      have hFd : DifferentiableAt ℂ F ((σ₀ : ℂ) + (t : ℂ) * I) :=
        (hGd.mul (Complex.differentiableAt_exp.comp _ ((differentiableAt_const _).mul differentiableAt_id))).div
          differentiableAt_id hne0
      have hg_cont : ContinuousAt (fun r : ℝ => (σ₀ : ℂ) + (r : ℂ) * I) t :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (hFd.continuousAt.comp (f := fun r : ℝ => (σ₀ : ℂ) + (r : ℂ) * I) hg_cont).norm.continuousWithinAt
    have hinv_cont : Continuous (fun t : ℝ => ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun t h => by
        rw [norm_eq_zero] at h
        have := congrArg Complex.re h; simp at this; exact hσ₀_pos.ne' this
    calc ‖∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in (-T)..T, ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in (-T)..T, (C_G * Real.log (T + 4) * x ^ σ₀) * ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            (hF_cont.intervalIntegrable_of_Icc (by linarith))
            ((hinv_cont.const_mul _).intervalIntegrable _ _) hpt
      _ = (C_G * Real.log (T + 4) * x ^ σ₀) * ∫ t in (-T)..T, ‖(σ₀ : ℂ) + (t : ℂ) * I‖⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (C_G * Real.log (T + 4) * x ^ σ₀) * (2 / σ₀ + 2 * Real.log T) :=
          mul_le_mul_of_nonneg_left (perron_vert_log_integral_le hσ₀_pos (by linarith)) (by positivity)
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  have hxσ₀ : x ^ σ₀ ≤ x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
    dsimp [σ₀]
    rw [show 1 - c₁ / Real.log (T + 4) = 1 + (-(c₁ / Real.log (T + 4))) by ring,
        Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le
    have hdiv : c₁ / 3 * Real.sqrt (Real.log x) ≤ Real.log x * (c₁ / Real.log (T + 4)) := by
      have hsq : Real.log x = Real.sqrt (Real.log x) * Real.sqrt (Real.log x) :=
        (Real.mul_self_sqrt (by linarith)).symm
      have h1 : c₁ / 3 ≤ Real.sqrt (Real.log x) * (c₁ / Real.log (T + 4)) := by
        rw [← mul_div_assoc, le_div_iff₀ hlogT4_pos]; nlinarith [hlogT4, hc₁_pos]
      calc c₁ / 3 * Real.sqrt (Real.log x)
          ≤ (Real.sqrt (Real.log x) * (c₁ / Real.log (T + 4))) * Real.sqrt (Real.log x) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) * (c₁ / Real.log (T + 4)) := by ring
        _ = Real.log x * (c₁ / Real.log (T + 4)) := by rw [← hsq]
    linarith
  have hvert_simp : C_G * Real.log (T + 4) * x ^ σ₀ * (2 / σ₀ + 2 * Real.log T) ≤
      18 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
    have h2σ : 2 / σ₀ ≤ 4 := by
      rw [div_le_iff₀ hσ₀_pos]; linarith
    have hlogT : Real.log T = Real.sqrt (Real.log x) := Real.log_exp _
    have hfac : 2 / σ₀ + 2 * Real.log T ≤ 6 * Real.sqrt (Real.log x) := by linarith
    have hprod : Real.log (T + 4) * (2 / σ₀ + 2 * Real.log T) ≤ 18 * Real.log x := by
      calc Real.log (T + 4) * (2 / σ₀ + 2 * Real.log T)
          ≤ (3 * Real.sqrt (Real.log x)) * (6 * Real.sqrt (Real.log x)) :=
            mul_le_mul hlogT4 hfac (by linarith [hlogT, show 0 < 2 / σ₀ by positivity]) (by positivity)
        _ = 18 * Real.log x := by rw [show 3 * Real.sqrt (Real.log x) * (6 * Real.sqrt (Real.log x)) =
              18 * (Real.sqrt (Real.log x) ^ 2) by ring, Real.sq_sqrt (by linarith)]
    calc C_G * Real.log (T + 4) * x ^ σ₀ * (2 / σ₀ + 2 * Real.log T)
        = C_G * (Real.log (T + 4) * (2 / σ₀ + 2 * Real.log T)) * x ^ σ₀ := by ring
      _ ≤ C_G * (18 * Real.log x) * (x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod hCG) hxσ₀ (by positivity) (by positivity)
      _ = 18 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by ring
  have hhoriz_simp : 12 * C_G * Real.log (T + 4) * x / T ≤
      36 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
    have hT_inv : T⁻¹ ≤ Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      dsimp [T]; rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hlog_le : Real.log (T + 4) ≤ 3 * Real.log x := by nlinarith [hlogT4, hsq_ge1, Real.sq_sqrt (by linarith : 0 ≤ Real.log x)]
    calc 12 * C_G * Real.log (T + 4) * x / T
        = 12 * C_G * Real.log (T + 4) * x * T⁻¹ := by ring
      _ ≤ 12 * C_G * (3 * Real.log x) * x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hx_pos.le)
            hT_inv (by positivity) (by positivity)
      _ = 36 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by ring
  change ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I))‖ ≤ _
  rw [hrearr, norm_mul, h2pi_norm]
  have htri1 := norm_sub_le
    (I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) + ∫ σ in σ₀..c, F ((σ : ℂ) + (T : ℝ) * I))
    (∫ σ in σ₀..c, F ((σ : ℂ) + (-T : ℝ) * I))
  have htri2 := norm_add_le
    (I * ∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I))
    (∫ σ in σ₀..c, F ((σ : ℂ) + (T : ℝ) * I))
  have hh1 := hhoriz T (abs_of_pos hT_pos)
  have hh2 := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT_pos])
  have hpi_gt3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsum_le : ‖I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) +
      (∫ σ in σ₀..c, F ((σ : ℂ) + (T : ℝ) * I)) -
      (∫ σ in σ₀..c, F ((σ : ℂ) + (-T : ℝ) * I))‖ ≤
      54 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
    have hhh : 6 * C_G * Real.log (T + 4) * x / T + 6 * C_G * Real.log (T + 4) * x / T =
        12 * C_G * Real.log (T + 4) * x / T := by ring
    linarith [htri1, htri2, hh1, hh2, hvert, hvert_simp, hhoriz_simp, hhh]
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (54 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 * 3)⁻¹ * (54 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
    _ ≤ 10 * C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        have : 0 ≤ C_G * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by positivity
        linarith

/-- **Classical unconditional de la Vallée Poussin Mertens bound:**
`∃ C_M c : ℝ, CasuCasu.FareyA11TailCancellation.MertensExpBound C_M c`. -/
theorem exists_mertens_exp_bound :
    ∃ C_M c : ℝ, CasuCasu.FareyA11TailCancellation.MertensExpBound C_M c := by
  obtain ⟨c₁, _, C_inv, _, hc₁_pos, hc₁_le, _, hCinv, _, hzf, _, hinv_bd, _⟩ := dvp_analytic_bounds
  set c : ℝ := c₁ / 6
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set K_big : ℝ := (66 + 10 * C_inv) * (2 / c ^ 2)
  set K_small : ℝ := Real.exp (c * Real.sqrt (Real.log 3))
  set C_M : ℝ := max ((4 / 3) * Real.exp c * K_big) K_small
  refine ⟨C_M, c, le_trans (Real.exp_pos _).le (le_max_right _ _), hc_pos, ?_⟩
  intro y hy
  by_cases hy3 : y < 3
  · have hsum_le : |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ y := by
      calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)|
          ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ y := Nat.floor_le (by linarith)
    have hlog_le : Real.log y ≤ Real.log 3 := Real.log_le_log (by linarith) hy3.le
    have hsq_le : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log 3) := Real.sqrt_le_sqrt hlog_le
    have h1 : (1 : ℝ) ≤ K_small * Real.exp (-c * Real.sqrt (Real.log y)) := by
      dsimp [K_small]; rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ y := hsum_le
      _ ≤ y * (K_small * Real.exp (-c * Real.sqrt (Real.log y))) := le_mul_of_one_le_right (by linarith) h1
      _ = K_small * y * Real.exp (-c * Real.sqrt (Real.log y)) := by ring
      _ ≤ C_M * y * Real.exp (-c * Real.sqrt (Real.log y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
            (Real.exp_pos _).le
  · push Not at hy3
    set N : ℕ := ⌊y⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN1 : 1 ≤ N := by omega
    set x : ℝ := (N : ℝ) + 1 / 2
    have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hx_gt_N : (N : ℝ) < x := by dsimp [x]; linarith
    have hx_le : x ≤ (4 / 3) * y := by dsimp [x]; linarith
    have hx_pos : 0 < x := by linarith
    have hlogx : 1 ≤ Real.log x := by
      have hx_ge : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx_ge
    set c_line : ℝ := 1 + 1 / Real.log x
    have hc1 : 1 < c_line := by dsimp [c_line]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
    have hc2 : c_line ≤ 2 := by dsimp [c_line]; linarith [div_le_one_of_le₀ hlogx (by linarith)]
    set T : ℝ := Real.exp (Real.sqrt (Real.log x))
    have hT_pos : 0 < T := Real.exp_pos _
    have hsumm_mu : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else |((μ n : ℤ) : ℝ)| * (n : ℝ) ^ (-c_line)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (summable_nat_add_one_rpow hc1)
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hmu : |((μ (n + 1) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
      nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (-c_line)]
    have hswap := perron_sum_integral_swap_c (a := fun n => ((μ n : ℤ) : ℝ)) hc1 hx_pos hT_pos hsumm_mu
    have hL_eq : ∀ t : ℝ, LSeries (fun n => ((((μ n : ℤ) : ℝ) : ℂ))) ((c_line : ℂ) + (t : ℂ) * I) =
        invZetaCont ((c_line : ℂ) + (t : ℂ) * I) := fun t => by
      have hcast : (fun n => ((((μ n : ℤ) : ℝ) : ℂ))) = (fun n => ((μ n : ℤ) : ℂ)) := by
        ext n; push_cast; rfl
      rw [hcast]; exact LSeries_moebius_eq_invZetaCont (by simp [hc1])
    simp_rw [hL_eq] at hswap
    have hU_open : IsOpen {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re} := isOpen_dvp_region c₁
    have hcontour := rect_contour_exp_bound (G := invZetaCont) hc₁_pos hc₁_le hCinv
      (invZetaCont_differentiableOn_of_ne_zero hU_open fun s hs hs1 => hzf s (le_of_lt hs) hs1)
      hinv_bd hx_pos hlogx
    have hM_eq : (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) := by
      have hfin : (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          fun n : ℕ => if n ∈ Finset.Icc 1 N then ((μ n : ℤ) : ℂ) else 0 := by
        ext n; by_cases h0 : n = 0
        · simp [h0]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hiff : 1 < x / (n : ℝ) ↔ n ∈ Finset.Icc 1 N := by
            rw [one_lt_div hn_pos, Finset.mem_Icc]
            constructor
            · intro hlt; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
              by_contra hgt; push Not at hgt
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              dsimp [x] at hlt; linarith
            · rintro ⟨_, hle⟩
              have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
              dsimp [x]; linarith
          by_cases hm : n ∈ Finset.Icc 1 N
          · simp [h0, hm, hiff.mpr hm]
          · simp [h0, hm, mt hiff.mp hm]
      rw [hfin, tsum_eq_sum fun n hn => ite_eq_right hn]
      rw [Finset.sum_congr rfl fun n hn => ite_eq_left hn]
      push_cast; rfl
    have hsumm_err : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) := by
      have hmaj := ((summable_nat_add_one_rpow hc1).mul_left (x ^ c_line / (Real.pi * T * Real.log 2)))
      rw [← summable_nat_add_iff (2 * N + 2)]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        ((summable_nat_add_iff (2 * N + 1)).mpr hmaj)
      set n : ℕ := k + (2 * N + 2)
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have hn_gt : 2 * x < (n : ℝ) := by
        have : (2 * N + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * N + 2 ≤ n by omega)
        dsimp [x]; linarith
      have hfar : Real.log 2 ≤ |Real.log (x / (n : ℝ))| :=
        abs_log_ge_log_two_of_far (div_pos hx_pos (by positivity))
          (Or.inl (by rw [div_lt_iff₀ (by positivity)]; linarith))
      rw [Real.div_rpow hx_pos.le (by positivity)]
      have hdiv : (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * |Real.log (x / (n : ℝ))|) ≤
          (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * Real.log 2) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos Real.pi_pos hT_pos) (Real.log_pos (by norm_num)))
          (mul_le_mul_of_nonneg_left hfar (mul_pos Real.pi_pos hT_pos).le)
      refine hdiv.trans_eq ?_
      rw [show k + (2 * N + 1) + 1 = n by omega, Real.rpow_neg (by positivity)]; ring
    have hpt_err : ∀ n : ℕ,
        ‖(if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
         (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))‖ ≤
        if n = 0 then (0 : ℝ) else
          (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|) := by
      intro n; by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, ← mul_sub, norm_mul]
        have hmu : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        have hne1 : x / (n : ℝ) ≠ 1 := by
          intro h; have heq : x = (n : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
          have : (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (N : ℝ) + 1 := by dsimp [x] at heq; constructor <;> linarith
          have : N < n ∧ n < N + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
        calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
          _ = _ := one_mul _
          _ ≤ _ := truncated_perron_kernel_bound_c (by linarith) (div_pos hx_pos (by positivity)) hne1 hT_pos
    have hsum_err_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
        (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
        66 * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter
        (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
      let e : ℕ → ℝ := fun n => if n = 0 then 0 else (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|
      have hfactor : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) =
          (Real.pi * T)⁻¹ * ∑' n : ℕ, e n := by
        rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
        dsimp [e]; split_ifs <;> ring
      have he_summ : Summable e := by
        have := hsumm_err.mul_left (Real.pi * T)
        refine this.congr fun n => ?_
        dsimp [e]; split_ifs
        · simp
        · field_simp [Real.pi_pos.ne', hT_pos.ne']
      have hsplit : ∑' n : ℕ, e n = (∑ n ∈ near, e n) + ∑' n : ℕ, (if n ∈ near then 0 else e n) := by
        have h1 : ∀ n : ℕ, e n = (if n ∈ near then e n else 0) + (if n ∈ near then 0 else e n) :=
          fun n => by split_ifs <;> ring
        have hs1 : Summable (fun n : ℕ => if n ∈ near then e n else 0) :=
          summable_of_ne_finset_zero (s := near) fun n hn => ite_eq_right hn
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          he_summ.of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity)
            (fun n => by dsimp [e]; split_ifs <;> first | exact le_rfl | positivity)
        rw [tsum_congr h1, hs1.tsum_add hs2, tsum_eq_sum fun n hn => ite_eq_right hn]
        congr 1; exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      have hnear_bd : ∑ n ∈ near, e n ≤ 96 * x * (1 + Real.log x) := by
        have heq : ∑ n ∈ near, e n = ∑ n ∈ near, (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))| :=
          Finset.sum_congr rfl fun n hn => by
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            exact ite_eq_right (by omega)
        rw [heq]; exact perron_near_sum_log_le hN1 hc1 hc2
      have hfar_bd : ∑' n : ℕ, (if n ∈ near then 0 else e n) ≤ 5 * x * (1 + Real.log x) := by
        have hmaj : Summable (fun n : ℕ =>
            (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line))) := by
          refine Summable.mul_left _ ?_
          rw [← summable_nat_add_iff 1]
          exact (summable_nat_add_one_rpow hc1).congr fun n => by simp
        have hle_pt : ∀ n : ℕ, (if n ∈ near then 0 else e n) ≤
            (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) := by
          intro n; by_cases h0 : n = 0
          · simp [e, h0]
          · by_cases hm : n ∈ near
            · simp [hm]; positivity
            · simp only [hm, ↓reduceIte, e, h0]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hfar_c : x / (n : ℝ) < 1 / 2 ∨ 2 < x / (n : ℝ) := by
                by_contra h; push Not at h
                apply hm; refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, ?_⟩, ?_, ?_⟩
                · have hle_2x : (n : ℝ) ≤ 2 * x := by
                    have := (le_div_iff₀ hn_pos).mp h.1; linarith
                  have : (n : ℝ) ≤ (2 * N + 1 : ℝ) := by dsimp [x] at hle_2x; linarith
                  exact_mod_cast this
                · exact (div_le_iff₀ hn_pos).mp h.2 |> fun h' => by linarith
                · exact (le_div_iff₀ hn_pos).mp h.1 |> fun h' => by linarith
              have hl2 := abs_log_ge_log_two_of_far (div_pos hx_pos hn_pos) hfar_c
              rw [Real.div_rpow hx_pos.le hn_pos.le]
              calc (x ^ c_line / (n : ℝ) ^ c_line) / |Real.log (x / (n : ℝ))|
                  ≤ (x ^ c_line / (n : ℝ) ^ c_line) / Real.log 2 :=
                    div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hl2
                _ = (x ^ c_line / Real.log 2) * (n : ℝ) ^ (-c_line) := by
                    rw [Real.rpow_neg hn_pos.le]; ring
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          hmaj.of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity) hle_pt
        have hzeta_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) ≤ 1 + Real.log x := by
          have hs_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) := by
            rw [← summable_nat_add_iff 1]
            exact (summable_nat_add_one_rpow hc1).congr fun n => by simp
          rw [hs_z.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
          have hs1 : ∑' n : ℕ, (if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-c_line)) =
              ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-c_line) := tsum_congr fun n => by simp
          rw [hs1, (summable_nat_add_one_rpow hc1).tsum_eq_zero_add]
          have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-c_line) = 1 := by norm_num
          rw [h1]
          have h2 := tsum_nat_add_two_rpow_le hc1
          have hsub : 1 / (c_line - 1) = Real.log x := by dsimp [c_line]; field_simp [(by linarith : Real.log x ≠ 0)]; ring
          linarith
        have hxc : x ^ c_line ≤ 3 * x := by
          dsimp [c_line]
          rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
              mul_one_div, div_self (by linarith : Real.log x ≠ 0)]
          nlinarith [Real.exp_one_lt_d9]
        have hlog2_gt : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        calc ∑' n : ℕ, (if n ∈ near then 0 else e n)
            ≤ ∑' n : ℕ, (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) :=
              hs2.tsum_le_tsum hle_pt hmaj
          _ = (x ^ c_line / Real.log 2) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c_line)) :=
              tsum_mul_left
          _ ≤ (3 * x / 0.6) * (1 + Real.log x) :=
              mul_le_mul (div_le_div₀ (by positivity) hxc (by norm_num) hlog2_gt.le) hzeta_le
                (tsum_nonneg fun n => by split_ifs <;> positivity) (by positivity)
          _ = 5 * x * (1 + Real.log x) := by ring
      have htot : ∑' n : ℕ, e n ≤ 202 * x * Real.log x := by
        rw [hsplit]; nlinarith
      have hT_inv : T⁻¹ ≤ Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        dsimp [T]; rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
      rw [hfactor]
      have hpi_gt : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      calc (Real.pi * T)⁻¹ * ∑' n : ℕ, e n
          = Real.pi⁻¹ * (∑' n : ℕ, e n) * T⁻¹ := by ring
        _ ≤ (3.1 : ℝ)⁻¹ * (202 * x * Real.log x) * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
            refine mul_le_mul ?_ hT_inv (by positivity) (by positivity)
            exact mul_le_mul (inv_anti₀ (by norm_num) hpi_gt.le) htot
              (tsum_nonneg fun n => by dsimp [e]; split_ifs <;> positivity) (by positivity)
        _ ≤ 66 * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
            nlinarith [show (0 : ℝ) ≤ x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) by positivity]
    have hM_norm : |∑ m ∈ Finset.Icc 1 N, (μ m : ℝ)| ≤
        (66 + 10 * C_inv) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      have hcast : |∑ m ∈ Finset.Icc 1 N, (μ m : ℝ)| = ‖(∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have hdiff_s :
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          ∑' n : ℕ, ((if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))) := by
        have hs_m : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) := by
          refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
          by_cases h0 : n = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have hnot : ¬(1 < x / (n : ℝ)) := by
              rw [one_lt_div (by positivity : (0 : ℝ) < (n : ℝ))]; intro hlt
              apply hn; rw [Finset.mem_Icc]; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
              by_contra hgt; push Not at hgt
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              dsimp [x] at hlt; linarith
            simp [hnot]
        have hs_diff : Summable (fun n : ℕ =>
            (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))) :=
          Summable.of_norm_bounded hsumm_err hpt_err
        exact (((hs_diff.add hs_m).congr fun n => sub_add_cancel _ _).tsum_sub hs_m).symm
      have herr_norm :
          ‖(∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)‖ ≤
          66 * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        rw [hM_eq, hdiff_s]
        calc _ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm (hsumm_err.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_err)
          _ ≤ ∑' n : ℕ, _ := (hsumm_err.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_err).tsum_le_tsum hpt_err hsumm_err
          _ ≤ _ := hsum_err_le
      have htri := norm_le_norm_sub_add
        (∑ m ∈ Finset.Icc 1 N, (μ m : ℝ) : ℂ)
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T)
      rw [norm_sub_rev] at htri
      have hP_bd : ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T‖ ≤
          10 * C_inv * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        have hsw : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * ∫ t in (-T)..T, invZetaCont ((c_line : ℂ) + (t : ℂ) * I) *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) =
            ∑' n : ℕ, if n = 0 then (0 : ℂ) else ((μ n : ℤ) : ℂ) * perronKernelC c_line (x / (n : ℝ)) T := by
          simpa using hswap
        rw [← hsw]; exact hcontour
      linarith
    have habsorb : Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) ≤
        (2 / c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hsq : Real.log x = Real.sqrt (Real.log x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hexp_sp : Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) =
          Real.exp (-c * Real.sqrt (Real.log x)) * Real.exp (-c * Real.sqrt (Real.log x)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      rw [hexp_sp]
      nth_rw 1 [hsq]
      rw [← mul_assoc]
      have hsq_bd := sq_mul_exp_neg_le hc_pos (Real.sqrt_nonneg (Real.log x))
      exact mul_le_mul_of_nonneg_right hsq_bd (Real.exp_pos _).le
    have hmono_x : x * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        (4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
      have hlog_gap : Real.log y ≤ Real.log x + 1 := by
        have hy_le : y ≤ 2 * x := by
          have := Nat.lt_floor_add_one y; dsimp [x, N]; linarith
        calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy_le
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 1 + Real.log x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = Real.log x + 1 := by ring
      have hsqrt_gap : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log x) + 1 := by
        have h1 : Real.log y ≤ (Real.sqrt (Real.log x) + 1) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by linarith)]; linarith [Real.sqrt_nonneg (Real.log x)]
        calc Real.sqrt (Real.log y) ≤ Real.sqrt ((Real.sqrt (Real.log x) + 1) ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt (Real.log x) + 1 := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (Real.log x)])
      have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp c * Real.exp (-c * Real.sqrt (Real.log y)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc x * Real.exp (-c * Real.sqrt (Real.log x))
          ≤ ((4 / 3) * y) * (Real.exp c * Real.exp (-c * Real.sqrt (Real.log y))) :=
            mul_le_mul hx_le hexp_le (Real.exp_pos _).le (by linarith)
        _ = (4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y)) := by ring
    calc |∑ m ∈ Finset.Icc 1 N, (μ m : ℝ)|
        ≤ (66 + 10 * C_inv) * x * (Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) := by linarith
      _ ≤ (66 + 10 * C_inv) * x * ((2 / c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = K_big * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by dsimp [K_big]; ring
      _ ≤ K_big * ((4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y))) :=
          mul_le_mul_of_nonneg_left hmono_x (by dsimp [K_big]; positivity)
      _ = ((4 / 3) * Real.exp c * K_big) * y * Real.exp (-c * Real.sqrt (Real.log y)) := by ring
      _ ≤ C_M * y * Real.exp (-c * Real.sqrt (Real.log y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (Real.exp_pos _).le

/-- **Unconditional reduced cutoff decomposition** (eliminates `MertensExpBound` from
`CasuCasu.FareyA11TailCancellation.elemT_reduced_cutoff_decomp`). -/
theorem elemT_reduced_cutoff_uncond :
    ∃ C_M c : ℝ, 0 ≤ C_M ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a < c / 2 →
      ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
        let KX := ⌊Real.sqrt X * Real.exp (-a * Real.sqrt (Real.log X))⌋₊
        |RH.A11.Dirichlet.elemT X -
            ∑ k ∈ Finset.Icc 1 KX, ((μ k : ℝ) / (k : ℝ) ^ 2) * CasuCasu.FareyA11Transfer.elemTf (X / (k : ℝ))| ≤
          8 * (16 * C_M + 2) / Real.sqrt X := by
  obtain ⟨C_M, c, hM⟩ := exists_mertens_exp_bound
  exact ⟨C_M, c, hM.1, hM.2.1, fun a ha0 hac =>
    CasuCasu.FareyA11TailCancellation.elemT_reduced_cutoff_decomp hM ha0 hac⟩

/-! ## Section 6: Unconditional `B → ∞` Mertens Energy Limit (closing `PAPER_ONLY` #5) -/

/-- `x ↦ exp(-2 c √(log x)) / x` is integrable on `Ioi H` for every `H > 0` and `c > 0`. -/
private lemma integrableOn_exp_neg_sqrt_log_div {H c : ℝ} (hH : 0 < H) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-2 * c * Real.sqrt (Real.log x)) / x) (Ioi H) := by
  set A : ℝ := max H (Real.exp 1)
  have hA_ge_e : Real.exp 1 ≤ A := le_max_right _ _
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA_ge_e
  have hHA : H ≤ A := le_max_left _ _
  have hsplit : Ioi H = Set.Ioc H A ∪ Ioi A := (Set.Ioc_union_Ioi_eq_Ioi hHA).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => Real.exp (-2 * c * Real.sqrt (Real.log x)) / x)
        (Set.Icc H A) :=
      (Real.continuous_exp.continuousOn.comp
        (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.comp
          (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le hH hx.1).ne')
          (fun _ _ => Set.mem_univ _)))
        (fun _ _ => Set.mem_univ _)).div continuousOn_id fun x hx => (lt_of_lt_of_le hH hx.1).ne'
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have hlog_int : IntegrableOn (fun x : ℝ => (x * Real.log x ^ 2)⁻¹) (Ioi A) := by
      have hderiv : ∀ x ∈ Set.Ioi A,
          HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hA_pos hx
        have hlog_ge1 : 1 ≤ Real.log x := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (hA_ge_e.trans (le_of_lt hx))
        have h1 := ((Real.hasDerivAt_log hx_pos.ne').inv (by linarith)).neg
        convert h1 using 1; field_simp [hx_pos.ne', (by linarith : Real.log x ≠ 0)]
      have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
      have hpos_f : ∀ x ∈ Set.Ioi A, 0 ≤ (x * Real.log x ^ 2)⁻¹ := fun x hx => by
        have hx_pos : 0 < x := lt_trans hA_pos hx
        have : 1 ≤ Real.log x := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (hA_ge_e.trans hx.le)
        positivity
      have hA_d : HasDerivWithinAt (fun t : ℝ => -(Real.log t)⁻¹) ((A * Real.log A ^ 2)⁻¹) (Set.Ici A) A := by
        have hlog_ge1 : 1 ≤ Real.log A := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log A := Real.log_le_log (Real.exp_pos 1) hA_ge_e
        have h1 := (((Real.hasDerivAt_log hA_pos.ne').inv (by linarith)).neg).hasDerivWithinAt (s := Set.Ici A)
        convert h1 using 1; field_simp [hA_pos.ne', (by linarith : Real.log A ≠ 0)]
      exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hA_d.continuousWithinAt hderiv hpos_f hlim
    refine (hlog_int.const_mul ((2 / c ^ 2) ^ 2)).mono' ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul
        (Real.continuous_sqrt.measurable.comp Real.measurable_log))).div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans hA_pos hx
      have hlog_ge1 : 1 ≤ Real.log x := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (hA_ge_e.trans hx.le)
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hx_pos)]
      have hexp_le : Real.exp (-2 * c * Real.sqrt (Real.log x)) ≤
          (2 / c ^ 2) ^ 2 / Real.log x ^ 2 := by
        have h1 := sq_mul_exp_neg_le (c := c) (u := Real.sqrt (Real.log x)) hc (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by linarith)] at h1
        have hsq2 : (Real.log x * Real.exp (-c * Real.sqrt (Real.log x))) ^ 2 ≤ (2 / c ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have hpow : (Real.log x * Real.exp (-c * Real.sqrt (Real.log x))) ^ 2 =
            Real.log x ^ 2 * Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [hpow] at hsq2
        exact (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr (by linarith)
      calc Real.exp (-2 * c * Real.sqrt (Real.log x)) / x
          ≤ ((2 / c ^ 2) ^ 2 / Real.log x ^ 2) / x := div_le_div_of_nonneg_right hexp_le hx_pos.le
        _ = (2 / c ^ 2) ^ 2 * (x * Real.log x ^ 2)⁻¹ := by ring

/-- **Unconditional `B → ∞` Mertens energy limit** (eliminates the Mertens hypothesis from
`CasuCasu.MertensTailEnergy.mertens_energy_tendsto_of_power_bound`, closing `PAPER_ONLY` #5!). -/
theorem mertens_energy_tendsto_uncond (H : ℕ) (hH : 1 ≤ H) :
    Tendsto (fun N : ℕ => CasuCasu.EnergyCore.finiteMertensEnergy H N) atTop
      (nhds (2 * ∫ x in Ioi (H : ℝ), (∑ k ∈ Finset.Ioc H ⌊x⌋₊, (μ k : ℝ)) ^ 2 / x ^ 3)) := by
  obtain ⟨C_M, c₀, hCM, hc₀, hM₀⟩ := exists_mertens_exp_bound
  set c : ℝ := min c₀ 1
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hM : ∀ y : ℝ, 1 ≤ y →
      |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ C_M * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
    intro y hy
    refine (hM₀ y hy).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [min_le_left c₀ 1, Real.sqrt_nonneg (Real.log y)]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  set A : ℝ := max (H : ℝ) (Real.exp 1)
  have hA_ge_e : Real.exp 1 ≤ A := le_max_right _ _
  have hHA : (H : ℝ) ≤ A := le_max_left _ _
  set K_e : ℝ := max C_M 3
  let F : ℕ → ℝ → ℝ := fun N x => (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 / x ^ 3
  let f : ℝ → ℝ := fun x => (∑ k ∈ Finset.Ioc H ⌊x⌋₊, (μ k : ℝ)) ^ 2 / x ^ 3
  let bound : ℝ → ℝ := fun x =>
    if x ≤ A then (2 * A) ^ 2 / (H : ℝ) ^ 3
    else (4 * K_e ^ 2) * (Real.exp (-2 * c * Real.sqrt (Real.log x)) / x)
  have hbound_int : IntegrableOn bound (Ioi (H : ℝ)) := by
    rw [show Ioi (H : ℝ) = Set.Ioc (H : ℝ) A ∪ Ioi A from (Set.Ioc_union_Ioi_eq_Ioi hHA).symm]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.congr_fun
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 * A) ^ 2 / (H : ℝ) ^ 3))
        (fun x hx => by simp [bound, hx.2]) measurableSet_Ioc
    · refine IntegrableOn.congr_fun
        ((integrableOn_exp_neg_sqrt_log_div (lt_of_lt_of_le hH_pos hHA) hc).const_mul (4 * K_e ^ 2))
        (fun x hx => by dsimp only [bound]; rw [ite_eq_right (not_le.mpr hx)]) measurableSet_Ioi
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioi (H : ℝ))) := by
    intro N
    refine Measurable.aestronglyMeasurable ?_
    refine (Measurable.pow_const ?_ 2).div (measurable_id.pow_const 3)
    have : (fun x : ℝ => ∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) =
        fun x : ℝ => ∑ k ∈ Finset.Ioc H (H + N), (if (k : ℝ) ≤ x then (μ k : ℝ) else 0) := by
      funext x; rw [← Finset.sum_filter]; congr 1; ext k
      simp only [Finset.mem_Ioc, Finset.mem_filter, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by
          by_contra hx; push Not at hx
          have := Nat.floor_eq_zero.mpr (by linarith : x < 1)
          omega))⟩
      · rintro ⟨⟨h1, h3⟩, hle⟩; exact ⟨h1, Nat.le_floor hle, h3⟩
    rw [this]
    exact Finset.measurable_sum _ fun k _ => measurable_const.ite measurableSet_Ici measurable_const
  have hF_bound : ∀ N, ∀ᵐ x ∂(volume.restrict (Ioi (H : ℝ))), ‖F N x‖ ≤ bound x := by
    intro N; filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans hH_pos hx
    have hx_ge1 : 1 ≤ x := le_trans (by exact_mod_cast hH) hx.le
    have hfl_ge : H ≤ ⌊x⌋₊ := Nat.le_floor hx.le
    have hm_le : min ⌊x⌋₊ (H + N) ≤ ⌊x⌋₊ := min_le_left _ _
    have hm_ge : H ≤ min ⌊x⌋₊ (H + N) := le_min hfl_ge (by omega)
    have hsub : ∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ) =
        (∑ k ∈ Finset.Icc 1 (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) - (∑ k ∈ Finset.Icc 1 H, (μ k : ℝ)) := by
      have hu : Finset.Icc 1 H ∪ Finset.Ioc H (min ⌊x⌋₊ (H + N)) = Finset.Icc 1 (min ⌊x⌋₊ (H + N)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 1 H) (Finset.Ioc H (min ⌊x⌋₊ (H + N))) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have := Finset.sum_union hd (f := fun k => (μ k : ℝ)); rw [hu] at this; linarith
    rw [Real.norm_eq_abs]; dsimp only [F, bound]
    rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hx_pos 3)]
    by_cases hxA : x ≤ A
    · rw [ite_eq_left hxA]
      have htriv : ∀ m : ℕ, |∑ k ∈ Finset.Icc 1 m, (μ k : ℝ)| ≤ (m : ℝ) := fun m => by
        calc |∑ k ∈ Finset.Icc 1 m, (μ k : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 m, |(μ k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          _ = (m : ℝ) := by simp [Nat.card_Icc]
      have habs : |∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)| ≤ 2 * A := by
        rw [hsub]
        have htri := abs_sub (∑ k ∈ Finset.Icc 1 (min ⌊x⌋₊ (H + N)), (μ k : ℝ))
          (∑ k ∈ Finset.Icc 1 H, (μ k : ℝ))
        have h1 : ((min ⌊x⌋₊ (H + N) : ℕ) : ℝ) ≤ A :=
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le hx_pos.le)).trans hxA
        linarith [htriv (min ⌊x⌋₊ (H + N)), htriv H]
      have hsq : (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 ≤ (2 * A) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
      exact div_le_div₀ (by positivity) hsq (pow_pos hH_pos 3) (pow_le_pow_left₀ hH_pos.le hx.le 3)
    · rw [ite_eq_right hxA]; push Not at hxA
      have hlogx_ge1 : 1 ≤ Real.log x := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (hA_ge_e.trans hxA.le)
      have hM_le_x : ∀ y : ℝ, 1 ≤ y → y ≤ x →
          |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ K_e * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        intro y hy1 hyx
        by_cases hye : Real.exp 1 ≤ y
        · have hlogy_ge1 : 1 ≤ Real.log y := by
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) hye
          have hmono : y * Real.exp (-c * Real.sqrt (Real.log y)) ≤
              x * Real.exp (-c * Real.sqrt (Real.log x)) := by
            rw [show y = Real.exp (Real.log y) from (Real.exp_log (by linarith)).symm,
                show x = Real.exp (Real.log x) from (Real.exp_log hx_pos).symm,
                ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            set u : ℝ := Real.sqrt (Real.log y)
            set v : ℝ := Real.sqrt (Real.log x)
            have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr hlogy_ge1
            have huv : u ≤ v := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hyx)
            have hly : Real.log y = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
            have hlx : Real.log x = v ^ 2 := (Real.sq_sqrt (by linarith)).symm
            have hfac : (v ^ 2 - c * v) - (u ^ 2 - c * u) = (v - u) * (v + u - c) := by ring
            have hnn : 0 ≤ (v - u) * (v + u - c) := mul_nonneg (by linarith) (by linarith)
            have hstep : Real.log y - c * u ≤ Real.log x - c * v := by linarith [hly, hlx, hfac, hnn]
            rw [Real.log_exp, Real.log_exp]
            change Real.log y + -c * u ≤ Real.log x + -c * v
            linarith [hstep]
          calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)|
              ≤ C_M * (y * Real.exp (-c * Real.sqrt (Real.log y))) := (hM y hy1).trans_eq (by ring)
            _ ≤ K_e * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
                mul_le_mul (le_max_left _ _) hmono (by positivity) (by positivity)
            _ = K_e * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
        · push Not at hye
          have htriv : |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ 3 := by
            calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)|
                ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
              _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Icc]
              _ ≤ y := Nat.floor_le (by linarith)
              _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h1_le : (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
            have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
              nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log x), Real.sqrt_nonneg (Real.log x)]
            calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
              _ ≤ Real.exp (Real.log x - c * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (by nlinarith)
              _ = x * Real.exp (-c * Real.sqrt (Real.log x)) := by
                  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx_pos]; ring_nf
          calc |∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (μ m : ℝ)| ≤ 3 * 1 := by linarith
            _ ≤ K_e * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
                mul_le_mul (le_max_right _ _) h1_le (by norm_num) (by positivity)
            _ = K_e * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
      have habs : |∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)| ≤
          2 * K_e * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        rw [hsub]
        have h1 := hM_le_x ((min ⌊x⌋₊ (H + N) : ℕ) : ℝ) (by exact_mod_cast le_trans hH hm_ge)
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le hx_pos.le))
        rw [Nat.floor_natCast] at h1
        have h2 := hM_le_x (H : ℝ) (by exact_mod_cast hH) hx.le
        rw [Nat.floor_natCast] at h2
        linarith [abs_sub (∑ k ∈ Finset.Icc 1 (min ⌊x⌋₊ (H + N)), (μ k : ℝ))
          (∑ k ∈ Finset.Icc 1 H, (μ k : ℝ))]
      have hsq : (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 ≤
          (2 * K_e * x * Real.exp (-c * Real.sqrt (Real.log x))) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
      calc (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 / x ^ 3
          ≤ (2 * K_e * x * Real.exp (-c * Real.sqrt (Real.log x))) ^ 2 / x ^ 3 :=
            div_le_div_of_nonneg_right hsq (pow_pos hx_pos 3).le
        _ = 4 * K_e ^ 2 * (Real.exp (-2 * c * Real.sqrt (Real.log x)) / x) := by
            have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ^ 2 = Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rw [mul_pow, mul_pow, hexp]; field_simp [hx_pos.ne']; ring
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi (H : ℝ))), Tendsto (fun N => F N x) atTop (nhds (f x)) := by
    filter_upwards with x
    refine tendsto_atTop_of_eventually_const (i₀ := ⌊x⌋₊) fun N hN => ?_
    dsimp only [F, f]; rw [min_eq_left (by omega : ⌊x⌋₊ ≤ H + N)]
  have hdom := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  refine (hdom.const_mul 2).congr fun N => ?_
  exact (CasuCasu.MertensTailEnergy.finiteMertensEnergy_eq_integral H N hH).symm

/-! ## Section 7: Unconditional de la Vallée Poussin `ψ(x)` & Prime Interval Lower Bound -/

set_option maxHeartbeats 800000 in
/-- **Classical unconditional de la Vallée Poussin Chebyshev `ψ` asymptotic:**
`|∑_{1 ≤ n ≤ x} Λ(n) - x| ≤ C_ψ * x * exp(-c_ψ * √(log x))` for all `x ≥ 1`. -/
theorem psi_dvp_bound :
    ∃ C_ψ c_ψ : ℝ, 0 ≤ C_ψ ∧ 0 < c_ψ ∧ ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n - y| ≤ C_ψ * y * Real.exp (-c_ψ * Real.sqrt (Real.log y)) := by
  obtain ⟨c₁, _, _, C_sub, hc₁_pos, hc₁_le, _, _, hCsub, hzf, _, _, hsub_bd⟩ := dvp_analytic_bounds
  obtain ⟨C_p, hCp, hpole⟩ := exists_real_logDeriv_pole_const
  set c : ℝ := c₁ / 6
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set K_big : ℝ := (380 * (1 + C_p) + 10 * C_sub + 3) * (2 / c ^ 2)
  set K_small : ℝ := Real.exp (c * Real.sqrt (Real.log 3)) * (3 * Real.log 3 + 3)
  set C_ψ : ℝ := max ((4 / 3) * Real.exp c * K_big + 1) K_small
  refine ⟨C_ψ, c, le_trans (by positivity) (le_max_right _ _), hc_pos, ?_⟩
  intro y hy
  by_cases hy3 : y < 3
  · have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n ≤ 3 * Real.log 3 := by
      calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n
          ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log (n : ℝ) :=
            Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt_le_log
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log 3 :=
            Finset.sum_le_sum fun n hn => Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
              (by exact_mod_cast ((Finset.mem_Icc.mp hn).2 |> fun h =>
                (Nat.cast_le.mpr h).trans ((Nat.floor_le (by linarith)).trans hy3.le)))
        _ = (⌊y⌋₊ : ℝ) * Real.log 3 := by simp [Nat.card_Icc]
        _ ≤ 3 * Real.log 3 := mul_le_mul_of_nonneg_right
            ((Nat.floor_le (by linarith)).trans hy3.le) (Real.log_nonneg (by norm_num))
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have htri : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n - y| ≤ 3 * Real.log 3 + 3 := by
      rw [abs_le]; constructor <;> linarith
    have h1 : (1 : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log 3)) * Real.exp (-c * Real.sqrt (Real.log y)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hy3.le)])
    calc |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n - y| ≤ 3 * Real.log 3 + 3 := htri
      _ ≤ (3 * Real.log 3 + 3) * (Real.exp (c * Real.sqrt (Real.log 3)) *
            Real.exp (-c * Real.sqrt (Real.log y))) := le_mul_of_one_le_right (by positivity) h1
      _ = K_small * 1 * Real.exp (-c * Real.sqrt (Real.log y)) := by dsimp [K_small]; ring
      _ ≤ C_ψ * y * Real.exp (-c * Real.sqrt (Real.log y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hy (by norm_num)
            (le_trans (by positivity) (le_max_right _ _))) (Real.exp_pos _).le
  · push Not at hy3
    set N : ℕ := ⌊y⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN1 : 1 ≤ N := by omega
    set x : ℝ := (N : ℝ) + 1 / 2
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hx_le : x ≤ (4 / 3) * y := by have := Nat.floor_le (by linarith : 0 ≤ y); dsimp [x]; linarith
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hlogx : 1 ≤ Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by dsimp [x]; linarith [Real.exp_one_lt_d9])
    set c_line : ℝ := 1 + 1 / Real.log x
    have hc1 : 1 < c_line := by dsimp [c_line]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
    have hc2 : c_line ≤ 2 := by dsimp [c_line]; linarith [div_le_one_of_le₀ hlogx (by linarith)]
    set T : ℝ := Real.exp (Real.sqrt (Real.log x))
    have hT_pos : 0 < T := Real.exp_pos _
    have hsumm_vm : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else |Λ n| * (n : ℝ) ^ (-c_line)) := by
      have hre : 1 < ((c_line : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simp [hc1]
      refine (summable_vonMangoldt_term_norm hre).congr fun n => ?_
      by_cases h0 : n = 0
      · simp [LSeries.term, h0]
      · simp only [LSeries.term, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
        have : ((c_line : ℂ) + ((0 : ℝ) : ℂ) * I).re = c_line := by simp
        rw [this, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    have hswap := perron_sum_integral_swap_c (a := fun n => Λ n) hc1 hx_pos hT_pos hsumm_vm
    have hL_eq : ∀ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c_line : ℂ) + (t : ℂ) * I) =
        logDerivZetaSubPole ((c_line : ℂ) + (t : ℂ) * I) +
          (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ := fun t => by
      have hre : 1 < ((c_line : ℂ) + (t : ℂ) * I).re := by simp [hc1]
      have hne1 : (c_line : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
          logDerivZetaSubPole_eq (by linarith) hne1 (riemannZeta_ne_zero_of_one_le_re hre.le)]
      ring
    -- Pole integral: (1/(2πi)) ∫_{c-iT}^{c+iT} x^s / (s(s-1)) ds = x + O(x/T)
    have hpole_int :
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ∫ t in (-T)..T, (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) -
          (x : ℂ)‖ ≤ 3 * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      have hpf : ∀ t : ℝ, (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ *
          Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I) =
          (x : ℂ) * (Complex.exp ((Real.log x : ℂ) * (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) /
            (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
          Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I) := by
        intro t
        set s : ℂ := (c_line : ℂ) + (t : ℂ) * I
        have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
        have hs1 : s - 1 ≠ 0 := fun h => by
          have := congrArg Complex.re (sub_eq_zero.mp h); simp [s] at this; linarith
        have hsub : ((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I = s - 1 := by dsimp [s]; push_cast; ring
        have hexp : (x : ℂ) * Complex.exp ((Real.log x : ℂ) * (s - 1)) =
            Complex.exp ((Real.log x : ℂ) * s) := by
          rw [mul_sub, mul_one, Complex.exp_sub,
              show Complex.exp (Real.log x : ℂ) = (x : ℂ) by
                rw [← Complex.ofReal_exp, Real.exp_log hx_pos]]
          have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
          field_simp [hx0]
        rw [hsub, mul_div_assoc', hexp]
        field_simp [hs0, hs1]; ring
      have hc1_pos : 0 < c_line - 1 := by linarith
      have hcont1 : Continuous (fun t : ℝ =>
          Complex.exp ((Real.log x : ℂ) * (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) /
            (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; simp at this; exact hc1_pos.ne' this
      have hcont2 : Continuous (fun t : ℝ =>
          Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; simp at this; linarith
      simp_rw [hpf]
      rw [intervalIntegral.integral_sub ((hcont1.const_mul _).intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
      have hrew' : (2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ((x : ℂ) * (∫ t in (-T)..T,
              Complex.exp ((Real.log x : ℂ) * (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) /
                (((c_line - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
            ∫ t in (-T)..T,
              Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) /
                ((c_line : ℂ) + (t : ℂ) * I))) - (x : ℂ) =
          (x : ℂ) * (perronKernelC (c_line - 1) x T - 1) - perronKernelC c_line x T := by
        unfold perronKernelC; ring
      rw [hrew']
      have hx_gt1 : 1 < x := by dsimp [x]; linarith
      have hk1 := truncated_perron_kernel_bound_c hc1_pos hx_pos hx_gt1.ne' hT_pos
      rw [ite_eq_left hx_gt1, abs_of_pos (by linarith : 0 < Real.log x)] at hk1
      have hk2 := truncated_perron_kernel_bound_c (by linarith : 0 < c_line) hx_pos hx_gt1.ne' hT_pos
      rw [ite_eq_left hx_gt1, abs_of_pos (by linarith : 0 < Real.log x)] at hk2
      have hxc1 : x ^ (c_line - 1) = Real.exp 1 := by
        dsimp [c_line]; rw [add_sub_cancel_left, Real.rpow_def_of_pos hx_pos,
          mul_one_div, div_self (by linarith : Real.log x ≠ 0)]
      have hxc2 : x ^ c_line = Real.exp 1 * x := by
        dsimp [c_line]; rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
          mul_one_div, div_self (by linarith : Real.log x ≠ 0), mul_comm]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hT_inv : T⁻¹ ≤ Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        dsimp [T]; rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x), hc₁_le])
      have hb1 : ‖(x : ℂ) * (perronKernelC (c_line - 1) x T - 1)‖ ≤
          x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        calc x * ‖perronKernelC (c_line - 1) x T - 1‖
            ≤ x * (Real.exp 1 / (Real.pi * T * Real.log x)) :=
              mul_le_mul_of_nonneg_left (hxc1 ▸ hk1) hx_pos.le
          _ ≤ x * (3 / (3 * T * 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) he3 (by positivity)
                (by
                  have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
                  have h1 := mul_le_mul_of_nonneg_right hpi3 hT_pos.le
                  have h2 := mul_le_mul_of_nonneg_left hlogx (mul_pos Real.pi_pos hT_pos).le
                  linarith)) hx_pos.le
          _ = x * T⁻¹ := by ring
          _ ≤ x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
              nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-(c₁ / 3) * Real.sqrt (Real.log x))).le]
      have hb2 : ‖perronKernelC c_line x T - 1‖ ≤
          x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        have h1 : x ^ c_line / (Real.pi * T * Real.log x) ≤
            x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
          rw [hxc2]
          calc Real.exp 1 * x / (Real.pi * T * Real.log x)
              ≤ (3 * x) / (3 * T * 1) := div_le_div₀ (by positivity) (by nlinarith) (by positivity)
                (by
                  have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
                  have h1 := mul_le_mul_of_nonneg_right hpi3 hT_pos.le
                  have h2 := mul_le_mul_of_nonneg_left hlogx (mul_pos Real.pi_pos hT_pos).le
                  linarith)
            _ = x * T⁻¹ := by ring
            _ ≤ x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
                nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-(c₁ / 3) * Real.sqrt (Real.log x))).le]
        exact hk2.trans h1
      have h1_abs : (1 : ℝ) ≤ x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log x), Real.sqrt_nonneg (Real.log x)]
        have hc3_le1 : c₁ / 3 ≤ 1 := by linarith
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (Real.log x - (c₁ / 3) * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx_pos]; ring_nf
          _ ≤ x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
              nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-(c₁ / 3) * Real.sqrt (Real.log x))).le]
      have hrew2 : (x : ℂ) * (perronKernelC (c_line - 1) x T - 1) - perronKernelC c_line x T =
          (x : ℂ) * (perronKernelC (c_line - 1) x T - 1) - (perronKernelC c_line x T - 1) - 1 := by ring
      rw [hrew2]
      have ht1 := norm_sub_le ((x : ℂ) * (perronKernelC (c_line - 1) x T - 1) - (perronKernelC c_line x T - 1)) 1
      have ht2 := norm_sub_le ((x : ℂ) * (perronKernelC (c_line - 1) x T - 1)) (perronKernelC c_line x T - 1)
      rw [norm_one] at ht1
      linarith
    have hU_open : IsOpen {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re} := isOpen_dvp_region c₁
    have hsub_int := rect_contour_exp_bound (G := logDerivZetaSubPole) hc₁_pos hc₁_le hCsub
      (logDerivZetaSubPole_differentiableOn_of_ne_zero hU_open
        (fun _ hs => dvp_region_re_pos hc₁_le hs)
        (fun s hs hs1 => hzf s (le_of_lt hs) hs1))
      hsub_bd hx_pos hlogx
    -- Combine swap, pole, sub, and Perron truncation error
    have hsplit_int :
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ∫ t in (-T)..T, LSeries (fun n => (Λ n : ℂ)) ((c_line : ℂ) + (t : ℂ) * I) *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) =
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ∫ t in (-T)..T, logDerivZetaSubPole ((c_line : ℂ) + (t : ℂ) * I) *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (I * ∫ t in (-T)..T, (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I)) := by
      simp_rw [hL_eq, add_mul, add_div]
      have hc1_int : IntervalIntegrable (fun t : ℝ =>
          logDerivZetaSubPole ((c_line : ℂ) + (t : ℂ) * I) *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I))
          volume (-T) T := by
        refine (Continuous.intervalIntegrable ?_ _ _)
        refine ((continuous_iff_continuousAt.mpr fun t => ?_).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h => by
            have := congrArg Complex.re h; simp at this; linarith
        have hmem : (c_line : ℂ) + (t : ℂ) * I ∈ {s : ℂ | 1 - 4 * c₁ / Real.log (|s.im| + 2) < s.re} := by
          simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add, Complex.add_im,
            Complex.mul_im]
          have : 0 < 4 * c₁ / Real.log (|t| + 2) :=
            div_pos (by linarith [hc₁_pos]) (Real.log_pos (by linarith [abs_nonneg t]))
          linarith [hc1]
        have hre_pos_U : ∀ s ∈ {w : ℂ | 1 - 4 * c₁ / Real.log (|w.im| + 2) < w.re}, 0 < s.re :=
          fun _ hs => dvp_region_re_pos hc₁_le hs
        have hld_d := logDerivZetaSubPole_differentiableOn_of_ne_zero hU_open hre_pos_U
          (fun s hs hs1 => hzf s (le_of_lt hs) hs1)
        have hcomp_c : ContinuousAt (fun r : ℝ => (c_line : ℂ) + (r : ℂ) * I) t :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact (hld_d.differentiableAt (hU_open.mem_nhds hmem)).continuousAt.comp
          (f := fun r : ℝ => (c_line : ℂ) + (r : ℂ) * I) hcomp_c
      have hc2_int : IntervalIntegrable (fun t : ℝ =>
          (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ *
            Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I))
          volume (-T) T := by
        refine (Continuous.intervalIntegrable ?_ _ _)
        have hc_aff : Continuous (fun r : ℝ => (c_line : ℂ) + (r : ℂ) * I) := by fun_prop
        have hc_sub : Continuous (fun r : ℝ => ((c_line : ℂ) + (r : ℂ) * I) - 1) := by fun_prop
        have hc_exp : Continuous (fun r : ℝ => Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (r : ℂ) * I))) := by fun_prop
        exact ((hc_sub.inv₀ fun r h => by
            have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith).mul hc_exp).div hc_aff
          fun r h => by have := congrArg Complex.re h; simp at this; linarith
      rw [intervalIntegral.integral_add hc1_int hc2_int]; ring
    have hψ_eq : (∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) := by
      have hfin : (fun n : ℕ => if n = 0 then (0 : ℂ) else
          (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          fun n : ℕ => if n ∈ Finset.Icc 1 N then (Λ n : ℂ) else 0 := by
        ext n; by_cases h0 : n = 0
        · simp [h0]
        · have hiff : 1 < x / (n : ℝ) ↔ n ∈ Finset.Icc 1 N := by
            rw [one_lt_div (by positivity : (0 : ℝ) < (n : ℝ)), Finset.mem_Icc]
            constructor
            · intro hlt; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
              by_contra hgt; push Not at hgt
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              dsimp [x] at hlt; linarith
            · rintro ⟨_, hle⟩
              have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
              dsimp [x]; linarith
          by_cases hm : n ∈ Finset.Icc 1 N
          · simp [h0, hm, hiff.mpr hm]
          · simp [h0, hm, mt hiff.mp hm]
      rw [hfin, tsum_eq_sum fun n hn => ite_eq_right hn, Finset.sum_congr rfl fun n hn => ite_eq_left hn]
    have hpt_err : ∀ n : ℕ,
        ‖(if n = 0 then (0 : ℂ) else (Λ n : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
         (if n = 0 then (0 : ℂ) else (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))‖ ≤
        if n = 0 then (0 : ℝ) else
          Λ n * (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|) := by
      intro n; by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hne1 : x / (n : ℝ) ≠ 1 := by
          intro h; have heq : x = (n : ℝ) := (div_eq_one_iff_eq (by positivity)).mp h
          have : (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (N : ℝ) + 1 := by dsimp [x] at heq; constructor <;> linarith
          have : N < n ∧ n < N + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
        calc Λ n * ‖_‖ ≤ Λ n * ((x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) :=
              mul_le_mul_of_nonneg_left
                (truncated_perron_kernel_bound_c (by linarith) (div_pos hx_pos (by positivity)) hne1 hT_pos)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = _ := by ring
    have hsumm_err : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) := by
      rw [← summable_nat_add_iff (2 * N + 2)]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (((summable_nat_add_iff (2 * N + 2)).mpr hsumm_vm).mul_left (x ^ c_line / (Real.pi * T * Real.log 2)))
      set n : ℕ := k + (2 * N + 2)
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_gt : 2 * x < (n : ℝ) := by
        have : (2 * N + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * N + 2 ≤ n by omega)
        dsimp [x]; linarith
      have hfar : Real.log 2 ≤ |Real.log (x / (n : ℝ))| :=
        abs_log_ge_log_two_of_far (div_pos hx_pos (by positivity))
          (Or.inl (by rw [div_lt_iff₀ (by positivity)]; linarith))
      rw [Real.div_rpow hx_pos.le (by positivity)]
      calc Λ n * (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * |Real.log (x / (n : ℝ))|)
          ≤ Λ n * (x ^ c_line / (n : ℝ) ^ c_line) / (Real.pi * T * Real.log 2) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos Real.pi_pos hT_pos) (Real.log_pos (by norm_num)))
              (mul_le_mul_of_nonneg_left hfar (mul_pos Real.pi_pos hT_pos).le)
        _ = (x ^ c_line / (Real.pi * T * Real.log 2)) * (Λ n * (n : ℝ) ^ (-c_line)) := by
            rw [Real.rpow_neg (by positivity)]; ring
    have hsum_err_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
        Λ n * (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
        380 * (1 + C_p) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter
        (fun n => x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x)
      let e : ℕ → ℝ := fun n => if n = 0 then 0 else Λ n * (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|
      have hfactor : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          Λ n * (x / (n : ℝ)) ^ c_line / (Real.pi * T * |Real.log (x / (n : ℝ))|)) =
          (Real.pi * T)⁻¹ * ∑' n : ℕ, e n := by
        rw [← tsum_mul_left]; refine tsum_congr fun n => ?_; dsimp [e]; split_ifs <;> ring
      have he_summ : Summable e := (hsumm_err.mul_left (Real.pi * T)).congr fun n => by
        dsimp [e]; split_ifs
        · simp
        · field_simp [Real.pi_pos.ne', hT_pos.ne']
      have hsplit : ∑' n : ℕ, e n = (∑ n ∈ near, e n) + ∑' n : ℕ, (if n ∈ near then 0 else e n) := by
        have h1 : ∀ n : ℕ, e n = (if n ∈ near then e n else 0) + (if n ∈ near then 0 else e n) :=
          fun n => by split_ifs <;> ring
        have hs1 : Summable (fun n : ℕ => if n ∈ near then e n else 0) :=
          summable_of_ne_finset_zero (s := near) fun n hn => ite_eq_right hn
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          he_summ.of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity)
            (fun n => by dsimp [e]; split_ifs <;> first | exact le_rfl | positivity)
        rw [tsum_congr h1, hs1.tsum_add hs2, tsum_eq_sum fun n hn => ite_eq_right hn]
        congr 1; exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      have hnear_bd : ∑ n ∈ near, e n ≤ 384 * x * Real.log x ^ 2 := by
        have hpt : ∀ n ∈ near, e n ≤ (2 * Real.log x) * ((x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|) := by
          intro n hn
          have hn_mem := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem.1).1
          dsimp [e]; rw [ite_eq_right (by omega)]
          have hlam : Λ n ≤ 2 * Real.log x := by
            calc Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hn_mem.2.2
              _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
              _ ≤ 2 * Real.log x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc Λ n * (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|
              = Λ n * ((x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|) := by ring
            _ ≤ (2 * Real.log x) * ((x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))|) :=
                mul_le_mul_of_nonneg_right hlam (by positivity)
        calc ∑ n ∈ near, e n
            ≤ (2 * Real.log x) * ∑ n ∈ near, (x / (n : ℝ)) ^ c_line / |Real.log (x / (n : ℝ))| := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
          _ ≤ (2 * Real.log x) * (96 * x * (1 + Real.log x)) :=
              mul_le_mul_of_nonneg_left (perron_near_sum_log_le hN1 hc1 hc2) (by positivity)
          _ ≤ 384 * x * Real.log x ^ 2 := by
            have h1 : 1 + Real.log x ≤ 2 * Real.log x := by linarith
            nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 96 * x), hlogx, hx_pos]
      have hfar_bd : ∑' n : ℕ, (if n ∈ near then 0 else e n) ≤ 5 * (1 + C_p) * x * Real.log x := by
        have hle_pt : ∀ n : ℕ, (if n ∈ near then 0 else e n) ≤
            (x ^ c_line / Real.log 2) * (if n = 0 then (0 : ℝ) else |Λ n| * (n : ℝ) ^ (-c_line)) := by
          intro n; by_cases h0 : n = 0
          · simp [e, h0]
          · by_cases hm : n ∈ near
            · simp [hm]; positivity
            · simp only [hm, ↓reduceIte, e, h0, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              have hfar_c : x / (n : ℝ) < 1 / 2 ∨ 2 < x / (n : ℝ) := by
                by_contra h; push Not at h
                apply hm; refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, ?_⟩, ?_, ?_⟩
                · have hle_2x : (n : ℝ) ≤ 2 * x := by have := (le_div_iff₀ hn_pos).mp h.1; linarith
                  exact_mod_cast (by dsimp [x] at hle_2x; linarith : (n : ℝ) ≤ (2 * N + 1 : ℝ))
                · exact (div_le_iff₀ hn_pos).mp h.2 |> fun h' => by linarith
                · exact (le_div_iff₀ hn_pos).mp h.1 |> fun h' => by linarith
              have hl2 := abs_log_ge_log_two_of_far (div_pos hx_pos hn_pos) hfar_c
              rw [Real.div_rpow hx_pos.le hn_pos.le]
              calc Λ n * (x ^ c_line / (n : ℝ) ^ c_line) / |Real.log (x / (n : ℝ))|
                  ≤ Λ n * (x ^ c_line / (n : ℝ) ^ c_line) / Real.log 2 :=
                    div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hl2
                _ = (x ^ c_line / Real.log 2) * (Λ n * (n : ℝ) ^ (-c_line)) := by
                    rw [Real.rpow_neg hn_pos.le]; ring
        have hs2 : Summable (fun n : ℕ => if n ∈ near then 0 else e n) :=
          (hsumm_vm.mul_left _).of_nonneg_of_le (fun n => by dsimp [e]; split_ifs <;> positivity) hle_pt
        have hvm_sum : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else |Λ n| * (n : ℝ) ^ (-c_line)) ≤
            (1 + C_p) * Real.log x := by
          have heq := neg_re_logDeriv_eq_tsum (σ := c_line) (t := 0) hc1
          simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at heq
          have heq' : (∑' n : ℕ, if n = 0 then (0 : ℝ) else |Λ n| * (n : ℝ) ^ (-c_line)) =
              (-deriv riemannZeta (c_line : ℂ) / riemannZeta (c_line : ℂ)).re := by
            rw [heq]; exact tsum_congr fun n => by
              split_ifs <;> simp [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          rw [heq']
          have hp := hpole c_line hc1 hc2
          have hsub : 1 / (c_line - 1) = Real.log x := by dsimp [c_line]; field_simp [(by linarith : Real.log x ≠ 0)]; ring
          rw [hsub] at hp; nlinarith [hlogx, hCp]
        have hxc : x ^ c_line ≤ 3 * x := by
          dsimp [c_line]; rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
            mul_one_div, div_self (by linarith : Real.log x ≠ 0)]
          nlinarith [Real.exp_one_lt_d9]
        have hlog2_gt : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        calc ∑' n : ℕ, (if n ∈ near then 0 else e n)
            ≤ (x ^ c_line / Real.log 2) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else |Λ n| * (n : ℝ) ^ (-c_line)) := by
              rw [← tsum_mul_left]; exact hs2.tsum_le_tsum hle_pt (hsumm_vm.mul_left _)
          _ ≤ (3 * x / 0.6) * ((1 + C_p) * Real.log x) :=
              mul_le_mul (div_le_div₀ (by positivity) hxc (by norm_num) hlog2_gt.le) hvm_sum
                (tsum_nonneg fun n => by split_ifs <;> positivity) (by positivity)
          _ = 5 * (1 + C_p) * x * Real.log x := by ring
      have htot : ∑' n : ℕ, e n ≤ 389 * (1 + C_p) * x * Real.log x ^ 2 := by
        rw [hsplit]
        have hfb' : 5 * (1 + C_p) * x * Real.log x ≤ 5 * (1 + C_p) * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hlogx]) (by positivity)
        have h389 : 384 * x * Real.log x ^ 2 + 5 * (1 + C_p) * x * Real.log x ^ 2 ≤ 389 * (1 + C_p) * x * Real.log x ^ 2 := by
          have hnn : 0 ≤ C_p * (x * Real.log x ^ 2) := mul_nonneg hCp (mul_nonneg hx_pos.le (sq_nonneg _))
          linarith
        linarith [hnear_bd, hfar_bd, hfb', h389]
      -- Absorb extra log x into exp(-√(log x))
      have hlogx_T : Real.log x * T⁻¹ ≤ 3 * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        dsimp [T]
        have h1 : Real.exp (-Real.sqrt (Real.log x)) =
            Real.exp (-(1 - c₁ / 3) * Real.sqrt (Real.log x)) *
            Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(Real.sqrt (Real.log x))) = (Real.exp (Real.sqrt (Real.log x)))⁻¹ :=
          Real.exp_neg _
        rw [← h2, h1, ← mul_assoc]
        have h3 := sq_mul_exp_neg_le (c := 1 - c₁ / 3) (u := Real.sqrt (Real.log x))
          (by linarith) (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by linarith)] at h3
        have h4 : 2 / (1 - c₁ / 3) ^ 2 ≤ 3 := by
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
        exact mul_le_mul_of_nonneg_right (h3.trans (by linarith)) (Real.exp_pos _).le
      rw [hfactor]
      have hpi_gt : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      calc (Real.pi * T)⁻¹ * ∑' n : ℕ, e n
          = Real.pi⁻¹ * (∑' n : ℕ, e n) * T⁻¹ := by ring
        _ ≤ (3.1 : ℝ)⁻¹ * (389 * (1 + C_p) * x * Real.log x ^ 2) * T⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (inv_anti₀ (by norm_num) hpi_gt.le) htot
              (tsum_nonneg fun n => by dsimp [e]; split_ifs <;> positivity) (by positivity)
        _ = ((3.1 : ℝ)⁻¹ * 389) * (1 + C_p) * x * Real.log x * (Real.log x * T⁻¹) := by ring
        _ ≤ ((3.1 : ℝ)⁻¹ * 389) * (1 + C_p) * x * Real.log x *
              (3 * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left hlogx_T (by positivity)
        _ ≤ 380 * (1 + C_p) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
            nlinarith [show (0 : ℝ) ≤ (1 + C_p) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) by positivity]
    have hψ_norm : |∑ n ∈ Finset.Icc 1 N, Λ n - x| ≤
        (380 * (1 + C_p) + 10 * C_sub + 3) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
      have hcast : |∑ n ∈ Finset.Icc 1 N, Λ n - x| = ‖(∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) - (x : ℂ)‖ := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have hdiff_s :
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else (Λ n : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
          (∑' n : ℕ, if n = 0 then (0 : ℂ) else (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) =
          ∑' n : ℕ, ((if n = 0 then (0 : ℂ) else (Λ n : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (if n = 0 then (0 : ℂ) else (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0))) := by
        have hs_m : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            (Λ n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) := by
          refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
          by_cases h0 : n = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have hnot : ¬(1 < x / (n : ℝ)) := by
              rw [one_lt_div (by positivity : (0 : ℝ) < (n : ℝ))]; intro hlt
              apply hn; rw [Finset.mem_Icc]; refine ⟨Nat.pos_of_ne_zero h0, ?_⟩
              by_contra hgt; push Not at hgt
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              dsimp [x] at hlt; linarith
            simp [hnot]
        have hs_diff := Summable.of_norm_bounded hsumm_err hpt_err
        exact (((hs_diff.add hs_m).congr fun n => sub_add_cancel _ _).tsum_sub hs_m).symm
      have herr_norm :
          ‖(∑' n : ℕ, if n = 0 then (0 : ℂ) else (Λ n : ℂ) * perronKernelC c_line (x / (n : ℝ)) T) -
            (∑ n ∈ Finset.Icc 1 N, Λ n : ℂ)‖ ≤
          380 * (1 + C_p) * x * Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) := by
        rw [hψ_eq, hdiff_s]
        calc _ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm (hsumm_err.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_err)
          _ ≤ ∑' n : ℕ, _ := (hsumm_err.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_err).tsum_le_tsum hpt_err hsumm_err
          _ ≤ _ := hsum_err_le
      set P_sum : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else (Λ n : ℂ) * perronKernelC c_line (x / (n : ℝ)) T
      set I_sub : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * ∫ t in (-T)..T, logDerivZetaSubPole ((c_line : ℂ) + (t : ℂ) * I) *
          Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I))
      set I_pole : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * ∫ t in (-T)..T, (((c_line : ℂ) + (t : ℂ) * I) - 1)⁻¹ *
          Complex.exp ((Real.log x : ℂ) * ((c_line : ℂ) + (t : ℂ) * I)) / ((c_line : ℂ) + (t : ℂ) * I))
      have hP_eq : P_sum = I_sub + I_pole := hswap.symm.trans hsplit_int
      have hrew_ψ : (∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) - (x : ℂ) =
          ((∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) - P_sum) + I_sub + (I_pole - (x : ℂ)) := by
        rw [hP_eq]; ring
      rw [hrew_ψ]
      have ht1 := norm_add_le (((∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) - P_sum) + I_sub) (I_pole - (x : ℂ))
      have ht2 := norm_add_le ((∑ n ∈ Finset.Icc 1 N, Λ n : ℂ) - P_sum) I_sub
      rw [norm_sub_rev] at ht2
      linarith
    have habsorb : Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) ≤
        (2 / c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hsq : Real.log x = Real.sqrt (Real.log x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hexp_sp : Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x)) =
          Real.exp (-c * Real.sqrt (Real.log x)) * Real.exp (-c * Real.sqrt (Real.log x)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      rw [hexp_sp]
      nth_rw 1 [hsq]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sq_mul_exp_neg_le hc_pos (Real.sqrt_nonneg (Real.log x))) (Real.exp_pos _).le
    have hmono_x : x * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        (4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
      have hlog_gap : Real.log y ≤ Real.log x + 1 := by
        have hy_le : y ≤ 2 * x := by
          have := Nat.lt_floor_add_one y; dsimp [x, N]; linarith
        calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy_le
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 1 + Real.log x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = Real.log x + 1 := by ring
      have hsqrt_gap : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log x) + 1 := by
        have h1 : Real.log y ≤ (Real.sqrt (Real.log x) + 1) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by linarith)]; linarith [Real.sqrt_nonneg (Real.log x)]
        calc Real.sqrt (Real.log y) ≤ Real.sqrt ((Real.sqrt (Real.log x) + 1) ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt (Real.log x) + 1 := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (Real.log x)])
      have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp c * Real.exp (-c * Real.sqrt (Real.log y)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc x * Real.exp (-c * Real.sqrt (Real.log x))
          ≤ ((4 / 3) * y) * (Real.exp c * Real.exp (-c * Real.sqrt (Real.log y))) :=
            mul_le_mul hx_le hexp_le (Real.exp_pos _).le (by linarith)
        _ = (4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y)) := by ring
    have hψ_y : |∑ n ∈ Finset.Icc 1 N, Λ n - y| ≤ |∑ n ∈ Finset.Icc 1 N, Λ n - x| + 1 := by
      have hxy : |x - y| ≤ 1 := by
        have hfl1 := Nat.floor_le (by linarith : 0 ≤ y)
        have hfl2 := Nat.lt_floor_add_one y
        exact abs_le.mpr ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have := abs_add_le (∑ n ∈ Finset.Icc 1 N, Λ n - x) (x - y)
      rw [sub_add_sub_cancel] at this; linarith
    have h1_le : (1 : ℝ) ≤ y * Real.exp (-c * Real.sqrt (Real.log y)) := by
      have hsq : Real.sqrt (Real.log y) ≤ Real.log y := by
        have h1 : 1 ≤ Real.log y := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log y), Real.sqrt_nonneg (Real.log y)]
      have hc_le1 : c ≤ 1 := by dsimp [c]; linarith
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (Real.log y - c * Real.sqrt (Real.log y)) := Real.exp_le_exp.mpr (by nlinarith [hc_le1, hsq, Real.sqrt_nonneg (Real.log y)])
        _ = y * Real.exp (-c * Real.sqrt (Real.log y)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]; ring_nf
    calc |∑ n ∈ Finset.Icc 1 N, Λ n - y|
        ≤ (380 * (1 + C_p) + 10 * C_sub + 3) * x * (Real.log x * Real.exp (-(c₁ / 3) * Real.sqrt (Real.log x))) + 1 := by
          linarith
      _ ≤ (380 * (1 + C_p) + 10 * C_sub + 3) * x * ((2 / c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x))) + 1 := by
          linarith [mul_le_mul_of_nonneg_left habsorb (by positivity : 0 ≤ (380 * (1 + C_p) + 10 * C_sub + 3) * x)]
      _ = K_big * (x * Real.exp (-c * Real.sqrt (Real.log x))) + 1 := by dsimp [K_big]; ring
      _ ≤ K_big * ((4 / 3) * Real.exp c * y * Real.exp (-c * Real.sqrt (Real.log y))) +
            y * Real.exp (-c * Real.sqrt (Real.log y)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmono_x (by dsimp [K_big]; positivity)) h1_le
      _ = ((4 / 3) * Real.exp c * K_big + 1) * y * Real.exp (-c * Real.sqrt (Real.log y)) := by ring
      _ ≤ C_ψ * y * Real.exp (-c * Real.sqrt (Real.log y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (Real.exp_pos _).le

/-- **Unconditional prime-in-interval lower bound from DVP `ψ(x)` (PNT ingredient for `PAPER_ONLY` #4):**
For all sufficiently large `H`, `#{p prime : 5H/6 < p ≤ 7H/8} ≥ (1/96) * H / Real.log H`. -/
theorem chebyshev_prime_interval_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ H0 : ℕ, 2 ≤ H0 ∧ ∀ H : ℕ, H0 ≤ H →
      c * (H : ℝ) / Real.log (H : ℝ) ≤
        (((Finset.Ioc (5 * H / 6) (7 * H / 8)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨C_ψ, c_ψ, hCψ, hcψ, hψ⟩ := psi_dvp_bound
  have herr_ev : ∀ᶠ x : ℝ in Filter.atTop,
      C_ψ * Real.exp (-c_ψ * Real.sqrt (Real.log x)) ≤ 1 / 192 := by
    have htend : Tendsto (fun x : ℝ => C_ψ * Real.exp (-c_ψ * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -c_ψ * Real.sqrt (Real.log x)) atTop atBot := by
        have hpos := Filter.Tendsto.const_mul_atTop hcψ (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
        simpa [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hpos
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_ψ
    exact htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 192))
  have hpp_ev : ∀ᶠ H : ℝ in Filter.atTop, Real.sqrt H * Real.log H ^ 2 ≤ H / 96 := by
    have h1 : Tendsto (fun H : ℝ => Real.log H ^ 2 / Real.sqrt H) atTop (𝓝 0) := by
      have hsq : ∀ H : ℝ, 1 ≤ H → Real.log H ^ 2 / Real.sqrt H ≤ (16 * H ^ (1 / 8 : ℝ)) ^ 2 / H ^ (1 / 2 : ℝ) := by
        intro H hH
        have hpos : 0 < H := by linarith
        have hlog : Real.log H ≤ 8 * H ^ (1 / 8 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 8 : ℝ))
          rw [Real.log_rpow hpos] at this; linarith
        rw [Real.sqrt_eq_rpow]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.log_nonneg hH]) (Real.rpow_pos_of_pos hpos _).le
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
        (eventually_atTop.mpr ⟨1, hsq⟩) ?_
      have heq : ∀ᶠ H : ℝ in Filter.atTop,
          (16 * H ^ (1 / 8 : ℝ)) ^ 2 / H ^ (1 / 2 : ℝ) = 256 * H ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
        rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hH.le,
            mul_div_assoc, ← Real.rpow_sub hH]; norm_num
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 256).congr' (heq.mono fun _ h => h.symm)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 96))] with H hH hbd
    have hsq_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
    have := (div_le_iff₀ hsq_pos).mp hbd
    nlinarith [Real.sq_sqrt hH.le]
  have h1_ev : ∀ᶠ H : ℝ in Filter.atTop,
      C_ψ * Real.exp (-c_ψ * Real.sqrt (Real.log (5 * H / 6))) ≤ 1 / 192 :=
    ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 6) tendsto_id).eventually herr_ev).mono
      fun H hH => by rwa [show (5 : ℝ) * H / 6 = (5 / 6 : ℝ) * H by ring]
  have h2_ev : ∀ᶠ H : ℝ in Filter.atTop,
      C_ψ * Real.exp (-c_ψ * Real.sqrt (Real.log (7 * H / 8))) ≤ 1 / 192 :=
    ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 8) tendsto_id).eventually herr_ev).mono
      fun H hH => by rwa [show (7 : ℝ) * H / 8 = (7 / 8 : ℝ) * H by ring]
  have hall := (eventually_ge_atTop (24 : ℝ)).and (h1_ev.and (h2_ev.and hpp_ev))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hall
  refine ⟨1 / 96, by norm_num, max 24 ⌈R⌉₊, le_trans (by norm_num) (le_max_left _ _), fun H hH => ?_⟩
  have hHR : R ≤ (H : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_trans (le_max_right 24 ⌈R⌉₊) hH)
  obtain ⟨hH24, hE1, hE2, hpp⟩ := hR (H : ℝ) hHR
  set a : ℕ := 5 * H / 6
  set b : ℕ := 7 * H / 8
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by
    have : 1 ≤ a := by dsimp [a]; omega
    exact_mod_cast this
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by
    have : 1 ≤ b := by dsimp [b]; omega
    exact_mod_cast this
  have hab : a ≤ b := by dsimp [a, b]; omega
  have ha_le : (a : ℝ) ≤ 5 * (H : ℝ) / 6 := by
    dsimp [a]; have := Nat.div_mul_le_self (5 * H) 6
    have : ((5 * H / 6 * 6 : ℕ) : ℝ) ≤ ((5 * H : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have ha_ge : 5 * (H : ℝ) / 6 - 1 < (a : ℝ) := by
    dsimp [a]
    have := Nat.lt_div_mul_add (a := 5 * H) (b := 6) (by norm_num)
    have : ((5 * H : ℕ) : ℝ) < ((5 * H / 6 * 6 + 6 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hb_le : (b : ℝ) ≤ 7 * (H : ℝ) / 8 := by
    dsimp [b]; have := Nat.div_mul_le_self (7 * H) 8
    have : ((7 * H / 8 * 8 : ℕ) : ℝ) ≤ ((7 * H : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hb_ge : 7 * (H : ℝ) / 8 - 1 < (b : ℝ) := by
    dsimp [b]
    have := Nat.lt_div_mul_add (a := 7 * H) (b := 8) (by norm_num)
    have : ((7 * H : ℕ) : ℝ) < ((7 * H / 8 * 8 + 8 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  -- Use ψ(7H/8) and ψ(5H/6) directly (note ⌊7H/8⌋₊ = b and ⌊5H/6⌋₊ = a!)
  have hfla : ⌊5 * (H : ℝ) / 6⌋₊ = a := by
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨ha_le, by linarith⟩
  have hflb : ⌊7 * (H : ℝ) / 8⌋₊ = b := by
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨hb_le, by linarith⟩
  have hψa := hψ (5 * (H : ℝ) / 6) (by linarith)
  rw [hfla] at hψa
  have hψb := hψ (7 * (H : ℝ) / 8) (by linarith)
  rw [hflb] at hψb
  have hdiff_ψ : ∑ n ∈ Finset.Ioc a b, Λ n =
      (∑ n ∈ Finset.Icc 1 b, Λ n) - (∑ n ∈ Finset.Icc 1 a, Λ n) := by
    have hu : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have := Finset.sum_union hd (f := Λ); rw [hu] at this; linarith
  have hψ_lower : (H : ℝ) / 48 ≤ ∑ n ∈ Finset.Ioc a b, Λ n := by
    rw [hdiff_ψ]
    have h1 := (abs_le.mp hψa).2
    have h2 := (abs_le.mp hψb).1
    nlinarith
  -- Bound higher prime powers in (a, b] by √H * (log H)^2
  have hpp_bd : ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n), Λ n ≤
      Real.sqrt (H : ℝ) * Real.log (H : ℝ) ^ 2 := by
    have hsub : ((Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)) ⊆
        ((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).filter Nat.Prime).biUnion fun p =>
          (Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).image fun k => p ^ k := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnp, hppn⟩
      have hnb : n ≤ H := (Finset.mem_Ioc.mp hnI).2.trans (by dsimp [b]; omega)
      rw [isPrimePow_nat_iff] at hppn
      obtain ⟨p, k, hp, hk, rfl⟩ := hppn
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; simp at hnp; exact hnp hp
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, hp⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, ?_⟩, rfl⟩⟩
      · refine Nat.le_floor ?_
        have hsq : (p : ℝ) ^ 2 ≤ (H : ℝ) := by
          have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          exact_mod_cast this.trans hnb
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      · refine Nat.le_floor ?_
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have h2k : (2 : ℝ) ^ k ≤ (H : ℝ) := by
          have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          exact_mod_cast this.trans hnb
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
          _ ≤ Real.log (H : ℝ) := Real.log_le_log (by positivity) h2k
    have hfilt_eq : ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n), Λ n =
        ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n), Λ n := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n)) IsPrimePow]
      have hzero : ∑ n ∈ ((Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n)).filter (fun n => ¬ IsPrimePow n), Λ n = 0 :=
        Finset.sum_eq_zero fun n hn =>
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2
      rw [hzero, add_zero]; congr 1; ext n; simp [and_assoc]
    rw [hfilt_eq]
    have hlogH_ge : Real.log 2 ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    calc ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n), Λ n
        ≤ ∑ n ∈ ((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).filter Nat.Prime).biUnion (fun p =>
            (Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).image fun k => p ^ k), Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).filter Nat.Prime,
            ∑ n ∈ (Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).image (fun k => p ^ k), Λ n :=
          finset_sum_biUnion_le _ _ _ fun _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊, Λ (p ^ k) :=
          Finset.sum_le_sum fun p _ => Finset.sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).filter Nat.Prime,
            ∑ _k ∈ Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
          have hpp_p : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hpp_p]
      _ ≤ ∑ p ∈ Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊,
            ∑ _k ∈ Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
            Finset.sum_nonneg fun _ _ => Real.log_nonneg (by
              exact_mod_cast (show 1 ≤ p by have := (Finset.mem_Icc.mp hp).1; omega))
      _ ≤ Real.sqrt (H : ℝ) * Real.log (H : ℝ) ^ 2 := by
          have hcard_p : ((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).card : ℝ) ≤ Real.sqrt (H : ℝ) := by
            have := Nat.card_Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊
            have hle : (Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).card ≤ ⌊Real.sqrt (H : ℝ)⌋₊ := by omega
            exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hcard_k : ((Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).card : ℝ) ≤ Real.log (H : ℝ) / Real.log 2 := by
            have := Nat.card_Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊
            have hle : (Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).card ≤ ⌊Real.log (H : ℝ) / Real.log 2⌋₊ := by omega
            exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (Real.log_pos (by norm_num)).le))
          have hlog_p : ∀ p ∈ Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊, Real.log (p : ℝ) ≤ (1 / 2) * Real.log (H : ℝ) := by
            intro p hp
            have hple : (p : ℝ) ≤ Real.sqrt (H : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
            calc Real.log (p : ℝ) ≤ Real.log (Real.sqrt (H : ℝ)) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < p by have := (Finset.mem_Icc.mp hp).1; omega)) hple
              _ = (1 / 2) * Real.log (H : ℝ) := by
                  rw [Real.log_sqrt (by linarith)]; ring
          calc _ ≤ ((Finset.Icc 2 ⌊Real.sqrt (H : ℝ)⌋₊).card : ℝ) *
                (((Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).card : ℝ) * ((1 / 2) * Real.log (H : ℝ))) := by
                refine (Finset.sum_le_sum
                  (g := fun _ => ((Finset.Icc 2 ⌊Real.log (H : ℝ) / Real.log 2⌋₊).card : ℝ) * ((1 / 2) * Real.log (H : ℝ)))
                  fun p hp => ?_).trans_eq ?_
                · refine (Finset.sum_le_sum fun _ _ => hlog_p p hp).trans_eq ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                · rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Real.sqrt (H : ℝ) * ((Real.log (H : ℝ) / Real.log 2) * ((1 / 2) * Real.log (H : ℝ))) := by
                gcongr
            _ ≤ Real.sqrt (H : ℝ) * Real.log (H : ℝ) ^ 2 := by
                have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
                have hfrac : (1 / 2 : ℝ) / Real.log 2 ≤ 1 := (div_le_one (by linarith)).mpr hl2
                have hrew : Real.sqrt (H : ℝ) * ((Real.log (H : ℝ) / Real.log 2) * ((1 / 2) * Real.log (H : ℝ))) =
                    ((1 / 2) / Real.log 2) * (Real.sqrt (H : ℝ) * Real.log (H : ℝ) ^ 2) := by ring
                rw [hrew]; nlinarith [mul_nonneg (Real.sqrt_nonneg (H : ℝ)) (sq_nonneg (Real.log (H : ℝ)))]
  -- Combine to get prime count lower bound
  have hsplit_p : ∑ n ∈ Finset.Ioc a b, Λ n =
      (∑ n ∈ (Finset.Ioc a b).filter Nat.Prime, Λ n) +
      (∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ Nat.Prime n), Λ n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) Nat.Prime Λ).symm
  have hprimes_ge : (H : ℝ) / 96 ≤ ∑ n ∈ (Finset.Ioc a b).filter Nat.Prime, Λ n := by linarith
  have hprimes_le : ∑ n ∈ (Finset.Ioc a b).filter Nat.Prime, Λ n ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (H : ℝ) := by
    calc ∑ n ∈ (Finset.Ioc a b).filter Nat.Prime, Λ n
        ≤ ∑ _n ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (H : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpp_p⟩
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpp_p]
          exact Real.log_le_log (by exact_mod_cast hpp_p.pos)
            (by exact_mod_cast (Finset.mem_Ioc.mp hpI).2.trans (by dsimp [b]; omega))
      _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (H : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlogH_pos]
  linarith

end CasuCasu.ClassicalMertensDVP
