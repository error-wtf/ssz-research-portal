import Mathlib
import BaselSpectralEnergy
import FareyRamanujan

/-!
# SawtoothFareyGram — Scaled Sawtooth Gram Operator, Farey Discrepancy & Jordan B1 Factorization
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585` + `BaselSpectralEnergy` + `FareyRamanujan`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `riemannZeta_two`,
0 Bernoulli polynomials, 0 `sorry`, 0 extra axioms).
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral
set_option autoImplicit false

namespace CasuCasu.SawtoothFareyGram

open CasuCasu.BaselSpectralEnergy
open CasuCasu.FareyRamanujan

/-- Periodic centered sawtooth `ψ(x) = {x} - 1/2`. -/
noncomputable def sawtoothPeriodic (x : ℝ) : ℝ := Int.fract x - 1 / 2

theorem sawtoothPeriodic_periodic : Function.Periodic sawtoothPeriodic 1 := by
  intro x; unfold sawtoothPeriodic; rw [Int.fract_add_one]

theorem sawtoothPeriodic_eq_on_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    sawtoothPeriodic x = x - 1 / 2 := by
  unfold sawtoothPeriodic; rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

theorem sawtoothPeriodic_abs_le (x : ℝ) : |sawtoothPeriodic x| ≤ 1 / 2 := by
  unfold sawtoothPeriodic
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

theorem sawtoothPeriodic_measurable : Measurable sawtoothPeriodic :=
  measurable_fract.sub measurable_const

private theorem sawtoothPeriodic_memLp (d : ℕ) :
    MemLp (fun x : ℝ => (sawtoothPeriodic ((d : ℝ) * x) : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine MemLp.of_bound
    ((Complex.continuous_ofReal.measurable.comp
      (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (1 / 2) ?_
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact sawtoothPeriodic_abs_le _

private theorem norm_exp_neg_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (-2 * ↑π * Complex.I * (r : ℂ))‖ = 1 := by
  have : -2 * ↑π * Complex.I * (r : ℂ) = (((-2 * π * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private theorem intervalIntegrable_exp_sawtooth (d : ℕ) (m : ℤ) :
    IntervalIntegrable (fun x : ℝ =>
      Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (sawtoothPeriodic ((d : ℝ) * x) : ℂ))
      volume 0 1 := by
  have hm : Measurable (fun x : ℝ =>
      Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (sawtoothPeriodic ((d : ℝ) * x) : ℂ)) := by
    have h1 : Continuous (fun x : ℝ => Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ))) := by fun_prop
    exact h1.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)))
  refine (intervalIntegrable_const (c := (1 / 2 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul]
  have h1 : ‖Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
    have := norm_exp_neg_two_pi_I_mul ((m : ℝ) * x)
    convert this using 2; push_cast; ring
  rw [h1, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact sawtoothPeriodic_abs_le _

private theorem integral_split_nat {g : ℝ → ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hInt : ∀ j : ℕ, j < d → IntervalIntegrable g volume ((j : ℝ) / d) (((j + 1 : ℕ) : ℝ) / d)) :
    (∫ x in (0 : ℝ)..1, g x) =
      ∑ j ∈ Finset.range d, ∫ x in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), g x := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / (d : ℝ)) (f := g) (n := d) (fun k hk => hInt k hk)
  rw [show ((0 : ℕ) : ℝ) / (d : ℝ) = 0 by simp, show (d : ℝ) / (d : ℝ) = 1 by field_simp [hd_ne]] at hsum
  exact hsum.symm

/-- Geometric sum over `j = 0..d-1` of `exp(-2π i m j / d)` for integer `m`. -/
private theorem sum_roots_of_unity_int {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    (∑ j ∈ Finset.range d, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (j : ℂ) / (d : ℂ))) =
    if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hshift : (∑ j ∈ Finset.range d, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (j : ℂ) / (d : ℂ))) =
      Complex.exp (2 * ↑π * Complex.I * (m : ℂ) / (d : ℂ)) *
      ∑ k ∈ Finset.Icc 1 d, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (k : ℂ) / (d : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    · intro k hk; exact mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · intro j _; omega
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro j _; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hshift]
  rcases Int.eq_nat_or_neg m with ⟨r, rfl | rfl⟩
  · have hpos := sum_roots_of_unity hd r
    have hconj : (∑ k ∈ Finset.Icc 1 d, Complex.exp (-2 * ↑π * Complex.I * ((r : ℤ) : ℂ) * (k : ℂ) / (d : ℂ))) =
        starRingEnd ℂ (∑ k ∈ Finset.Icc 1 d, Complex.exp (2 * ↑π * Complex.I * (k : ℂ) * (r : ℂ) / (d : ℂ))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_conj]; congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, Int.cast_natCast]
      ring
    rw [hconj, hpos]
    by_cases hdvd : (d : ℤ) ∣ (r : ℤ)
    · have hdvd' : d ∣ r := by exact_mod_cast hdvd
      rw [ite_eq_left hdvd', ite_eq_left hdvd, map_natCast]
      rcases hdvd' with ⟨t, rfl⟩
      have hexp1 : Complex.exp (2 * ↑π * Complex.I * ((d * t : ℕ) : ℂ) / (d : ℂ)) = 1 := by
        rw [show 2 * ↑π * Complex.I * ((d * t : ℕ) : ℂ) / (d : ℂ) = (t : ℂ) * (2 * ↑π * Complex.I) by
          push_cast; field_simp [hd_ne]]
        exact Complex.exp_nat_mul_two_pi_mul_I t
      rw [Int.cast_natCast, hexp1, one_mul]
    · have hdvd' : ¬ d ∣ r := fun h => hdvd (by exact_mod_cast h)
      rw [ite_eq_right hdvd', ite_eq_right hdvd, map_zero, mul_zero]
  · have hpos := sum_roots_of_unity hd r
    have heq : (∑ k ∈ Finset.Icc 1 d, Complex.exp (-2 * ↑π * Complex.I * ((-(r : ℤ) : ℤ) : ℂ) * (k : ℂ) / (d : ℂ))) =
        ∑ k ∈ Finset.Icc 1 d, Complex.exp (2 * ↑π * Complex.I * (k : ℂ) * (r : ℂ) / (d : ℂ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_; congr 1; push_cast; ring
    rw [heq, hpos]
    by_cases hdvd : (d : ℤ) ∣ -(r : ℤ)
    · have hdvd' : d ∣ r := by rw [dvd_neg] at hdvd; exact_mod_cast hdvd
      rw [ite_eq_left hdvd', ite_eq_left hdvd]
      rcases hdvd' with ⟨t, rfl⟩
      have hexp1 : Complex.exp (2 * ↑π * Complex.I * ((-(d * t : ℕ) : ℤ) : ℂ) / (d : ℂ)) = 1 := by
        rw [show 2 * ↑π * Complex.I * ((-(d * t : ℕ) : ℤ) : ℂ) / (d : ℂ) = (-(t : ℤ) : ℂ) * (2 * ↑π * Complex.I) by
          push_cast; field_simp [hd_ne]]
        simpa only [Int.cast_neg, Int.cast_natCast] using Complex.exp_int_mul_two_pi_mul_I (-(t : ℤ))
      rw [hexp1, one_mul]
    · have hdvd' : ¬ d ∣ r := fun h => hdvd (dvd_neg.mpr (by exact_mod_cast h))
      rw [ite_eq_right hdvd', ite_eq_right hdvd, mul_zero]

private theorem fourierCoeffOn_eq_exp_integral (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m =
    ∫ x in (0 : ℝ)..1, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * f x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; ring

/-- Exact Fourier coefficients of `x ↦ ψ(d·x)` on `[0, 1]`, reusing `BaselSpectralEnergy` and
`FareyRamanujan.sum_roots_of_unity`. -/
theorem sawtoothPeriodic_fourierCoeffOn {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun x : ℝ => (sawtoothPeriodic ((d : ℝ) * x) : ℂ)) m =
    if (d : ℤ) ∣ m then
      if m = 0 then 0 else 1 / (-2 * ↑π * Complex.I * ((m / (d : ℤ) : ℤ) : ℂ))
    else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [fourierCoeffOn_eq_exp_integral]
  let φ : ℝ → ℂ := fun x =>
    Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (sawtoothPeriodic ((d : ℝ) * x) : ℂ)
  have hInt_all : IntervalIntegrable φ volume 0 1 := intervalIntegrable_exp_sawtooth d m
  have hsub : ∀ j : ℕ, j < d → IntervalIntegrable φ volume ((j : ℝ) / d) (((j + 1 : ℕ) : ℝ) / d) := by
    intro j hj
    refine hInt_all.mono_set ?_
    rw [Set.uIcc_of_le (by gcongr; exact_mod_cast Nat.le_succ j),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    exact ⟨le_trans (by positivity) hx.1,
           le_trans hx.2 ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : j + 1 ≤ d)))⟩
  rw [show (∫ x in (0 : ℝ)..1, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (sawtoothPeriodic ((d : ℝ) * x) : ℂ)) =
      ∫ x in (0 : ℝ)..1, φ x from rfl, integral_split_nat hd hsub]
  have hpiece : ∀ j ∈ Finset.range d,
      (∫ x in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), φ x) =
      (1 / (d : ℂ)) * Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (j : ℂ) / (d : ℂ)) *
        (∫ u in (0 : ℝ)..1,
          Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) / (d : ℂ) * (u : ℂ)) * ((u - 1 / 2 : ℝ) : ℂ)) := by
    intro j _
    have hcomp := intervalIntegral.integral_comp_mul_add φ (a := (0 : ℝ)) (b := 1)
      (inv_ne_zero hd_ne) ((j : ℝ) / d)
    have ha : (d : ℝ)⁻¹ * 0 + (j : ℝ) / d = (j : ℝ) / d := by ring
    have hb : (d : ℝ)⁻¹ * 1 + (j : ℝ) / d = ((j + 1 : ℕ) : ℝ) / d := by push_cast; field_simp [hd_ne]; ring
    rw [ha, hb, inv_inv] at hcomp
    have hsc : (∫ x in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), φ x) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, φ ((d : ℝ)⁻¹ * u + (j : ℝ) / d) := by
      rw [← Complex.real_smul]
      have h1 : (d : ℝ) • ∫ x in ((j : ℝ) / d)..(((j + 1 : ℕ) : ℝ) / d), φ x =
          ∫ u in (0 : ℝ)..1, φ ((d : ℝ)⁻¹ * u + (j : ℝ) / d) := hcomp.symm
      rw [← h1, smul_smul, show (1 / (d : ℝ)) * (d : ℝ) = 1 by field_simp [hd_ne], one_smul]
    rw [hsc, show ((1 / (d : ℝ) : ℝ) : ℂ) = 1 / (d : ℂ) by push_cast; rfl, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by simp [ae_iff]
    filter_upwards [hne1] with u hu1 hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hult : u < 1 := lt_of_le_of_ne hu.2 hu1
    dsimp only [φ]
    have harg : (d : ℝ) * ((d : ℝ)⁻¹ * u + (j : ℝ) / d) = u + (j : ℝ) := by field_simp [hd_ne]
    rw [harg]
    have hfract : sawtoothPeriodic (u + (j : ℝ)) = u - 1 / 2 := by
      unfold sawtoothPeriodic; rw [Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hu0, hult⟩]
    rw [hfract, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hdC_ne]; ring
  rw [Finset.sum_congr rfl hpiece, ← Finset.sum_mul, ← Finset.mul_sum, sum_roots_of_unity_int hd m]
  by_cases hdvd : (d : ℤ) ∣ m
  · rw [ite_eq_left hdvd, ite_eq_left hdvd]
    rw [show (1 / (d : ℂ)) * (d : ℂ) = 1 by field_simp [hdC_ne], one_mul]
    rcases hdvd with ⟨k, rfl⟩
    have hcast : ((d : ℤ) * k) / (d : ℤ) = k := Int.mul_ediv_cancel_left k (by omega)
    have hcoeff : (∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * ↑π * Complex.I * (((d : ℤ) * k : ℤ) : ℂ) / (d : ℂ) * (u : ℂ)) * ((u - 1 / 2 : ℝ) : ℂ)) =
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC k := by
      rw [fourierCoeffOn_eq_exp_integral]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold sawtoothC; congr 2; push_cast; field_simp [hdC_ne]
    rw [hcoeff]
    by_cases hk : k = 0
    · subst hk; simp [basel_fourierCoeffOn_zero]
    · have hne0 : (d : ℤ) * k ≠ 0 := mul_ne_zero (by omega) hk
      rw [ite_eq_right hne0, hcast, basel_fourierCoeffOn_ne_zero hk]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero, zero_mul]

/-- **Scaled sawtooth Gram identity** (reusing `BaselSpectralEnergy.basel_hasSum_inv_sq`):
`∫₀¹ ψ(dx) ψ(ex) dx = gcd(d,e)² / (12 d e)` for all `d, e ≥ 1`. -/
theorem sawtooth_gram_inner {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    (∫ x in (0 : ℝ)..1, sawtoothPeriodic ((d : ℝ) * x) * sawtoothPeriodic ((e : ℝ) * x)) =
    ((Nat.gcd d e : ℝ) ^ 2) / (12 * (d : ℝ) * (e : ℝ)) := by
  let fd : ℝ → ℂ := fun x => (sawtoothPeriodic ((d : ℝ) * x) : ℂ)
  let fe : ℝ → ℂ := fun x => (sawtoothPeriodic ((e : ℝ) * x) : ℂ)
  have hLd : MemLp fd 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := sawtoothPeriodic_memLp d
  have hLe : MemLp fe 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := sawtoothPeriodic_memLp e
  have hPadd := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (hLd.add hLe)
  have hPsub := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (hLd.sub hLe)
  simp only [sub_zero, inv_one, one_smul] at hPadd hPsub
  have hlin_add : ∀ m : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fd + fe) m =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) fd m + fourierCoeffOn (by norm_num : (0 : ℝ) < 1) fe m := by
    intro m
    rw [fourierCoeffOn_eq_exp_integral, fourierCoeffOn_eq_exp_integral, fourierCoeffOn_eq_exp_integral]
    have hmul : ∀ x : ℝ, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (fd + fe) x =
        Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * fd x +
        Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * fe x := fun x => mul_add _ _ _
    simp_rw [hmul]
    exact intervalIntegral.integral_add (intervalIntegrable_exp_sawtooth d m) (intervalIntegrable_exp_sawtooth e m)
  have hlin_sub : ∀ m : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fd - fe) m =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) fd m - fourierCoeffOn (by norm_num : (0 : ℝ) < 1) fe m := by
    intro m
    rw [fourierCoeffOn_eq_exp_integral, fourierCoeffOn_eq_exp_integral, fourierCoeffOn_eq_exp_integral]
    have hmul : ∀ x : ℝ, Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * (fd - fe) x =
        Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * fd x -
        Complex.exp (-2 * ↑π * Complex.I * (m : ℂ) * (x : ℂ)) * fe x := fun x => mul_sub _ _ _
    simp_rw [hmul]
    exact intervalIntegral.integral_sub (intervalIntegrable_exp_sawtooth d m) (intervalIntegrable_exp_sawtooth e m)
  have hpol := (hPadd.sub hPsub).mul_left (1 / 4 : ℝ)
  have hLHS : (1 / 4 : ℝ) * ((∫ x in (0 : ℝ)..1, ‖(fd + fe) x‖ ^ 2) - (∫ x in (0 : ℝ)..1, ‖(fd - fe) x‖ ^ 2)) =
      ∫ x in (0 : ℝ)..1, sawtoothPeriodic ((d : ℝ) * x) * sawtoothPeriodic ((e : ℝ) * x) := by
    have hId : ∀ g : ℝ → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
        IntervalIntegrable (fun x : ℝ => (g x) ^ 2) volume 0 1 := by
      intro g hg hb
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hg.pow_const 2).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith [abs_le.mp (hb x)]
    have hIa : IntervalIntegrable (fun x : ℝ => ‖(fd + fe) x‖ ^ 2) volume 0 1 := by
      have heq : (fun x : ℝ => ‖(fd + fe) x‖ ^ 2) = fun x => (sawtoothPeriodic ((d : ℝ) * x) + sawtoothPeriodic ((e : ℝ) * x)) ^ 2 := by
        funext x; dsimp only [fd, fe]; rw [Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine hId _ ((sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)).add
        (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id))) fun x => ?_
      have := abs_add_le (sawtoothPeriodic ((d : ℝ) * x)) (sawtoothPeriodic ((e : ℝ) * x))
      linarith [sawtoothPeriodic_abs_le ((d : ℝ) * x), sawtoothPeriodic_abs_le ((e : ℝ) * x)]
    have hIs : IntervalIntegrable (fun x : ℝ => ‖(fd - fe) x‖ ^ 2) volume 0 1 := by
      have heq : (fun x : ℝ => ‖(fd - fe) x‖ ^ 2) = fun x => (sawtoothPeriodic ((d : ℝ) * x) - sawtoothPeriodic ((e : ℝ) * x)) ^ 2 := by
        funext x; dsimp only [fd, fe]; rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine hId _ ((sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)).sub
        (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id))) fun x => ?_
      have := abs_sub (sawtoothPeriodic ((d : ℝ) * x)) (sawtoothPeriodic ((e : ℝ) * x))
      linarith [sawtoothPeriodic_abs_le ((d : ℝ) * x), sawtoothPeriodic_abs_le ((e : ℝ) * x)]
    rw [← intervalIntegral.integral_sub hIa hIs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [fd, fe]
    rw [Pi.add_apply, Pi.sub_apply, ← Complex.ofReal_add, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [hLHS] at hpol
  let L : ℕ := Nat.lcm d e
  have hL_pos : 1 ≤ L := Nat.lcm_pos hd he
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have hterm : ∀ m : ℤ,
      (1 / 4 : ℝ) * (‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fd + fe) m‖ ^ 2 -
        ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fd - fe) m‖ ^ 2) =
      if (L : ℤ) ∣ m ∧ m ≠ 0 then (d : ℝ) * (e : ℝ) / (4 * π ^ 2 * (m : ℝ) ^ 2) else 0 := by
    intro m
    rw [hlin_add m, hlin_sub m, sawtoothPeriodic_fourierCoeffOn hd m, sawtoothPeriodic_fourierCoeffOn he m]
    have hiff : (d : ℤ) ∣ m ∧ (e : ℤ) ∣ m ↔ (L : ℤ) ∣ m := by
      have h1 : (d : ℤ) ∣ m ↔ d ∣ m.natAbs := Int.natCast_dvd
      have h2 : (e : ℤ) ∣ m ↔ e ∣ m.natAbs := Int.natCast_dvd
      have h3 : (L : ℤ) ∣ m ↔ L ∣ m.natAbs := Int.natCast_dvd
      rw [h1, h2, h3]; exact (Nat.lcm_dvd_iff).symm
    by_cases hcond : (L : ℤ) ∣ m ∧ m ≠ 0
    · rcases hiff.mpr hcond.1 with ⟨hdm, hem⟩
      have hm0 := hcond.2
      rw [ite_eq_left hcond, ite_eq_left hdm, ite_eq_left hem, ite_eq_right hm0, ite_eq_right hm0]
      set kd : ℤ := m / (d : ℤ)
      set ke : ℤ := m / (e : ℤ)
      have hkd : (d : ℤ) * kd = m := Int.mul_ediv_cancel' hdm
      have hke : (e : ℤ) * ke = m := Int.mul_ediv_cancel' hem
      have hkd_ne : (kd : ℝ) ≠ 0 := by intro h0; apply hm0; rw [← hkd, show kd = 0 by exact_mod_cast h0, mul_zero]
      have hke_ne : (ke : ℝ) ≠ 0 := by intro h0; apply hm0; rw [← hke, show ke = 0 by exact_mod_cast h0, mul_zero]
      have hbase_norm : ‖(1 : ℂ) / (-2 * ↑π * Complex.I)‖ ^ 2 = 1 / (4 * π ^ 2) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
            one_div_pow, mul_pow]; ring
      have hadd_eq : 1 / (-2 * ↑π * Complex.I * (kd : ℂ)) + 1 / (-2 * ↑π * Complex.I * (ke : ℂ)) =
          ((1 / (kd : ℝ) + 1 / (ke : ℝ) : ℝ) : ℂ) * (1 / (-2 * ↑π * Complex.I)) := by
        push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hkd_ne, hke_ne]; ring
      have hsub_eq : 1 / (-2 * ↑π * Complex.I * (kd : ℂ)) - 1 / (-2 * ↑π * Complex.I * (ke : ℂ)) =
          ((1 / (kd : ℝ) - 1 / (ke : ℝ) : ℝ) : ℂ) * (1 / (-2 * ↑π * Complex.I)) := by
        push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hkd_ne, hke_ne]; ring
      rw [hadd_eq, hsub_eq, norm_mul, norm_mul, mul_pow, mul_pow, hbase_norm,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hmd : (m : ℝ) = (d : ℝ) * (kd : ℝ) := by exact_mod_cast hkd.symm
      have hme : (m : ℝ) = (e : ℝ) * (ke : ℝ) := by exact_mod_cast hke.symm
      have hprod : (1 / (kd : ℝ)) * (1 / (ke : ℝ)) = (d : ℝ) * (e : ℝ) / (m : ℝ) ^ 2 := by
        rw [show (m : ℝ) ^ 2 = ((d : ℝ) * (kd : ℝ)) * ((e : ℝ) * (ke : ℝ)) by rw [← hmd, ← hme]; ring]; field_simp [hd_ne, he_ne, hkd_ne, hke_ne]
      calc (1 / 4 : ℝ) * (((1 / (kd : ℝ) + 1 / (ke : ℝ)) ^ 2 * (1 / (4 * π ^ 2))) -
              ((1 / (kd : ℝ) - 1 / (ke : ℝ)) ^ 2 * (1 / (4 * π ^ 2))))
          = (1 / (kd : ℝ)) * (1 / (ke : ℝ)) * (1 / (4 * π ^ 2)) := by ring
        _ = (d : ℝ) * (e : ℝ) / (4 * π ^ 2 * (m : ℝ) ^ 2) := by rw [hprod]; ring
    · rw [ite_eq_right hcond]
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hnot : ¬ ((d : ℤ) ∣ m ∧ (e : ℤ) ∣ m) := fun h => hcond ⟨hiff.mp h, hm0⟩
        by_cases hdm : (d : ℤ) ∣ m
        · have hem : ¬ (e : ℤ) ∣ m := fun h => hnot ⟨hdm, h⟩
          simp [hdm, hem]
        · simp [hdm]
  have hpol' := hpol.congr_fun (fun m => by simpa only [fd, fe] using (hterm m).symm)
  let fpos : ℤ → ℝ := fun m => if (L : ℤ) ∣ m ∧ m ≠ 0 then (d : ℝ) * (e : ℝ) / (4 * π ^ 2 * (m : ℝ) ^ 2) else 0
  have hbasel_L : HasSum (fun j : ℕ => (d : ℝ) * (e : ℝ) / (2 * π ^ 2 * (((j + 1) * L : ℕ) : ℝ) ^ 2))
      ((Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ))) := by
    have h1 := basel_hasSum_inv_sq
    rw [← hasSum_nat_add_iff' 1] at h1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h1
    have h2 := h1.mul_left ((d : ℝ) * (e : ℝ) / (2 * π ^ 2 * (L : ℝ) ^ 2))
    have hgl : (Nat.gcd d e : ℝ) * (L : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have hval : (d : ℝ) * (e : ℝ) / (2 * π ^ 2 * (L : ℝ) ^ 2) * (π ^ 2 / 6) =
        (Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ)) := by
      have hg_ne : (Nat.gcd d e : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left e hd).ne'
      have hLeq : (L : ℝ) = (d : ℝ) * (e : ℝ) / (Nat.gcd d e : ℝ) := by field_simp [hg_ne]; linarith
      rw [hLeq]; field_simp [Real.pi_ne_zero, hd_ne, he_ne, hg_ne]; ring
    rw [hval] at h2
    refine h2.congr_fun fun j => ?_
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    push_cast; field_simp [Real.pi_ne_zero, hL_ne, hj_ne]
  have hS : Summable fpos := hpol'.summable
  have h1 : (∑' n : ℕ+, fpos (n : ℤ)) = ∑' j : ℕ, (d : ℝ) * (e : ℝ) / (4 * π ^ 2 * (((j + 1) * L : ℕ) : ℝ) ^ 2) := by
    let ι : ℕ → ℕ+ := fun j => ⟨(j + 1) * L, Nat.mul_pos (Nat.succ_pos j) hL_pos⟩
    have hι : Function.Injective ι := by
      intro a b hab
      have hval := congrArg PNat.val hab
      dsimp only [ι] at hval
      have := Nat.eq_of_mul_eq_mul_right hL_pos hval; omega
    have hsupp : ∀ n : ℕ+, n ∉ Set.range ι → fpos (n : ℤ) = 0 := by
      intro n hn
      dsimp only [fpos]
      split_ifs with hc
      · exfalso; apply hn
        have hdvd_nat : L ∣ (n : ℕ) := by
          have := Int.natCast_dvd.mp hc.1
          simpa using this
        rcases hdvd_nat with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; exact n.pos.ne' hq
        refine ⟨q - 1, Subtype.ext ?_⟩
        change (q - 1 + 1) * L = (n : ℕ); rw [show q - 1 + 1 = q by omega, mul_comm, ← hq]
      · rfl
    rw [← hι.tsum_eq (f := fun n : ℕ+ => fpos (n : ℤ)) (fun n hn => by by_contra hnr; exact hn (hsupp n hnr))]
    refine tsum_congr fun j => ?_
    dsimp only [fpos, ι]
    have hdvd : (L : ℤ) ∣ (((j + 1) * L : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left L (j + 1)
    have hne : (((j + 1) * L : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (Nat.succ_pos j) hL_pos).ne'
    rw [ite_eq_left ⟨hdvd, hne⟩]; simp only [PNat.mk_coe]; push_cast; rfl
  have h2 : (∑' n : ℕ+, fpos (-(n : ℤ))) = ∑' n : ℕ+, fpos (n : ℤ) := by
    refine tsum_congr fun n => ?_
    dsimp only [fpos]
    simp only [dvd_neg, neg_ne_zero, Int.cast_neg, neg_sq]
  have ht := hpol'.tsum_eq
  rw [tsum_int_eq_zero_add_tsum_pnat hS] at ht
  have h0 : fpos 0 = 0 := by simp [fpos]
  rw [h0, zero_add, h2, h1, ← two_mul, ← tsum_mul_left] at ht
  have hdoubled : (∑' j : ℕ, 2 * ((d : ℝ) * (e : ℝ) / (4 * π ^ 2 * (((j + 1) * L : ℕ) : ℝ) ^ 2))) =
      ∑' j : ℕ, (d : ℝ) * (e : ℝ) / (2 * π ^ 2 * (((j + 1) * L : ℕ) : ℝ) ^ 2) :=
    tsum_congr fun _ => by ring
  rw [hdoubled, hbasel_L.tsum_eq] at ht
  exact ht.symm

/-- Concrete verification example: `⟨ψ(2x), ψ(3x)⟩ = 1 / 72`. -/
theorem sawtooth_gram_two_three :
    (∫ x in (0 : ℝ)..1, sawtoothPeriodic (2 * x) * sawtoothPeriodic (3 * x)) = 1 / 72 := by
  have := sawtooth_gram_inner (d := 2) (e := 3) (by norm_num) (by norm_num)
  norm_num at this; exact this

/-- Shell Mertens difference `A_d = M(⌊b/d⌋) - M(⌊h/d⌋)`. -/
def shellA (h b d : ℕ) : ℝ := mertens (b / d) - mertens (h / d)

/-- Helper: `∑_{k ∣ q} μ(k) = if q = 1 then 1 else 0`. -/
private theorem sum_moebius_divisors (q : ℕ) :
    (∑ k ∈ q.divisors, (μ k : ℝ)) = if q = 1 then 1 else 0 := by
  have hq : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q) = (1 : ArithmeticFunction ℤ) q :=
    congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hq
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hq
    have hsum : (∑ k ∈ q.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q / k)) =
        ∑ k ∈ q.divisors, μ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv : q / k ≠ 0 := by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        intro h0; rw [h0, mul_zero] at this; exact hq0 this.symm
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hdiv, Nat.cast_one, mul_one]
    rw [hsum] at hq
    exact_mod_cast hq

/-- Helper: double sum swap `∑ d ∈ Icc 1 b, ∑ k ∈ Icc 1 (n / d), F d k = ∑ q ∈ Icc 1 n, ∑ d ∈ q.divisors, F d (q / d)`. -/
private theorem sum_hyperbola_div {b n : ℕ} (hnb : n ≤ b) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 (n / d), F d k) =
    ∑ q ∈ Finset.Icc (1 : ℕ) n, ∑ d ∈ q.divisors, F d (q / d) := by
  have hL : (∑ d ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 (n / d), F d k) =
      ∑ p ∈ (Finset.Icc 1 b).sigma (fun d => Finset.Icc 1 (n / d)), F p.1 p.2 :=
    Finset.sum_sigma' _ _ _
  have hR : (∑ q ∈ Finset.Icc (1 : ℕ) n, ∑ d ∈ q.divisors, F d (q / d)) =
      ∑ p ∈ (Finset.Icc (1 : ℕ) n).sigma (fun q => q.divisors), F p.2 (p.1 / p.2) :=
    Finset.sum_sigma' _ _ _
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hd1 : 1 ≤ p.1 := hp.1.1
    have hk1 : 1 ≤ p.2 := hp.2.1
    have hle : p.1 * p.2 ≤ n := by have := (Nat.le_div_iff_mul_le hd1).mp hp.2.2; linarith
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1, hle⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hd1 hk1).ne'⟩⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    have hd_dvd : p.2 ∣ p.1 := hp.2.1
    have hd1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hd_dvd
    have hk1 : 1 ≤ p.1 / p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hdb : p.2 ≤ b := le_trans (Nat.le_of_dvd hp.1.1 hd_dvd) (le_trans hp.1.2 hnb)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdb⟩,
      Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, hmul]; exact hp.1.2)⟩⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine Sigma.ext rfl (heq_of_eq ?_); dsimp only; exact Nat.mul_div_cancel_left p.2 hp.1.1
  · intro p hp
    rw [Finset.mem_sigma] at hp
    refine Sigma.ext ?_ HEq.rfl; dsimp only; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
    dsimp only; rw [Nat.mul_div_cancel_left p.2 hp.1.1]

/-- Helper: divisor-sum swap `∑ k ∈ n.divisors, ∑ d ∈ k.divisors, F k d = ∑ d ∈ n.divisors, ∑ m ∈ (n/d).divisors, F (d*m) d`. -/
private theorem sum_divisors_swap {n : ℕ} (hn : 1 ≤ n) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ n.divisors, ∑ d ∈ k.divisors, F k d) =
    ∑ d ∈ n.divisors, ∑ m ∈ (n / d).divisors, F (d * m) d := by
  have hL : (∑ k ∈ n.divisors, ∑ d ∈ k.divisors, F k d) =
      ∑ p ∈ n.divisors.sigma (fun k => k.divisors), F p.1 p.2 :=
    Finset.sum_sigma' _ _ _
  have hR : (∑ d ∈ n.divisors, ∑ m ∈ (n / d).divisors, F (d * m) d) =
      ∑ p ∈ n.divisors.sigma (fun d => (n / d).divisors), F (p.1 * p.2) p.1 :=
    Finset.sum_sigma' _ _ _
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hk_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hp.1
    have hd_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hp.2
    have hd_pos : 0 < p.2 := Nat.pos_of_mem_divisors hp.2
    have hd_dvd_n : p.2 ∣ n := dvd_trans hd_dvd hk_dvd
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, by omega⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
    · rcases hk_dvd with ⟨s, hs⟩; rcases hd_dvd with ⟨t, ht⟩
      refine ⟨s, ?_⟩
      have hnd : n / p.2 = t * s := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos; rw [Nat.mul_div_cancel' hd_dvd_n, ← mul_assoc, ← ht, hs]
      have hpd : p.1 / p.2 = t := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos; rw [Nat.mul_div_cancel' (⟨t, ht⟩ : p.2 ∣ p.1), ht]
      rw [hnd, hpd]
    · have := Nat.mul_div_cancel' hd_dvd_n; intro h0; rw [h0, mul_zero] at this; omega
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hp.1
    have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hp.1
    have hm_dvd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hp.2
    have hkm : p.1 * p.2 ∣ n := by
      rcases hm_dvd with ⟨s, hs⟩
      exact ⟨s, by have := Nat.mul_div_cancel' hd_dvd; rw [hs] at this; linarith⟩
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hkm, by omega⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hd_pos (Nat.pos_of_mem_divisors hp.2)).ne'⟩⟩
  · intro p hp; rw [Finset.mem_sigma] at hp
    refine Sigma.ext ?_ HEq.rfl; dsimp only; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)
  · intro p hp; rw [Finset.mem_sigma] at hp
    refine Sigma.ext rfl (heq_of_eq ?_); dsimp only; exact Nat.mul_div_cancel_left p.2 (Nat.pos_of_mem_divisors hp.1)
  · intro p hp; rw [Finset.mem_sigma] at hp
    dsimp only; rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)]

/-- Helper: Möbius inversion on divisor sums. -/
private theorem moebius_inv_divisors {f g : ℕ → ℝ} (hfg : ∀ q : ℕ, 1 ≤ q → g q = ∑ d ∈ q.divisors, f d)
    {q : ℕ} (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, (μ (q / d) : ℝ) * g d) = f q := by
  have h1 : (∑ d ∈ q.divisors, (μ (q / d) : ℝ) * g d) =
      ∑ d ∈ q.divisors, ∑ e ∈ d.divisors, (μ (q / d) : ℝ) * f e :=
    Finset.sum_congr rfl fun d hd => by rw [hfg d (Nat.pos_of_mem_divisors hd), Finset.mul_sum]
  rw [h1, sum_divisors_swap hq (fun d e => (μ (q / d) : ℝ) * f e)]
  have h2 : ∀ e ∈ q.divisors,
      (∑ m ∈ (q / e).divisors, (μ (q / (e * m)) : ℝ) * f e) =
      f e * ∑ k ∈ (q / e).divisors, (μ k : ℝ) := by
    intro e he
    have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hqe_pos : 0 < q / e := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.mul_div_cancel' he_dvd; rw [h0, mul_zero] at this; omega
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun m => (q / e) / m) (fun k => (q / e) / k)
      (fun m hm => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hqe_pos.ne'⟩)
      (fun k hk => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hqe_pos.ne'⟩)
      (fun m hm => Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hqe_pos.ne')
      (fun k hk => Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hqe_pos.ne')
      (fun m _ => by rw [Nat.div_div_eq_div_mul]; ring)
  rw [Finset.sum_congr rfl h2]
  simp_rw [sum_moebius_divisors]
  have hpick : ∀ e ∈ q.divisors, f e * (if q / e = 1 then (1 : ℝ) else 0) = if e = q then f q else 0 := by
    intro e he
    by_cases heq : e = q
    · subst heq; simp [Nat.div_self hq]
    · have hne1 : q / e ≠ 1 := fun h1' => heq (by have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he); rw [h1', mul_one] at this; exact this)
      simp [heq, hne1]
  rw [Finset.sum_congr rfl hpick]; simp [Nat.mem_divisors.mpr ⟨dvd_rfl, (by linarith : _ ≠ 0)⟩]

/-- `∑_{d=1}^b A_d = 0` for `1 ≤ h ≤ b`. -/
theorem sum_shellA_eq_zero {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (∑ d ∈ Finset.Icc 1 b, shellA h b d) = 0 := by
  have hsum : ∀ n : ℕ, 1 ≤ n → n ≤ b → (∑ d ∈ Finset.Icc 1 b, mertens (n / d)) = 1 := by
    intro n hn hnb
    unfold mertens
    rw [sum_hyperbola_div hnb (fun _ k => (μ k : ℝ))]
    have hre : ∀ q ∈ Finset.Icc (1 : ℕ) n, (∑ d ∈ q.divisors, (μ (q / d) : ℝ)) = ∑ k ∈ q.divisors, (μ k : ℝ) := by
      intro q hq
      have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
      exact Finset.sum_nbij' (fun d => q / d) (fun k => q / k)
        (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hq0⟩)
        (fun k hk => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hq0⟩)
        (fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq0)
        (fun k hk => Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hq0)
        (fun _ _ => rfl)
    rw [Finset.sum_congr rfl hre]
    simp_rw [sum_moebius_divisors]
    simp [Finset.mem_Icc.mpr ⟨le_rfl, hn⟩]
  unfold shellA
  rw [Finset.sum_sub_distrib, hsum b (by omega) le_rfl, hsum h hh hbh, sub_self]

/-- Exact Möbius–sawtooth representation of `shellFareyDiscrepancy h b u` for all `u ∈ [0, 1)`. -/
theorem shellFareyDiscrepancy_eq_neg_sum_sawtooth {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    shellFareyDiscrepancy h b u =
      -∑ d ∈ Finset.Icc 1 b, shellA h b d * sawtoothPeriodic ((d : ℝ) * u) := by
  have hcnt_eq : ∀ q : ℕ, 1 ≤ q →
      (((Finset.Icc 1 q).filter fun a : ℕ => Nat.Coprime a q ∧ (a : ℝ) / (q : ℝ) ≤ u).card : ℝ) =
      ∑ d ∈ q.divisors, (μ (q / d) : ℝ) * (Nat.floor ((d : ℝ) * u) : ℝ) := by
    intro q hq
    refine (moebius_inv_divisors
      (f := fun d => (((Finset.Icc 1 d).filter fun a : ℕ => Nat.Coprime a d ∧ (a : ℝ) / (d : ℝ) ≤ u).card : ℝ))
      (g := fun d => (Nat.floor ((d : ℝ) * u) : ℝ)) ?_ hq).symm
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfloor_card : Nat.floor ((n : ℝ) * u) =
        ((Finset.Icc (1 : ℕ) n).filter fun a : ℕ => (a : ℝ) / (n : ℝ) ≤ u).card := by
      have hset : (Finset.Icc (1 : ℕ) n).filter (fun a : ℕ => (a : ℝ) / (n : ℝ) ≤ u) =
          Finset.Icc (1 : ℕ) (Nat.floor ((n : ℝ) * u)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨ha1, _⟩, hdiv⟩
          exact ⟨ha1, (Nat.le_floor_iff (by positivity)).mpr (by linarith [(div_le_iff₀ hn_pos).mp hdiv])⟩
        · rintro ⟨ha1, hfl⟩
          have hle : (a : ℝ) ≤ (n : ℝ) * u := (Nat.le_floor_iff (by positivity)).mp hfl
          have hlt : (a : ℝ) < (n : ℝ) := lt_of_le_of_lt hle (by nlinarith)
          exact ⟨⟨ha1, le_of_lt (by exact_mod_cast hlt)⟩, (div_le_iff₀ hn_pos).mpr (by linarith [hle])⟩
      rw [hset, Nat.card_Icc]; omega
    rw [hfloor_card]; norm_cast; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun a _ => ⟨n / Nat.gcd a n, a / Nat.gcd a n⟩) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      have hg_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_right a hn
      have hg_dvd_a : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
      have hg_dvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
      have hd_mem : n / Nat.gcd a n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hg_dvd_n, by omega⟩
      have ha'_pos : 1 ≤ a / Nat.gcd a n := Nat.pos_of_ne_zero fun h0 => by
        have := Nat.mul_div_cancel' hg_dvd_a; rw [h0, mul_zero] at this; omega
      have hcop : Nat.Coprime (a / Nat.gcd a n) (n / Nat.gcd a n) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hratio : ((a / Nat.gcd a n : ℕ) : ℝ) / ((n / Nat.gcd a n : ℕ) : ℝ) = (a : ℝ) / (n : ℝ) := by
        have hg_ne : (Nat.gcd a n : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hae : (Nat.gcd a n : ℝ) * ((a / Nat.gcd a n : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_a
        have hne : (Nat.gcd a n : ℝ) * ((n / Nat.gcd a n : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_n
        rw [← hae, ← hne]; field_simp [hg_ne]
      exact Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha'_pos, Nat.div_le_div_right ha.1.2⟩, hcop, by rw [hratio]; exact ha.2⟩⟩
    · intro a₁ _ a₂ _ heq
      have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
      dsimp only at h1 h2
      have hgeq : Nat.gcd a₁ n = Nat.gcd a₂ n := by
        rw [← Nat.div_div_self (Nat.gcd_dvd_right a₁ n) (by omega),
            ← Nat.div_div_self (Nat.gcd_dvd_right a₂ n) (by omega), h1]
      calc a₁ = Nat.gcd a₁ n * (a₁ / Nat.gcd a₁ n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ n)).symm
        _ = Nat.gcd a₂ n * (a₂ / Nat.gcd a₂ n) := by rw [h2, hgeq]
        _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ n)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hp.1
      have hgn : (n / p.1) * p.1 = n := Nat.div_mul_cancel hd_dvd
      have hg_pos : 0 < n / p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hgn; omega
      refine ⟨(n / p.1) * p.2, ?_, ?_⟩
      · have hratio : ((((n / p.1) * p.2 : ℕ) : ℝ)) / (n : ℝ) = (p.2 : ℝ) / (p.1 : ℝ) := by
          have hg_ne : ((n / p.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
          rw [show (n : ℝ) = ((n / p.1 : ℕ) : ℝ) * (p.1 : ℝ) by exact_mod_cast hgn.symm]
          push_cast; field_simp [hg_ne]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hp.2.1.1, by calc (n / p.1) * p.2 ≤ (n / p.1) * p.1 := Nat.mul_le_mul_left _ hp.2.1.2
             _ = n := hgn⟩,
           by rw [show ((n / p.1) * p.2 : ℕ) = (n / p.1) * p.2 from rfl, hratio]; exact hp.2.2.2⟩
      · have hgcd : Nat.gcd ((n / p.1) * p.2) n = n / p.1 := by
          have h1 : Nat.gcd ((n / p.1) * p.2) ((n / p.1) * p.1) = n / p.1 := by rw [Nat.gcd_mul_left, hp.2.2.1.gcd_eq_one, mul_one]
          rwa [hgn] at h1
        exact Sigma.ext (by dsimp only; rw [hgcd, Nat.div_div_self hd_dvd (by omega)])
          (by dsimp only; rw [hgcd, Nat.mul_div_cancel_left p.2 hg_pos])
  have hphi_eq : ∀ q : ℕ, 1 ≤ q → (Nat.totient q : ℝ) = ∑ d ∈ q.divisors, (μ (q / d) : ℝ) * (d : ℝ) :=
    fun q hq => (moebius_inv_divisors (f := fun d => (Nat.totient d : ℝ)) (g := fun d => (d : ℝ))
      (fun n _ => by exact_mod_cast (Nat.sum_totient n).symm) hq).symm
  have hrewrite_sum : ∀ f : ℕ → ℝ,
      (∑ q ∈ Finset.Ioc h b, ∑ d ∈ q.divisors, (μ (q / d) : ℝ) * f d) =
      ∑ d ∈ Finset.Icc 1 b, shellA h b d * f d := by
    intro f
    have hsplit : ∀ n : ℕ, n ≤ b →
        (∑ q ∈ Finset.Icc (1 : ℕ) n, ∑ d ∈ q.divisors, (μ (q / d) : ℝ) * f d) =
        ∑ d ∈ Finset.Icc 1 b, mertens (n / d) * f d := by
      intro n hnb
      rw [← sum_hyperbola_div hnb (fun d k => (μ k : ℝ) * f d)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul]; rfl
    have hIoc : Finset.Ioc h b = Finset.Icc 1 b \ Finset.Icc 1 h := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hsub_set : Finset.Icc 1 h ⊆ Finset.Icc 1 b := fun q hq => by
      simp only [Finset.mem_Icc] at hq ⊢; exact ⟨hq.1, le_trans hq.2 hbh⟩
    rw [hIoc, Finset.sum_sdiff_eq_sub hsub_set, hsplit b le_rfl, hsplit h hbh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by unfold shellA; ring
  unfold shellFareyDiscrepancy
  have hinner : ∀ q ∈ Finset.Ioc h b,
      ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℝ) else 0) - (Nat.totient q : ℝ) * u) =
      -∑ d ∈ q.divisors, (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u) := by
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hcard_sum : (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℝ) else 0) =
        (((Finset.Icc 1 q).filter fun a : ℕ => Nat.Coprime a q ∧ (a : ℝ) / (q : ℝ) ≤ u).card : ℝ) := by
      rw [← Finset.sum_filter]; simp [Finset.filter_filter]
    rw [hcard_sum, hcnt_eq q hq1, hphi_eq q hq1, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hconst : (∑ d ∈ q.divisors, (μ (q / d) : ℝ)) = 0 := by
      have hre : (∑ d ∈ q.divisors, (μ (q / d) : ℝ)) = ∑ k ∈ q.divisors, (μ k : ℝ) :=
        Finset.sum_nbij' (fun d => q / d) (fun k => q / k)
          (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩)
          (fun k hk => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), by omega⟩)
          (fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega))
          (fun k hk => Nat.div_div_self (Nat.dvd_of_mem_divisors hk) (by omega))
          (fun _ _ => rfl)
      rw [hre, sum_moebius_divisors]; simp [show q ≠ 1 by omega]
    have hadd0 : (∑ d ∈ q.divisors, ((μ (q / d) : ℝ) * (Nat.floor ((d : ℝ) * u) : ℝ) -
        (μ (q / d) : ℝ) * (d : ℝ) * u)) =
        (∑ d ∈ q.divisors, ((μ (q / d) : ℝ) * (Nat.floor ((d : ℝ) * u) : ℝ) -
          (μ (q / d) : ℝ) * (d : ℝ) * u)) + (1 / 2 : ℝ) * (∑ d ∈ q.divisors, (μ (q / d) : ℝ)) := by
      rw [hconst, mul_zero, add_zero]
    rw [hadd0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by unfold sawtoothPeriodic; rw [Int.fract, show (⌊(d : ℝ) * u⌋ : ℝ) = (Nat.floor ((d : ℝ) * u) : ℝ) by exact_mod_cast (Int.floor_eq_iff.mpr ⟨Nat.floor_le (by positivity : (0 : ℝ) ≤ (d : ℝ) * u), Nat.lt_floor_add_one _⟩)]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, hrewrite_sum (fun d => sawtoothPeriodic ((d : ℝ) * u))]

/-- **Exact Farey `L²` energy as sawtooth Gram quadratic form**. -/
theorem farey_energy_eq_sawtooth_gram {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2) =
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      shellA h b d * shellA h b e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) := by
  have hcongr : (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2) =
      ∫ u in (0 : ℝ)..1, (∑ d ∈ Finset.Icc 1 b, shellA h b d * sawtoothPeriodic ((d : ℝ) * u)) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by simp [ae_iff]
    filter_upwards [hne1] with u hu1 hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [shellFareyDiscrepancy_eq_neg_sum_sawtooth hh hbh hu.1.le (lt_of_le_of_ne hu.2 hu1), neg_sq]
  rw [hcongr]
  have hexpand : ∀ u : ℝ, (∑ d ∈ Finset.Icc 1 b, shellA h b d * sawtoothPeriodic ((d : ℝ) * u)) ^ 2 =
      ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
        (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)) := by
    intro u; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hexpand]
  have hInt_pair : ∀ d e : ℕ,
      IntervalIntegrable (fun u : ℝ =>
        (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)))
        volume 0 1 := by
    intro d e
    have hm : Measurable (fun u : ℝ =>
        (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))) :=
      measurable_const.mul ((sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)).mul
        (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)))
    refine (intervalIntegrable_const (c := |shellA h b d * shellA h b e|)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, norm_of_nonneg (abs_nonneg _)]
    have h1 := sawtoothPeriodic_abs_le ((d : ℝ) * u)
    have h2 := sawtoothPeriodic_abs_le ((e : ℝ) * u)
    have h12 : |sawtoothPeriodic ((d : ℝ) * u)| * |sawtoothPeriodic ((e : ℝ) * u)| ≤ 1 := by nlinarith [abs_nonneg (sawtoothPeriodic ((d : ℝ) * u)), abs_nonneg (sawtoothPeriodic ((e : ℝ) * u))]
    have hres : |shellA h b d * shellA h b e| * (|sawtoothPeriodic ((d : ℝ) * u)| * |sawtoothPeriodic ((e : ℝ) * u)|) ≤ |shellA h b d * shellA h b e| := mul_le_of_le_one_right (abs_nonneg _) h12
    simpa only [abs_mul, mul_assoc] using hres
  trans ∑ d ∈ Finset.Icc 1 b, ∫ u in (0 : ℝ)..1, ∑ e ∈ Finset.Icc 1 b,
      (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))
  · exact intervalIntegral.integral_finsetSum (f := fun d u => ∑ e ∈ Finset.Icc 1 b, (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))) (fun d _ => (by
      refine Finset.induction_on (Finset.Icc 1 b) (by simp) fun e s hes ih => ?_
      simp_rw [Finset.sum_insert hes]; exact (hInt_pair d e).add ih))
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun e u => (shellA h b d * shellA h b e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))) (fun e _ => hInt_pair d e), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_const_mul,
      sawtooth_gram_inner (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1]; ring

/-- Jordan's second totient `J₂(k) = ∑_{d ∣ k} μ(k/d) d²`. -/
def jordanTotient2 (k : ℕ) : ℝ := ∑ d ∈ k.divisors, (μ (k / d) : ℝ) * (d : ℝ) ^ 2

theorem sum_divisors_jordanTotient2 {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ n.divisors, jordanTotient2 k) = (n : ℝ) ^ 2 := by
  unfold jordanTotient2
  rw [sum_divisors_swap hn (fun k d => (μ (k / d) : ℝ) * (d : ℝ) ^ 2)]
  have hre : ∀ d ∈ n.divisors,
      (∑ m ∈ (n / d).divisors, (μ (d * m / d) : ℝ) * (d : ℝ) ^ 2) =
      (d : ℝ) ^ 2 * ∑ m ∈ (n / d).divisors, (μ m : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left m hd_pos]; ring
  rw [Finset.sum_congr rfl hre]
  simp_rw [sum_moebius_divisors]
  have hpick : ∀ d ∈ n.divisors, (d : ℝ) ^ 2 * (if n / d = 1 then (1 : ℝ) else 0) = if d = n then (n : ℝ) ^ 2 else 0 := by
    intro d hd
    by_cases hdn : d = n
    · subst hdn; simp [Nat.div_self hn]
    · have hne1 : n / d ≠ 1 := fun h1 => hdn (by have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd); rw [h1, mul_one] at this; exact this)
      simp [hdn, hne1]
  rw [Finset.sum_congr rfl hpick]; simp [Nat.mem_divisors.mpr ⟨dvd_rfl, (by linarith : _ ≠ 0)⟩]

theorem gcd_sq_eq_sum_jordanTotient2 {d e : ℕ} (hd : 1 ≤ d) :
    ((Nat.gcd d e : ℝ) ^ 2) = ∑ k ∈ (Nat.gcd d e).divisors, jordanTotient2 k :=
  (sum_divisors_jordanTotient2 (Nat.gcd_pos_of_pos_left e hd)).symm

/-- `J₂(k) = k² ∏_{p ∣ k} (1 - p⁻²)` for all `k ≥ 1`. -/
theorem jordanTotient2_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    jordanTotient2 k = (k : ℝ) ^ 2 * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  let muR : ArithmeticFunction ℝ := ⟨fun n => (μ n : ℝ), by simp⟩
  let sqR : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) ^ 2, by simp⟩
  let J : ArithmeticFunction ℝ := muR * sqR
  have hJ_eq : ∀ n : ℕ, 1 ≤ n → J n = jordanTotient2 n := by
    intro n _
    dsimp only [J, jordanTotient2]
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (fun a b => muR a * sqR b)]
    refine Finset.sum_congr rfl fun d _ => by dsimp only [muR, sqR]; simp [ArithmeticFunction.coe_mk]
  have hmu_mult : muR.IsMultiplicative :=
    ⟨by change (μ 1 : ℝ) = 1; simp, fun {m n} h => by change (μ (m * n) : ℝ) = (μ m : ℝ) * (μ n : ℝ); rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]; push_cast; rfl⟩
  have hsq_mult : sqR.IsMultiplicative :=
    ⟨by change ((1 : ℕ) : ℝ) ^ 2 = 1; norm_num, fun {m n} _ => by change ((m * n : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 * (n : ℝ) ^ 2; push_cast; ring⟩
  have hJ_mult : J.IsMultiplicative := hmu_mult.mul hsq_mult
  have hJ_pp : ∀ (p e : ℕ), p.Prime → 1 ≤ e →
      J (p ^ e) = ((p ^ e : ℕ) : ℝ) ^ 2 * (1 - 1 / (p : ℝ) ^ 2) := by
    intro p e hp he
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hJ_eq (p ^ e) (Nat.one_le_pow e p hp.pos)]
    unfold jordanTotient2
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ i ∈ Finset.range (e + 1),
        (μ (p ^ e / p ^ i) : ℝ) * ((p ^ i : ℕ) : ℝ) ^ 2 =
        (if i = e then ((p ^ e : ℕ) : ℝ) ^ 2 else 0) +
        (if i = e - 1 then -((p ^ (e - 1) : ℕ) : ℝ) ^ 2 else 0) := by
      intro i hi
      have hile : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div hile hp.pos]
      by_cases h0 : e - i = 0
      · have hie : i = e := by omega
        rw [h0, pow_zero, hie, ite_eq_left rfl, ite_eq_right (show e ≠ e - 1 by omega)]; simp
      · by_cases h1' : e - i = 1
        · have hie1 : i = e - 1 := by omega
          rw [h1', pow_one, ArithmeticFunction.moebius_apply_prime hp,
              ite_eq_right (show i ≠ e by omega), ite_eq_left hie1]
          subst hie1; simp
        · have hge2 : 2 ≤ e - i := by omega
          have hmu0 : μ (p ^ (e - i)) = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsf =>
              hp.ne_one (Nat.isUnit_iff.mp (hsf p (by
                rw [show p * p = p ^ 2 by ring]; exact Nat.pow_dvd_pow p hge2)))
          simp [hmu0, show i ≠ e by omega, show i ≠ e - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.mem_range.mpr (by omega : e < e + 1), Finset.mem_range.mpr (by omega : e - 1 < e + 1)]
    have hpow : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
      conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
    rw [hpow]; field_simp [hp_ne]; ring
  rw [← hJ_eq k hk]
  have hkp_eq : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
  have hfac : J k = ∏ p ∈ k.primeFactors, J (p ^ k.factorization p) := by
    have hmul_s : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → J (∏ p ∈ s, p ^ k.factorization p) = ∏ p ∈ s, J (p ^ k.factorization p) := by
      intro s; refine Finset.induction_on s (by intro _; simp [hJ_mult.1]) fun p t hpt ih hpr => ?_
      rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
      have hcop : Nat.Coprime (p ^ k.factorization p) (∏ q ∈ t, q ^ k.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun h => hpt (h ▸ hq)
        exact ((Nat.coprime_primes (hpr p (Finset.mem_insert_self p t)) (hpr q (Finset.mem_insert_of_mem hq))).mpr hne).pow _ _
      rw [hJ_mult.2 hcop, ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]
    conv_lhs => rw [← hkp_eq]
    exact hmul_s k.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hfac]
  have hprod_eq : (∏ p ∈ k.primeFactors, J (p ^ k.factorization p)) =
      (∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℝ) ^ 2) *
      (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact hJ_pp p (k.factorization p) hpr (Nat.Prime.factorization_pos_of_dvd hpr (by omega) (Nat.dvd_of_mem_primeFactors hp))
  rw [hprod_eq]; congr 1
  have hp2 : (∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℝ) ^ 2) = (∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℝ)) ^ 2 := Finset.prod_pow _ _ _
  rw [hp2]
  exact_mod_cast congrArg (fun n : ℕ => n ^ 2) hkp_eq

theorem jordanTotient2_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ jordanTotient2 k := by
  rw [jordanTotient2_eq_prod hk]
  refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  linarith

theorem jordanTotient2_le_sq {k : ℕ} (hk : 1 ≤ k) : jordanTotient2 k ≤ (k : ℝ) ^ 2 := by
  rw [jordanTotient2_eq_prod hk]
  have hprod : ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2) ≤ 1 := by
    refine Finset.induction_on k.primeFactors (by simp) fun p s hps ih => ?_
    rw [Finset.prod_insert hps]
    have h0 : 0 ≤ ∏ q ∈ s, (1 - 1 / (q : ℝ) ^ 2) := Finset.prod_nonneg fun q _ => by
      by_cases hq : q = 0
      · subst hq; norm_num
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
        have : 1 / (q : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
    have hp1 : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := sub_le_self _ (by positivity)
    have hp0 : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
      by_cases hpz : p = 0
      · subst hpz; norm_num
      · have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hpz]
        linarith
    nlinarith
  exact mul_le_of_le_one_right (sq_nonneg _) hprod

/-- **Anti-circular Euler-product lower bound** (reusing `BaselSpectralEnergy.basel_hasSum_inv_sq`):
for every finite set `S` of primes, `6 / π² ≤ ∏_{p ∈ S} (1 - 1 / p²)`. -/
theorem finite_euler_prod_lower (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    6 / π ^ 2 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  have hpos_prod : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
  have hfin : ∀ N : ℕ, (∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤ π ^ 2 / 6 := by
    intro N
    let E := S.pi (fun _ => Finset.range (N + 1))
    let mapN : (∀ p ∈ S, ℕ) → ℕ := fun e => ∏ p ∈ S.attach, p.1 ^ e p.1 p.2
    have hexp : (∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j) =
        ∑ e ∈ E, 1 / (mapN e : ℝ) ^ 2 := by
      rw [Finset.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [mapN]
      have hterm : ∀ p ∈ S.attach, (1 / (p.1 : ℝ) ^ 2) ^ e p.1 p.2 =
          1 / ((p.1 ^ e p.1 p.2 : ℕ) : ℝ) ^ 2 := by
        intro p _; push_cast; rw [one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      push_cast; rfl
    rw [hexp]
    have hfac_eval : ∀ (e : ∀ p ∈ S, ℕ) (p : ℕ) (hp : p ∈ S), (mapN e).factorization p = e p hp := by
      intro e p hp
      dsimp only [mapN]
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hS q.1 q.2).ne_zero), Finsupp.finsetSum_apply]
      have hpick : ∀ q ∈ S.attach, (q.1 ^ e q.1 q.2).factorization p = if q = ⟨p, hp⟩ then e p hp else 0 := by
        intro q _
        rw [Nat.Prime.factorization_pow (hS q.1 q.2), Finsupp.single_apply]
        by_cases hqp : q = ⟨p, hp⟩
        · subst hqp; simp
        · have hne : q.1 ≠ p := fun h => hqp (Subtype.ext h)
          simp [hne, hqp]
      rw [Finset.sum_congr rfl hpick]
      simp [Finset.mem_attach]
    have hinj : Set.InjOn mapN (E : Set _) := by
      intro e₁ _ e₂ _ heq
      funext p hp
      rw [← hfac_eval e₁ p hp, ← hfac_eval e₂ p hp, heq]
    have hsum_eq : (∑ e ∈ E, 1 / (mapN e : ℝ) ^ 2) = ∑ n ∈ E.image mapN, 1 / (n : ℝ) ^ 2 :=
      (Finset.sum_image (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) (fun a ha b hb hab => hinj ha hb hab)).symm
    rw [hsum_eq, ← basel_hasSum_inv_sq.tsum_eq]
    exact basel_hasSum_inv_sq.summable.sum_le_tsum (E.image mapN) (fun _ _ => by positivity)
  have htend : Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j)
      Filter.atTop (nhds (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹)) := by
    refine tendsto_finsetProd S fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    exact (hasSum_geometric_of_lt_one (by positivity) hlt).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hinv_le : (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2))⁻¹ ≤ π ^ 2 / 6 := by
    rw [← Finset.prod_inv_distrib]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)
  calc 6 / π ^ 2 = (π ^ 2 / 6)⁻¹ := by field_simp [Real.pi_ne_zero]
    _ ≤ ((∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2))⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos_prod) hinv_le
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := inv_inv _

theorem jordanTotient2_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    6 / π ^ 2 * (k : ℝ) ^ 2 ≤ jordanTotient2 k := by
  rw [jordanTotient2_eq_prod hk, mul_comm ((k : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (finite_euler_prod_lower k.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp)
    (sq_nonneg _)

/-- **B1 positive-square factorization** for any vector `A : ℕ → ℝ`. -/
theorem sawtooth_gram_eq_jordan_squares (b : ℕ) (A : ℕ → ℝ) :
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      A d * A e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) =
    (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 b, jordanTotient2 k *
      (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) ^ 2 := by
  congr 1
  have hlhs : (∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      A d * A e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ)))) =
      ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b,
        if k ∣ d ∧ k ∣ e then jordanTotient2 k * (A d / (d : ℝ)) * (A e / (e : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    have hd1 := (Finset.mem_Icc.mp hd).1
    have he1 := (Finset.mem_Icc.mp he).1
    rw [gcd_sq_eq_sum_jordanTotient2 (e := e) hd1]
    have hfilt : (Finset.Icc 1 b).filter (fun k => k ∣ d ∧ k ∣ e) = (Nat.gcd d e).divisors := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hkd, hke⟩; exact ⟨Nat.dvd_gcd hkd hke, (Nat.gcd_pos_of_pos_left e hd1).ne'⟩
      · rintro ⟨hg, _⟩
        have hkd := dvd_trans hg (Nat.gcd_dvd_left d e)
        have hke := dvd_trans hg (Nat.gcd_dvd_right d e)
        exact ⟨⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hkd; omega,
                le_trans (Nat.le_of_dvd hd1 hkd) (Finset.mem_Icc.mp hd).2⟩, hkd, hke⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs]
  trans ∑ d ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      if k ∣ d ∧ k ∣ e then jordanTotient2 k * (A d / (d : ℝ)) * (A e / (e : ℝ)) else 0
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 b, if k ∣ d then A d / (d : ℝ) else 0 := Finset.sum_filter _ _
  rw [hfilt, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hkd : k ∣ d <;> by_cases hke : k ∣ e <;> simp [hkd, hke]; ring

theorem farey_energy_eq_jordan_squares {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2) =
    (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 b, jordanTotient2 k *
      (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), shellA h b d / (d : ℝ)) ^ 2 := by
  rw [farey_energy_eq_sawtooth_gram hh hbh, sawtooth_gram_eq_jordan_squares]

theorem sawtooth_gram_posSemidef (b : ℕ) (A : ℕ → ℝ) :
    0 ≤ (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      A d * A e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) := by
  rw [sawtooth_gram_eq_jordan_squares]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk =>
    mul_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (sq_nonneg _))

/-- Harmonic number `H_b = ∑_{n=1}^b 1 / n`. -/
noncomputable def harmonicNum (b : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 b, (1 : ℝ) / (n : ℝ)

theorem harmonicNum_mono {a b : ℕ} (hab : a ≤ b) : harmonicNum a ≤ harmonicNum b := by
  unfold harmonicNum
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
    simp only [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, le_trans hn.2 hab⟩)
    (fun _ _ _ => by positivity)

theorem harmonicNum_pos {b : ℕ} (hb : 1 ≤ b) : 0 < harmonicNum b := by
  have h1 : (1 : ℝ) ≤ harmonicNum b := by simpa [harmonicNum] using harmonicNum_mono hb
  linarith

/-- **Unconditional upper harmonic conditioning bound** for any vector `A`. -/
theorem sawtooth_gram_upper_harmonic (b : ℕ) (A : ℕ → ℝ) :
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      A d * A e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) ≤
    (harmonicNum b) ^ 2 / 12 * ∑ d ∈ Finset.Icc 1 b, (A d) ^ 2 := by
  rw [sawtooth_gram_eq_jordan_squares]
  suffices h : (∑ k ∈ Finset.Icc 1 b, jordanTotient2 k *
      (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) ^ 2) ≤
      (harmonicNum b) ^ 2 * ∑ d ∈ Finset.Icc 1 b, (A d) ^ 2 by linarith
  have hstep1 : ∀ k ∈ Finset.Icc 1 b,
      jordanTotient2 k * (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) ^ 2 ≤
      harmonicNum b * ∑ r ∈ Finset.Icc 1 (b / k), (A (k * r)) ^ 2 / (r : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hsum_eq : (k : ℝ) * (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) =
        ∑ r ∈ Finset.Icc 1 (b / k), A (k * r) / (r : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun d => d / k) (fun r => k * r) ?_ ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd
        have hmul := Nat.mul_div_cancel' hd.2
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega,
          Nat.div_le_div_right hd.1.2⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hr.1,
          by have := (Nat.le_div_iff_mul_le hk1).mp hr.2; linarith⟩, dvd_mul_right k r⟩
      · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro r _; exact Nat.mul_div_cancel_left r hk1
      · intro d hd
        have hdiv : k * (d / k) = d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
        have hr_ne : ((d / k : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show d / k ≠ 0 from fun h0 => by rw [h0, mul_zero] at hdiv; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega)
        rw [hdiv, show (d : ℝ) = (k : ℝ) * ((d / k : ℕ) : ℝ) by exact_mod_cast hdiv.symm]
        field_simp [hk_ne, hr_ne]
    calc jordanTotient2 k * (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) ^ 2
        ≤ (k : ℝ) ^ 2 * (∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (jordanTotient2_le_sq hk1) (sq_nonneg _)
      _ = (∑ r ∈ Finset.Icc 1 (b / k), A (k * r) / (r : ℝ)) ^ 2 := by rw [← mul_pow, hsum_eq]
      _ = (∑ r ∈ Finset.Icc 1 (b / k), (1 / Real.sqrt (r : ℝ)) * (A (k * r) / Real.sqrt (r : ℝ))) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun r hr => ?_
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          field_simp [Real.sqrt_ne_zero'.mpr hr_pos]; rw [sq, Real.mul_self_sqrt hr_pos.le]
      _ ≤ (∑ r ∈ Finset.Icc 1 (b / k), (1 / Real.sqrt (r : ℝ)) ^ 2) *
            (∑ r ∈ Finset.Icc 1 (b / k), (A (k * r) / Real.sqrt (r : ℝ)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = harmonicNum (b / k) * ∑ r ∈ Finset.Icc 1 (b / k), (A (k * r)) ^ 2 / (r : ℝ) := by
          congr 1
          · unfold harmonicNum; refine Finset.sum_congr rfl fun r _ => by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
          · refine Finset.sum_congr rfl fun r _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      _ ≤ harmonicNum b * ∑ r ∈ Finset.Icc 1 (b / k), (A (k * r)) ^ 2 / (r : ℝ) :=
          mul_le_mul_of_nonneg_right (harmonicNum_mono (Nat.div_le_self b k))
            (Finset.sum_nonneg fun _ _ => by positivity)
  refine le_trans (Finset.sum_le_sum hstep1) ?_
  rw [← Finset.mul_sum, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold harmonicNum; exact Finset.sum_nonneg fun _ _ => by positivity)
  have hswap : (∑ k ∈ Finset.Icc 1 b, ∑ r ∈ Finset.Icc 1 (b / k), (A (k * r)) ^ 2 / (r : ℝ)) =
      ∑ d ∈ Finset.Icc 1 b, (A d) ^ 2 * ∑ r ∈ d.divisors, (1 : ℝ) / (r : ℝ) := by
    rw [sum_hyperbola_div le_rfl (fun k r => (A (k * r)) ^ 2 / (r : ℝ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k => d / k) (fun r => d / r)
      (fun k hk => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hd_pos.ne'⟩)
      (fun r hr => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), hd_pos.ne'⟩)
      (fun k hk => Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hd_pos.ne')
      (fun r hr => Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hd_pos.ne')
      (fun k hk => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)]; ring)
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [mul_comm (harmonicNum b)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold harmonicNum
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hr, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 (Nat.dvd_of_mem_divisors hr)) (Finset.mem_Icc.mp hd).2⟩)
    (fun _ _ _ => by positivity)

/-- **Unconditional lower harmonic conditioning bound** for any vector `A`. -/
theorem sawtooth_gram_lower_harmonic {b : ℕ} (hb : 1 ≤ b) (A : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 b, (A d) ^ 2) / (2 * π ^ 2 * (harmonicNum b) ^ 2) ≤
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 b, ∑ e ∈ Finset.Icc 1 b,
      A d * A e * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * (e : ℝ))) := by
  rw [sawtooth_gram_eq_jordan_squares]
  have hH_pos := harmonicNum_pos hb
  let v : ℕ → ℝ := fun k => ∑ d ∈ (Finset.Icc 1 b).filter (k ∣ ·), A d / (d : ℝ)
  have hinv : ∀ d ∈ Finset.Icc 1 b,
      A d / (d : ℝ) = ∑ m ∈ Finset.Icc 1 (b / d), (μ m : ℝ) * v (m * d) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    dsimp only [v]; simp_rw [Finset.mul_sum]
    have hswap : (∑ m ∈ Finset.Icc 1 (b / d), ∑ e ∈ (Finset.Icc 1 b).filter (m * d ∣ ·), (μ m : ℝ) * (A e / (e : ℝ))) =
        ∑ e ∈ (Finset.Icc 1 b).filter (d ∣ ·), (A e / (e : ℝ)) * ∑ m ∈ (e / d).divisors, (μ m : ℝ) := by
      rw [show (∑ m ∈ Finset.Icc 1 (b / d), ∑ e ∈ (Finset.Icc 1 b).filter (m * d ∣ ·), (μ m : ℝ) * (A e / (e : ℝ))) =
          ∑ p ∈ (Finset.Icc 1 (b / d)).sigma (fun m => (Finset.Icc 1 b).filter (m * d ∣ ·)), (μ p.1 : ℝ) * (A p.2 / (p.2 : ℝ))
          from Finset.sum_sigma' _ _ _]
      trans ∑ p ∈ ((Finset.Icc 1 b).filter (d ∣ ·)).sigma (fun e => (e / d).divisors),
          (A p.1 / (p.1 : ℝ)) * (μ p.2 : ℝ)
      · refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hp
          rcases hp.2.2 with ⟨t, ht⟩
          have hd_dvd_e : d ∣ p.2 := ⟨p.1 * t, by linarith⟩
          have hed : p.2 / d = p.1 * t := by
            apply Nat.eq_of_mul_eq_mul_left hd1; rw [Nat.mul_div_cancel' hd_dvd_e]; linarith
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.2.1, hd_dvd_e⟩,
            Nat.mem_divisors.mpr ⟨⟨t, hed⟩, by
              have := Nat.mul_div_cancel' hd_dvd_e; intro h0; rw [h0, mul_zero] at this; omega⟩⟩
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp
          have hm_pos : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
          have hmd_dvd : p.2 * d ∣ p.1 := by
            rcases hp.2.1 with ⟨t, ht⟩
            exact ⟨t, by have := Nat.mul_div_cancel' hp.1.2; rw [ht] at this; linarith⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le hd1).mpr
              (by have := Nat.le_of_dvd hp.1.1.1 hmd_dvd; linarith [hp.1.1.2])⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1.1, hmd_dvd⟩⟩
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; ring
      · rw [show (∑ p ∈ ((Finset.Icc 1 b).filter (d ∣ ·)).sigma (fun e => (e / d).divisors), (A p.1 / (p.1 : ℝ)) * (μ p.2 : ℝ)) =
            ∑ e ∈ (Finset.Icc 1 b).filter (d ∣ ·), ∑ m ∈ (e / d).divisors, (A e / (e : ℝ)) * (μ m : ℝ) from (Finset.sum_sigma' ((Finset.Icc 1 b).filter (d ∣ ·)) (fun e => (e / d).divisors) (fun e m => (A e / (e : ℝ)) * (μ m : ℝ))).symm]
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]; simp_rw [sum_moebius_divisors]
    have hpick : ∀ e ∈ (Finset.Icc 1 b).filter (d ∣ ·),
        (A e / (e : ℝ)) * (if e / d = 1 then (1 : ℝ) else 0) = if e = d then A d / (d : ℝ) else 0 := by
      intro e he
      by_cases heq : e = d
      · subst heq; simp [Nat.div_self hd1]
      · have hne1 : e / d ≠ 1 := fun h1 => heq (by have := Nat.mul_div_cancel' (Finset.mem_filter.mp he).2; rw [h1, mul_one] at this; exact this.symm)
        simp [heq, hne1]
    rw [Finset.sum_congr rfl hpick]; simp [Finset.mem_filter.mpr ⟨hd, dvd_rfl⟩]
  have hbound : (∑ d ∈ Finset.Icc 1 b, (A d) ^ 2) ≤
      (harmonicNum b) ^ 2 * ∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ 2 * (v k) ^ 2 := by
    have hstep : ∀ d ∈ Finset.Icc 1 b,
        (A d) ^ 2 ≤ harmonicNum b * ∑ m ∈ Finset.Icc 1 (b / d), ((m * d : ℕ) : ℝ) ^ 2 * (v (m * d)) ^ 2 / (m : ℝ) := by
      intro d hd
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : d ≠ 0)
      have hAd : A d = ∑ m ∈ Finset.Icc 1 (b / d), ((μ m : ℝ) / (m : ℝ)) * (((m * d : ℕ) : ℝ) * v (m * d)) := by
        have := congrArg (fun x => (d : ℝ) * x) (hinv d hd)
        rw [show (d : ℝ) * (A d / (d : ℝ)) = A d by field_simp [hd_ne], Finset.mul_sum] at this
        rw [this]; refine Finset.sum_congr rfl fun m hm => ?_
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)
        push_cast; field_simp [hm_ne]
      rw [hAd]
      calc (∑ m ∈ Finset.Icc 1 (b / d), ((μ m : ℝ) / (m : ℝ)) * (((m * d : ℕ) : ℝ) * v (m * d))) ^ 2
          = (∑ m ∈ Finset.Icc 1 (b / d), ((μ m : ℝ) / Real.sqrt (m : ℝ)) * (((m * d : ℕ) : ℝ) * v (m * d) / Real.sqrt (m : ℝ))) ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun m hm => ?_
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              field_simp [Real.sqrt_ne_zero'.mpr hm_pos]; rw [Real.sq_sqrt hm_pos.le]; ring
        _ ≤ (∑ m ∈ Finset.Icc 1 (b / d), ((μ m : ℝ) / Real.sqrt (m : ℝ)) ^ 2) *
              (∑ m ∈ Finset.Icc 1 (b / d), (((m * d : ℕ) : ℝ) * v (m * d) / Real.sqrt (m : ℝ)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ harmonicNum (b / d) * ∑ m ∈ Finset.Icc 1 (b / d), ((m * d : ℕ) : ℝ) ^ 2 * (v (m * d)) ^ 2 / (m : ℝ) := by
            refine mul_le_mul ?_ (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by unfold harmonicNum; exact Finset.sum_nonneg fun _ _ => by positivity)
            · unfold harmonicNum; refine Finset.sum_le_sum fun m hm => ?_
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              rw [div_pow, Real.sq_sqrt hm_pos.le]
              have hm1 : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
              exact div_le_div_of_nonneg_right (by nlinarith [abs_le.mp hm1]) hm_pos.le
            · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
        _ ≤ harmonicNum b * ∑ m ∈ Finset.Icc 1 (b / d), ((m * d : ℕ) : ℝ) ^ 2 * (v (m * d)) ^ 2 / (m : ℝ) :=
            mul_le_mul_of_nonneg_right (harmonicNum_mono (Nat.div_le_self b d))
              (Finset.sum_nonneg fun _ _ => by positivity)
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hH_pos.le
    have hswap : (∑ d ∈ Finset.Icc 1 b, ∑ m ∈ Finset.Icc 1 (b / d),
        ((m * d : ℕ) : ℝ) ^ 2 * (v (m * d)) ^ 2 / (m : ℝ)) =
        ∑ k ∈ Finset.Icc 1 b, ((k : ℝ) ^ 2 * (v k) ^ 2) * ∑ m ∈ k.divisors, (1 : ℝ) / (m : ℝ) := by
      rw [sum_hyperbola_div le_rfl (fun d m => ((m * d : ℕ) : ℝ) ^ 2 * (v (m * d)) ^ 2 / (m : ℝ))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun d => k / d) (fun m => k / m)
        (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk_pos.ne'⟩)
        (fun m hm => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hk_pos.ne'⟩)
        (fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk_pos.ne')
        (fun m hm => Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hk_pos.ne')
        (fun d hd => by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]; ring)
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_comm (harmonicNum b)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold harmonicNum
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hm, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 (Nat.dvd_of_mem_divisors hm)) (Finset.mem_Icc.mp hk).2⟩)
      (fun _ _ _ => by positivity)
  have hJ : (∑ k ∈ Finset.Icc 1 b, (k : ℝ) ^ 2 * (v k) ^ 2) ≤
      (π ^ 2 / 6) * ∑ k ∈ Finset.Icc 1 b, jordanTotient2 k * (v k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hj := jordanTotient2_lower_bound (Finset.mem_Icc.mp hk).1
    have hkl : (k : ℝ) ^ 2 ≤ π ^ 2 / 6 * jordanTotient2 k := by
      calc (k : ℝ) ^ 2 = (π ^ 2 / 6) * (6 / π ^ 2 * (k : ℝ) ^ 2) := by field_simp [Real.pi_ne_zero]
        _ ≤ (π ^ 2 / 6) * jordanTotient2 k := mul_le_mul_of_nonneg_left hj (by positivity)
    calc (k : ℝ) ^ 2 * (v k) ^ 2 ≤ (π ^ 2 / 6 * jordanTotient2 k) * (v k) ^ 2 :=
          mul_le_mul_of_nonneg_right hkl (sq_nonneg _)
      _ = π ^ 2 / 6 * (jordanTotient2 k * (v k) ^ 2) := by ring
  have htot := le_trans hbound (mul_le_mul_of_nonneg_left hJ (sq_nonneg _))
  rw [div_le_iff₀ (by positivity : 0 < 2 * π ^ 2 * (harmonicNum b) ^ 2)]
  calc (∑ d ∈ Finset.Icc 1 b, (A d) ^ 2)
      ≤ (harmonicNum b) ^ 2 * (π ^ 2 / 6 * ∑ k ∈ Finset.Icc 1 b, jordanTotient2 k * (v k) ^ 2) := htot
    _ = 1 / 12 * (∑ k ∈ Finset.Icc 1 b, jordanTotient2 k * (v k) ^ 2) * (2 * π ^ 2 * (harmonicNum b) ^ 2) := by ring

theorem farey_energy_upper_harmonic {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2) ≤
    (harmonicNum b) ^ 2 / 12 * ∑ d ∈ Finset.Icc 1 b, (shellA h b d) ^ 2 := by
  rw [farey_energy_eq_sawtooth_gram hh hbh]
  exact sawtooth_gram_upper_harmonic b (shellA h b)

theorem farey_energy_lower_harmonic {h b : ℕ} (hh : 1 ≤ h) (hbh : h ≤ b) :
    (∑ d ∈ Finset.Icc 1 b, (shellA h b d) ^ 2) / (2 * π ^ 2 * (harmonicNum b) ^ 2) ≤
    (∫ u in (0 : ℝ)..1, (shellFareyDiscrepancy h b u) ^ 2) := by
  rw [farey_energy_eq_sawtooth_gram hh hbh]
  exact sawtooth_gram_lower_harmonic (le_trans hh hbh) (shellA h b)

end CasuCasu.SawtoothFareyGram
