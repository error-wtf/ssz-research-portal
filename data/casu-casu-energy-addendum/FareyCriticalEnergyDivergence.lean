import Mathlib
import FareyScaleDecomposition

/-!
# FareyCriticalEnergyDivergence — Mellin–Dirichlet Identity & Unconditional Divergence of `E(h) / h`

Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585` + `FareyScaleDecomposition`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms;
note: the global divergence theorems take the single classical input
`hzero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0` explicitly as a theorem parameter,
using Mathlib's functional equation `riemannZeta_one_sub` to place a zero in `1/2 ≤ Re ρ₀ < 1`).

Formalizes the critical-line Mellin obstruction showing `E(h) / h → +∞`:
- Real step function `scaleCReal x = scaleC ⌊x⌋₊ = ∑_{x/2 < n ≤ x} f(n)` for `x ≥ 1`.
- Exact Dirichlet series `LSeries fareyF s = ζ(s + 1) / ζ(s)` for `Re(s) > 1`.
- Exact Mellin transform `∫₁^∞ C(x) x^{-s-1} dx = ((1 - 2^{-s})/s) * ζ(s + 1) / ζ(s)` for `Re(s) > 1`.
- Exact `L²` equivalence: `IntegrableOn (C(x)²/x²) (Ioi 1) ↔ Summable (C_{j+1}² / ((j+1)(j+2)))`.
- Sharp Cauchy–Schwarz bound `‖F(s)‖ ≤ √I / √(2 Re(s) - 1)` for `Re(s) > 1/2` (via optimized AM–GM).
- Holomorphicity & analytic continuation `F(s) * s * ζ(s) = (1 - 2^{-s}) * ζ(s + 1)` on `Re(s) > 1/2, s ≠ 1`.
- Contradiction from ANY nontrivial zero `ρ` (`0 < Re ρ < 1`, `ζ(ρ) = 0`), yielding
  `¬ Summable (C_{j+1}² / ((j+1)(j+2)))`, `¬ IntegrableOn (C(x)²/x²) (Ioi 1)`, and
  `Tendsto (fun h => E(h) / h) atTop atTop`.

**Honesty note:** This refutes a linear Farey energy bound `E(h) = O(h)` without assuming RH;
it does NOT refute `E(h) = O_ε(h^{1+ε})` and does NOT resolve `CollectiveEnergyBudget` or the
standalone Casu–Casu producer.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.FareyCriticalEnergyDivergence

open CasuCasu.FareyRamanujan
open CasuCasu.FareyScaleDecomposition

/-- Real-variable scale state `C(x) = C_{⌊x⌋₊}`. -/
noncomputable def scaleCReal (x : ℝ) : ℝ := scaleC ⌊x⌋₊

/-- On `[j, j+1)`, `scaleCReal` is identically constant equal to `scaleC j`. -/
theorem scaleCReal_eq_on_Ico {j : ℕ} {x : ℝ} (hx0 : (j : ℝ) ≤ x) (hx1 : x < (j : ℝ) + 1) :
    scaleCReal x = scaleC j := by
  unfold scaleCReal
  have hfl : ⌊x⌋₊ = j := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hx0)).mpr ⟨hx0, hx1⟩
  rw [hfl]

/-- For every `x ≥ 1`, `scaleCReal x = ∑_{x/2 < n ≤ x} f(n)`. -/
theorem scaleCReal_eq_Ioc {x : ℝ} (hx : 1 ≤ x) :
    scaleCReal x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if x / 2 < (n : ℝ) then fareyF n else 0 := by
  unfold scaleCReal scaleC
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  set j := ⌊x⌋₊
  have hj_le : (j : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hiff : j / 2 < n ↔ x / 2 < (n : ℝ) := by
    have hm := Nat.div_add_mod j 2
    have hmod := Nat.mod_lt j (by norm_num : 0 < 2)
    have hq_le : ((j / 2 : ℕ) : ℝ) ≤ x / 2 := by
      have : 2 * ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 * (j / 2) ≤ j)
      linarith
    have hq_lt : x / 2 < ((j / 2 : ℕ) : ℝ) + 1 := by
      have : (j : ℝ) + 1 ≤ 2 * ((j / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : j + 1 ≤ 2 * (j / 2) + 2)
      linarith
    constructor
    · intro hlt
      have : ((j / 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    · intro hlt
      have : ((j / 2 : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt hq_le hlt
      exact_mod_cast this
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩, hiff.mp h1⟩
  · rintro ⟨⟨_, h2⟩, hgt⟩
    exact ⟨hiff.mpr hgt, h2⟩

/-- Helper: `|μ k| ≤ 1` for all `k : ℕ`. -/
private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Helper: for `x > 0`, `(x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ))`. -/
private lemma ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm]

/-- Helper: continuity of `x ↦ (x : ℂ) ^ w` on `Set.Ioi 0`. -/
private lemma aestronglyMeasurable_ofReal_cpow (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (ofReal_cpow_eq_exp (lt_trans zero_lt_one ht) w).symm

private lemma continuousOn_ofReal_cpow (w : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.Ioi (0 : ℝ)) := by
  have hcongr : Set.EqOn (fun x : ℝ => (x : ℂ) ^ w)
      (fun x : ℝ => Complex.exp (w * (Real.log x : ℂ))) (Set.Ioi 0) :=
    fun x hx => ofReal_cpow_eq_exp hx w
  refine ContinuousOn.congr ?_ hcongr
  intro x hx
  have hlog : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx.ne')
  exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)).continuousWithinAt

/-- Helper: `Re (ζ 3) > 0`. -/
private lemma re_zeta_three_pos : 0 < (riemannZeta 3).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
  have hreal : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, inv_pow, one_div]; norm_cast
  have hsumC : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) := by
    refine Summable.of_norm (hreal.congr fun n => ?_)
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    norm_cast; simp [inv_pow]
  have hre := Complex.reCLM.hasSum hsumC.hasSum
  have hval : Complex.reCLM (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = (riemannZeta 3).re := by
    have hz' : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = riemannZeta 3 := by
      rw [hz]; exact tsum_congr fun n => by push_cast; rfl
    rw [hz']; rfl
  rw [hval] at hre
  have hterm : ∀ n : ℕ, Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
    intro n
    rw [Complex.reCLM_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        show (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 3 = ((((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) by
          push_cast; simp [inv_pow], Complex.ofReal_re]
  have hhs := hre.congr_fun fun n => (hterm n).symm
  calc (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by norm_num
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := hhs.summable.le_tsum 0 fun _ _ => by positivity
    _ = (riemannZeta 3).re := hhs.tsum_eq

/-- Exact Dirichlet series identity `LSeries fareyF s = ζ(s + 1) / ζ(s)` for `Re(s) > 1`. -/
theorem LSeries_fareyF_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (fareyF n : ℂ)) s = riemannZeta (s + 1) / riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hs10 : s + 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hLmu : LSeriesSummable (fun n => (μ n : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    simpa [Complex.norm_intCast, ← Complex.norm_real] using abs_moebius_le_one n
  have hL1 : LSeriesSummable (fun _ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) hs
  have hLinv : LSeriesSummable (fun n => (1 : ℂ) / (n : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ hn1 (by linarith)
  have hconv_mu_1 : ∀ n : ℕ, LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ)) n =
      if n = 1 then 1 else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution]
    rw [LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℂ) * (1 : ℂ))]
    simp only [mul_one]
    have hμz := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hμz
    have hsum : (∑ k ∈ n.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / k)) =
        ∑ k ∈ n.divisors, μ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv : n / k ≠ 0 := by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        intro h0; rw [h0, mul_zero] at this; exact hn this.symm
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hdiv, Nat.cast_one, mul_one]
    rw [hsum] at hμz
    have hc : (∑ k ∈ n.divisors, (μ k : ℂ)) = ((if n = 1 then (1 : ℤ) else 0) : ℂ) := by
      exact_mod_cast hμz
    rw [hc]; split_ifs <;> simp
  have hmu_mul := LSeries_convolution' hLmu hL1
  have hL_delta : LSeries (LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ))) s = 1 := by
    rw [show LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ)) =
        fun n => if n = 1 then (1 : ℂ) else 0 from funext hconv_mu_1]
    unfold LSeries; rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro n hn; by_cases h0 : n = 0 <;> simp [LSeries.term, h0, hn]
  have hL1_eq : LSeries (fun _ => (1 : ℂ)) s = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]; unfold LSeries
    exact tsum_congr fun n => by by_cases h0 : n = 0 <;> simp [LSeries.term, h0, Complex.zero_cpow hs0]
  rw [hL_delta, hL1_eq] at hmu_mul
  have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hLmu_eq : LSeries (fun n => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
    field_simp [hz_ne]; exact hmu_mul.symm
  have hLinv_eq : LSeries (fun n => (1 : ℂ) / (n : ℂ)) s = riemannZeta (s + 1) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith : 1 < (s + 1).re)]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term, Complex.zero_cpow hs10]
    · rw [LSeries.term_of_ne_zero h0]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
      ring
  have hconv_f : ∀ n : ℕ,
      LSeries.convolution (fun k => (μ k : ℂ)) (fun r => (1 : ℂ) / (r : ℂ)) n = (fareyF n : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution]
    rw [LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℂ) * ((1 : ℂ) / (b : ℂ)))]
    unfold fareyF; push_cast
    rw [← Nat.sum_div_divisors n (fun r => (μ (n / r) : ℂ) / (r : ℂ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_div_self hd_dvd hn]
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    ring
  rw [← funext hconv_f, LSeries_convolution' hLmu hLinv, hLmu_eq, hLinv_eq]
  ring

/-- Helper: elementary antiderivative `∫_{a}^{b} x^{-s-1} dx = (a^{-s} - b^{-s}) / s` for `0 < a ≤ b`, `s ≠ 0`. -/
private lemma integral_cpow_neg_sub_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : s ≠ 0) :
    (∫ x in Set.Ico a b, (x : ℂ) ^ (-s - 1)) = ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (-s)) / s) ((x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
    have hlog : HasDerivAt (fun t : ℝ => (-s) * (Real.log t : ℂ)) ((-s) * ((x⁻¹ : ℝ) : ℂ)) x :=
      ((Real.hasDerivAt_log hx_pos.ne').ofReal_comp).const_mul (-s)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((-s) * (Real.log t : ℂ)))
        (Complex.exp ((-s) * (Real.log x : ℂ)) * ((-s) * ((x⁻¹ : ℝ) : ℂ))) x :=
      (Complex.hasDerivAt_exp _).comp x hlog
    have hcp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hev : (fun t : ℝ => Complex.exp ((-s) * (Real.log t : ℂ))) =ᶠ[𝓝 x]
          (fun t : ℝ => (t : ℂ) ^ (-s)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht
        exact (ofReal_cpow_eq_exp ht (-s)).symm
      have hval : Complex.exp ((-s) * (Real.log x : ℂ)) * ((-s) * ((x⁻¹ : ℝ) : ℂ)) =
          (-s) * (x : ℂ) ^ (-s - 1) := by
        rw [← ofReal_cpow_eq_exp hx_pos (-s), Complex.ofReal_inv, sub_eq_add_neg,
            Complex.cpow_add _ _ hx_ne, Complex.cpow_neg_one]; ring
      rw [hval] at hexp
      exact hexp.congr_of_eventuallyEq hev.symm
    have h2 := hcp.neg.div_const s
    convert h2 using 1
    field_simp [hs]
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_ofReal_cpow (-s - 1)).mono fun x hx => lt_of_lt_of_le ha hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Helper: elementary real integral `∫_{a}^{∞} x^{-α} dx = a^{1-α} / (α - 1)` for `a > 0`, `α > 1`. -/
private lemma integral_rpow_Ioi {a α : ℝ} (ha : 0 < a) (hα : 1 < α) :
    (∫ x in Set.Ioi a, x ^ (-α)) = a ^ (1 - α) / (α - 1) := by
  have h := integral_Ioi_rpow_of_lt (a := -α) (by linarith : -α < -1) ha
  rw [h, show -α + 1 = 1 - α by ring, show -a ^ (1 - α) / (1 - α) = a ^ (1 - α) / (α - 1) by rw [show 1 - α = -(α - 1) by ring, neg_div_neg_eq]]

/-- Exact Mellin transform identity for `Re(s) > 1`. -/
theorem mellin_scaleCReal_eq {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)) =
      ((1 - (2 : ℂ) ^ (-s)) / s) * (riemannZeta (s + 1) / riemannZeta s) := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
  let g : ℕ → ℝ → ℂ := fun n x =>
    (Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
      (fun t => (fareyF (n + 1) : ℂ) * (t : ℂ) ^ (-s - 1)) x
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1) = ∑' n : ℕ, g n x := by
    intro x hx
    have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [scaleCReal_eq_Ioc hx1, Complex.ofReal_sum, Finset.sum_mul]
    have hsupp : ∀ n : ℕ, g n x ≠ 0 → n < ⌊x⌋₊ := by
      intro n hne
      dsimp only [g] at hne
      by_cases hmem : x ∈ Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)
      · have hle : n + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hmem.1
        omega
      · exfalso; exact hne (Set.indicator_of_notMem hmem _)
    have hfin : (∑' n : ℕ, g n x) = ∑ n ∈ Finset.range ⌊x⌋₊, g n x :=
      tsum_eq_sum fun n hn => by_contra fun hne => hn (Finset.mem_range.mpr (hsupp n hne))
    rw [hfin]
    have hsum_eq :
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          ((if x / 2 < (k : ℝ) then fareyF k else 0 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
        ∑ n ∈ Finset.range ⌊x⌋₊,
          if x / 2 < ((n + 1 : ℕ) : ℝ) then (fareyF (n + 1) : ℂ) * (x : ℂ) ^ (-s - 1) else 0 := by
      refine Finset.sum_nbij' (fun k => k - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Nat.succ_le_of_lt this⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro n _; omega
      · intro k hk
        have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show k - 1 + 1 = k by omega]
        split_ifs <;> simp
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (Nat.floor_le (by linarith))
    dsimp only [g]
    have h2eq : ((2 * (n + 1) : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    by_cases hgt : x / 2 < ((n + 1 : ℕ) : ℝ)
    · have hmem : x ∈ Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ) :=
        ⟨hn_le, by rw [h2eq]; linarith⟩
      rw [ite_eq_left hgt, Set.indicator_of_mem hmem]
    · have hnot : x ∉ Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ) :=
        fun hm => hgt (by have hlt := hm.2; rw [h2eq] at hlt; linarith)
      rw [ite_eq_right hgt, Set.indicator_of_notMem hnot]
  have hmeas_g : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro n
    exact (aestronglyMeasurable_const.mul (aestronglyMeasurable_ofReal_cpow (-s - 1))).indicator measurableSet_Ico
  have hint_norm : ∀ n : ℕ,
      (∫⁻ x in Set.Ioi (1 : ℝ), ‖g n x‖ₑ) ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    intro n
    have ha_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hbound : ∀ x : ℝ, ‖g n x‖ ≤
        (Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
          (fun _ => ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) x := by
      intro x
      dsimp only [g]
      by_cases hm : x ∈ Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
        have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hm.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
        have hpow : x ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos ha_pos hm.1 (by linarith)
        calc |fareyF (n + 1)| * x ^ (-s.re - 1)
            ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
              mul_le_mul (abs_fareyF_le_one _) hpow (Real.rpow_nonneg hx_pos.le _) zero_le_one
          _ = ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := one_mul _
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero]
    calc ∫⁻ x in Set.Ioi (1 : ℝ), ‖g n x‖ₑ
        ≤ ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal
            ((Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
              (fun _ => ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) x) :=
          lintegral_mono fun x => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound x)
      _ ≤ ∫⁻ x, ENNReal.ofReal
            ((Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
              (fun _ => ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) x) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) *
            volume (Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)) := by
          have : (fun x => ENNReal.ofReal
              ((Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
                (fun _ => ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) x)) =
              (Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)).indicator
                (fun _ => ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
            ext x; by_cases hm : x ∈ Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
          rw [this, lintegral_indicator measurableSet_Ico, setLIntegral_const]
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
          congr 1
          have hlen : ((2 * (n + 1) : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [hlen]
          calc ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) * ((n + 1 : ℕ) : ℝ)
              = ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) * ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ((n + 1 : ℕ) : ℝ) ^ ((-s.re - 1) + 1) := (Real.rpow_add ha_pos _ _).symm
            _ = ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by ring_nf
  have hsum_fin : (∑' n : ℕ, ∫⁻ x in Set.Ioi (1 : ℝ), ‖g n x‖ₑ) ≠ ⊤ := by
    have hsumR : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ s.re) :=
        Real.summable_one_div_nat_rpow.mpr hs
      refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    have hle : (∑' n : ℕ, ∫⁻ x in Set.Ioi (1 : ℝ), ‖g n x‖ₑ) ≤
        ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-s.re)) :=
      ENNReal.tsum_le_tsum hint_norm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsumR] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hswap := MeasureTheory.integral_tsum hmeas_g hsum_fin
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, hswap]
  have hterm : ∀ n : ℕ, (∫ x in Set.Ioi (1 : ℝ), g n x) =
      ((1 - (2 : ℂ) ^ (-s)) / s) * LSeries.term (fun k => (fareyF k : ℂ)) s (n + 1) := by
    intro n
    set A := Set.Ico ((n + 1 : ℕ) : ℝ) ((2 * (n + 1) : ℕ) : ℝ)
    have ha_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hb_ge : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * (n + 1))
    have hae : (A ∩ Set.Ioi (1 : ℝ)) =ᵐ[volume] A := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null (fun _ ht => absurd ht.1.1 ht.2) measure_empty
      · have hsub1 : A \ (A ∩ Set.Ioi (1 : ℝ)) ⊆ {(1 : ℝ)} := by
          intro t ⟨htA, htnot⟩
          have h1 : 1 ≤ t := le_trans (by exact_mod_cast Nat.succ_pos n) htA.1
          have h2 : ¬ 1 < t := fun h => htnot ⟨htA, h⟩
          exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp h2) h1)
        exact measure_mono_null hsub1 Real.volume_singleton
    have hrestrict : (∫ x in Set.Ioi (1 : ℝ), g n x) =
        ∫ x in A, (fareyF (n + 1) : ℂ) * (x : ℂ) ^ (-s - 1) := by
      dsimp only [g]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
          Set.inter_comm, MeasureTheory.setIntegral_congr_set hae]
    rw [hrestrict, MeasureTheory.integral_const_mul, integral_cpow_neg_sub_one ha_pos hb_ge hs0]
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
    have hmul_cpow : (((2 * (n + 1) : ℕ) : ℝ) : ℂ) ^ (-s) =
        (2 : ℂ) ^ (-s) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
      have : (((2 * (n + 1) : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg _)]
      norm_cast
    rw [hmul_cpow, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]
    have hns : (n.succ : ℕ) = n + 1 := rfl
    rw [hns]; push_cast; ring
  simp_rw [hterm, tsum_mul_left]
  rw [← LSeries_fareyF_eq hs]
  congr 1
  have hLf : LSeriesSummable (fun k => (fareyF k : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun k _ => ?_) hs
    simpa [Complex.norm_real] using abs_fareyF_le_one k
  have hshift := (hasSum_nat_add_iff' 1).mpr hLf.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  exact hshift.tsum_eq

/-- Exact `L²` equivalence between `∫₁^∞ C(x)²/x² dx` and `∑_{j≥1} C_j²/(j(j+1))`. -/
theorem scaleCReal_L2_eq_tsum :
    (IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume ↔
      Summable (fun j : ℕ => scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))) := by
  let S : ℕ → Set ℝ := fun j => Set.Ico ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    have : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((a + 2 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 2 ≤ b + 1)
        linarith
      · have : ((b + 2 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 2 ≤ a + 1)
        linarith
    exact hab this
  have hunion : (⋃ j : ℕ, S j) = Set.Ici (1 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨j, hj, _⟩; exact le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)) hj
    · intro hx
      refine ⟨⌊x⌋₊ - 1, ?_, ?_⟩
      · have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
        rw [show ⌊x⌋₊ - 1 + 1 = ⌊x⌋₊ by omega]; exact Nat.floor_le (by linarith)
      · have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
        rw [show ⌊x⌋₊ - 1 + 2 = ⌊x⌋₊ + 1 by omega]; push_cast; exact Nat.lt_floor_add_one x
  have hae_set : Set.Ioi (1 : ℝ) =ᵐ[volume] Set.Ici (1 : ℝ) := Ioi_ae_eq_Ici
  have hpiece : ∀ j : ℕ,
      (∫⁻ x in S j, ENNReal.ofReal (scaleCReal x ^ 2 / x ^ 2)) =
        ENNReal.ofReal (scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
    intro j
    have ha_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hb_ge : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ j + 2)
    have hcongr : ∀ x ∈ S j, scaleCReal x ^ 2 / x ^ 2 = scaleC (j + 1) ^ 2 * x ^ (-2 : ℝ) := by
      intro x hx
      rw [scaleCReal_eq_on_Ico hx.1 (by have := hx.2; push_cast at this ⊢; linarith)]
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast,
          div_eq_mul_inv]
    have hcont : ContinuousOn (fun x : ℝ => scaleC (j + 1) ^ 2 * x ^ (-2 : ℝ))
        (Set.Icc ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ)) :=
      continuousOn_const.mul fun x hx =>
        (Real.continuousAt_rpow_const x (-2) (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
    have hint : IntegrableOn (fun x : ℝ => scaleC (j + 1) ^ 2 * x ^ (-2 : ℝ)) (S j) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have heq_int : (∫ x in S j, scaleC (j + 1) ^ 2 * x ^ (-2 : ℝ)) =
        scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hb_ge,
          integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
            rw [Set.uIcc_of_le hb_ge] at h0; linarith [h0.1]⟩)]
      have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := ha_pos
      have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 2)
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
      push_cast; field_simp [h1.ne', h2.ne']; ring
    have hae_nn : ∀ᵐ x ∂(volume.restrict (S j)), 0 ≤ scaleC (j + 1) ^ 2 * x ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_trans ha_pos.le hx.1) _)
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ico (fun x hx => by rw [hcongr x hx]),
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae_nn, heq_int]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (volume.restrict (Set.Ioi 1)) := by
    have hfl_m : Measurable scaleCReal := (measurable_of_countable scaleC).comp Nat.measurable_floor
    exact ((hfl_m.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable
  have hlint : (∫⁻ x in Set.Ioi (1 : ℝ), ‖scaleCReal x ^ 2 / x ^ 2‖ₑ) =
      ∑' j : ℕ, ENNReal.ofReal (scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
    simp_rw [show ∀ x : ℝ, ‖scaleCReal x ^ 2 / x ^ 2‖ₑ = ENNReal.ofReal (scaleCReal x ^ 2 / x ^ 2) from
      fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]]
    rw [MeasureTheory.setLIntegral_congr hae_set, ← hunion,
        MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ico) hdisj]
    exact tsum_congr hpiece
  constructor
  · intro hI
    have hfin : (∫⁻ x in Set.Ioi (1 : ℝ), ‖scaleCReal x ^ 2 / x ^ 2‖ₑ) ≠ ⊤ := hI.hasFiniteIntegral.ne
    rw [hlint] at hfin
    have hsr : Summable (fun j : ℕ => (ENNReal.ofReal (scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))).toReal) :=
      ENNReal.summable_toReal hfin
    exact hsr.congr fun j => ENNReal.toReal_ofReal (by positivity)
  · intro hsum
    refine ⟨hmeas, ?_⟩
    show (∫⁻ x in Set.Ioi (1 : ℝ), ‖scaleCReal x ^ 2 / x ^ 2‖ₑ) < ⊤
    rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
    exact ENNReal.ofReal_lt_top

/-- Sharp Cauchy–Schwarz bound via optimized AM–GM:
`‖∫₁^∞ C(x) x^{-s-1} dx‖ ≤ √I / √(2 Re(s) - 1)` for `Re(s) > 1/2`. -/
theorem mellin_integrable_and_bound
    (hI : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun x : ℝ => (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume ∧
    ‖∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
      Real.sqrt (∫ x in Set.Ioi (1 : ℝ), scaleCReal x ^ 2 / x ^ 2) / Real.sqrt (2 * s.re - 1) := by
  set I := ∫ x in Set.Ioi (1 : ℝ), scaleCReal x ^ 2 / x ^ 2
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity
  have hα : 1 < 2 * s.re := by linarith
  have hden_pos : 0 < 2 * s.re - 1 := by linarith
  have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-(2 * s.re))) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hrpow_val : (∫ x in Set.Ioi (1 : ℝ), x ^ (-(2 * s.re))) = 1 / (2 * s.re - 1) := by
    have := integral_rpow_Ioi (a := 1) (α := 2 * s.re) zero_lt_one hα
    rwa [Real.one_rpow] at this
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hfl_m : Measurable (fun x : ℝ => (scaleCReal x : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_of_countable scaleC).comp Nat.measurable_floor)
    exact hfl_m.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow (-s - 1))
  have hamgm : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖(scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
        (1 / (2 * t)) * (scaleCReal x ^ 2 / x ^ 2) + (t / 2) * x ^ (-(2 * s.re)) := by
    intro t ht x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
    have hsplit : x ^ (-s.re - 1) = x ^ (-1 : ℝ) * x ^ (-s.re) := by
      rw [← Real.rpow_add hx_pos]; ring_nf
    rw [hsplit, Real.rpow_neg_one]
    have hsq : 0 ≤ (|scaleCReal x| * x⁻¹ - t * x ^ (-s.re)) ^ 2 := sq_nonneg _
    have ha2 : (|scaleCReal x| * x⁻¹) ^ 2 = scaleCReal x ^ 2 / x ^ 2 := by
      rw [mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
    have hb2 : (x ^ (-s.re)) ^ 2 = x ^ (-(2 * s.re)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; ring_nf
    have h2t : 0 < 2 * t := by linarith
    have hexp : |scaleCReal x| * (x⁻¹ * x ^ (-s.re)) =
        (|scaleCReal x| * x⁻¹) * x ^ (-s.re) := by ring
    rw [hexp]
    have hkey : 2 * t * ((|scaleCReal x| * x⁻¹) * x ^ (-s.re)) ≤
        scaleCReal x ^ 2 / x ^ 2 + t ^ 2 * x ^ (-(2 * s.re)) := by
      rw [← ha2, ← hb2]; nlinarith
    rw [show (1 / (2 * t)) * (scaleCReal x ^ 2 / x ^ 2) + (t / 2) * x ^ (-(2 * s.re)) =
        (scaleCReal x ^ 2 / x ^ 2 + t ^ 2 * x ^ (-(2 * s.re))) / (2 * t) by field_simp [ht.ne']]
    exact (le_div_iff₀' h2t).mpr hkey
  have hint : IntegrableOn (fun x : ℝ => (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume := by
    refine Integrable.mono' ((hI.const_mul (1 / 2)).add (hrpow_int.const_mul (1 / 2))) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa using hamgm 1 zero_lt_one x hx
  refine ⟨hint, ?_⟩
  by_cases hI0 : I = 0
  · have hae0 : (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) =ᵐ[volume.restrict (Set.Ioi 1)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => by positivity) hI).mp hI0
    have hint0 : (∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with x hx0 hgt
      have hx_pos : 0 < x := lt_trans zero_lt_one hgt
      have hc0 : scaleCReal x = 0 := by
        have hsq0 : scaleCReal x ^ 2 = 0 := by
          rcases div_eq_zero_iff.mp hx0 with h | h
          · exact h
          · exact absurd h (pow_ne_zero 2 hx_pos.ne')
        exact sq_eq_zero_iff.mp hsq0
      simp [hc0]
    simp [hint0, hI0]
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    set t := Real.sqrt (I * (2 * s.re - 1))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos hI_pos hden_pos)
    have hmaj_int : IntegrableOn
        (fun x : ℝ => (1 / (2 * t)) * (scaleCReal x ^ 2 / x ^ 2) + (t / 2) * x ^ (-(2 * s.re)))
        (Set.Ioi 1) volume :=
      Integrable.add (hI.const_mul (1 / (2 * t))) (hrpow_int.const_mul (t / 2))
    calc ‖∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖(scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ),
            ((1 / (2 * t)) * (scaleCReal x ^ 2 / x ^ 2) + (t / 2) * x ^ (-(2 * s.re))) :=
          MeasureTheory.setIntegral_mono_on hint.norm hmaj_int measurableSet_Ioi (hamgm t ht_pos)
      _ = (1 / (2 * t)) * I + (t / 2) * (1 / (2 * s.re - 1)) := by
          rw [MeasureTheory.integral_add (hI.const_mul _) (hrpow_int.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hrpow_val]
      _ = Real.sqrt I / Real.sqrt (2 * s.re - 1) := by
          have hsI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
          have hsD : Real.sqrt (2 * s.re - 1) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
          have ht_eq : t = Real.sqrt I * Real.sqrt (2 * s.re - 1) := Real.sqrt_mul hI_nn _
          rw [ht_eq]
          have h1 : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_nn
          have h2 : Real.sqrt (2 * s.re - 1) ^ 2 = 2 * s.re - 1 := Real.sq_sqrt hden_pos.le
          field_simp [hsI, hsD]
          nlinarith [h1, h2]

/-- Holomorphicity of the Mellin transform `F(s)` on `{s ∈ ℂ | 1/2 < Re(s)}` when `I < ∞`. -/
theorem mellin_differentiableOn_half_plane
    (hI : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀_gt : 1 / 2 < s₀.re := hs₀
  set δ : ℝ := (s₀.re - 1 / 2) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hgt : 1 / 2 < (((s₀.re - 2 * δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; dsimp only [δ]; linarith
  let bound : ℝ → ℝ := fun x =>
    (1 / δ) * ‖(scaleCReal x : ℂ) * (x : ℂ) ^ (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1)‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((mellin_integrable_and_bound hI hgt).1.norm).const_mul (1 / δ)
  let Φ : ℂ → ℝ → ℂ := fun s x => (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)
  let Φ' : ℂ → ℝ → ℂ := fun s x => -((Real.log x : ℂ) * ((scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)))
  have hF_deriv : HasDerivAt (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), Φ s x)
      (∫ x in Set.Ioi (1 : ℝ), Φ' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
      (bound := bound) (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun s => ?_
      have hfl_m : Measurable (fun x : ℝ => (scaleCReal x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((measurable_of_countable scaleC).comp Nat.measurable_floor)
      exact hfl_m.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow (-s - 1))
    · exact (mellin_integrable_and_bound hI hs₀_gt).1
    · have hfl_m : Measurable (fun x : ℝ => (scaleCReal x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((measurable_of_countable scaleC).comp Nat.measurable_floor)
      have hlog_m : Measurable (fun x : ℝ => (Real.log x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp Real.measurable_log
      exact (hlog_m.aestronglyMeasurable.mul (hfl_m.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow (-s₀ - 1)))).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs_ball
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hs_re : s₀.re - δ < s.re := by
        have hd : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
        have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
        simp only [Complex.sub_re] at this; linarith [(abs_lt.mp this).1]
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := by
        have h1 : Real.log (x ^ δ) ≤ x ^ δ := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)]
        rw [Real.log_rpow hx_pos] at h1
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      dsimp only [Φ', bound]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hr1 : (-s - 1).re = -s.re - 1 := by simp
      have hr2 : (-((s₀.re - 2 * δ : ℝ) : ℂ) - 1).re = -(s₀.re - 2 * δ) - 1 := by simp
      rw [hr1, hr2]
      calc Real.log x * (|scaleCReal x| * x ^ (-s.re - 1))
          ≤ ((1 / δ) * x ^ δ) * (|scaleCReal x| * x ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_right hlog_le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx_pos.le _))
        _ = (1 / δ) * (|scaleCReal x| * x ^ (δ - s.re - 1)) := by
            have hxpow : x ^ δ * x ^ (-s.re - 1) = x ^ (δ - s.re - 1) := by
              rw [← Real.rpow_add hx_pos]; ring_nf
            rw [mul_assoc, mul_left_comm (x ^ δ), hxpow]
        _ ≤ (1 / δ) * (|scaleCReal x| * x ^ (-(s₀.re - 2 * δ) - 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
          ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s :=
        h1.const_cpow (Or.inl (by exact_mod_cast hx_pos.ne'))
      have h3 := h2.const_mul (scaleCReal x : ℂ)
      rw [← Complex.ofReal_log hx_pos.le] at h3
      dsimp only [Φ, Φ']
      convert h3 using 1
      ring
  exact hF_deriv.differentiableAt.differentiableWithinAt

/-- Analytic continuation of the Mellin identity to `{s ∈ ℂ | 1/2 < Re(s) ∧ s ≠ 1}` when `I < ∞`. -/
theorem mellin_identity_half_plane
    (hI : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    (∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-s - 1)) * s * riemannZeta s =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta (s + 1) := by
  let U : Set ℂ := {w : ℂ | 1 / 2 < w.re}
  let F : ℂ → ℂ := fun w => ∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-w - 1)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let U1 : Set ℂ := U \ {1}
  have hU1_open : IsOpen U1 := hU_open.sdiff isClosed_singleton
  have hU1_conn : IsPreconnected U1 := by
    have hmem_path : ∀ z ∈ U1, JoinedIn U1 z (2 : ℂ) := by
      intro z ⟨hz_re, hz_ne⟩
      have hz_re' : 1 / 2 < z.re := hz_re
      by_cases him : z.im = 0
      · have hre_ne : z.re ≠ 1 := fun h => hz_ne (Complex.ext h him)
        let w : ℂ := ⟨z.re, 1⟩
        have h1 : JoinedIn U1 z w := by
          have hpc := (convex_segment z w).isPathConnected ⟨z, left_mem_segment ℝ z w⟩
          exact (hpc.joinedIn z (left_mem_segment ℝ z w) w (right_mem_segment ℝ z w)).mono fun p hp => by
            rcases hp with ⟨a, b, _, _, hab, rfl⟩
            have hp_re : (a • z + b • w).re = z.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]
              linear_combination z.re * hab
            refine ⟨?_, ?_⟩
            · change 1 / 2 < (a • z + b • w).re; linarith
            · intro h; rw [Set.mem_singleton_iff] at h
              have := congrArg Complex.re h; rw [hp_re, Complex.one_re] at this; exact hre_ne this
        have h2 : JoinedIn U1 w (2 : ℂ) := by
          have hpc := (convex_segment w (2 : ℂ)).isPathConnected ⟨w, left_mem_segment ℝ w 2⟩
          exact (hpc.joinedIn w (left_mem_segment ℝ w 2) 2 (right_mem_segment ℝ w 2)).mono fun p hp => by
            rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
            have hp_re : (a • w + b • (2 : ℂ)).re = a * z.re + b * 2 := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, w]; norm_num
            have hp_im : (a • w + b • (2 : ℂ)).im = a := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, w]; norm_num
            refine ⟨?_, ?_⟩
            · change 1 / 2 < (a • w + b • (2 : ℂ)).re; rw [hp_re]
              rcases eq_or_lt_of_le hb with rfl | hb_pos
              · have : a = 1 := by linarith
                subst this; linarith
              · nlinarith
            · intro h; rw [Set.mem_singleton_iff] at h
              have hre1 : a * z.re + b * 2 = 1 := by have := congrArg Complex.re h; rwa [hp_re, Complex.one_re] at this
              have him0 : a = 0 := by have := congrArg Complex.im h; rwa [hp_im, Complex.one_im] at this
              have hb1 : b = 1 := by linarith
              rw [him0, hb1] at hre1; norm_num at hre1
        exact h1.trans h2
      · have hpc := (convex_segment z (2 : ℂ)).isPathConnected ⟨z, left_mem_segment ℝ z 2⟩
        exact (hpc.joinedIn z (left_mem_segment ℝ z 2) 2 (right_mem_segment ℝ z 2)).mono fun p hp => by
          rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
          have hp_re : (a • z + b • (2 : ℂ)).re = a * z.re + b * 2 := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]; norm_num
          have hp_im : (a • z + b • (2 : ℂ)).im = a * z.im := by
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; norm_num
          refine ⟨?_, ?_⟩
          · change 1 / 2 < (a • z + b • (2 : ℂ)).re; rw [hp_re]
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have : a = 1 := by linarith
              subst this; linarith
            · nlinarith
          · intro h; rw [Set.mem_singleton_iff] at h
            have hre1 : a * z.re + b * 2 = 1 := by have := congrArg Complex.re h; rwa [hp_re, Complex.one_re] at this
            have him0 : a * z.im = 0 := by have := congrArg Complex.im h; rwa [hp_im, Complex.one_im] at this
            have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
            have hb1 : b = 1 := by linarith
            rw [ha0, hb1] at hre1; norm_num at hre1
    have h2in : (2 : ℂ) ∈ U1 := ⟨by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
    have hconn : IsConnected U1 :=
      (show IsPathConnected U1 from ⟨2, h2in, fun {y} hy => (hmem_path y hy).symm⟩).isConnected
    exact hconn.isPreconnected
  let L : ℂ → ℂ := fun w => F w * w * riemannZeta w
  let R : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (-w)) * riemannZeta (w + 1)
  have hF_diff : DifferentiableOn ℂ F U1 := (mellin_differentiableOn_half_plane hI).mono Set.sdiff_subset
  have hL_an : AnalyticOnNhd ℂ L U1 := by
    refine DifferentiableOn.analyticOnNhd ?_ hU1_open
    intro w hw
    have hz : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw.2
    exact (((hF_diff.differentiableAt (hU1_open.mem_nhds hw)).mul differentiableAt_id).mul hz).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U1 := by
    refine DifferentiableOn.analyticOnNhd ?_ hU1_open
    intro w hw
    have hw1 : w + 1 ≠ 1 := by
      intro h
      have hw0 : w = 0 := by linear_combination h
      have hr : 1 / 2 < w.re := hw.1
      rw [hw0, Complex.zero_re] at hr; norm_num at hr
    have hz1 : DifferentiableAt ℂ (fun u => riemannZeta (u + 1)) w :=
      (differentiableAt_riemannZeta hw1).comp w (differentiableAt_id.add_const 1)
    have hpow : DifferentiableAt ℂ (fun u => 1 - (2 : ℂ) ^ (-u)) w :=
      (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num)))
    exact (hpow.mul hz1).differentiableWithinAt
  have h2_mem : (2 : ℂ) ∈ U1 := ⟨by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_re : 1 < w.re := by
      have hd : ‖w - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := (Complex.abs_re_le_norm (w - 2)).trans_lt hd
      simp only [Complex.sub_re] at this; norm_num at this; linarith [(abs_lt.mp this).1]
    have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re; norm_num at hw_re
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re.le
    dsimp only [L, R, F]
    rw [mellin_scaleCReal_eq hw_re]
    field_simp [hw0, hzw]
  have heq_U1 : Set.EqOn L R U1 := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU1_conn h2_mem hev
  exact heq_U1 ⟨hs, hs1⟩

/-- Unconditional divergence of `∑_{j≥1} C_j² / (j(j+1))` from ANY nontrivial zero of `ζ`. -/
theorem not_summable_scaleC_sq_of_nontrivial_zero
    (hzero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0) :
    ¬ Summable (fun j : ℕ => scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
  intro hsum
  have hI : IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume :=
    scaleCReal_L2_eq_tsum.mpr hsum
  rcases hzero with ⟨ρ, hρ0, hρ1, hζρ⟩
  have hρ₀ : ∃ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re ∧ ρ₀.re < 1 ∧ riemannZeta ρ₀ = 0 := by
    by_cases hhalf : 1 / 2 ≤ ρ.re
    · exact ⟨ρ, hhalf, hρ1, hζρ⟩
    · refine ⟨1 - ρ, by simp; linarith, by simp; linarith, ?_⟩
      rw [riemannZeta_one_sub (fun n h => by
            have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
            (fun h => by rw [h, Complex.one_re] at hρ1; norm_num at hρ1)]
      simp [hζρ]
  rcases hρ₀ with ⟨ρ₀, hre_ge, hre_lt, hζ₀⟩
  have hρ₀_ne0 : ρ₀ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre_ge; norm_num at hre_ge
  have hρ₀_ne1 : ρ₀ ≠ 1 := by intro h; rw [h, Complex.one_re] at hre_lt; norm_num at hre_lt
  have hpow_ne : 1 - (2 : ℂ) ^ (-ρ₀) ≠ 0 := by
    intro h
    have heq : (2 : ℂ) ^ (-ρ₀) = 1 := by linear_combination -h
    have hn : ‖(2 : ℂ) ^ (-ρ₀)‖ = 1 := by rw [heq, norm_one]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
    simp only [Complex.neg_re] at hn
    have hlt : (2 : ℝ) ^ (-ρ₀.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
    linarith
  have hζ1_ne : riemannZeta (ρ₀ + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hRHS_ne : (1 - (2 : ℂ) ^ (-ρ₀)) * riemannZeta (ρ₀ + 1) ≠ 0 :=
    mul_ne_zero hpow_ne hζ1_ne
  set I := ∫ x in Set.Ioi (1 : ℝ), scaleCReal x ^ 2 / x ^ 2
  have hI_nn : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity
  let δ : ℕ → ℝ := fun n => (1 - ρ₀.re) / ((n : ℝ) + 2)
  let sn : ℕ → ℂ := fun n => ρ₀ + ((δ n : ℝ) : ℂ)
  have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hsn_gt : ∀ n, 1 / 2 < (sn n).re := fun n => by
    simp only [sn, Complex.add_re, Complex.ofReal_re]; linarith [hδ_pos n]
  have hsn_lt1 : ∀ n, (sn n).re < 1 := fun n => by
    simp only [sn, Complex.add_re, Complex.ofReal_re, δ]
    have hfrac : (1 - ρ₀.re) / ((n : ℝ) + 2) < 1 - ρ₀.re :=
      div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hsn_ne1 : ∀ n, sn n ≠ 1 := fun n h => by
    have := congrArg Complex.re h; rw [Complex.one_re] at this; linarith [hsn_lt1 n]
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsn_tendsto : Tendsto sn atTop (𝓝 ρ₀) := by
    simpa [sn] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_tendsto)
  have hRHS_tendsto : Tendsto (fun n => (1 - (2 : ℂ) ^ (-(sn n))) * riemannZeta (sn n + 1)) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (-ρ₀)) * riemannZeta (ρ₀ + 1))) := by
    have hcp1 : ContinuousAt (fun w : ℂ => 1 - (2 : ℂ) ^ (-w)) ρ₀ :=
      continuousAt_const.sub (continuousAt_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
    have hne1 : ρ₀ + 1 ≠ 1 := fun h => hρ₀_ne0 (by linear_combination h)
    have hcp2 : ContinuousAt (fun w : ℂ => riemannZeta (w + 1)) ρ₀ :=
      (differentiableAt_riemannZeta hne1).continuousAt.comp (f := fun w : ℂ => w + 1) (continuousAt_id.add continuousAt_const)
    exact (hcp1.mul hcp2).tendsto.comp hsn_tendsto
  have hζ_deriv := (differentiableAt_riemannZeta hρ₀_ne1).hasDerivAt
  have hslope : Tendsto (fun n => ‖(riemannZeta (sn n) - riemannZeta ρ₀) / (sn n - ρ₀)‖) atTop
      (𝓝 ‖deriv riemannZeta ρ₀‖) := by
    have hsub : ∀ n, sn n ≠ ρ₀ := fun n h => by
      have := congrArg Complex.re h; simp only [sn, Complex.add_re, Complex.ofReal_re] at this
      linarith [hδ_pos n]
    exact (((hasDerivAt_iff_tendsto_slope.mp hζ_deriv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_tendsto
        (Filter.Eventually.of_forall hsub))).norm).congr fun n => by simp [slope_def_field]
  let g_bd : ℕ → ℝ := fun n =>
    (Real.sqrt I / Real.sqrt 2) * ‖sn n‖ *
      ‖(riemannZeta (sn n) - riemannZeta ρ₀) / (sn n - ρ₀)‖ * Real.sqrt (δ n)
  have hsqrt_t : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hδ_tendsto
  have hbound_LHS : Tendsto g_bd atTop (𝓝 0) := by
    have hlim := ((tendsto_const_nhds (x := Real.sqrt I / Real.sqrt 2)).mul hsn_tendsto.norm).mul hslope
    have hlim2 := hlim.mul hsqrt_t
    rwa [mul_zero] at hlim2
  have hLHS_norm : Tendsto (fun n => ‖(1 - (2 : ℂ) ^ (-(sn n))) * riemannZeta (sn n + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound_LHS
    rw [← mellin_identity_half_plane hI (hsn_gt n) (hsn_ne1 n), norm_mul, norm_mul]
    have hF_bd := (mellin_integrable_and_bound hI (hsn_gt n)).2
    have h2re : 2 * δ n ≤ 2 * (sn n).re - 1 := by
      simp only [sn, Complex.add_re, Complex.ofReal_re]; linarith
    have hF_bd' : ‖∫ x in Set.Ioi (1 : ℝ), (scaleCReal x : ℂ) * (x : ℂ) ^ (-(sn n) - 1)‖ ≤
        Real.sqrt I / Real.sqrt (2 * δ n) :=
      hF_bd.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg I)
        (Real.sqrt_pos.mpr (by linarith [hδ_pos n])) (Real.sqrt_le_sqrt h2re))
    have hζ_eq : ‖riemannZeta (sn n)‖ = ‖(riemannZeta (sn n) - riemannZeta ρ₀) / (sn n - ρ₀)‖ * δ n := by
      have hdiff : sn n - ρ₀ = ((δ n : ℝ) : ℂ) := by dsimp only [sn]; ring
      rw [hζ₀, sub_zero, hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hδ_pos n).le]
      field_simp [(hδ_pos n).ne']
    have hsimp : (Real.sqrt I / Real.sqrt (2 * δ n)) * ‖sn n‖ *
        (‖(riemannZeta (sn n) - riemannZeta ρ₀) / (sn n - ρ₀)‖ * δ n) = g_bd n := by
      dsimp only [g_bd]
      have hsq2 : Real.sqrt (2 * δ n) = Real.sqrt 2 * Real.sqrt (δ n) := Real.sqrt_mul (by norm_num) _
      have hsδ_ne : Real.sqrt (δ n) ≠ 0 := (Real.sqrt_pos.mpr (hδ_pos n)).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hδ_eq : δ n = Real.sqrt (δ n) * Real.sqrt (δ n) := (Real.mul_self_sqrt (hδ_pos n).le).symm
      rw [hsq2]; conv_lhs => rw [hδ_eq]
      field_simp [hsδ_ne, hs2_ne]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    rw [hζ_eq, ← hsimp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF_bd' (norm_nonneg _)) (by positivity)
  have hRHS_pos : 0 < ‖(1 - (2 : ℂ) ^ (-ρ₀)) * riemannZeta (ρ₀ + 1)‖ := norm_pos_iff.mpr hRHS_ne
  have hzero_eq : ‖(1 - (2 : ℂ) ^ (-ρ₀)) * riemannZeta (ρ₀ + 1)‖ = 0 :=
    tendsto_nhds_unique hRHS_tendsto.norm hLHS_norm
  linarith

/-- Unconditional divergence of `∫₁^∞ C(x)² / x² dx` from any nontrivial zero of `ζ`. -/
theorem not_integrableOn_scaleCReal_sq_of_nontrivial_zero
    (hzero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0) :
    ¬ IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioi 1) volume :=
  fun hI => not_summable_scaleC_sq_of_nontrivial_zero hzero (scaleCReal_L2_eq_tsum.mp hI)

/-- Unconditional divergence `lim_{h → ∞} E(h) / h = +∞` from any nontrivial zero of `ζ`. -/
theorem farey_energy_div_h_tendsto_top_of_nontrivial_zero
    (hzero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0) :
    Tendsto (fun h : ℕ => (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) / (h : ℝ))
      atTop atTop := by
  have hnsum := not_summable_scaleC_sq_of_nontrivial_zero hzero
  have hz_pos := re_zeta_three_pos
  rw [Filter.tendsto_atTop]
  intro M
  have hc_pos : 0 < 1 / (6 * (riemannZeta 3).re) := by positivity
  have hbig : ∃ J : ℕ, (M + 1) * (6 * (riemannZeta 3).re) ≤
      ∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    by_contra hall
    push Not at hall
    apply hnsum
    refine summable_of_sum_range_le (c := (M + 1) * (6 * (riemannZeta 3).re)) (fun j => by positivity) fun J => ?_
    have heq : (∑ j ∈ Finset.range J, scaleC (j + 1) ^ 2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) =
        ∑ k ∈ Finset.Icc 1 J, scaleC k ^ 2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro j _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro j _; rfl
    rw [heq]; exact (hall J).le
  rcases hbig with ⟨J, hJ⟩
  obtain ⟨H, _, hH⟩ := farey_energy_div_h_liminf_partial J (by norm_num : (0 : ℝ) < 1)
  refine Filter.eventually_atTop.mpr ⟨H, fun h hh => ?_⟩
  have h1 := hH h hh
  have h2 : M + 1 ≤ (1 / (6 * (riemannZeta 3).re)) *
      ∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    calc M + 1 = (1 / (6 * (riemannZeta 3).re)) * ((M + 1) * (6 * (riemannZeta 3).re)) := by
            field_simp [hz_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ hc_pos.le
  linarith

end CasuCasu.FareyCriticalEnergyDivergence
