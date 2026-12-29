import Mathlib
import FareyCollectiveEnergyFlux
import FareyA11GroundEnergy
import FareyA11MellinObstruction

/-!
# B14CollectiveMellinEnergy — Exact Tonelli Transfer & Critical Amplifier for Collective Farey Energy

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareyCollectiveEnergyFlux`
+ `FareyA11GroundEnergy` + `FareyA11MellinObstruction`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`,
0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- Weighted `L²` energies `weightedEnergyTf ε` and `weightedCollectiveEnergy ε` in `ENNReal`,
  together with the series representation `collectiveWindowEnergy X` of `fareyWindowEnergyT X`
  (`collectiveWindowEnergy_eq_fareyWindowEnergyT` for `0 ≤ X`, agreeing with
  `fareyWindowEnergy X` for `1 ≤ X`).
- Exact Dirichlet series of the second Jordan totient `jordanTotient2_lseries_eq`:
  for `3 < s.re`,
  `HasSum (fun k : ℕ => (jordanTotient2 (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s) (riemannZeta (s - 2) / riemannZeta s)`,
  and its positive real specialization `tsum_jordanTotient2_div_rpow` for `ε > 0`.
- Energy amplifier `energyAmplifier ε = Re ζ(1 + 2ε) / (12 Re ζ(3 + 2ε))`, positivity
  `energyAmplifier_pos`, and the exact `ENNReal` Tonelli transfer identity
  `weightedCollectiveEnergy_eq`:
  `weightedCollectiveEnergy ε = ENNReal.ofReal (energyAmplifier ε) * weightedEnergyTf ε`
  valid for all `ε > 0` (including when both sides equal `⊤`), plus the finite-integral
  corollary `weightedCollectiveEnergy_eq_finite`.
- Critical pole asymptotic `energyAmplifier_asymp`:
  `Tendsto (fun ε : ℝ => ε * energyAmplifier ε) (𝓝[>] 0) (𝓝 (1 / (24 * (riemannZeta 3).re)))`.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real MeasureTheory Filter

set_option autoImplicit false

namespace CasuCasu.B14CollectiveMellinEnergy

open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11WindowEnergy
open CasuCasu.FareyCollectiveEnergyFlux
open CasuCasu.FareyA11GroundEnergy
open CasuCasu.FareyA11MellinObstruction
open RH.A11.Elem

/-- Weighted `L²` energy of `elemTf` on `(0, ∞)` valued in `ENNReal`. -/
noncomputable def weightedEnergyTf (ε : ℝ) : ENNReal :=
  ∫⁻ X in Set.Ioi (0 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)

/-- Jordan-weighted collective window energy as an infinite series over `k ≥ 1`. -/
noncomputable def collectiveWindowEnergy (X : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑' k : ℕ,
    ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4) * elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2

/-- Weighted collective energy on `(0, ∞)` valued in `ENNReal`. -/
noncomputable def weightedCollectiveEnergy (ε : ℝ) : ENNReal :=
  ∫⁻ X in Set.Ioi (0 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * collectiveWindowEnergy X)

/-- Energy amplification factor `Re ζ(1 + 2ε) / (12 Re ζ(3 + 2ε))`. -/
noncomputable def energyAmplifier (ε : ℝ) : ℝ :=
  (riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).re / (12 * (riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re)

/-- Helper: `|μ k| ≤ 1` for all `k : ℕ`. -/
private lemma abs_moebius_le_one' (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Helper: `0 < (riemannZeta (x : ℂ)).re` for every real `x > 1`. -/
theorem re_zeta_ofReal_pos {x : ℝ} (hx : 1 < x) : 0 < (riemannZeta (x : ℂ)).re := by
  have hxC : 1 < (x : ℂ).re := by simpa using hx
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hxC
  have hreal : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ x) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ x) :=
      Real.summable_one_div_nat_rpow.mpr hx
    exact (h1.comp_injective Nat.succ_injective).congr fun n => by
      simp [Function.comp_apply]
  have hsumC : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ)) := by
    refine Summable.of_norm (hreal.congr fun n => ?_)
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re]
  have hre := Complex.reCLM.hasSum hsumC.hasSum
  have hval : Complex.reCLM (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ)) =
      (riemannZeta (x : ℂ)).re := by
    have hz' : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ)) = riemannZeta (x : ℂ) := by
      rw [hz]; exact tsum_congr fun n => by push_cast; rfl
    rw [hz']; rfl
  rw [hval] at hre
  have hterm : ∀ n : ℕ,
      Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (x : ℂ)) = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ x := by
    intro n
    rw [Complex.reCLM_apply, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)),
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hhs := hre.congr_fun fun n => (hterm n).symm
  calc (0 : ℝ) < (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ x := by norm_num
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ x :=
        hhs.summable.le_tsum 0 fun _ _ => by positivity
    _ = (riemannZeta (x : ℂ)).re := hhs.tsum_eq

/-- Support cutoff: `elemTf (X / (k + 1)) = 0` for `⌊eC * X⌋₊ ≤ k` and `0 ≤ X`. -/
private lemma elemTf_div_eq_zero_of_floor_le {X : ℝ} (hX : 0 ≤ X) {k : ℕ}
    (hk : ⌊eC * X⌋₊ ≤ k) : elemTf (X / ((k + 1 : ℕ) : ℝ)) = 0 := by
  refine elemTf_eq_zero_of_le ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [div_le_div_iff₀ hk_pos eC_pos]
  have hlt : eC * X < ((k + 1 : ℕ) : ℝ) := by
    have : ⌊eC * X⌋₊ < k + 1 := Nat.lt_succ_of_le hk
    exact (Nat.floor_lt (mul_nonneg eC_pos.le hX)).mp this
  linarith

/-- Exact identification of `collectiveWindowEnergy X` with `fareyWindowEnergyT X` for `0 ≤ X`. -/
theorem collectiveWindowEnergy_eq_fareyWindowEnergyT {X : ℝ} (hX : 0 ≤ X) :
    collectiveWindowEnergy X = fareyWindowEnergyT X := by
  unfold collectiveWindowEnergy fareyWindowEnergyT
  congr 1
  rw [tsum_eq_sum (s := Finset.range ⌊eC * X⌋₊)]
  · refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro _ _; omega
    · intro j hj
      have := (Finset.mem_Icc.mp hj).1; omega
    · intro _ _; rfl
  · intro k hk
    have hge : ⌊eC * X⌋₊ ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
    rw [elemTf_div_eq_zero_of_floor_le hX hge]; simp

/-- Exact identification of `collectiveWindowEnergy X` with `fareyWindowEnergy X` for `1 ≤ X`. -/
theorem collectiveWindowEnergy_eq_fareyWindowEnergy {X : ℝ} (hX : 1 ≤ X) :
    collectiveWindowEnergy X = fareyWindowEnergy X := by
  rw [collectiveWindowEnergy_eq_fareyWindowEnergyT (by linarith),
      fareyWindowEnergyT_eq_fareyWindowEnergy hX]

/-- Pointwise nonnegativity of `collectiveWindowEnergy`. -/
theorem collectiveWindowEnergy_nonneg (X : ℝ) : 0 ≤ collectiveWindowEnergy X := by
  unfold collectiveWindowEnergy
  refine mul_nonneg (by norm_num) (tsum_nonneg fun k => ?_)
  exact mul_nonneg (div_nonneg (jordanTotient2_nonneg (Nat.succ_pos k)) (by positivity))
    (sq_nonneg _)

/-- Borel measurability of `collectiveWindowEnergy` on `ℝ`. -/
theorem collectiveWindowEnergy_measurable : Measurable collectiveWindowEnergy := by
  let S : ℕ → ℝ → ℝ := fun N X =>
    (1 / 12 : ℝ) * ∑ k ∈ Finset.range N,
      ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4) *
        elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      measurable_const.mul ((elemTf_measurable.comp (measurable_id.div_const _)).pow_const 2))
  have htend : ∀ X : ℝ, Tendsto (fun N : ℕ => S N X) atTop (𝓝 (collectiveWindowEnergy X)) := by
    intro X
    let K : ℕ := if 0 ≤ X then ⌊eC * X⌋₊ else 0
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun N hN => ?_
    dsimp only [S]
    unfold collectiveWindowEnergy
    congr 1
    symm
    refine tsum_eq_sum (s := Finset.range N) fun k hk => ?_
    have hkN : N ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
    by_cases hX : 0 ≤ X
    · have hfl : ⌊eC * X⌋₊ ≤ k := le_trans (by simpa [K, hX] using hN) hkN
      rw [elemTf_div_eq_zero_of_floor_le hX hfl]; simp
    · push Not at hX
      have hle : X / ((k + 1 : ℕ) : ℝ) ≤ 1 / eC :=
        le_trans (div_nonpos_of_nonpos_of_nonneg hX.le (Nat.cast_nonneg _))
          (div_nonneg zero_le_one eC_pos.le)
      rw [elemTf_eq_zero_of_le hle]; simp
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

/-- Exact Dirichlet series of `jordanTotient2` for `3 < s.re`:
`∑_{k=1}^∞ J₂(k) / k^s = ζ(s - 2) / ζ(s)`. -/
theorem jordanTotient2_lseries_eq {s : ℂ} (hs : 3 < s.re) :
    HasSum (fun k : ℕ => (jordanTotient2 (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s)
      (riemannZeta (s - 2) / riemannZeta s) := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 2).re := by simp; linarith
  have hLmu : LSeriesSummable (fun n => (μ n : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs1
    simpa [Complex.norm_intCast, ← Complex.norm_real] using abs_moebius_le_one' n
  have hLsq : LSeriesSummable (fun n => ((n : ℂ) ^ 2)) s := by
    rw [LSeriesSummable]
    have hreal : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s.re - 2)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine Summable.of_norm_bounded hreal fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, Real.zero_rpow (by linarith : s.re - 2 ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have heq : (n : ℝ) ^ 2 / (n : ℝ) ^ s.re = 1 / (n : ℝ) ^ (s.re - 2) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_two]; field_simp [hn_pos.ne']
      exact heq.le
  have hconv_eq : LSeries.convolution (fun n => (μ n : ℂ)) (fun n => (n : ℂ) ^ 2) =
      fun k => (jordanTotient2 k : ℂ) := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp [LSeries.convolution, jordanTotient2]
    · rw [LSeries.convolution_def]; dsimp only
      rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℂ) * (b : ℂ) ^ 2)]
      unfold jordanTotient2
      push_cast; rfl
  have hLj_sum : LSeriesSummable (fun k => (jordanTotient2 k : ℂ)) s := by
    rw [LSeriesSummable]
    have hreal : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (s.re - 2)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine Summable.of_norm_bounded hreal fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, Real.zero_rpow (by linarith : s.re - 2 ≠ 0)]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (jordanTotient2_nonneg hn1),
          Complex.norm_natCast_cpow_of_pos hn1]
      calc jordanTotient2 n / (n : ℝ) ^ s.re
          ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (jordanTotient2_le_sq hn1) (by positivity)
        _ = 1 / (n : ℝ) ^ (s.re - 2) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_two]; field_simp [hn_pos.ne']
  have hmul := LSeries_convolution' hLmu hLsq
  rw [hconv_eq] at hmul
  have hLsq_eq : LSeries (fun n => (n : ℂ) ^ 2) s = riemannZeta (s - 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs2]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      have hne : s - 2 ≠ 0 := fun h => by
        have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
      simp [LSeries.term, Complex.zero_cpow hne]
    · rw [LSeries.term_of_ne_zero hn]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [Complex.cpow_sub _ _ hn_ne, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_natCast]
      field_simp [hn_ne]
  have hLmu_eq : LSeries (fun n => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  have hLj_eq : LSeries (fun k => (jordanTotient2 k : ℂ)) s =
      riemannZeta (s - 2) / riemannZeta s := by
    rw [hmul, hLmu_eq, hLsq_eq, div_eq_inv_mul]
  have hshift := (hasSum_nat_add_iff' 1).mpr hLj_sum.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  rw [show (∑' n, LSeries.term (fun k => (jordanTotient2 k : ℂ)) s n) =
        LSeries (fun k => (jordanTotient2 k : ℂ)) s from rfl, hLj_eq] at hshift
  exact hshift.congr_fun fun k =>
    (LSeries.term_of_ne_zero (Nat.succ_ne_zero k) (fun k => (jordanTotient2 k : ℂ)) s).symm

/-- Positive real specialization for `ε > 0`:
`∑_{k=1}^∞ J₂(k) / k^(3 + 2ε) = Re ζ(1 + 2ε) / Re ζ(3 + 2ε)`. -/
theorem tsum_jordanTotient2_div_rpow {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun k : ℕ => (jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε))
      ((riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).re / (riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re) := by
  have hs : 3 < (((3 + 2 * ε : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
  have hC := jordanTotient2_lseries_eq hs
  have hsub : ((3 + 2 * ε : ℝ) : ℂ) - 2 = ((1 + 2 * ε : ℝ) : ℂ) := by push_cast; ring
  rw [hsub] at hC
  have hre := Complex.reCLM.hasSum hC
  have him1 : (riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).im = 0 :=
    riemannZeta_im_eq_zero_of_one_lt (by linarith)
  have him3 : (riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).im = 0 :=
    riemannZeta_im_eq_zero_of_one_lt (by linarith)
  have hrhs : Complex.reCLM (riemannZeta ((1 + 2 * ε : ℝ) : ℂ) /
        riemannZeta ((3 + 2 * ε : ℝ) : ℂ)) =
      (riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).re / (riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re := by
    change (riemannZeta ((1 + 2 * ε : ℝ) : ℂ) / riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re = _
    have h1 : riemannZeta ((1 + 2 * ε : ℝ) : ℂ) = ((riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl him1
    have h3 : riemannZeta ((3 + 2 * ε : ℝ) : ℂ) = ((riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl him3
    conv_lhs => rw [h1, h3]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [hrhs] at hre
  refine hre.congr_fun fun k => ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k + 1)),
      ← Complex.ofReal_div, Complex.ofReal_re]

/-- Strict positivity of `energyAmplifier ε` for every `ε > 0`. -/
theorem energyAmplifier_pos {ε : ℝ} (hε : 0 < ε) : 0 < energyAmplifier ε := by
  unfold energyAmplifier
  exact div_pos (re_zeta_ofReal_pos (by linarith))
    (mul_pos (by norm_num) (re_zeta_ofReal_pos (by linarith)))

/-- Change of variables in `ENNReal`: for `a > 0`, `ε : ℝ`,
`∫⁻ X in Ioi 0, ofReal (X^(-2ε) * elemTf (X / a)^2) = ofReal (a^(1 - 2ε)) * weightedEnergyTf ε`. -/
private lemma lintegral_weightedEnergyTf_comp_div {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    (∫⁻ X in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (X ^ (-2 * ε) * elemTf (X / a) ^ 2)) =
      ENNReal.ofReal (a ^ (1 - 2 * ε)) * weightedEnergyTf ε := by
  let f : ℝ → ENNReal := fun Y => ENNReal.ofReal (Y ^ (-2 * ε) * elemTf Y ^ 2)
  have hrew : Set.EqOn (fun X : ℝ => ENNReal.ofReal (X ^ (-2 * ε) * elemTf (X / a) ^ 2))
      (fun X : ℝ => ENNReal.ofReal (a ^ (-2 * ε)) * f (X / a)) (Set.Ioi 0) := by
    intro X hX
    have hX_pos : 0 < X := hX
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    have hpow : X ^ (-2 * ε) = a ^ (-2 * ε) * (X / a) ^ (-2 * ε) := by
      rw [← Real.mul_rpow ha.le (div_nonneg hX_pos.le ha.le), mul_div_cancel₀ X ha.ne']
    rw [hpow]; ring
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hrew,
      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hind : (∫⁻ X in Set.Ioi (0 : ℝ), f (X / a)) =
      ∫⁻ X : ℝ, (Set.Ioi (0 : ℝ)).indicator f (a⁻¹ * X) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]
    congr 1; funext X
    have hmem : X ∈ Set.Ioi (0 : ℝ) ↔ a⁻¹ * X ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]
      exact ⟨fun h => mul_pos (inv_pos.mpr ha) h, fun h => by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hle) h⟩
    by_cases hX : X ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (hmem.mp hX), div_eq_inv_mul]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt hmem.mpr hX)]
  have hf_meas : Measurable ((Set.Ioi (0 : ℝ)).indicator f) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-2 * ε)).mul (elemTf_measurable.pow_const 2))).indicator
      measurableSet_Ioi
  rw [hind, ← MeasureTheory.lintegral_map hf_meas (measurable_const_mul a⁻¹),
      Real.map_volume_mul_left (inv_ne_zero ha.ne'), MeasureTheory.lintegral_smul_measure,
      smul_eq_mul, inv_inv, abs_of_pos ha,
      MeasureTheory.lintegral_indicator measurableSet_Ioi,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  congr 2
  rw [show 1 - 2 * ε = -2 * ε + 1 by ring, Real.rpow_add ha, Real.rpow_one, mul_comm]

/-- **Exact Tonelli Transfer Theorem** (valid in `ENNReal` for all `ε > 0`, including `⊤ = ⊤`):
`weightedCollectiveEnergy ε = ENNReal.ofReal (energyAmplifier ε) * weightedEnergyTf ε`. -/
theorem weightedCollectiveEnergy_eq {ε : ℝ} (hε : 0 < ε) :
    weightedCollectiveEnergy ε = ENNReal.ofReal (energyAmplifier ε) * weightedEnergyTf ε := by
  let w : ℕ → ℝ := fun k =>
    (1 / 12 : ℝ) * ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k =>
    mul_nonneg (by norm_num) (div_nonneg (jordanTotient2_nonneg (Nat.succ_pos k)) (by positivity))
  let g : ℕ → ℝ → ENNReal := fun k X =>
    ENNReal.ofReal (w k) * ENNReal.ofReal (X ^ (-2 * ε) * elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2)
  have hpt : Set.EqOn (fun X : ℝ => ENNReal.ofReal (X ^ (-2 * ε) * collectiveWindowEnergy X))
      (fun X : ℝ => ∑' k : ℕ, g k X) (Set.Ioi 0) := by
    intro X hX
    have hX_pos : 0 < X := hX
    have hterm_eq : X ^ (-2 * ε) * collectiveWindowEnergy X =
        ∑' k : ℕ, w k * (X ^ (-2 * ε) * elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2) := by
      unfold collectiveWindowEnergy
      rw [show X ^ (-2 * ε) * ((1 / 12 : ℝ) * ∑' k : ℕ,
              ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4) *
                elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2) =
            (X ^ (-2 * ε) * (1 / 12 : ℝ)) * ∑' k : ℕ,
              ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4) *
                elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2 by ring,
          ← tsum_mul_left]
      exact tsum_congr fun k => by dsimp only [w]; ring
    have hsumm : Summable (fun k : ℕ =>
        w k * (X ^ (-2 * ε) * elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2)) :=
      summable_of_ne_finset_zero (s := Finset.range ⌊eC * X⌋₊) fun k hk => by
        have hge : ⌊eC * X⌋₊ ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
        rw [elemTf_div_eq_zero_of_floor_le hX_pos.le hge]; simp
    have hnn : ∀ k : ℕ, 0 ≤ w k * (X ^ (-2 * ε) * elemTf (X / ((k + 1 : ℕ) : ℝ)) ^ 2) :=
      fun k => mul_nonneg (hw_nn k) (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (sq_nonneg _))
    dsimp only
    rw [hterm_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact tsum_congr fun k => ENNReal.ofReal_mul (hw_nn k)
  have hmeas : ∀ k : ℕ, Measurable (g k) := fun k =>
    measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-2 * ε)).mul
        ((elemTf_measurable.comp (measurable_id.div_const _)).pow_const 2)))
  unfold weightedCollectiveEnergy
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hpt,
      MeasureTheory.lintegral_tsum fun k => (hmeas k).aemeasurable]
  have hterm_int : ∀ k : ℕ, (∫⁻ X in Set.Ioi (0 : ℝ), g k X) =
      ENNReal.ofReal ((1 / 12 : ℝ) *
        ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε))) *
        weightedEnergyTf ε := by
    intro k
    dsimp only [g]
    have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_weightedEnergyTf_comp_div ha ε, ← mul_assoc,
        ← ENNReal.ofReal_mul (hw_nn k)]
    congr 2
    dsimp only [w]
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * ε) / ((k + 1 : ℕ) : ℝ) ^ 4 =
        1 / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε) := by
      rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 4, ← Real.rpow_sub ha,
          show 1 - 2 * ε - ((4 : ℕ) : ℝ) = -(3 + 2 * ε) by norm_num; ring,
          Real.rpow_neg ha.le, one_div]
    calc (1 / 12 : ℝ) * (jordanTotient2 (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 4) *
            ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * ε)
        = (1 / 12 : ℝ) * (jordanTotient2 (k + 1) *
            (((k + 1 : ℕ) : ℝ) ^ (1 - 2 * ε) / ((k + 1 : ℕ) : ℝ) ^ 4)) := by ring
      _ = (1 / 12 : ℝ) * (jordanTotient2 (k + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε))) := by
            rw [hpow]
      _ = (1 / 12 : ℝ) * (jordanTotient2 (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε)) := by ring
  simp_rw [hterm_int]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hhs := (tsum_jordanTotient2_div_rpow hε).mul_left (1 / 12 : ℝ)
  have hnn : ∀ k : ℕ, 0 ≤ (1 / 12 : ℝ) *
      ((jordanTotient2 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 + 2 * ε)) := fun k =>
    mul_nonneg (by norm_num) (div_nonneg (jordanTotient2_nonneg (Nat.succ_pos k)) (by positivity))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable, hhs.tsum_eq]
  congr 1; unfold energyAmplifier; ring

/-- Finite-integral corollary of `weightedCollectiveEnergy_eq`. -/
theorem weightedCollectiveEnergy_eq_finite {ε : ℝ} (hε : 0 < ε)
    (hInt : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * elemTf X ^ 2) (Set.Ioi 0) volume) :
    IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * collectiveWindowEnergy X) (Set.Ioi 0) volume ∧
    (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * collectiveWindowEnergy X) =
      energyAmplifier ε * (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) := by
  have hnn_tf : ∀ᵐ X ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ X ^ (-2 * ε) * elemTf X ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have hnn_coll : ∀ᵐ X ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ X ^ (-2 * ε) * collectiveWindowEnergy X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    exact mul_nonneg (Real.rpow_nonneg hX.le _) (collectiveWindowEnergy_nonneg X)
  have hW_tf : weightedEnergyTf ε =
      ENNReal.ofReal (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn_tf).symm
  have hW_coll : weightedCollectiveEnergy ε =
      ENNReal.ofReal (energyAmplifier ε *
        ∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) := by
    rw [weightedCollectiveEnergy_eq hε, hW_tf, ← ENNReal.ofReal_mul (energyAmplifier_pos hε).le]
  have hmeas_coll : AEStronglyMeasurable
      (fun X : ℝ => X ^ (-2 * ε) * collectiveWindowEnergy X) (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const (-2 * ε)).mul collectiveWindowEnergy_measurable).aestronglyMeasurable
  have hInt_coll : IntegrableOn (fun X : ℝ => X ^ (-2 * ε) * collectiveWindowEnergy X)
      (Set.Ioi 0) volume := by
    refine ⟨hmeas_coll, ?_⟩
    have hlint : (∫⁻ X in Set.Ioi (0 : ℝ), ‖X ^ (-2 * ε) * collectiveWindowEnergy X‖ₑ) =
        weightedCollectiveEnergy ε := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hX.le _) (collectiveWindowEnergy_nonneg X))]
    rw [HasFiniteIntegral, hlint, hW_coll]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt_coll, ?_⟩
  have heq_ofReal : ENNReal.ofReal
      (∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * collectiveWindowEnergy X) =
      ENNReal.ofReal (energyAmplifier ε *
        ∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_coll hnn_coll]
    exact hW_coll
  have hI_tf_nn : 0 ≤ ∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * elemTf X ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun X hX =>
      mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have hI_coll_nn : 0 ≤ ∫ X in Set.Ioi (0 : ℝ), X ^ (-2 * ε) * collectiveWindowEnergy X :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun X hX =>
      mul_nonneg (Real.rpow_nonneg hX.le _) (collectiveWindowEnergy_nonneg X)
  exact (ENNReal.ofReal_eq_ofReal_iff hI_coll_nn
    (mul_nonneg (energyAmplifier_pos hε).le hI_tf_nn)).mp heq_ofReal

/-- Critical amplifier asymptotic from the residue-1 pole of `riemannZeta`:
`Tendsto (fun ε : ℝ => ε * energyAmplifier ε) (𝓝[>] 0) (𝓝 (1 / (24 * (riemannZeta 3).re)))`. -/
theorem energyAmplifier_asymp :
    Tendsto (fun ε : ℝ => ε * energyAmplifier ε) (𝓝[>] 0)
      (𝓝 (1 / (24 * (riemannZeta 3).re))) := by
  have hpath : Tendsto (fun ε : ℝ => ((1 + 2 * ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun ε : ℝ => (1 + 2 * ε : ℝ)) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      intro heq
      have := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at this
      linarith
  have hres := riemannZeta_residue_one.comp hpath
  have hnum : Tendsto (fun ε : ℝ => ε * (riemannZeta ((1 + 2 * ε : ℝ) : ℂ)).re)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp hres).const_mul (1 / 2 : ℝ)
    simp only [Complex.one_re, mul_one] at hre
    refine hre.congr fun ε => ?_
    dsimp only [Function.comp_apply]
    have hsub : ((1 + 2 * ε : ℝ) : ℂ) - 1 = ((2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hden : Tendsto (fun ε : ℝ => 12 * (riemannZeta ((3 + 2 * ε : ℝ) : ℂ)).re)
      (𝓝[>] 0) (𝓝 (12 * (riemannZeta 3).re)) := by
    have h3 : Tendsto (fun ε : ℝ => ((3 + 2 * ε : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (3 : ℂ)) := by
      have h1 : Tendsto (fun ε : ℝ => (3 + 2 * ε : ℝ)) (𝓝 (0 : ℝ)) (𝓝 3) := by
        simpa using (tendsto_const_nhds (x := (3 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr (fun _ => rfl)
        |>.trans (by norm_num)
    have hcont : ContinuousAt riemannZeta (3 : ℂ) :=
      (differentiableAt_riemannZeta (by norm_num)).continuousAt
    exact ((Complex.continuous_re.continuousAt.tendsto.comp
      (hcont.tendsto.comp h3)).const_mul 12).mono_left nhdsWithin_le_nhds
  have hden_ne : 12 * (riemannZeta 3).re ≠ 0 :=
    (mul_pos (by norm_num) re_zeta_three_pos).ne'
  have hdiv := hnum.div hden hden_ne
  rw [show (1 / 2 : ℝ) / (12 * (riemannZeta 3).re) = 1 / (24 * (riemannZeta 3).re) by ring] at hdiv
  refine hdiv.congr fun ε => ?_
  dsimp only [Pi.div_apply]
  unfold energyAmplifier; ring

end CasuCasu.B14CollectiveMellinEnergy
