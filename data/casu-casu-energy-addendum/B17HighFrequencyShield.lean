import Mathlib
import B15DirectedFourierBridge
import B15PrimitiveSectorBounds

/-!
# B17HighFrequencyShield — Unconditional High-Frequency Shield (B17.1–B17.8)

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `B15DirectedFourierBridge` + `B15PrimitiveSectorBounds`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 `HybridB4` / `PTATGHybrid` / `grh-compact` imports,
0 `RiemannHypothesis`, 0 `riemannZeta_two`, 0 `hasSum_zeta_two`, 0 `sorry`, 0 custom axioms).

Formalizes:
1. Dyadic partition `dyadicPowers H` and `dyadicMoebius H D t` with exact reconstruction of
   `moebiusPoly H t` (`dyadicPowers_card`, `mem_dyadicPowers_bounds`,
   `dyadicMoebius_sum_eq_moebiusPoly`).
2. `dyadic_log_frequency_separation`: lower bound on `|log (d / e)|` and oscillatory integral
   bound `‖∫ t in U..(2 * U), exp (i t log (d / e))‖ ≤ 4 D / |d - e|`.
3. `dyadic_moebius_mean_square_bound` (B17.3):
   `∫ t in U..(2 * U), ‖dyadicMoebius H D t‖^2 ≤ U / D + 8 * (1 + log D)`.
4. `large_product_bilinear_bound` (B17.4): for `1 ≤ D, E ≤ H ≤ U`, `0 < X`, `√X < D * E`,
   `∫ t in U..(2 * U), ‖dyadicMoebius H D t * dyadicMoebius H E t‖ ≤ 9 * U * X^(-1/4) * (1 + log H)`.
5. `norm_riemannZeta_one_sub_I_mul_le`: 1-step Euler–Maclaurin bound
   `‖ζ(1 - i t)‖ ≤ 5 * log (2 + |t|)` for `|t| ≥ 1` with cutoff `N = ⌊|t|⌋₊`.
6. `smoothed_kernel_cubic_decay` (B17.5):
   `‖kernelFourier t * fejerFactor δ t‖ ≤ 80 * log (2 + |t|) / (δ^2 * |t|^3)` for `δ > 0, |t| ≥ 1`.
7. `high_frequency_tail_bound` (B17.6), `small_blocks_bound` (B17.2),
   `critical_five_eighth_cutoff` and `critical_five_eighth_cutoff_eps` (B17.7).
8. `elemT_eq_reduced_directed_integral` (B17.8) and exact reality
   `reducedDirectedIntegral_im_eq_zero`.

Honest scope: this module proves the unconditional high-frequency shield and reduction of
`-elemT X` to `reducedDirectedIntegral X` up to `O_ε(X^(-1/2 + ε))`. Bounding
`reducedDirectedIntegral X` itself (B17.9) and proving `RiemannHypothesis` remain strictly open.
-/

open scoped BigOperators ArithmeticFunction.Moebius Topology
open Finset Real MeasureTheory Set Filter Complex

set_option autoImplicit false

namespace CasuCasu.B17HighFrequencyShield

open CasuCasu.B15SignedSmoothing
open CasuCasu.B15DirectedFourierBridge
open CasuCasu.B15PrimitiveSectorBounds
open CasuCasu.ClassicalMertensDVP
open CasuCasu.FareyA11MellinObstruction
open PTATGKernelAndHybridBridge
open RH.A11.Elem RH.A11.Dirichlet RH.A11.Arith

/-! ## Definitions -/

/-- Dyadic block `[D, 2D - 1] ∩ [1, H]` (for `D ≥ 1`). -/
def dyadicBlock (H D : ℕ) : Finset ℕ :=
  (Finset.Icc D (2 * D - 1)).filter (· ≤ H)

/-- Dyadic slice of the Möbius Dirichlet polynomial:
`M_D(t) = ∑_{d ∈ [D, 2D - 1], d ≤ H} (μ(d) / d) * exp(i t log d)`. -/
noncomputable def dyadicMoebius (H D : ℕ) (t : ℝ) : ℂ :=
  ∑ d ∈ (Finset.Icc D (2 * D - 1)).filter (· ≤ H),
    (((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I)

/-- Powers of `2` covering `[1, H]`: `{2^j : 0 ≤ j ≤ ⌊log₂ H⌋}`. -/
def dyadicPowers (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 H + 1)).image (fun j => 2 ^ j)

/-- Product integrand `k̂(t) Φ_δ(t) e^{-it log X} M_D(t) M_E(t)`. -/
noncomputable def b17Integrand (δ X : ℝ) (H D E : ℕ) (t : ℝ) : ℂ :=
  kernelFourier t * fejerFactor δ t *
    Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
    (dyadicMoebius H D t * dyadicMoebius H E t)

/-- Complex-valued reduced directed integral on `[-T, T]` with `δ = X^(-1/2)`,
`H = ⌊√(eC * X * exp δ)⌋₊`, `T = X^(5/8)`, summing over dyadic pairs with `D * E > √X`. -/
noncomputable def reducedDirectedIntegralComplex (X : ℝ) : ℂ :=
  let δ : ℝ := X ^ (-(1 : ℝ) / 2)
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  let T : ℝ := X ^ ((5 : ℝ) / 8)
  let largePairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ))
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-T)..T, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t

/-- Real reduced directed integral `Re(reducedDirectedIntegralComplex X)`. -/
noncomputable def reducedDirectedIntegral (X : ℝ) : ℝ :=
  (reducedDirectedIntegralComplex X).re

/-- Complex-valued small-blocks full-line integral summing over dyadic pairs with `D * E ≤ √X`. -/
noncomputable def smallBlocksIntegralComplex (X : ℝ) : ℂ :=
  let δ : ℝ := X ^ (-(1 : ℝ) / 2)
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  let smallPairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => (p.1 : ℝ) * (p.2 : ℝ) ≤ Real.sqrt X)
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, ∑ p ∈ smallPairs, b17Integrand δ X H p.1 p.2 t

/-- Real small-blocks integral `Re(smallBlocksIntegralComplex X)`. -/
noncomputable def smallBlocksIntegral (X : ℝ) : ℝ :=
  (smallBlocksIntegralComplex X).re

/-- High-frequency tail integral over `{t : ℝ | T ≤ |t|}` summing over dyadic pairs `D * E > √X`. -/
noncomputable def highFreqTailComplex (X T : ℝ) : ℂ :=
  let δ : ℝ := X ^ (-(1 : ℝ) / 2)
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  let largePairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ))
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t

/-! ## Elementary harmonic, exponential, and logarithmic helpers -/

private lemma inv_le_log_sub_log_pred {b : ℕ} (hb : 2 ≤ b) :
    (1 : ℝ) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
  have hexp : ((b - 1 : ℕ) : ℝ) / (b : ℝ) ≤ Real.exp (-(1 / (b : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (b : ℝ)))
    have heq : -(1 / (b : ℝ)) + 1 = ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
      rw [hcast]; field_simp [hb_pos.ne']; ring
    linarith
  have hlog := Real.log_le_log (div_pos hb1_pos hb_pos) hexp
  rw [Real.log_div hb1_pos.ne' hb_pos.ne', Real.log_exp] at hlog
  linarith

private lemma sum_inv_Icc_succ_le_log {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ b ∈ Finset.Icc (a + 1) M, (1 : ℝ) / (b : ℝ) ≤ Real.log (M : ℝ) - Real.log (a : ℝ) := by
  induction M, haM using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (a + 1) a = ∅ := by
      ext b; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hins : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
    rw [hins, Finset.sum_insert hnot]
    have hstep := inv_le_log_sub_log_pred (b := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

private lemma harmonic_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 := sum_inv_Icc_succ_le_log (a := 1) (M := K) le_rfl hK
  simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at h1 ⊢
  linarith

private lemma exp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hge
  push Not at hge
  have : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have he : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  have := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at this

private lemma one_add_log_two_mul_le_rpow {X η : ℝ} (hX : 1 ≤ X) (hη : 0 < η) :
    1 + Real.log (2 * X) ≤ (1 + 1 / η) * (2 : ℝ) ^ η * X ^ η := by
  have h2X_pos : 0 < 2 * X := by linarith
  have h2X_ge1 : 1 ≤ 2 * X := by linarith
  have hlog_le : Real.log (2 * X) ≤ (2 * X) ^ η / η := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2X_pos η)
    rw [Real.log_rpow h2X_pos] at h
    exact (le_div_iff₀' hη).mpr (by linarith)
  have h1_le : (1 : ℝ) ≤ (2 * X) ^ η := Real.one_le_rpow h2X_ge1 hη.le
  calc 1 + Real.log (2 * X)
      ≤ (2 * X) ^ η + (2 * X) ^ η / η := add_le_add h1_le hlog_le
    _ = (1 + 1 / η) * (2 * X) ^ η := by ring
    _ = (1 + 1 / η) * (2 : ℝ) ^ η * X ^ η := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ X)]; ring

private lemma delta_bounds {X : ℝ} (hX : 16 ≤ X) :
    let δ := X ^ (-(1 : ℝ) / 2)
    0 < δ ∧ δ ≤ 1 / 4 ∧ δ = 1 / Real.sqrt X := by
  intro δ
  have hX_pos : 0 < X := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX_pos _
  have hδ_eq : δ = 1 / Real.sqrt X := by
    dsimp only [δ]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX_pos.le,
        ← Real.sqrt_eq_rpow X, one_div]
  have hsqrt4 : 4 ≤ Real.sqrt X := by
    nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_eq]
    exact one_div_le_one_div_of_le (by norm_num) hsqrt4
  exact ⟨hδ_pos, hδ_le, hδ_eq⟩

private lemma H_bounds {X : ℝ} (hX : 16 ≤ X) :
    let δ := X ^ (-(1 : ℝ) / 2)
    let H := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
    1 ≤ H ∧ (H : ℝ) ≤ 2 * Real.sqrt X ∧ (H : ℝ) ≤ 2 * X := by
  intro δ H
  have hX_pos : 0 < X := by linarith
  obtain ⟨hδ_pos, hδ_le, _⟩ := delta_bounds hX
  have hprod_ge : 1 ≤ PTATGKernelAndHybridBridge.eC * X * Real.exp δ := by
    have he1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ_pos.le
    unfold PTATGKernelAndHybridBridge.eC
    nlinarith
  have hH1 : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hprod_ge)
  have hprod_le : PTATGKernelAndHybridBridge.eC * X * Real.exp δ ≤ 4 * X := by
    have he2 : Real.exp δ ≤ 2 := (Real.exp_le_exp.mpr hδ_le).trans exp_quarter_lt_two.le
    unfold PTATGKernelAndHybridBridge.eC
    nlinarith
  have hH_le_2sqrt : (H : ℝ) ≤ 2 * Real.sqrt X := by
    calc (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ) :=
          Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt 4 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
      _ = 2 * Real.sqrt X := by norm_num
  have hsqrt_le_X : Real.sqrt X ≤ X := by
    nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
  exact ⟨hH1, hH_le_2sqrt, by linarith⟩

/-! ## Section 1: Exact dyadic partition (B17.1) -/

/-- Exact cardinality of `dyadicPowers H`. -/
theorem dyadicPowers_card (H : ℕ) :
    (dyadicPowers H).card = Nat.log 2 H + 1 := by
  unfold dyadicPowers
  rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 2)),
      Finset.card_range]

/-- Every element `D ∈ dyadicPowers H` satisfies `1 ≤ D ≤ H` when `H ≥ 1`. -/
theorem mem_dyadicPowers_bounds {H D : ℕ} (hH : 1 ≤ H) (hD : D ∈ dyadicPowers H) :
    1 ≤ D ∧ D ≤ H := by
  unfold dyadicPowers at hD
  rcases Finset.mem_image.mp hD with ⟨j, hj, rfl⟩
  have hj_le : j ≤ Nat.log 2 H := by
    have := Finset.mem_range.mp hj
    omega
  exact ⟨Nat.one_le_pow j 2 (by norm_num),
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hj_le).trans
      (Nat.pow_log_le_self 2 (by omega : H ≠ 0))⟩

private lemma dyadicBlock_pairwiseDisjoint (H : ℕ) :
    Set.PairwiseDisjoint (dyadicPowers H : Set ℕ) (dyadicBlock H) := by
  intro D₁ hD₁ D₂ hD₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  apply hne
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hD₁) with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hD₂) with ⟨j₂, _, rfl⟩
  have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1
  have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1
  have hp1 : 0 < 2 ^ j₁ := Nat.pos_of_ne_zero (by positivity)
  have hp2 : 0 < 2 ^ j₂ := Nat.pos_of_ne_zero (by positivity)
  have hlog1 : Nat.log 2 d = j₁ := by
    apply le_antisymm
    · have : d < 2 ^ (j₁ + 1) := by rw [Nat.pow_succ]; omega
      have := Nat.log_lt_of_lt_pow (by omega : d ≠ 0) this
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) h1.1
  have hlog2 : Nat.log 2 d = j₂ := by
    apply le_antisymm
    · have : d < 2 ^ (j₂ + 1) := by rw [Nat.pow_succ]; omega
      have := Nat.log_lt_of_lt_pow (by omega : d ≠ 0) this
      omega
    · exact Nat.le_log_of_pow_le (by norm_num) h2.1
  rw [← hlog1, hlog2]

private lemma dyadicBlock_biUnion_eq_Icc (H : ℕ) :
    (dyadicPowers H).biUnion (dyadicBlock H) = Finset.Icc 1 H := by
  ext d
  simp only [Finset.mem_biUnion, dyadicBlock, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨D, hD, ⟨hlo, _⟩, hdH⟩
    by_cases hH : H = 0
    · subst hH; simp [dyadicPowers] at hD; subst hD; omega
    · have hD1 : 1 ≤ D := (mem_dyadicPowers_bounds (by omega : 1 ≤ H) hD).1
      exact ⟨le_trans hD1 hlo, hdH⟩
  · rintro ⟨hd1, hdH⟩
    let j := Nat.log 2 d
    refine ⟨2 ^ j, ?_, ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩, hdH⟩
    · unfold dyadicPowers
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have : j ≤ Nat.log 2 H := Nat.log_mono_right hdH
      omega
    · have hlt : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
      rw [Nat.pow_succ] at hlt
      omega

/-- Exact dyadic partition identity:
`∑ D ∈ dyadicPowers H, dyadicMoebius H D t = moebiusPoly H t` for all `H ≥ 1` and `t : ℝ`. -/
theorem dyadicMoebius_sum_eq_moebiusPoly {H : ℕ} (_hH : 1 ≤ H) (t : ℝ) :
    ∑ D ∈ dyadicPowers H, dyadicMoebius H D t = moebiusPoly H t := by
  unfold moebiusPoly
  change ∑ D ∈ dyadicPowers H, ∑ d ∈ dyadicBlock H D,
      (((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) = _
  rw [← Finset.sum_biUnion (dyadicBlock_pairwiseDisjoint H), dyadicBlock_biUnion_eq_Icc H]

/-! ## Section 2: Frequency separation, mean-square, and bilinear bounds (B17.3–B17.4) -/

/-- Dyadic logarithmic frequency separation and oscillatory integral bound. -/
theorem dyadic_log_frequency_separation {D d e : ℕ} {U : ℝ}
    (hD : 1 ≤ D) (hd : d ∈ Finset.Icc D (2 * D - 1)) (he : e ∈ Finset.Icc D (2 * D - 1))
    (hde : d ≠ e) (_hU : 0 ≤ U) :
    |(d : ℝ) - (e : ℝ)| / (2 * (D : ℝ)) ≤ |Real.log ((d : ℝ) / (e : ℝ))| ∧
    ‖∫ t in U..(2 * U),
      Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)‖ ≤
      4 * (D : ℝ) / |(d : ℝ) - (e : ℝ)| := by
  have hd_mem := Finset.mem_Icc.mp hd
  have he_mem := Finset.mem_Icc.mp he
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (le_trans hD hd_mem.1)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (le_trans hD he_mem.1)
  have hd_le : (d : ℝ) ≤ 2 * (D : ℝ) := by
    have : d ≤ 2 * D := by omega
    exact_mod_cast this
  have he_le : (e : ℝ) ≤ 2 * (D : ℝ) := by
    have : e ≤ 2 * D := by omega
    exact_mod_cast this
  have hstep : ∀ {a b : ℝ}, 0 < b → b < a → a ≤ 2 * (D : ℝ) →
      (a - b) / (2 * (D : ℝ)) ≤ Real.log (a / b) := by
    intro a b hb hba ha
    have ha_pos : 0 < a := lt_trans hb hba
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    have h1 : (a - b) / a ≤ Real.log (a / b) := by
      have : b / a - 1 = -((a - b) / a) := by field_simp [ha_pos.ne']; ring
      linarith
    exact (div_le_div_of_nonneg_left (by linarith) ha_pos ha).trans h1
  have hsep : |(d : ℝ) - (e : ℝ)| / (2 * (D : ℝ)) ≤ |Real.log ((d : ℝ) / (e : ℝ))| := by
    rcases lt_or_gt_of_ne (by exact_mod_cast hde : (d : ℝ) ≠ (e : ℝ)) with hlt | hgt
    · have h := hstep hd_pos hlt he_le
      have hneg : Real.log ((e : ℝ) / (d : ℝ)) = -Real.log ((d : ℝ) / (e : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [abs_of_neg (by linarith : (d : ℝ) - (e : ℝ) < 0),
          show -((d : ℝ) - (e : ℝ)) = (e : ℝ) - (d : ℝ) by ring]
      exact h.trans (by rw [hneg]; exact neg_le_abs _)
    · have h := hstep he_pos hgt hd_le
      rw [abs_of_pos (by linarith : 0 < (d : ℝ) - (e : ℝ))]
      exact h.trans (le_abs_self _)
  refine ⟨hsep, ?_⟩
  set ω : ℝ := Real.log ((d : ℝ) / (e : ℝ))
  have hdiff_pos : 0 < |(d : ℝ) - (e : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hde))
  have hω_pos : 0 < |ω| := lt_of_lt_of_le (div_pos hdiff_pos (by positivity)) hsep
  have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  have hc_ne : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne) Complex.I_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => Complex.exp ((x : ℂ) * (ω : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * ((ω : ℂ) * Complex.I)) ((ω : ℂ) * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((ω : ℂ) * Complex.I)
    have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const ((ω : ℂ) * Complex.I)
    refine (h2.congr_deriv (by
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
        field_simp [hc_ne, hωc])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by
        dsimp only [Function.comp_apply]; congr 2; ring)
  have hcont : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable _ _)]
  rw [← sub_div, norm_div]
  have hnum : ‖Complex.exp (((2 * U : ℝ) : ℂ) * (ω : ℂ) * Complex.I) -
      Complex.exp ((U : ℂ) * (ω : ℂ) * Complex.I)‖ ≤ 2 := by
    calc ‖Complex.exp (((2 * U : ℝ) : ℂ) * (ω : ℂ) * Complex.I) -
            Complex.exp ((U : ℂ) * (ω : ℂ) * Complex.I)‖
        ≤ ‖Complex.exp (((2 * U : ℝ) : ℂ) * (ω : ℂ) * Complex.I)‖ +
            ‖Complex.exp ((U : ℂ) * (ω : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [Complex.norm_exp, Complex.norm_exp]
          simp
      _ = 2 := by norm_num
  have hden : ‖(ω : ℂ) * Complex.I‖ = |ω| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hden]
  calc ‖Complex.exp (((2 * U : ℝ) : ℂ) * (ω : ℂ) * Complex.I) -
          Complex.exp ((U : ℂ) * (ω : ℂ) * Complex.I)‖ / |ω|
      ≤ 2 / |ω| := div_le_div_of_nonneg_right hnum hω_pos.le
    _ ≤ 2 / (|(d : ℝ) - (e : ℝ)| / (2 * (D : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hdiff_pos (by positivity)) hsep
    _ = 4 * (D : ℝ) / |(d : ℝ) - (e : ℝ)| := by field_simp [hdiff_pos.ne', hD_pos.ne']; ring

/-- Helper: continuity of `dyadicMoebius H D`. -/
private lemma dyadicMoebius_continuous (H D : ℕ) : Continuous (dyadicMoebius H D) := by
  unfold dyadicMoebius
  exact continuous_finsetSum _ fun d _ =>
    continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))

/-- Helper: uniform trivial bound `‖dyadicMoebius H D t‖ ≤ 1` for `D ≥ 1`. -/
private lemma norm_dyadicMoebius_le_one (H D : ℕ) (hD : 1 ≤ D) (t : ℝ) :
    ‖dyadicMoebius H D t‖ ≤ 1 := by
  unfold dyadicMoebius
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  calc ‖∑ d ∈ (Finset.Icc D (2 * D - 1)).filter (· ≤ H),
          (((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ d ∈ (Finset.Icc D (2 * D - 1)).filter (· ≤ H),
          ‖(((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc D (2 * D - 1), (1 : ℝ) / (D : ℝ) := by
        refine (Finset.sum_le_sum fun d hd => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        have hd_lo : D ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (le_trans hD hd_lo)
        have hd_rlo : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
        rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast,
            show Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((t * Real.log (d : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |(μ d : ℝ)| / (d : ℝ)
            ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right hmu hd_pos.le
          _ ≤ 1 / (D : ℝ) := one_div_le_one_div_of_le hD_pos hd_rlo
    _ = ((Finset.Icc D (2 * D - 1)).card : ℝ) * (1 / (D : ℝ)) := by simp
    _ = 1 := by
        have hcard : (Finset.Icc D (2 * D - 1)).card = D := by rw [Nat.card_Icc]; omega
        rw [hcard]; field_simp [hD_pos.ne']

/-- Helper: off-diagonal reciprocal sum bound on a dyadic block `[D, 2D - 1]`. -/
private lemma sum_offdiag_inv_abs_sub_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc D (2 * D - 1),
      ∑ e ∈ (Finset.Icc D (2 * D - 1)).filter (· ≠ d),
        (1 : ℝ) / |(d : ℝ) - (e : ℝ)| ≤
      2 * (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  let I := Finset.Icc D (2 * D - 1)
  have hrow : ∀ d ∈ I, ∑ e ∈ I.filter (· ≠ d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| ≤
      2 * (1 + Real.log (D : ℝ)) := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hsplit : I.filter (· ≠ d) = I.filter (· < d) ∪ I.filter (d < ·) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨he, hne⟩ => (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
             fun h => h.elim (fun ⟨he, hlt⟩ => ⟨he, hlt.ne⟩) (fun ⟨he, hgt⟩ => ⟨he, hgt.ne'⟩)⟩
    have hdisj : Disjoint (I.filter (· < d)) (I.filter (d < ·)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ e ∈ I.filter (· < d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| ≤
        1 + Real.log (D : ℝ) := by
      let f : ℕ → ℕ := fun e => d - e
      have hinj : Set.InjOn f (I.filter (· < d) : Set ℕ) := by
        intro e1 h1 e2 h2 heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp [f] at heq; omega
      have hsub : (I.filter (· < d)).image f ⊆ Finset.Icc 1 D := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
        have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
        have helt := (Finset.mem_filter.mp he).2
        exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
      have heq : ∑ e ∈ I.filter (· < d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| =
          ∑ k ∈ (I.filter (· < d)).image f, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun e he => ?_
        have helt : e < d := (Finset.mem_filter.mp he).2
        have hlt_r : (e : ℝ) < (d : ℝ) := by exact_mod_cast helt
        rw [abs_of_pos (by linarith : 0 < (d : ℝ) - (e : ℝ))]
        congr 1; exact_mod_cast (Nat.cast_sub helt.le).symm
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (harmonic_le_one_add_log hD)
    have hright : ∑ e ∈ I.filter (d < ·), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| ≤
        1 + Real.log (D : ℝ) := by
      let f : ℕ → ℕ := fun e => e - d
      have hinj : Set.InjOn f (I.filter (d < ·) : Set ℕ) := by
        intro e1 h1 e2 h2 heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp [f] at heq; omega
      have hsub : (I.filter (d < ·)).image f ⊆ Finset.Icc 1 D := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
        have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
        have hegt := (Finset.mem_filter.mp he).2
        exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
      have heq : ∑ e ∈ I.filter (d < ·), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| =
          ∑ k ∈ (I.filter (d < ·)).image f, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun e he => ?_
        have hegt : d < e := (Finset.mem_filter.mp he).2
        have hgt_r : (d : ℝ) < (e : ℝ) := by exact_mod_cast hegt
        rw [abs_of_neg (by linarith : (d : ℝ) - (e : ℝ) < 0),
            show -((d : ℝ) - (e : ℝ)) = (e : ℝ) - (d : ℝ) by ring]
        congr 1; exact_mod_cast (Nat.cast_sub hegt.le).symm
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (harmonic_le_one_add_log hD)
    linarith
  calc ∑ d ∈ I, ∑ e ∈ I.filter (· ≠ d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)|
      ≤ ∑ _d ∈ I, 2 * (1 + Real.log (D : ℝ)) := Finset.sum_le_sum hrow
    _ = (I.card : ℝ) * (2 * (1 + Real.log (D : ℝ))) := by simp
    _ = 2 * (D : ℝ) * (1 + Real.log (D : ℝ)) := by
        have hcard : I.card = D := by dsimp [I]; rw [Nat.card_Icc]; omega
        rw [hcard]; ring

/-- B17.3: Mean-square bound for a single dyadic Möbius Dirichlet polynomial on `[U, 2U]`:
`∫ t in U..(2 * U), ‖dyadicMoebius H D t‖^2 ≤ U / D + 8 * (1 + log D)`. -/
theorem dyadic_moebius_mean_square_bound (H D : ℕ) {U : ℝ} (hD : 1 ≤ D) (hU : 0 ≤ U) :
    ∫ t in U..(2 * U), ‖dyadicMoebius H D t‖ ^ 2 ≤ U / (D : ℝ) + 8 * (1 + Real.log (D : ℝ)) := by
  let S := dyadicBlock H D
  let I := Finset.Icc D (2 * D - 1)
  have hS_sub : S ⊆ I := Finset.filter_subset _ _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpt : ∀ t : ℝ, ‖dyadicMoebius H D t‖ ^ 2 =
      (∑ d ∈ S, ∑ e ∈ S,
        ((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re := by
    intro t
    have hns : (‖dyadicMoebius H D t‖ ^ 2 : ℝ) =
        (dyadicMoebius H D t * starRingEnd ℂ (dyadicMoebius H D t)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hns]
    congr 1
    unfold dyadicMoebius
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast le_trans hD (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      exact_mod_cast le_trans hD (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    rw [map_mul, map_div₀, map_intCast, map_natCast, ← Complex.exp_conj]
    have hconj_exp : starRingEnd ℂ ((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I) =
        -((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj_exp, Real.log_div hd_pos.ne' he_pos.ne']
    have hexp : Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((t : ℂ) * ((Real.log (d : ℝ) - Real.log (e : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (((μ d : ℤ) : ℂ) / (d : ℂ)) * Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) *
            ((((μ e : ℤ) : ℂ) / (e : ℂ)) * Complex.exp (-((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I)))
        = (((μ d : ℤ) : ℂ) * ((μ e : ℤ) : ℂ) / ((d : ℂ) * (e : ℂ))) *
            (Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  have hcont_term : ∀ d e : ℕ, Continuous (fun t : ℝ =>
      ((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)) := fun d e =>
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  simp_rw [hpt]
  have hsum_re : ∀ t : ℝ,
      (∑ d ∈ S, ∑ e ∈ S,
        ((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
      ∑ d ∈ S, ∑ e ∈ S,
        (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re := by
    intro t
    simp [Complex.re_sum]
  simp_rw [hsum_re]
  have hsum_int_eq :
      ∫ t in U..(2 * U), ∑ d ∈ S, ∑ e ∈ S,
        (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
      ∑ d ∈ S, ∫ t in U..(2 * U), ∑ e ∈ S,
        (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re :=
    intervalIntegral.integral_finsetSum fun d _ =>
      (continuous_finsetSum _ fun e _ =>
        Complex.continuous_re.comp (hcont_term d e)).intervalIntegrable _ _
  rw [hsum_int_eq]
  have hinner_int : ∀ d ∈ S,
      ∫ t in U..(2 * U), ∑ e ∈ S,
        (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
      ∑ e ∈ S, (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
        (∫ t in U..(2 * U),
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re := by
    intro d _
    have hsum_e :
        ∫ t in U..(2 * U), ∑ e ∈ S,
          (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
        ∑ e ∈ S, ∫ t in U..(2 * U),
          (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re :=
      intervalIntegral.integral_finsetSum fun e _ =>
        (Complex.continuous_re.comp (hcont_term d e)).intervalIntegrable _ _
    rw [hsum_e]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hre : ∀ t : ℝ,
        (((((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
        (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
          (Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re := fun t => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hre]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).intervalIntegrable _ _)
  rw [Finset.sum_congr rfl hinner_int]
  have hsplit : ∀ d ∈ S,
      ∑ e ∈ S, (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
          (∫ t in U..(2 * U),
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re =
      (((μ d : ℝ) * (μ d : ℝ)) / ((d : ℝ) * (d : ℝ))) * U +
      ∑ e ∈ S.filter (· ≠ d), (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
          (∫ t in U..(2 * U),
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re := by
    intro d hd
    have hpart : S = insert d (S.filter (· ≠ d)) := by
      ext e; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro he
        by_cases h : e = d
        · left; exact h
        · right; exact ⟨he, h⟩
      · rintro (rfl | ⟨he, _⟩)
        · exact hd
        · exact he
    have hnot : d ∉ S.filter (· ≠ d) := by simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnot]
    congr 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast le_trans hD (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdiag_int : (∫ t in U..(2 * U),
        Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (d : ℝ)) : ℂ) * Complex.I)).re = U := by
      rw [show (d : ℝ) / (d : ℝ) = 1 from div_self hd_pos.ne', Real.log_one]
      have : (fun t : ℝ => Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I)) = fun _ => (1 : ℂ) := by
        funext t; simp
      rw [this, intervalIntegral.integral_const]; simp; ring
    rw [hdiag_int]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hdiag : ∑ d ∈ S, (((μ d : ℝ) * (μ d : ℝ)) / ((d : ℝ) * (d : ℝ))) * U ≤ U / (D : ℝ) := by
    calc ∑ d ∈ S, (((μ d : ℝ) * (μ d : ℝ)) / ((d : ℝ) * (d : ℝ))) * U
        ≤ ∑ _d ∈ I, (1 / ((D : ℝ) * (D : ℝ))) * U := by
          refine (Finset.sum_le_sum fun d hd => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity)
          have hd_lo : D ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd_rlo : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
          have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hnum : (μ d : ℝ) * (μ d : ℝ) ≤ 1 := by
            have : (μ d : ℝ) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (μ d : ℝ)]
            linarith [show (μ d : ℝ) * (μ d : ℝ) = (μ d : ℝ) ^ 2 by ring]
          have hden : (D : ℝ) * (D : ℝ) ≤ (d : ℝ) * (d : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by norm_num) hnum (by positivity) hden) hU
      _ = (I.card : ℝ) * ((1 / ((D : ℝ) * (D : ℝ))) * U) := by simp
      _ = U / (D : ℝ) := by
          have hcard : I.card = D := by dsimp [I]; rw [Nat.card_Icc]; omega
          rw [hcard]; field_simp [hD_pos.ne']
  have hoff : ∑ d ∈ S, ∑ e ∈ S.filter (· ≠ d),
        (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
          (∫ t in U..(2 * U),
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re ≤
      8 * (1 + Real.log (D : ℝ)) := by
    have hstep : ∑ d ∈ S, ∑ e ∈ S.filter (· ≠ d),
          (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
            (∫ t in U..(2 * U),
              Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re ≤
        (4 / (D : ℝ)) * ∑ d ∈ I, ∑ e ∈ I.filter (· ≠ d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun d hd => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun e he => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ hS_sub) fun _ _ _ => by positivity)
      have hdI : d ∈ I := hS_sub hd
      have heI : e ∈ I := hS_sub (Finset.mem_filter.mp he).1
      have hne : d ≠ e := (Finset.mem_filter.mp he).2.symm
      have hd_rlo : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hdI).1
      have he_rlo : (D : ℝ) ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp heI).1
      have hmu_d : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hmu_e : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
      have hcoef : |((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))| ≤ 1 / ((D : ℝ) * (D : ℝ)) := by
        rw [abs_div, abs_mul, abs_of_pos (by nlinarith : (0 : ℝ) < (d : ℝ) * (e : ℝ))]
        exact div_le_div₀ (by norm_num)
          (by nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)])
          (by positivity) (by nlinarith)
      have hosc := (dyadic_log_frequency_separation hD hdI heI hne hU).2
      have hre_le : |(∫ t in U..(2 * U),
            Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re| ≤
          4 * (D : ℝ) / |(d : ℝ) - (e : ℝ)| :=
        (Complex.abs_re_le_norm _).trans hosc
      calc (((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
              (∫ t in U..(2 * U),
                Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re
          ≤ |(((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))) *
              (∫ t in U..(2 * U),
                Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re| :=
            le_abs_self _
        _ = |((μ d : ℝ) * (μ e : ℝ)) / ((d : ℝ) * (e : ℝ))| *
              |(∫ t in U..(2 * U),
                Complex.exp ((t : ℂ) * (Real.log ((d : ℝ) / (e : ℝ)) : ℂ) * Complex.I)).re| :=
            abs_mul _ _
        _ ≤ (1 / ((D : ℝ) * (D : ℝ))) * (4 * (D : ℝ) / |(d : ℝ) - (e : ℝ)|) :=
            mul_le_mul hcoef hre_le (abs_nonneg _) (by positivity)
        _ = (4 / (D : ℝ)) * ((1 : ℝ) / |(d : ℝ) - (e : ℝ)|) := by field_simp [hD_pos.ne']
    calc _ ≤ (4 / (D : ℝ)) * ∑ d ∈ I, ∑ e ∈ I.filter (· ≠ d), (1 : ℝ) / |(d : ℝ) - (e : ℝ)| := hstep
      _ ≤ (4 / (D : ℝ)) * (2 * (D : ℝ) * (1 + Real.log (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_offdiag_inv_abs_sub_le D hD) (by positivity)
      _ = 8 * (1 + Real.log (D : ℝ)) := by field_simp [hD_pos.ne']; ring
  linarith

/-- Elementary Cauchy–Schwarz inequality for continuous nonnegative functions on `[a, b]`. -/
private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t) :
    ∫ t in a..b, f t * g t ≤
      Real.sqrt (∫ t in a..b, f t ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) := by
  set A : ℝ := ∫ t in a..b, f t ^ 2
  set B : ℝ := ∫ t in a..b, f t * g t
  set C : ℝ := ∫ t in a..b, g t ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun t _ => mul_nonneg (hf_nn t) (hg_nn t)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * B + C := fun lam => by
    have h0 : 0 ≤ ∫ t in a..b, (lam * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : (fun t : ℝ => (lam * f t - g t) ^ 2) =
        fun t => lam ^ 2 * f t ^ 2 - 2 * lam * (f t * g t) + g t ^ 2 := by
      funext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => lam ^ 2 * f t ^ 2) volume a b :=
      ((hf.pow 2).const_mul (lam ^ 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * lam * (f t * g t)) volume a b :=
      ((hf.mul hg).const_mul (2 * lam)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun t : ℝ => g t ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    rw [hexp,
        intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h0
    exact h0
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hBne)
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0] at hq
        have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
        linarith
      rw [hA0, hB0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (B / A)
      have heq : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [heq] at hq
      have := mul_le_mul_of_nonneg_right (by linarith : B ^ 2 / A ≤ C) hApos.le
      rw [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

/-- B17.4: Bilinear bound on dyadic pairs with `D * E > √X` over `[U, 2U]` (`1 ≤ D, E ≤ H ≤ U`):
`∫ t in U..(2 * U), ‖dyadicMoebius H D t * dyadicMoebius H E t‖ ≤ 9 * U * X^(-1/4) * (1 + log H)`. -/
theorem large_product_bilinear_bound {D E H : ℕ} {U X : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ E) (hDH : D ≤ H) (hEH : E ≤ H) (hHU : (H : ℝ) ≤ U)
    (hX : 0 < X) (hDE : Real.sqrt X < (D : ℝ) * (E : ℝ)) :
    ∫ t in U..(2 * U), ‖dyadicMoebius H D t * dyadicMoebius H E t‖ ≤
      9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_trans hD hDH)
  have hU_nn : 0 ≤ U := by linarith
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH_ge1
  have h1logH_pos : 0 < 1 + Real.log (H : ℝ) := by linarith
  have hsingle : ∀ K : ℕ, 1 ≤ K → K ≤ H →
      ∫ t in U..(2 * U), ‖dyadicMoebius H K t‖ ^ 2 ≤
        9 * (U / (K : ℝ)) * (1 + Real.log (H : ℝ)) := by
    intro K hK hKH
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hKU : (K : ℝ) ≤ U := (by exact_mod_cast hKH : (K : ℝ) ≤ (H : ℝ)).trans hHU
    have h1_le : 1 ≤ U / (K : ℝ) := (one_le_div hK_pos).mpr hKU
    have hlog_le : Real.log (K : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log hK_pos (by exact_mod_cast hKH)
    have hms := dyadic_moebius_mean_square_bound H K hK hU_nn
    have h1 : U / (K : ℝ) ≤ (U / (K : ℝ)) * (1 + Real.log (H : ℝ)) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h2 : 8 * (1 + Real.log (K : ℝ)) ≤ 8 * (U / (K : ℝ)) * (1 + Real.log (H : ℝ)) := by
      have ha : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (H : ℝ) := by linarith
      have hb : 1 + Real.log (H : ℝ) ≤ (U / (K : ℝ)) * (1 + Real.log (H : ℝ)) :=
        le_mul_of_one_le_left h1logH_pos.le h1_le
      linarith
    linarith
  have hcs := intervalIntegral_cauchy_schwarz (by linarith : U ≤ 2 * U)
    (dyadicMoebius_continuous H D).norm (dyadicMoebius_continuous H E).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have heq_norm : (fun t : ℝ => ‖dyadicMoebius H D t * dyadicMoebius H E t‖) =
      fun t => ‖dyadicMoebius H D t‖ * ‖dyadicMoebius H E t‖ := by
    funext t; exact norm_mul _ _
  rw [heq_norm]
  have hD_bd := hsingle D hD hDH
  have hE_bd := hsingle E hE hEH
  have hprod_le : (9 * (U / (D : ℝ)) * (1 + Real.log (H : ℝ))) *
      (9 * (U / (E : ℝ)) * (1 + Real.log (H : ℝ))) ≤
      (9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ))) ^ 2 := by
    have hinv : 1 / ((D : ℝ) * (E : ℝ)) ≤ X ^ (-(1 : ℝ) / 2) := by
      have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
      have h1 : 1 / ((D : ℝ) * (E : ℝ)) ≤ 1 / Real.sqrt X :=
        one_div_le_one_div_of_le hsqrt_pos hDE.le
      rw [show (1 : ℝ) / Real.sqrt X = X ^ (-(1 : ℝ) / 2) by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hX.le,
            ← Real.sqrt_eq_rpow X, one_div]] at h1
      exact h1
    have hsq_pow : (X ^ (-(1 : ℝ) / 4)) ^ 2 = X ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
    have hlhs : (9 * (U / (D : ℝ)) * (1 + Real.log (H : ℝ))) *
          (9 * (U / (E : ℝ)) * (1 + Real.log (H : ℝ))) =
        (9 * U * (1 + Real.log (H : ℝ))) ^ 2 * (1 / ((D : ℝ) * (E : ℝ))) := by
      ring
    have hrhs : (9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ))) ^ 2 =
        (9 * U * (1 + Real.log (H : ℝ))) ^ 2 * X ^ (-(1 : ℝ) / 2) := by
      rw [← hsq_pow]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hRHS_nn : 0 ≤ 9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ)) := by positivity
  calc ∫ t in U..(2 * U), ‖dyadicMoebius H D t‖ * ‖dyadicMoebius H E t‖
      ≤ Real.sqrt (∫ t in U..(2 * U), ‖dyadicMoebius H D t‖ ^ 2) *
          Real.sqrt (∫ t in U..(2 * U), ‖dyadicMoebius H E t‖ ^ 2) := hcs
    _ ≤ Real.sqrt (9 * (U / (D : ℝ)) * (1 + Real.log (H : ℝ))) *
          Real.sqrt (9 * (U / (E : ℝ)) * (1 + Real.log (H : ℝ))) :=
        mul_le_mul (Real.sqrt_le_sqrt hD_bd) (Real.sqrt_le_sqrt hE_bd)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((9 * (U / (D : ℝ)) * (1 + Real.log (H : ℝ))) *
          (9 * (U / (E : ℝ)) * (1 + Real.log (H : ℝ)))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt ((9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hprod_le
    _ = 9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ)) :=
        Real.sqrt_sq hRHS_nn

/-! ## Section 3: Euler–Maclaurin bound on `Re(s) = 1` and cubic kernel decay (B17.5) -/

private lemma emTerm_norm_le_inv_diff (k : ℕ) {s : ℂ} (hre : s.re = 1) (_hs1 : s ≠ 1) :
    ‖emTerm k s‖ ≤ ‖s‖ * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; norm_num at hre
  have hinner : ∀ v : ℝ, (k + 1 : ℝ) ≤ v →
      ((k + 1 : ℕ) : ℂ) ^ (-s) - (v : ℂ) ^ (-s) =
        s * ∫ u in ((k + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1) := by
    intro v hv
    have hne0 : (0 : ℝ) ∉ Set.uIcc ((k + 1 : ℝ)) v := by
      rw [Set.uIcc_of_le hv]; intro ⟨h0, _⟩; linarith
    have hint := integral_cpow (a := (k + 1 : ℝ)) (b := v) (r := -s - 1)
      (Or.inr ⟨by intro h; apply hs0; linear_combination -h, hne0⟩)
    rw [show -s - 1 + 1 = -s by ring] at hint
    rw [hint, show ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl]
    have hneg_s : -s ≠ 0 := neg_ne_zero.mpr hs0
    field_simp [hs0, hneg_s]; ring
  have hstep : emTerm k s =
      ∫ v in ((k + 1 : ℝ))..((k + 2 : ℝ)), (((k + 1 : ℕ) : ℂ) ^ (-s) - (v : ℂ) ^ (-s)) := by
    unfold emTerm
    rw [intervalIntegral.integral_sub intervalIntegrable_const]
    · simp [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring]
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv => Or.inl ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      simp only [Complex.ofReal_re]; linarith [hv.1]
  have hem : emTerm k s =
      s * ∫ v in ((k + 1 : ℝ))..((k + 2 : ℝ)), ∫ u in ((k + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1) := by
    rw [hstep, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact hinner v hv.1
  have hcont_r : ContinuousOn (fun u : ℝ => u ^ (-2 : ℝ)) (Icc ((k + 1 : ℝ)) ((k + 2 : ℝ))) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.1])
  have hint_val : ∫ u in ((k + 1 : ℝ))..((k + 2 : ℝ)), u ^ (-2 : ℝ) =
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
    have h := integral_rpow (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ)) (r := -2)
      (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le (by linarith)]; intro ⟨h0, _⟩; linarith⟩)
    rw [h, show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    push_cast; ring
  have hbd_v : ∀ v ∈ Icc ((k + 1 : ℝ)) ((k + 2 : ℝ)),
      ‖∫ u in ((k + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖ ≤
        ∫ u in ((k + 1 : ℝ))..((k + 2 : ℝ)), u ^ (-2 : ℝ) := by
    intro v hv
    calc ‖∫ u in ((k + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖
        ≤ ∫ u in ((k + 1 : ℝ))..v, ‖(u : ℂ) ^ (-s - 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hv.1
      _ = ∫ u in ((k + 1 : ℝ))..v, u ^ (-2 : ℝ) :=
            intervalIntegral.integral_congr fun u hu => by
              rw [Set.uIcc_of_le hv.1] at hu
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
              simp [hre]; norm_num
      _ ≤ ∫ u in ((k + 1 : ℝ))..((k + 2 : ℝ)), u ^ (-2 : ℝ) := by
            refine intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 ?_ ?_
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact Real.rpow_nonneg (by linarith [hu.1]) _
            · exact (hcont_r.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  rw [hem, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  calc ‖∫ v in ((k + 1 : ℝ))..((k + 2 : ℝ)), ∫ u in ((k + 1 : ℝ))..v, (u : ℂ) ^ (-s - 1)‖
      ≤ (∫ u in ((k + 1 : ℝ))..((k + 2 : ℝ)), u ^ (-2 : ℝ)) * |((k + 2 : ℝ)) - ((k + 1 : ℝ))| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
            rw [Set.uIoc_of_le (by linarith)] at hv
            exact hbd_v v ⟨hv.1.le, hv.2⟩
    _ = 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          rw [hint_val, show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, abs_one, mul_one]

private lemma emTerm_norm_le_rpow_local (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖emTerm n z‖ ≤ ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hinner : ∀ v : ℝ, (n + 1 : ℝ) ≤ v →
      ((n + 1 : ℕ) : ℂ) ^ (-z) - (v : ℂ) ^ (-z) =
        z * ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1) := by
    intro v hv
    have hne0 : (0 : ℝ) ∉ Set.uIcc ((n + 1 : ℝ)) v := by
      rw [Set.uIcc_of_le hv]; intro ⟨h0, _⟩; linarith
    have hint := integral_cpow (a := (n + 1 : ℝ)) (b := v) (r := -z - 1)
      (Or.inr ⟨by intro h; apply hz0; linear_combination -h, hne0⟩)
    rw [show -z - 1 + 1 = -z by ring] at hint
    rw [hint, show ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl]
    have hnz : -z ≠ 0 := neg_ne_zero.mpr hz0
    field_simp [hz0, hnz]; ring
  have hstep : emTerm n z =
      ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (((n + 1 : ℕ) : ℂ) ^ (-z) - (v : ℂ) ^ (-z)) := by
    unfold emTerm
    rw [intervalIntegral.integral_sub intervalIntegrable_const]
    · simp [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring]
    · exact (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
        Or.inl (by rw [Set.uIcc_of_le (by linarith)] at hv; simp only [Complex.ofReal_re]; linarith [hv.1])).intervalIntegrable
  have hem : emTerm n z =
      z * ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1) := by
    rw [hstep, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact hinner v hv.1
  rw [hem, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  calc ‖∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1)‖
      ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * |((n + 2 : ℝ)) - ((n + 1 : ℝ))| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
            rw [Set.uIoc_of_le (by linarith)] at hv
            calc ‖∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1)‖
                ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * |v - ((n + 1 : ℝ))| :=
                    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
                      rw [Set.uIoc_of_le hv.1.le] at hu
                      have hup : 0 < u := by linarith [hu.1]
                      rw [Complex.norm_cpow_eq_rpow_re_of_pos hup,
                          show (-z - 1).re = -(z.re + 1) by simp; ring]
                      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith [hu.1]) (by linarith)
              _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * 1 := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    rw [abs_of_pos (by linarith [hv.1])]; linarith [hv.2]
              _ = _ := mul_one _
    _ = _ := by rw [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, abs_one, mul_one]

private lemma summable_nat_add_one_rpow_local {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  refine ((Real.summable_one_div_nat_rpow.mpr hσ).comp_injective Nat.succ_injective).congr fun n => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, one_div, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma emTerm_differentiableOn_local (n : ℕ) :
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
      have hcont_c : ∀ r : ℂ, ContinuousOn (fun v : ℝ => (v : ℂ) ^ r)
          (Set.uIcc ((n + 1 : ℝ)) ((n + 2 : ℝ))) := fun r =>
        ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
          Or.inl (by rw [Set.uIcc_of_le (by linarith)] at hv; simp only [Complex.ofReal_re]; linarith [hv.1])
      have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := g) (F' := g') (x₀ := (1 : ℂ)) (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ))
        (s := Metric.ball (1 : ℂ) (1 / 2)) (bound := fun _ : ℝ => Real.log ((n + 2 : ℝ)))
        (Metric.ball_mem_nhds _ (by norm_num))
        (Eventually.of_forall fun z =>
          ((hcont_c (-z)).aestronglyMeasurable measurableSet_uIcc).mono_measure
            (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl))
        (show IntervalIntegrable (g 1) volume ((n + 1 : ℝ)) ((n + 2 : ℝ)) from (hcont_c (-1)).intervalIntegrable)
        ((ContinuousOn.mul
          (ContinuousOn.neg (Complex.continuous_ofReal.continuousOn.comp
            (Real.continuousOn_log.mono fun v hv => ne_of_gt
              (lt_of_lt_of_le (by linarith : (0 : ℝ) < n + 1)
                (Set.uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2) ▸ hv).1))
            (fun _ _ => Set.mem_univ _)))
          (hcont_c (-1))).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc)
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
          have hpow1 : v ^ (-z.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hv.1]) (by linarith)
          exact (mul_le_mul_of_nonneg_left hpow1 hlog_nn).trans
            (by rw [mul_one]; exact Real.log_le_log hvp hv.2))
        (continuous_const.intervalIntegrable _ _)
        (Eventually.of_forall fun v hv z _ => by
          rw [Set.uIoc_of_le (by linarith)] at hv
          have hvp : 0 < v := by linarith [hv.1]
          have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvp.ne'
          refine ((hasDerivAt_id z).neg.const_cpow (Or.inl hv_ne)).congr_deriv ?_
          dsimp [g']; rw [Complex.ofReal_log hvp.le]; ring)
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

private lemma riemannZeta_eq_inv_add_emSum_local {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    refine (IsPathConnected.isConnected ⟨(2 : ℂ), by simp [U], fun z hz => ?_⟩).isPreconnected
    have hre_z : 0 < z.re := hz.1
    have hne_z : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · have h1 : JoinedIn U z (z + Complex.I) :=
        ⟨⟨⟨fun t => z + (t : ℂ) * Complex.I, by fun_prop⟩, by simp, by simp⟩, fun t =>
          ⟨by simp; linarith, fun heq => by
            have hre_eq := congrArg Complex.re heq; simp at hre_eq
            exact hne_z (Complex.ext (by simpa using hre_eq) (by simpa using him))⟩⟩
      have h2 : JoinedIn U (z + Complex.I) (2 + Complex.I) := by
        refine ⟨⟨⟨fun t => (1 - (t : ℂ)) * (z + Complex.I) + (t : ℂ) * (2 + Complex.I), by fun_prop⟩,
          by simp, by simp⟩, fun t => ⟨?_, ?_⟩⟩
        · dsimp
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.re_ofNat,
            sub_zero, add_zero, sub_self, zero_mul]
          rcases t.2 with ⟨ht0, ht1⟩
          by_cases h : (t : ℝ) = 0
          · simp [h, hre_z]
          · have : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg (by linarith) hre_z.le
            have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
            linarith
        · intro heq; have := congrArg Complex.im heq; simp [him] at this
      have h3 : JoinedIn U (2 + Complex.I) (2 : ℂ) :=
        ⟨⟨⟨fun t => (2 : ℂ) + (1 - (t : ℂ)) * Complex.I, by fun_prop⟩, by simp, by simp⟩, fun t =>
          ⟨by simp, fun heq => by have := congrArg Complex.re heq; norm_num at this⟩⟩
      exact ((h1.trans h2).trans h3).symm
    · have h1 : JoinedIn U z (2 + (z.im : ℂ) * Complex.I) := by
        refine ⟨⟨⟨fun t => (1 - (t : ℂ)) * z + (t : ℂ) * (2 + (z.im : ℂ) * Complex.I), by fun_prop⟩,
          by simp, by simp⟩, fun t => ⟨?_, ?_⟩⟩
        · dsimp
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.re_ofNat,
            sub_zero, sub_self, zero_mul]
          rcases t.2 with ⟨ht0, ht1⟩
          by_cases h : (t : ℝ) = 0
          · simp [h, hre_z]
          · have : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg (by linarith) hre_z.le
            have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
            linarith
        · intro heq; have := congrArg Complex.im heq; simp at this; apply him; linarith
      have h2 : JoinedIn U (2 + (z.im : ℂ) * Complex.I) (2 : ℂ) :=
        ⟨⟨⟨fun t => (2 : ℂ) + (1 - (t : ℂ)) * (z.im : ℂ) * Complex.I, by fun_prop⟩,
          by simp, by simp⟩, fun t =>
          ⟨by simp, fun heq => by have := congrArg Complex.re heq; norm_num at this⟩⟩
      exact (h1.trans h2).symm
  have hemSum_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, emTerm n z) {z : ℂ | 0 < z.re} := by
    intro w hw
    set ε : ℝ := w.re / 2
    set R : ℝ := ‖w‖ + 1
    have hε : 0 < ε := by dsimp [ε]; linarith [hw.out]
    let V : Set ℂ := {z : ℂ | ε < z.re} ∩ Metric.ball (0 : ℂ) R
    have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
    have hwV : w ∈ V := ⟨by dsimp [ε]; linarith [hw.out], by simp [Metric.mem_ball, R]⟩
    have hdiffV : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, emTerm n z) V := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_nat_add_one_rpow_local (by linarith : 1 < ε + 1)).mul_left R)
        (fun n => (emTerm_differentiableOn_local n).mono fun z hz => lt_trans hε hz.1)
        hV_open fun n z hz => ?_
      have hnorm : ‖z‖ ≤ R := (by simpa [Metric.mem_ball] using hz.2 : ‖z‖ < R).le
      calc ‖emTerm n z‖ ≤ ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) :=
            emTerm_norm_le_rpow_local n (lt_trans hε hz.1)
        _ ≤ R * ((n + 1 : ℕ) : ℝ) ^ (-(ε + 1)) := by
            refine mul_le_mul hnorm ?_ (Real.rpow_nonneg (by positivity) _) (by dsimp [R]; positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n)
              (by linarith [show ε < z.re from hz.1])
    exact (hdiffV.differentiableAt (hV_open.mem_nhds hwV)).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ riemannZeta U :=
    (differentiableOn_riemannZeta.mono fun _ hz => hz.2).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z) U :=
    (((differentiableOn_id.sub_const 1).inv fun _ hz => sub_ne_zero.mpr hz.2).add
      (hemSum_diff.mono fun _ hz => hz.1)).analyticOnNhd hU_open
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → riemannZeta z = (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z := by
    intro z hz
    have hsum1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
      refine Summable.of_norm ?_
      have heq_n : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℂ) ^ (-z)‖ = ((n + 1 : ℕ) : ℝ) ^ (-z.re) := fun n => by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]; simp
      simp_rw [heq_n]; exact summable_nat_add_one_rpow_local hz
    have hsum2 : Summable (fun n : ℕ => ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)) := by
      refine Summable.of_norm_bounded (summable_nat_add_one_rpow_local hz) fun n => ?_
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
      have htele : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z) =
          ∫ v in (1 : ℝ)..((M + 1 : ℝ)), (v : ℂ) ^ (-z) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hcont_c : ∀ a b : ℝ, 0 < a → a ≤ b →
              IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-z)) volume a b := fun a b ha hab =>
            (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
              Or.inl (by rw [Set.uIcc_of_le hab] at hv; simp only [Complex.ofReal_re]; linarith [hv.1])).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_c 1 ((m + 1 : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
            (hcont_c ((m + 1 : ℝ)) ((m + 2 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
          convert hadd using 2; push_cast; ring
      have hpart : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z) =
          (((M + 1 : ℝ) : ℂ) ^ (-z + 1) - 1) / (-z + 1) := fun M => by
        rw [htele M, integral_cpow (Or.inr ⟨by intro h; have := congrArg Complex.re h; simp at this; linarith,
          by rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])]; intro ⟨h0, _⟩; linarith⟩)]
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
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)) heq_gt1
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_conn (by simp [U]) hev2 ⟨hs, hs1⟩

/-- Self-contained 1-step Euler–Maclaurin bound on `Re(s) = 1` with cutoff `N = ⌊|t|⌋₊`:
`‖riemannZeta (1 - t * I)‖ ≤ 5 * Real.log (2 + |t|)` for all `1 ≤ |t|`. -/
theorem norm_riemannZeta_one_sub_I_mul_le (t : ℝ) (ht : 1 ≤ |t|) :
    ‖riemannZeta (1 - (t : ℂ) * Complex.I)‖ ≤ 5 * Real.log (2 + |t|) := by
  set s : ℂ := 1 - (t : ℂ) * Complex.I
  have hs_re : s.re = 1 := by simp [s]
  have ht_pos : 0 < |t| := by linarith
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [s] at this; exact ht_ne this
  have hnorm_s : ‖s‖ ≤ 1 + |t| := by
    have h := norm_sub_le (1 : ℂ) ((t : ℂ) * Complex.I)
    simpa [s] using h
  have hnorm_s1 : ‖s - 1‖ = |t| := by simp [s]
  set N : ℕ := ⌊|t|⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using ht)
  have hN_le : (N : ℝ) ≤ |t| := Nat.floor_le ht_pos.le
  have hN_lt : |t| < ((N + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one |t|
  have htel_summable : Summable (fun n : ℕ =>
      1 / ((n + N + 1 : ℕ) : ℝ) - 1 / ((n + N + 2 : ℕ) : ℝ)) := by
    have hpos_eq : ∀ n : ℕ, 1 / ((n + N + 1 : ℕ) : ℝ) - 1 / ((n + N + 2 : ℕ) : ℝ) =
        1 / (((n + N + 1 : ℕ) : ℝ) * ((n + N + 2 : ℕ) : ℝ)) := fun n => by
      have h1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((n + N + 2 : ℕ) : ℝ) := by positivity
      field_simp [h1.ne', h2.ne']; push_cast; ring
    refine Summable.of_nonneg_of_le (fun n => by rw [hpos_eq]; positivity) (fun n => ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (fun a b h => by dsimp only at h; omega : Function.Injective (fun n : ℕ => n + N + 1)))
    rw [hpos_eq]; simp only [Function.comp_apply]
    have h1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le (sq_pos_of_pos h1) (by push_cast; nlinarith)
  have htel_tsum : ∑' n : ℕ, (1 / ((n + N + 1 : ℕ) : ℝ) - 1 / ((n + N + 2 : ℕ) : ℝ)) =
      1 / ((N + 1 : ℕ) : ℝ) := by
    have hpart : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, (1 / ((n + N + 1 : ℕ) : ℝ) - 1 / ((n + N + 2 : ℕ) : ℝ)) =
        1 / ((N + 1 : ℕ) : ℝ) - 1 / ((M + N + 1 : ℕ) : ℝ) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : m + N + 2 = m + 1 + N + 1 := by omega
        rw [this]; ring
    have htend : Tendsto (fun M : ℕ => 1 / ((N + 1 : ℕ) : ℝ) - 1 / ((M + N + 1 : ℕ) : ℝ))
        atTop (𝓝 (1 / ((N + 1 : ℕ) : ℝ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hcast : Tendsto (fun M : ℕ => ((M + N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun M => by dsimp; omega) tendsto_id)
      exact (tendsto_inv_atTop_zero.comp hcast).congr fun M => (one_div _).symm
    have hhas := htel_summable.hasSum.tendsto_sum_nat
    simp_rw [hpart] at hhas
    simpa using tendsto_nhds_unique hhas htend
  have hem_summable : Summable (fun n : ℕ => emTerm n s) := by
    refine Summable.of_norm_bounded
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective).mul_left ‖s‖) fun n => ?_
    have h1 := emTerm_norm_le_inv_diff n hs_re hs_ne1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg s))
    have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
        1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      field_simp [ha.ne', hb.ne']; push_cast; ring
    rw [hdiff]; simp only [Function.comp_apply, Nat.succ_eq_add_one]
    exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (by push_cast; nlinarith)
  rw [riemannZeta_eq_inv_add_emSum_local (by rw [hs_re]; norm_num) hs_ne1]
  rw [← hem_summable.sum_add_tsum_nat_add N]
  have hpart_em : ∑ n ∈ Finset.range N, emTerm n s =
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) -
      (((N + 1 : ℝ) : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    unfold emTerm
    rw [Finset.sum_sub_distrib]
    congr 1
    have htele : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-s) =
        ∫ v in (1 : ℝ)..((M + 1 : ℝ)), (v : ℂ) ^ (-s) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hcont_c : ∀ a b : ℝ, 0 < a → a ≤ b →
            IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-s)) volume a b := fun a b ha hab =>
          (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
            Or.inl (by rw [Set.uIcc_of_le hab] at hv; simp only [Complex.ofReal_re]; linarith [hv.1])).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hcont_c 1 ((m + 1 : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
          (hcont_c ((m + 1 : ℝ)) ((m + 2 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
        convert hadd using 2; push_cast; ring
    rw [htele N, integral_cpow (Or.inr ⟨by intro h; apply hs_ne1; linear_combination -h,
      by rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]; intro ⟨h0, _⟩; linarith⟩)]
    simp [show -s + 1 = 1 - s by ring]
  have hcombine : (s - 1)⁻¹ +
      ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) -
        (((N + 1 : ℝ) : ℂ) ^ (1 - s) - 1) / (1 - s)) =
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      ((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) := by
    have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have h2 : 1 - s ≠ 0 := fun h => h1 (by linear_combination -h)
    field_simp [h1, h2]; ring
  rw [hpart_em, ← add_assoc, hcombine]
  have hbd1 : ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 + Real.log |t| := by
    calc ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.range N, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_nbij' (fun n => n + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
          · intro n hn; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
          · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
          · intro _ _; omega
          · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
          · intro n _
            rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
            simp [hs_re, Real.rpow_neg_one, one_div]
      _ ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log hN1
      _ ≤ 1 + Real.log |t| := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          linarith [Real.log_le_log hN_pos hN_le]
  have hbd2 : ‖((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]),
        show (1 - s).re = 0 by simp [hs_re], Real.rpow_zero, hnorm_s1]
    exact (div_le_one ht_pos).mpr ht
  have hbd3 : ‖∑' n : ℕ, emTerm (n + N) s‖ ≤ 2 := by
    have htail_summable : Summable (fun n : ℕ => emTerm (n + N) s) :=
      hem_summable.comp_injective (fun a b h => by omega)
    calc ‖∑' n : ℕ, emTerm (n + N) s‖
        ≤ ∑' n : ℕ, ‖emTerm (n + N) s‖ := norm_tsum_le_tsum_norm htail_summable.norm
      _ ≤ ∑' n : ℕ, ‖s‖ * (1 / ((n + N + 1 : ℕ) : ℝ) - 1 / ((n + N + 2 : ℕ) : ℝ)) :=
          htail_summable.norm.tsum_le_tsum (fun n => emTerm_norm_le_inv_diff (n + N) hs_re hs_ne1)
            (htel_summable.mul_left ‖s‖)
      _ = ‖s‖ * (1 / ((N + 1 : ℕ) : ℝ)) := by rw [tsum_mul_left, htel_tsum]
      _ = ‖s‖ / ((N + 1 : ℕ) : ℝ) := by ring
      _ ≤ (1 + |t|) / |t| :=
          div_le_div₀ (by positivity) hnorm_s ht_pos hN_lt.le
      _ = 1 + 1 / |t| := by rw [add_div, div_self ht_pos.ne', add_comm]
      _ ≤ 2 := by linarith [(div_le_one ht_pos).mpr ht]
  have hlog3_gt1 : 1 < Real.log (2 + |t|) := by
    have he3 : Real.exp 1 < 2 + |t| := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hlog_mono : Real.log |t| ≤ Real.log (2 + |t|) := Real.log_le_log ht_pos (by linarith)
  calc ‖(∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
          ((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
          ∑' n : ℕ, emTerm (n + N) s‖
      ≤ ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖ +
          ‖((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ +
          ‖∑' n : ℕ, emTerm (n + N) s‖ :=
        by linarith [norm_add_le ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) + ((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1)) (∑' n : ℕ, emTerm (n + N) s), norm_add_le (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) (((N + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1))]
    _ ≤ (1 + Real.log |t|) + 1 + 2 := by linarith
    _ = 4 + Real.log |t| := by ring
    _ ≤ 5 * Real.log (2 + |t|) := by linarith

/-- B17.5: Cubic decay of the Fejér-smoothed kernel Fourier transform for `|t| ≥ 1`:
`‖kernelFourier t * fejerFactor δ t‖ ≤ 80 * log (2 + |t|) / (δ^2 * |t|^3)`. -/
theorem smoothed_kernel_cubic_decay {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (ht : 1 ≤ |t|) :
    ‖kernelFourier t * fejerFactor δ t‖ ≤ 80 * Real.log (2 + |t|) / (δ ^ 2 * |t| ^ 3) := by
  have ht_pos : 0 < |t| := by linarith
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have hs_ne : -(t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht_ne)) Complex.I_ne_zero
  have hM_bd : ‖mellinElemW (-(t : ℂ) * Complex.I)‖ ≤ 4 / |t| := by
    have hM_eq : ‖mellinElemW (-(t : ℂ) * Complex.I)‖ =
        ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 / |t| := by
      rw [mellinElemW_factor hs_ne, norm_mul, norm_neg, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos eA_pos,
          show (-(t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero,
          show ‖-(t : ℂ) * Complex.I‖ = |t| by simp, norm_pow]
      ring
    rw [hM_eq]
    have h1 : ‖(1 : ℂ) - ((5 / 4 : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ≤ 2 := by
      have hcp : ‖((5 / 4 : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
        rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),
            show (-(t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
      have htri := norm_sub_le (1 : ℂ) (((5 / 4 : ℂ)) ^ (-(t : ℂ) * Complex.I))
      rw [norm_one, hcp] at htri; linarith
    exact div_le_div_of_nonneg_right
      (by nlinarith [norm_nonneg ((1 : ℂ) - ((5 / 4 : ℂ)) ^ (-(t : ℂ) * Complex.I))]) ht_pos.le
  have hF_bd : ‖fejerFactor δ t‖ ≤ 4 / (δ ^ 2 * |t| ^ 2) := by
    simp only [fejerFactor, ite_eq_right ht_ne, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div]
    have hden_pos : 0 < |δ * t / 2| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero hδ.ne' ht_ne) two_ne_zero)
    have h1 : |Real.sin (δ * t / 2)| / |δ * t / 2| ≤ 1 / |δ * t / 2| :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le
    calc (|Real.sin (δ * t / 2)| / |δ * t / 2|) ^ 2
        ≤ (1 / |δ * t / 2|) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 / (δ * t / 2) ^ 2 := by rw [div_pow, one_pow, sq_abs]
      _ = 4 / (δ ^ 2 * |t| ^ 2) := by
          rw [show (δ * t / 2) ^ 2 = δ ^ 2 * |t| ^ 2 / 4 by rw [sq_abs]; ring]
          field_simp [hδ.ne', ht_pos.ne']
  have hZ_bd := norm_riemannZeta_one_sub_I_mul_le t ht
  have hlog_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith)
  simp only [kernelFourier, ite_eq_right ht_ne]
  rw [norm_mul, norm_mul]
  calc ‖riemannZeta (1 - (t : ℂ) * Complex.I)‖ * ‖mellinElemW (-(t : ℂ) * Complex.I)‖ *
          ‖fejerFactor δ t‖
      ≤ (5 * Real.log (2 + |t|)) * (4 / |t|) * (4 / (δ ^ 2 * |t| ^ 2)) :=
        mul_le_mul (mul_le_mul hZ_bd hM_bd (norm_nonneg _) (by positivity)) hF_bd
          (norm_nonneg _) (by positivity)
    _ = 80 * Real.log (2 + |t|) / (δ ^ 2 * |t| ^ 3) := by
        field_simp [hδ.ne', ht_pos.ne']; ring

/-! ## Section 4: Integrability and conjugate symmetry -/

private lemma fejerFactor_measurable (δ : ℝ) : Measurable (fejerFactor δ) := by
  unfold fejerFactor
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).measurable.div
      (((continuous_const.mul continuous_id).div_const 2).measurable))).pow_const 2

private lemma b17Integrand_integrable {δ : ℝ} (hδ : 0 < δ) (X : ℝ) (H D E : ℕ)
    (hD : 1 ≤ D) (hE : 1 ≤ E) :
    Integrable (b17Integrand δ X H D E) volume := by
  refine Integrable.mono' (kernelFourier_mul_fejer_integrable hδ).norm ?_ ?_
  · exact (((kernelFourier_continuous.measurable.mul (fejerFactor_measurable δ)).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.neg.measurable.mul measurable_const).mul measurable_const))).mul
      ((dyadicMoebius_continuous H D).measurable.mul
        (dyadicMoebius_continuous H E).measurable)).aestronglyMeasurable
  · filter_upwards with t
    unfold b17Integrand
    have hph : ‖Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(t : ℂ) * (Real.log X : ℂ) * Complex.I =
        ((-t * Real.log X : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul (kernelFourier t * fejerFactor δ t * _),
        norm_mul (kernelFourier t * fejerFactor δ t),
        norm_mul (dyadicMoebius H D t), hph, mul_one]
    have h1 := norm_dyadicMoebius_le_one H D hD t
    have h2 := norm_dyadicMoebius_le_one H E hE t
    calc ‖kernelFourier t * fejerFactor δ t‖ * (‖dyadicMoebius H D t‖ * ‖dyadicMoebius H E t‖)
        ≤ ‖kernelFourier t * fejerFactor δ t‖ * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = ‖kernelFourier t * fejerFactor δ t‖ := by ring

private lemma riemannZeta_conj_re_pos {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    starRingEnd ℂ (riemannZeta z) = riemannZeta (starRingEnd ℂ z) := by
  have hz'_re : 0 < (starRingEnd ℂ z).re := by simp [hz]
  have hz'_ne1 : starRingEnd ℂ z ≠ 1 := fun h => hz1 (by
    have := congrArg (starRingEnd ℂ) h
    simpa using this)
  have hcpow_conj : ∀ {v : ℝ}, 0 < v →
      starRingEnd ℂ ((v : ℂ) ^ (-z)) = (v : ℂ) ^ (-(starRingEnd ℂ z)) := by
    intro v hv
    have hv_ne : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [Complex.cpow_def_of_ne_zero hv_ne, Complex.cpow_def_of_ne_zero hv_ne,
        ← Complex.exp_conj, map_mul, map_neg, ← Complex.ofReal_log hv.le, Complex.conj_ofReal]
  have hem_conj : ∀ n : ℕ, starRingEnd ℂ (emTerm n z) = emTerm n (starRingEnd ℂ z) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    unfold emTerm
    rw [map_sub, show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        hcpow_conj (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    congr 1
    have hci : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-z)) volume ((n + 1 : ℝ)) ((n + 2 : ℝ)) :=
      (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
        Or.inl (by rw [Set.uIcc_of_le (by linarith)] at hv; simp only [Complex.ofReal_re]; linarith [hv.1])).intervalIntegrable
    rw [show starRingEnd ℂ (∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (v : ℂ) ^ (-z)) =
          ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), starRingEnd ℂ ((v : ℂ) ^ (-z)) from
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hci).symm]
    refine intervalIntegral.integral_congr fun v hv => ?__
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact hcpow_conj (by linarith [hv.1])
  have hem_summable : Summable (fun n : ℕ => emTerm n z) := by
    have hbd : ∀ n : ℕ, ‖emTerm n z‖ ≤ ‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) := by
      intro n
      have h0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
      have hinner : ∀ v : ℝ, (n + 1 : ℝ) ≤ v →
          ((n + 1 : ℕ) : ℂ) ^ (-z) - (v : ℂ) ^ (-z) =
            z * ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1) := by
        intro v hv
        have hne0 : (0 : ℝ) ∉ Set.uIcc ((n + 1 : ℝ)) v := by
          rw [Set.uIcc_of_le hv]; intro ⟨h0', _⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hint := integral_cpow (a := (n + 1 : ℝ)) (b := v) (r := -z - 1)
          (Or.inr ⟨by intro h; apply h0; linear_combination -h, hne0⟩)
        rw [show -z - 1 + 1 = -z by ring] at hint
        rw [hint, show ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl]
        have hnz : -z ≠ 0 := neg_ne_zero.mpr h0
        field_simp [h0, hnz]; ring
      have hstep : emTerm n z =
          ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), (((n + 1 : ℕ) : ℂ) ^ (-z) - (v : ℂ) ^ (-z)) := by
        unfold emTerm
        rw [intervalIntegral.integral_sub intervalIntegrable_const]
        · simp [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring]
        · exact (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun v hv =>
            Or.inl (by rw [Set.uIcc_of_le (by linarith)] at hv; simp only [Complex.ofReal_re]; linarith [hv.1, Nat.cast_nonneg (α := ℝ) n])).intervalIntegrable
      have hem : emTerm n z =
          z * ∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1) := by
        rw [hstep, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by linarith)] at hv
        exact hinner v hv.1
      rw [hem, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      calc ‖∫ v in ((n + 1 : ℝ))..((n + 2 : ℝ)), ∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1)‖
          ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * |((n + 2 : ℝ)) - ((n + 1 : ℝ))| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
                rw [Set.uIoc_of_le (by linarith)] at hv
                calc ‖∫ u in ((n + 1 : ℝ))..v, (u : ℂ) ^ (-z - 1)‖
                    ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * |v - ((n + 1 : ℝ))| :=
                        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
                          rw [Set.uIoc_of_le hv.1.le] at hu
                          have hup : 0 < u := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]
                          rw [Complex.norm_cpow_eq_rpow_re_of_pos hup,
                              show (-z - 1).re = -(z.re + 1) by simp; ring]
                          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith [hu.1]) (by linarith)
                  _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) * 1 := by
                        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                        rw [abs_of_pos (by linarith [hv.1])]; linarith [hv.2]
                  _ = _ := mul_one _
        _ = _ := by rw [show ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 by ring, abs_one, mul_one]
    refine Summable.of_norm_bounded
      (((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < z.re + 1)).comp_injective
        Nat.succ_injective).mul_left ‖z‖) fun n => ?_
    refine (hbd n).trans_eq ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, one_div,
      Real.rpow_neg (Nat.cast_nonneg _)]
  rw [riemannZeta_eq_inv_add_emSum_local hz hz1, riemannZeta_eq_inv_add_emSum_local hz'_re hz'_ne1,
      map_add, map_inv₀, map_sub, map_one]
  rw [show starRingEnd ℂ (∑' n : ℕ, emTerm n z) =
        Complex.conjCLE.toContinuousLinearMap (∑' n : ℕ, emTerm n z) from rfl,
      Complex.conjCLE.toContinuousLinearMap.map_tsum hem_summable]
  congr 1
  exact tsum_congr fun n => hem_conj n

private lemma kernelFourier_neg (t : ℝ) :
    kernelFourier (-t) = starRingEnd ℂ (kernelFourier t) := by
  by_cases ht : t = 0
  · subst ht
    simp only [neg_zero, kernelFourier, ite_true, map_neg, map_pow, Complex.conj_ofReal]
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    simp only [kernelFourier, ite_eq_right ht, ite_eq_right hnt, map_mul]
    have h1 : starRingEnd ℂ (riemannZeta (1 - (t : ℂ) * Complex.I)) =
        riemannZeta (1 - ((-t : ℝ) : ℂ) * Complex.I) := by
      have hs1 : 1 - (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; exact ht this
      rw [riemannZeta_conj_re_pos (by simp) hs1]
      congr 1; push_cast; simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hcpow_conj : ∀ {r : ℝ}, 0 < r →
        starRingEnd ℂ ((r : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (r : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I) := by
      intro r hr
      have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hr_ne,
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hr.le, Complex.conj_ofReal]
      congr 1; push_cast; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have h2 : starRingEnd ℂ (mellinElemW (-(t : ℂ) * Complex.I)) =
        mellinElemW (-((-t : ℝ) : ℂ) * Complex.I) := by
      unfold mellinElemW
      rw [map_div₀, map_sub, map_sub, map_mul, map_ofNat (starRingEnd ℂ) 2,
          hcpow_conj eB_pos, hcpow_conj eA_pos, hcpow_conj eC_pos]
      congr 1; push_cast; simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [h1, h2]

private lemma b17Integrand_neg (δ X : ℝ) (H D E : ℕ) (t : ℝ) :
    b17Integrand δ X H D E (-t) = starRingEnd ℂ (b17Integrand δ X H D E t) := by
  have hfejer : fejerFactor δ (-t) = starRingEnd ℂ (fejerFactor δ t) := by
    by_cases ht : t = 0
    · subst ht; simp [fejerFactor]
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
      simp only [fejerFactor, ite_eq_right ht, ite_eq_right hnt, map_pow, Complex.conj_ofReal]
      congr 1
      have : δ * -t / 2 = -(δ * t / 2) := by ring
      rw [this, Real.sin_neg, neg_div_neg_eq]
  have hphase : Complex.exp (-((-t : ℝ) : ℂ) * (Real.log X : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]; congr 1
    rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hmoeb : ∀ K : ℕ, dyadicMoebius H K (-t) = starRingEnd ℂ (dyadicMoebius H K t) := fun K => by
    unfold dyadicMoebius
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_div₀, map_intCast, map_natCast, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  unfold b17Integrand
  rw [map_mul, map_mul, map_mul, map_mul, kernelFourier_neg, hfejer, hphase, hmoeb D, hmoeb E]

/-- Exact reality of `reducedDirectedIntegralComplex X` via conjugate symmetry `t ↦ -t`. -/
theorem reducedDirectedIntegral_im_eq_zero (X : ℝ) :
    (reducedDirectedIntegralComplex X).im = 0 := by
  unfold reducedDirectedIntegralComplex
  dsimp only
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  set T : ℝ := X ^ ((5 : ℝ) / 8)
  set largePairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ))
  let F : ℝ → ℂ := fun t => ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t
  have hF_conj : ∀ t : ℝ, F (-t) = starRingEnd ℂ (F t) := fun t => by
    dsimp only [F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => b17Integrand_neg δ X H p.1 p.2 t
  by_cases hX : 0 < X
  · have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hX _
    have hF_int : IntervalIntegrable F volume (-T) T :=
      (integrable_finsetSum _ fun p hp =>
        b17Integrand_integrable hδ_pos X H p.1 p.2
          (by
            have hD := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            rcases Finset.mem_image.mp hD with ⟨j, _, hj⟩
            rw [← hj]; exact Nat.one_le_pow j 2 (by norm_num))
          (by
            have hE := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            rcases Finset.mem_image.mp hE with ⟨j, _, hj⟩
            rw [← hj]; exact Nat.one_le_pow j 2 (by norm_num))).intervalIntegrable
    have hI_conj : starRingEnd ℂ (∫ t in (-T)..T, F t) = ∫ t in (-T)..T, F t := by
      rw [show starRingEnd ℂ (∫ t in (-T)..T, F t) = ∫ t in (-T)..T, starRingEnd ℂ (F t) from
          (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hF_int).symm]
      calc ∫ t in (-T)..T, starRingEnd ℂ (F t)
          = ∫ t in (-T)..T, F (-t) := intervalIntegral.integral_congr fun t _ => (hF_conj t).symm
        _ = ∫ t in (-T)..T, F t := by
            have := intervalIntegral.integral_comp_neg F (a := -T) (b := T)
            simp [this]
    have hI_im : (∫ t in (-T)..T, F t).im = 0 := by
      have := congrArg Complex.im hI_conj
      simp at this
      linarith
    have hpre : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hI_im]; ring
  · have hH0 : H = 0 := by
      dsimp only [H]
      have hnonpos : PTATGKernelAndHybridBridge.eC * X * Real.exp δ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by unfold PTATGKernelAndHybridBridge.eC; norm_num) (not_lt.mp hX))
          (Real.exp_pos δ).le
      rw [Real.sqrt_eq_zero_of_nonpos hnonpos, Nat.floor_zero]
    have hF0 : ∀ t : ℝ, F t = 0 := fun t => by
      dsimp only [F]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp1 : p.1 = 1 := by
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        rw [hH0] at hmem; simpa [dyadicPowers] using hmem
      unfold b17Integrand dyadicMoebius
      have hempty : (Finset.Icc p.1 (2 * p.1 - 1)).filter (· ≤ H) = ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]; simp
    have hzero : ∫ t in (-T)..T, F t = 0 := by simp_rw [hF0]; exact intervalIntegral.integral_zero
    rw [hzero, mul_zero, Complex.zero_im]

/-! ## Section 5: High-frequency tail bound (B17.6) -/

private lemma sum_succ_div_four_pow_le (M : ℕ) :
    ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k ≤ 4 := by
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k ≤ 2 * ((1 / 2 : ℝ) ^ k) := fun k => by
    have hnat : k + 1 ≤ 2 * 2 ^ k := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [Nat.pow_succ]; omega
    have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hnat
    calc ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k
        ≤ (2 * (2 : ℝ) ^ k) / (4 : ℝ) ^ k := div_le_div_of_nonneg_right hle (by positivity)
      _ = 2 * ((2 : ℝ) / 4) ^ k := by rw [div_pow]; ring
      _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
  have hgeom : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    have hrew : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
    linarith
  calc ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k
      ≤ ∑ k ∈ Finset.range M, 2 * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 := by linarith

private lemma setIntegral_Ici_le_of_dyadic_sum {g : ℝ → ℝ} {T B : ℝ}
    (hT : 0 < T) (hg_int : Integrable g volume) (hg_nn : ∀ t, 0 ≤ g t)
    (hsum : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      ∫ t in ((2 : ℝ) ^ k * T)..((2 : ℝ) ^ (k + 1) * T), g t ≤ B) :
    ∫ t in Set.Ici T, g t ≤ B := by
  have hmono : ∀ M : ℕ, ∫ t in T..((2 : ℝ) ^ M * T), g t ≤ B := fun M => by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (a := fun k : ℕ => (2 : ℝ) ^ k * T) (n := M)
      (fun k _ => hg_int.intervalIntegrable)
    have h0 : (2 : ℝ) ^ 0 * T = T := by simp
    rw [h0] at hadj
    rw [← hadj]
    exact hsum M
  have htend : Tendsto (fun M : ℕ => ∫ t : ℝ, (Set.Ioc T ((2 : ℝ) ^ M * T)).indicator g t)
      atTop (𝓝 (∫ t : ℝ, (Set.Ioi T).indicator g t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := g) ?_ hg_int ?_ ?_
    · intro M
      exact (hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
    · intro M
      filter_upwards with t
      by_cases hm : t ∈ Set.Ioc T ((2 : ℝ) ^ M * T)
      · simp [Set.indicator_of_mem hm, Real.norm_of_nonneg (hg_nn t)]
      · simp [Set.indicator_of_notMem hm, hg_nn t]
    · filter_upwards with t
      by_cases ht : T < t
      · have hgrow : Tendsto (fun M : ℕ => (2 : ℝ) ^ M * T) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hT
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgrow.eventually_ge_atTop t] with M hM
        simp [Set.mem_Ioc, Set.mem_Ioi, ht, hM]
      · refine tendsto_const_nhds.congr fun M => ?_
        simp [Set.mem_Ioc, Set.mem_Ioi, ht]
  have hle_M : ∀ M : ℕ, ∫ t : ℝ, (Set.Ioc T ((2 : ℝ) ^ M * T)).indicator g t ≤ B := fun M => by
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by nlinarith : T ≤ (2 : ℝ) ^ M * T)]
    exact hmono M
  have hIoi : ∫ t in Set.Ioi T, g t ≤ B := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle_M)
  rwa [MeasureTheory.integral_Ici_eq_integral_Ioi]

/-- B17.6: Unconditional high-frequency tail bound for `16 ≤ X`, `1 ≤ T`, `H ≤ T`:
`‖highFreqTailComplex X T‖ ≤ C_hf * (X^(3/4) / T^2) * log (2 * T) * (1 + log (2 * X))^3`. -/
theorem high_frequency_tail_bound :
    ∃ C_hf : ℝ, 0 < C_hf ∧ ∀ X T : ℝ, 16 ≤ X →
      (Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X *
        Real.exp (X ^ (-(1 : ℝ) / 2)))) : ℝ) ≤ T →
      1 ≤ T →
      ‖highFreqTailComplex X T‖ ≤
        C_hf * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) ^ 3 := by
  refine ⟨23040, by norm_num, fun X T hX hHT hT => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨hδ_pos, _, hδ_eq⟩ := delta_bounds hX
  obtain ⟨hH1, _, hH_le_2X⟩ := H_bounds hX
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  set largePairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
  have hlogH_le : Real.log (H : ℝ) ≤ Real.log (2 * X) := Real.log_le_log hH_pos hH_le_2X
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog2T_ge : Real.log 2 ≤ Real.log (2 * T) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2T_pos : 0 < Real.log (2 * T) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2T_ge
  have hδ_inv_sq : 1 / δ ^ 2 = X := by
    rw [hδ_eq, one_div_pow, one_div_one_div, Real.sq_sqrt hX_pos.le]
  have hpair_bound : ∀ p ∈ largePairs,
      ∫ t in Set.Ici T, ‖b17Integrand δ X H p.1 p.2 t‖ ≤
        5760 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) := by
    intro p hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hD_bd := mem_dyadicPowers_bounds hH1 hp_prod.1
    have hE_bd := mem_dyadicPowers_bounds hH1 hp_prod.2
    have hDE : Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ) := (Finset.mem_filter.mp hp).2
    have hint_p := (b17Integrand_integrable hδ_pos X H p.1 p.2 hD_bd.1 hE_bd.1).norm
    refine setIntegral_Ici_le_of_dyadic_sum hT_pos hint_p (fun _ => norm_nonneg _) fun M => ?_
    have hshell : ∀ k : ℕ,
        ∫ t in ((2 : ℝ) ^ k * T)..((2 : ℝ) ^ (k + 1) * T), ‖b17Integrand δ X H p.1 p.2 t‖ ≤
        1440 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) *
          (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k) := by
      intro k
      set U : ℝ := (2 : ℝ) ^ k * T
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hU_geT : T ≤ U := by dsimp [U]; nlinarith
      have hU_ge1 : 1 ≤ U := le_trans hT hU_geT
      have hU_pos : 0 < U := by linarith
      have h2U : (2 : ℝ) ^ (k + 1) * T = 2 * U := by dsimp [U]; rw [pow_succ]; ring
      rw [h2U]
      have hlog_U : Real.log (2 + 2 * U) ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) := by
        have h1 : 2 + 2 * U ≤ 2 * (2 * U) := by linarith
        have h2 : Real.log (2 + 2 * U) ≤ Real.log 2 + Real.log (2 * U) := by
          calc Real.log (2 + 2 * U) ≤ Real.log (2 * (2 * U)) := Real.log_le_log (by linarith) h1
            _ = Real.log 2 + Real.log (2 * U) := Real.log_mul (by norm_num) (by linarith)
        have h3 : Real.log (2 * U) = (k : ℝ) * Real.log 2 + Real.log (2 * T) := by
          dsimp [U]
          rw [show 2 * ((2 : ℝ) ^ k * T) = (2 : ℝ) ^ k * (2 * T) by ring,
              Real.log_mul (by positivity) (by linarith), Real.log_pow]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hstep1 : Real.log (2 + 2 * U) ≤ ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) + Real.log (2 * T) := by
          rw [h3] at h2
          push_cast; nlinarith
        have hstep2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      let K_bd : ℝ := 160 * X * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) / U ^ 3
      have hpt : ∀ t ∈ Set.Icc U (2 * U),
          ‖b17Integrand δ X H p.1 p.2 t‖ ≤ K_bd * ‖dyadicMoebius H p.1 t * dyadicMoebius H p.2 t‖ := by
        intro t ht
        have ht_ge1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
        have ht_abs : U ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1
        have ht_abs_hi : |t| ≤ 2 * U := by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2
        unfold b17Integrand
        rw [norm_mul, norm_mul, Complex.norm_exp,
            show (-(t : ℂ) * (Real.log X : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcub := smoothed_kernel_cubic_decay hδ_pos t ht_ge1
        have hlog_t : Real.log (2 + |t|) ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) :=
          (Real.log_le_log (by linarith [ht.1]) (by linarith [ht_abs_hi])).trans hlog_U
        have hpow3 : U ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ hU_pos.le ht_abs 3
        calc ‖kernelFourier t * fejerFactor δ t‖
            ≤ 80 * Real.log (2 + |t|) / (δ ^ 2 * |t| ^ 3) := hcub
          _ ≤ 80 * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T)) / (δ ^ 2 * U ^ 3) :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity)
                (mul_le_mul_of_nonneg_left hpow3 (sq_nonneg δ))
          _ = K_bd := by
              dsimp [K_bd]
              rw [show 80 * (2 * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T)) / (δ ^ 2 * U ^ 3) =
                  (1 / δ ^ 2) * (160 * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) / U ^ 3) by ring,
                  hδ_inv_sq]
              ring
      have hbil := large_product_bilinear_bound hD_bd.1 hE_bd.1 hD_bd.2 hE_bd.2
        (le_trans hHT hU_geT) hX_pos hDE
      have hX34 : X * X ^ (-(1 : ℝ) / 4) = X ^ ((3 : ℝ) / 4) := by
        calc X * X ^ (-(1 : ℝ) / 4) = X ^ (1 : ℝ) * X ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
          _ = X ^ ((1 : ℝ) + -(1 : ℝ) / 4) := (Real.rpow_add hX_pos _ _).symm
          _ = X ^ ((3 : ℝ) / 4) := by norm_num
      calc ∫ t in U..(2 * U), ‖b17Integrand δ X H p.1 p.2 t‖
          ≤ ∫ t in U..(2 * U), K_bd * ‖dyadicMoebius H p.1 t * dyadicMoebius H p.2 t‖ :=
            intervalIntegral.integral_mono_on (by linarith) hint_p.intervalIntegrable
              ((((dyadicMoebius_continuous H p.1).mul
                (dyadicMoebius_continuous H p.2)).norm.const_mul K_bd).intervalIntegrable _ _) hpt
        _ = K_bd * ∫ t in U..(2 * U), ‖dyadicMoebius H p.1 t * dyadicMoebius H p.2 t‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ K_bd * (9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (H : ℝ))) :=
            mul_le_mul_of_nonneg_left hbil (by positivity)
        _ ≤ K_bd * (9 * U * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (2 * X))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
        _ = 1440 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) *
              (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k) := by
            dsimp [K_bd, U]
            have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
              rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
            rw [show 160 * X * ((k + 1 : ℕ) : ℝ) * Real.log (2 * T) / ((2 : ℝ) ^ k * T) ^ 3 *
                (9 * ((2 : ℝ) ^ k * T) * X ^ (-(1 : ℝ) / 4) * (1 + Real.log (2 * X))) =
                1440 * ((X * X ^ (-(1 : ℝ) / 4)) / T ^ 2) * Real.log (2 * T) *
                (1 + Real.log (2 * X)) * (((k + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k) ^ 2) by
              field_simp [hT_pos.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]; ring]
            rw [hX34, h4]
    calc ∑ k ∈ Finset.range M,
            ∫ t in ((2 : ℝ) ^ k * T)..((2 : ℝ) ^ (k + 1) * T), ‖b17Integrand δ X H p.1 p.2 t‖
        ≤ ∑ k ∈ Finset.range M,
            1440 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) *
              (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k) := Finset.sum_le_sum fun k _ => hshell k
      _ = 1440 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) *
            ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 1440 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) * 4 :=
          mul_le_mul_of_nonneg_left (sum_succ_div_four_pow_le M) (by positivity)
      _ = 5760 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) := by ring
  have hcard_dp : ((dyadicPowers H).card : ℝ) ≤ 2 * (1 + Real.log (2 * X)) := by
    rw [dyadicPowers_card]
    have hpow : (2 : ℝ) ^ Nat.log 2 H ≤ (H : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
    have hlog_ineq : (Nat.log 2 H : ℝ) * Real.log 2 ≤ Real.log (H : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog_le2 : (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
      nlinarith [half_lt_log_two, Nat.cast_nonneg (α := ℝ) (Nat.log 2 H)]
    push_cast; linarith
  have hcard_large : (largePairs.card : ℝ) ≤ 4 * (1 + Real.log (2 * X)) ^ 2 := by
    have h1 : largePairs.card ≤ (dyadicPowers H ×ˢ dyadicPowers H).card := Finset.card_filter_le _ _
    rw [Finset.card_product] at h1
    have h2 : (largePairs.card : ℝ) ≤ ((dyadicPowers H).card : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast h1
    calc (largePairs.card : ℝ) ≤ ((dyadicPowers H).card : ℝ) ^ 2 := h2
      _ ≤ (2 * (1 + Real.log (2 * X))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcard_dp 2
      _ = 4 * (1 + Real.log (2 * X)) ^ 2 := by ring
  unfold highFreqTailComplex
  dsimp only
  have hnorm_sym : ∀ p ∈ largePairs,
      ∫ t in {t : ℝ | T ≤ |t|}, ‖b17Integrand δ X H p.1 p.2 t‖ ≤
        2 * ∫ t in Set.Ici T, ‖b17Integrand δ X H p.1 p.2 t‖ := by
    intro p hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hD_bd := mem_dyadicPowers_bounds hH1 hp_prod.1
    have hE_bd := mem_dyadicPowers_bounds hH1 hp_prod.2
    have hint_p := (b17Integrand_integrable hδ_pos X H p.1 p.2 hD_bd.1 hE_bd.1).norm
    have hset : {t : ℝ | T ≤ |t|} = Set.Iic (-T) ∪ Set.Ici T := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · right; exact h
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; exact h
    have hdisj : Disjoint (Set.Iic (-T)) (Set.Ici T) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
    rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hint_p.integrableOn hint_p.integrableOn]
    have hneg_eq : ∫ t in Set.Iic (-T), ‖b17Integrand δ X H p.1 p.2 t‖ =
        ∫ t in Set.Ici T, ‖b17Integrand δ X H p.1 p.2 t‖ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
          ← MeasureTheory.integral_indicator measurableSet_Ici]
      rw [← MeasureTheory.integral_neg_eq_self
        ((Set.Ici T).indicator (fun t => ‖b17Integrand δ X H p.1 p.2 t‖)) volume]
      congr 1; funext t
      by_cases ht : t ≤ -T
      · have hnt : T ≤ -t := by linarith
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Set.indicator_of_mem (Set.mem_Ici.mpr hnt),
            b17Integrand_neg, Complex.norm_conj]
      · have hnt : ¬ T ≤ -t := by linarith
        rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using ht),
            Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hnt)]
    linarith
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_mul, show ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hsum_int : ‖∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t‖ ≤
      ∑ p ∈ largePairs, ∫ t in {t : ℝ | T ≤ |t|}, ‖b17Integrand δ X H p.1 p.2 t‖ := by
    have hint_each : ∀ p ∈ largePairs,
        IntegrableOn (fun t : ℝ => ‖b17Integrand δ X H p.1 p.2 t‖) {t : ℝ | T ≤ |t|} volume := by
      intro p hp
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact (b17Integrand_integrable hδ_pos X H p.1 p.2
        (mem_dyadicPowers_bounds hH1 hp_prod.1).1
        (mem_dyadicPowers_bounds hH1 hp_prod.2).1).norm.integrableOn
    calc ‖∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t‖
        ≤ ∫ t in {t : ℝ | T ≤ |t|}, ‖∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, ‖b17Integrand δ X H p.1 p.2 t‖ := by
          refine MeasureTheory.setIntegral_mono_on ?_ (integrable_finsetSum _ hint_each) ?_
            (fun t _ => norm_sum_le _ _)
          · have hint_sum : IntegrableOn (fun t : ℝ => ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t)
                {t : ℝ | T ≤ |t|} volume :=
              integrable_finsetSum largePairs fun p hp =>
                (b17Integrand_integrable hδ_pos X H p.1 p.2
                  (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
                  (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).integrableOn
            exact hint_sum.norm
          · exact isClosed_le continuous_const continuous_abs |>.measurableSet
      _ = ∑ p ∈ largePairs, ∫ t in {t : ℝ | T ≤ |t|}, ‖b17Integrand δ X H p.1 p.2 t‖ :=
          MeasureTheory.integral_finsetSum _ hint_each
  calc (1 / (2 * Real.pi)) *
          ‖∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t‖
      ≤ (1 / (2 * Real.pi)) *
          ∑ p ∈ largePairs, 2 * (5760 * (X ^ ((3 : ℝ) / 4) / T ^ 2) *
            Real.log (2 * T) * (1 + Real.log (2 * X))) := by
        refine mul_le_mul_of_nonneg_left (hsum_int.trans (Finset.sum_le_sum fun p hp => ?_)) (by positivity)
        exact (hnorm_sym p hp).trans (mul_le_mul_of_nonneg_left (hpair_bound p hp) (by norm_num))
    _ = (1 / Real.pi) * (largePairs.card : ℝ) *
          (5760 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [Real.pi_pos.ne']
    _ ≤ 1 * (4 * (1 + Real.log (2 * X)) ^ 2) *
          (5760 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
            hcard_large (by positivity) (by norm_num))
          (by positivity)
    _ = 23040 * (X ^ ((3 : ℝ) / 4) / T ^ 2) * Real.log (2 * T) * (1 + Real.log (2 * X)) ^ 3 := by
        ring

/-! ## Section 6: Small-blocks bound (B17.2) -/

/-- Exact expansion of a single dyadic pair `(D, E)` full-line integral into `logKernelSmooth`. -/
private lemma integral_b17Integrand_eq_smooth {δ X : ℝ} (hδ : 0 < δ) (_hX : 0 < X)
    (H D E : ℕ) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, b17Integrand δ X H D E t =
      ∑ d ∈ dyadicBlock H D, ∑ e ∈ dyadicBlock H E,
        (((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          (logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X) : ℂ) := by
  have hexpand : ∀ t : ℝ,
      (1 / (2 * Real.pi : ℂ)) * b17Integrand δ X H D E t =
      ∑ d ∈ dyadicBlock H D, ∑ e ∈ dyadicBlock H E,
        (((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            (kernelFourier t * fejerFactor δ t *
              Complex.exp ((t : ℂ) * ((Real.log ((d : ℝ) * (e : ℝ)) - Real.log X : ℝ) : ℂ) *
                Complex.I))) := by
    intro t
    unfold b17Integrand dyadicMoebius
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast le_trans hD (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      exact_mod_cast le_trans hE (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hexp : Complex.exp ((t : ℂ) * ((Real.log ((d : ℝ) * (e : ℝ)) - Real.log X : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
          (Complex.exp ((t : ℂ) * (Real.log (d : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * (Real.log (e : ℝ) : ℂ) * Complex.I)) := by
      rw [Real.log_mul hd_pos.ne' he_pos.ne', ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  have hint_de : ∀ d e : ℕ,
      Integrable (fun t : ℝ =>
        (((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            (kernelFourier t * fejerFactor δ t *
              Complex.exp ((t : ℂ) * ((Real.log ((d : ℝ) * (e : ℝ)) - Real.log X : ℝ) : ℂ) *
                Complex.I)))) volume := by
    intro d e
    set c : ℂ := (((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ))
    set r : ℝ := Real.log ((d : ℝ) * (e : ℝ)) - Real.log X
    refine Integrable.mono' ((kernelFourier_mul_fejer_integrable hδ).norm.const_mul ‖c‖) ?_ ?_
    · have hm : Measurable (fun t : ℝ =>
          c * (kernelFourier t * fejerFactor δ t * Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I))) :=
        measurable_const.mul ((kernelFourier_continuous.measurable.mul (fejerFactor_measurable δ)).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.mul measurable_const).mul measurable_const)))
      exact hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t => by
        dsimp only [c, r]; ring)
    · filter_upwards with t
      have : (((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ)) : ℝ) : ℂ) *
            ((1 / (2 * Real.pi : ℂ)) *
              (kernelFourier t * fejerFactor δ t * Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I))) =
          c * (kernelFourier t * fejerFactor δ t * Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I)) := by
        dsimp [c]; ring
      rw [this, norm_mul, norm_mul (kernelFourier t * fejerFactor δ t), Complex.norm_exp,
          show ((t : ℂ) * (r : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => hint_de d e]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun e _ => hint_de d e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← logKernelSmooth_inversion hδ]

/-- B17.2: Unconditional bound on the small dyadic blocks (`D * E ≤ √X`):
`∃ C_sm > 0, ∀ X ≥ 16, |smallBlocksIntegral X| ≤ C_sm * X^(-1/2) * (1 + log (2 * X))`. -/
theorem small_blocks_bound :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ X : ℝ, 16 ≤ X →
      |smallBlocksIntegral X| ≤ C_sm * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) := by
  refine ⟨12, by norm_num, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  obtain ⟨hδ_pos, hδ_le, hδ_eq⟩ := delta_bounds hX
  obtain ⟨hH1, _, _⟩ := H_bounds hX
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  set smallPairs := ((dyadicPowers H) ×ˢ (dyadicPowers H)).filter
    (fun p => (p.1 : ℝ) * (p.2 : ℝ) ≤ Real.sqrt X)
  have hre_eq : smallBlocksIntegral X =
      ∑ p ∈ smallPairs, ∑ d ∈ dyadicBlock H p.1, ∑ e ∈ dyadicBlock H p.2,
        ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) *
          logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X) := by
    unfold smallBlocksIntegral smallBlocksIntegralComplex
    dsimp only
    rw [MeasureTheory.integral_finsetSum _ fun p hp =>
        b17Integrand_integrable hδ_pos X H p.1 p.2
          (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
          (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1]
    rw [Finset.mul_sum]
    have hsumC : ∑ p ∈ smallPairs, (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, b17Integrand δ X H p.1 p.2 t =
        ((∑ p ∈ smallPairs, ∑ d ∈ dyadicBlock H p.1, ∑ e ∈ dyadicBlock H p.2,
          ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) *
            logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rw [integral_b17Integrand_eq_smooth hδ_pos hX_pos H p.1 p.2
          (mem_dyadicPowers_bounds hH1 hp_prod.1).1 (mem_dyadicPowers_bounds hH1 hp_prod.2).1]
      push_cast; rfl
    rw [hsumC, Complex.ofReal_re]
  have hterm_bd : ∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
      |((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) *
        logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X)| ≤ 3 / X := by
    intro d e hd he
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
    have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := mul_pos hd_pos he_pos
    have hks : |logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X)| ≤
        3 * ((d : ℝ) * (e : ℝ) / X) := by
      unfold logKernelSmooth
      calc |∫ u : ℝ, triKernel δ u * logKernel (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u)|
          ≤ ∫ u : ℝ, ‖triKernel δ u * logKernel (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u)‖ := by
            rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, triKernel δ u * (3 * ((d : ℝ) * (e : ℝ) / X)) := by
            have hpt_bd : ∀ u : ℝ,
                ‖triKernel δ u * logKernel (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u)‖ ≤
                  triKernel δ u * (3 * ((d : ℝ) * (e : ℝ) / X)) := fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (triKernel_nonneg hδ_pos u)]
              by_cases hu : |u| < δ
              · refine mul_le_mul_of_nonneg_left ?_ (triKernel_nonneg hδ_pos u)
                have hlog := logKernel_abs_le (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u)
                have heu : Real.exp (-u) ≤ 2 := by
                  have : -u ≤ 1 / 4 := by linarith [(abs_lt.mp hu).1]
                  exact (Real.exp_le_exp.mpr this).trans exp_quarter_lt_two.le
                have hexp_val : Real.exp (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u) =
                    ((d : ℝ) * (e : ℝ) / X) * Real.exp (-u) := by
                  rw [sub_eq_add_neg _ u, Real.exp_add, Real.exp_sub,
                      Real.exp_log hde_pos, Real.exp_log hX_pos]
                by_cases hlt : Real.log ((d : ℝ) * (e : ℝ)) - Real.log X - u < Real.log (15 / 8)
                · rw [ite_eq_left hlt, hexp_val] at hlog
                  nlinarith [div_pos hde_pos hX_pos]
                · rw [ite_eq_right hlt] at hlog
                  have : 0 ≤ 3 * ((d : ℝ) * (e : ℝ) / X) := by positivity
                  linarith
              · push Not at hu
                rw [triKernel_eq_zero_of_abs_ge hδ_pos hu, zero_mul, zero_mul]
            refine MeasureTheory.integral_mono_ae ?_ ((triKernel_integrable hδ_pos).mul_const _)
              (Filter.Eventually.of_forall hpt_bd)
            refine (Integrable.mono' ((triKernel_integrable hδ_pos).mul_const (3 * ((d : ℝ) * (e : ℝ) / X)))
              ((triKernel_continuous δ).measurable.mul
                (logKernel_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
              (Filter.Eventually.of_forall hpt_bd)).norm
        _ = (∫ u : ℝ, triKernel δ u) * (3 * ((d : ℝ) * (e : ℝ) / X)) :=
            MeasureTheory.integral_mul_const _ _
        _ = 3 * ((d : ℝ) * (e : ℝ) / X) := by rw [triKernel_integral_eq_one hδ_pos, one_mul]
    have hmu_d : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hmu_e : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
    calc (|(μ d : ℝ)| * |(μ e : ℝ)|) / ((d : ℝ) * (e : ℝ)) *
            |logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X)|
        ≤ (1 / ((d : ℝ) * (e : ℝ))) * (3 * ((d : ℝ) * (e : ℝ) / X)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right
              (by nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)]) hde_pos.le)
            hks (abs_nonneg _) (by positivity)
      _ = 3 / X := by field_simp [hde_pos.ne', hX_pos.ne']
  -- Inject small-block pairs into `{1 ≤ d, e ≤ H : d * e ≤ 4 * √X}`
  let S_small := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ 4 * Real.sqrt X)
  let tri := smallPairs.sigma fun p => (dyadicBlock H p.1) ×ˢ (dyadicBlock H p.2)
  have hcard_le : tri.card ≤ S_small.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, hde⟩
      rcases Finset.mem_product.mp hde with ⟨hd, he⟩
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp_le : (x.1.1 : ℝ) * (x.1.2 : ℝ) ≤ Real.sqrt X := (Finset.mem_filter.mp hp).2
      have hD1 : 1 ≤ x.1.1 := (mem_dyadicPowers_bounds hH1 hp_prod.1).1
      have hE1 : 1 ≤ x.1.2 := (mem_dyadicPowers_bounds hH1 hp_prod.2).1
      have hd_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have he_m := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
      have hd_le_H : x.2.1 ≤ H := (Finset.mem_filter.mp hd).2
      have he_le_H : x.2.2 ≤ H := (Finset.mem_filter.mp he).2
      have hd_lt : (x.2.1 : ℝ) ≤ 2 * (x.1.1 : ℝ) := by
        exact_mod_cast (by omega : x.2.1 ≤ 2 * x.1.1)
      have he_lt : (x.2.2 : ℝ) ≤ 2 * (x.1.2 : ℝ) := by
        exact_mod_cast (by omega : x.2.2 ≤ 2 * x.1.2)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hD1 hd_m.1, hd_le_H⟩,
          Finset.mem_Icc.mpr ⟨le_trans hE1 he_m.1, he_le_H⟩⟩, ?_⟩
      nlinarith
    · intro x hx y hy hxy
      rcases Finset.mem_sigma.mp hx with ⟨hpx, hdex⟩
      rcases Finset.mem_sigma.mp hy with ⟨hpy, hdey⟩
      have hx1 : x.1.1 = y.1.1 := by
        by_contra hne
        have hdisj := dyadicBlock_pairwiseDisjoint H
          (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hpx).1).1)
          (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hpy).1).1) hne
        have hmem1 := (Finset.mem_product.mp hdex).1
        have hmem2 := (Finset.mem_product.mp hdey).1
        rw [show x.2.1 = y.2.1 from congrArg Prod.fst hxy] at hmem1
        exact Finset.disjoint_left.mp hdisj hmem1 hmem2
      have hx2 : x.1.2 = y.1.2 := by
        by_contra hne
        have hdisj := dyadicBlock_pairwiseDisjoint H
          (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hpx).1).2)
          (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hpy).1).2) hne
        have hmem1 := (Finset.mem_product.mp hdex).2
        have hmem2 := (Finset.mem_product.mp hdey).2
        rw [show x.2.2 = y.2.2 from congrArg Prod.snd hxy] at hmem1
        exact Finset.disjoint_left.mp hdisj hmem1 hmem2
      cases x with | mk px dx =>
      cases y with | mk py dy =>
      dsimp at hxy hx1 hx2
      have : px = py := Prod.ext hx1 hx2
      subst this; subst hxy; rfl
  have hsqrt4 : 4 ≤ Real.sqrt X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
  have hY_ge1 : 1 ≤ 4 * Real.sqrt X := by linarith
  have hcard_S : (S_small.card : ℝ) ≤ 4 * Real.sqrt X * (1 + Real.log (4 * Real.sqrt X)) :=
    small_prod_card_le H hY_ge1
  have hcard_tri : (tri.card : ℝ) =
      ∑ p ∈ smallPairs, ∑ _d ∈ dyadicBlock H p.1, ∑ _e ∈ dyadicBlock H p.2, (1 : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_product, Nat.cast_mul]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hre_eq]
  have hsum_bd : |∑ p ∈ smallPairs, ∑ d ∈ dyadicBlock H p.1, ∑ e ∈ dyadicBlock H p.2,
        ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) *
          logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X)| ≤
      (tri.card : ℝ) * (3 / X) := by
    calc _ ≤ ∑ p ∈ smallPairs, ∑ d ∈ dyadicBlock H p.1, ∑ e ∈ dyadicBlock H p.2,
              |((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) *
                logKernelSmooth δ (Real.log ((d : ℝ) * (e : ℝ)) - Real.log X)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ =>
              Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ p ∈ smallPairs, ∑ _d ∈ dyadicBlock H p.1, ∑ _e ∈ dyadicBlock H p.2, (3 / X) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun d hd =>
            Finset.sum_le_sum fun e he => ?_
          have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact hterm_bd d e
            (le_trans (mem_dyadicPowers_bounds hH1 hp_prod.1).1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
            (le_trans (mem_dyadicPowers_bounds hH1 hp_prod.2).1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1)
      _ = (tri.card : ℝ) * (3 / X) := by
          rw [hcard_tri, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => (one_mul _).symm
  have hlog_le : Real.log (4 * Real.sqrt X) ≤ Real.log (2 * X) :=
    Real.log_le_log (by linarith) (by nlinarith [Real.sq_sqrt hX_pos.le])
  have hpow : Real.sqrt X / X = X ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow X,
        show X ^ ((1 : ℝ) / 2) / X = X ^ ((1 : ℝ) / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
    norm_num
  calc _ ≤ (tri.card : ℝ) * (3 / X) := hsum_bd
    _ ≤ (S_small.card : ℝ) * (3 / X) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ ≤ (4 * Real.sqrt X * (1 + Real.log (4 * Real.sqrt X))) * (3 / X) :=
        mul_le_mul_of_nonneg_right hcard_S (by positivity)
    _ ≤ (4 * Real.sqrt X * (1 + Real.log (2 * X))) * (3 / X) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    _ = 12 * (Real.sqrt X / X) * (1 + Real.log (2 * X)) := by ring
    _ = 12 * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) := by rw [hpow]

/-! ## Section 7: Critical cutoff `T = X^(5/8)` (B17.7) and reduction identity (B17.8) -/

/-- For `X ≥ 256`, the Vaughan cutoff satisfies `H ≤ X^(5/8)`. -/
theorem floor_sqrt_eC_mul_exp_le_five_eighth {X : ℝ} (hX : 256 ≤ X) :
    (Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X *
      Real.exp (X ^ (-(1 : ℝ) / 2)))) : ℝ) ≤ X ^ ((5 : ℝ) / 8) := by
  have hX_pos : 0 < X := by linarith
  obtain ⟨_, hH_2sqrt, _⟩ := H_bounds (by linarith : 16 ≤ X)
  have hX18 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 8) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ ≤ X ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hsplit : X ^ ((5 : ℝ) / 8) = X ^ ((1 : ℝ) / 8) * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow X, ← Real.rpow_add hX_pos]; norm_num
  calc (Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X *
          Real.exp (X ^ (-(1 : ℝ) / 2)))) : ℝ)
      ≤ 2 * Real.sqrt X := hH_2sqrt
    _ ≤ X ^ ((1 : ℝ) / 8) * Real.sqrt X :=
        mul_le_mul_of_nonneg_right hX18 (Real.sqrt_nonneg X)
    _ = X ^ ((5 : ℝ) / 8) := hsplit.symm

/-- B17.7: At the critical cutoff `T = X^(5/8)` (`X ≥ 256`),
`‖highFreqTailComplex X (X^(5/8))‖ ≤ C_cut * X^(-1/2) * (1 + log (2 * X))^4`. -/
theorem critical_five_eighth_cutoff :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ X : ℝ, 256 ≤ X →
      ‖highFreqTailComplex X (X ^ ((5 : ℝ) / 8))‖ ≤
        C_cut * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 4 := by
  obtain ⟨C_hf, hC_hf, hbd⟩ := high_frequency_tail_bound
  refine ⟨C_hf, hC_hf, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hT_ge1 : 1 ≤ X ^ ((5 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT := floor_sqrt_eC_mul_exp_le_five_eighth hX
  have h := hbd X (X ^ ((5 : ℝ) / 8)) (by linarith) hHT hT_ge1
  have hpow : X ^ ((3 : ℝ) / 4) / (X ^ ((5 : ℝ) / 8)) ^ 2 = X ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, ← Real.rpow_sub hX_pos]
    norm_num
  have hT_le_X : X ^ ((5 : ℝ) / 8) ≤ X := by
    calc X ^ ((5 : ℝ) / 8) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X
  have hlogT : Real.log (2 * X ^ ((5 : ℝ) / 8)) ≤ 1 + Real.log (2 * X) := by
    have := Real.log_le_log (by positivity) (by linarith : 2 * X ^ ((5 : ℝ) / 8) ≤ 2 * X)
    linarith
  have hlogX_nn : 0 ≤ 1 + Real.log (2 * X) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)]
  rw [hpow] at h
  calc ‖highFreqTailComplex X (X ^ ((5 : ℝ) / 8))‖
      ≤ C_hf * X ^ (-(1 : ℝ) / 2) * Real.log (2 * X ^ ((5 : ℝ) / 8)) *
          (1 + Real.log (2 * X)) ^ 3 := h
    _ ≤ C_hf * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) *
          (1 + Real.log (2 * X)) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogT (by positivity)) (by positivity)
    _ = C_hf * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 4 := by ring

/-- Epsilon-loss form of B17.7 for `X ≥ 256`. -/
theorem critical_five_eighth_cutoff_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C_eps : ℝ, 0 < C_eps ∧ ∀ X : ℝ, 256 ≤ X →
      ‖highFreqTailComplex X (X ^ ((5 : ℝ) / 8))‖ ≤ C_eps * X ^ (-(1 : ℝ) / 2 + ε) := by
  obtain ⟨C_cut, hC_cut, hbd⟩ := critical_five_eighth_cutoff
  let K : ℝ := (1 + 4 / ε) * (2 : ℝ) ^ (ε / 4)
  refine ⟨C_cut * K ^ 4, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlog : 1 + Real.log (2 * X) ≤ K * X ^ (ε / 4) := by
    have h := one_add_log_two_mul_le_rpow (by linarith : 1 ≤ X) (by positivity : 0 < ε / 4)
    simpa [K, div_div_eq_mul_div, one_div_div] using h
  have hlog4 : (1 + Real.log (2 * X)) ^ 4 ≤ K ^ 4 * X ^ ε := by
    have hnn : 0 ≤ 1 + Real.log (2 * X) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)]
    calc (1 + Real.log (2 * X)) ^ 4
        ≤ (K * X ^ (ε / 4)) ^ 4 := pow_le_pow_left₀ hnn hlog 4
      _ = K ^ 4 * (X ^ (ε / 4)) ^ 4 := mul_pow _ _ _
      _ = K ^ 4 * X ^ ε := by
          rw [← Real.rpow_natCast (X ^ (ε / 4)) 4, ← Real.rpow_mul hX_pos.le]; norm_num
  have hcombine : X ^ (-(1 : ℝ) / 2) * X ^ ε = X ^ (-(1 : ℝ) / 2 + ε) :=
    (Real.rpow_add hX_pos _ _).symm
  calc ‖highFreqTailComplex X (X ^ ((5 : ℝ) / 8))‖
      ≤ C_cut * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) ^ 4 := hbd X hX
    _ ≤ C_cut * X ^ (-(1 : ℝ) / 2) * (K ^ 4 * X ^ ε) :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = C_cut * K ^ 4 * (X ^ (-(1 : ℝ) / 2) * X ^ ε) := by ring
    _ = C_cut * K ^ 4 * X ^ (-(1 : ℝ) / 2 + ε) := by rw [hcombine]

/-- Exact algebraic decomposition of `-elemTSmooth δ X` into small blocks, reduced directed
integral, and high-frequency tail. -/
private lemma neg_elemTSmooth_decomp {X : ℝ} (hX : 256 ≤ X) :
    -(elemTSmooth (X ^ (-(1 : ℝ) / 2)) X : ℂ) =
      smallBlocksIntegralComplex X + reducedDirectedIntegralComplex X +
        highFreqTailComplex X (X ^ ((5 : ℝ) / 8)) := by
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  set T : ℝ := X ^ ((5 : ℝ) / 8)
  obtain ⟨hδ_pos, hδ_le, _⟩ := delta_bounds (by linarith : 16 ≤ X)
  obtain ⟨hH1, _, _⟩ := H_bounds (by linarith : 16 ≤ X)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (by linarith) _
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X * Real.exp δ))
  let allPairs := (dyadicPowers H) ×ˢ (dyadicPowers H)
  let smallPairs := allPairs.filter (fun p => (p.1 : ℝ) * (p.2 : ℝ) ≤ Real.sqrt X)
  let largePairs := allPairs.filter (fun p => Real.sqrt X < (p.1 : ℝ) * (p.2 : ℝ))
  have hpart : allPairs = smallPairs ∪ largePairs := by
    ext p; simp only [smallPairs, largePairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; rcases le_or_gt ((p.1 : ℝ) * (p.2 : ℝ)) (Real.sqrt X) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint smallPairs largePairs := by
    rw [Finset.disjoint_left]; intro p h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hpoly : ∀ t : ℝ,
      kernelFourier t * fejerFactor δ t * Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
        moebiusPoly H t ^ 2 =
      (∑ p ∈ smallPairs, b17Integrand δ X H p.1 p.2 t) +
      (∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t) := by
    intro t
    rw [← dyadicMoebius_sum_eq_moebiusPoly hH1 t, pow_two, Finset.sum_mul_sum,
        ← Finset.sum_product', Finset.mul_sum]
    have heq : ∑ p ∈ allPairs,
          kernelFourier t * fejerFactor δ t * Complex.exp (-(t : ℂ) * (Real.log X : ℂ) * Complex.I) *
            (dyadicMoebius H p.1 t * dyadicMoebius H p.2 t) =
        ∑ p ∈ allPairs, b17Integrand δ X H p.1 p.2 t := rfl
    rw [heq, hpart, Finset.sum_union hdisj]
  have hint_small : Integrable (fun t : ℝ => ∑ p ∈ smallPairs, b17Integrand δ X H p.1 p.2 t) volume :=
    integrable_finsetSum _ fun p hp =>
      b17Integrand_integrable hδ_pos X H p.1 p.2
        (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
  have hint_large : Integrable (fun t : ℝ => ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t) volume :=
    integrable_finsetSum _ fun p hp =>
      b17Integrand_integrable hδ_pos X H p.1 p.2
        (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        (mem_dyadicPowers_bounds hH1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
  have hsplit_large :
      (∫ t : ℝ, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t) =
      (∫ t in (-T)..T, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t) +
      (∫ t in {t : ℝ | T ≤ |t|}, ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t) := by
    let F : ℝ → ℂ := fun t => ∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 t
    have hcomp : ({t : ℝ | |t| < T} : Set ℝ) ∪ {t : ℝ | T ≤ |t|} = Set.univ := by
      ext t; simp [lt_or_ge]
    have hdj : Disjoint {t : ℝ | |t| < T} {t : ℝ | T ≤ |t|} := by
      rw [Set.disjoint_left]; intro t h1 h2
      have h1' : |t| < T := h1
      have h2' : T ≤ |t| := h2
      linarith
    have hm_tail : MeasurableSet {t : ℝ | T ≤ |t|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have h1 : ∫ t : ℝ, F t = (∫ t in {t : ℝ | |t| < T}, F t) + (∫ t in {t : ℝ | T ≤ |t|}, F t) := by
      rw [← MeasureTheory.setIntegral_univ, ← hcomp,
          MeasureTheory.setIntegral_union hdj hm_tail hint_large.integrableOn hint_large.integrableOn]
    have h2 : ∫ t in {t : ℝ | |t| < T}, F t = ∫ t in (-T)..T, F t := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hIoo : {t : ℝ | |t| < T} = Set.Ioo (-T) T := by
        ext t; simp [abs_lt]
      rw [hIoo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [h1, h2]
  rw [neg_elemTSmooth_eq_directed_fourier hδ_pos hδ_le (by linarith : 3 ≤ X)]
  have hint_eq : (∫ ω : ℝ, kernelFourier ω * fejerFactor δ ω *
        Complex.exp (-(ω : ℂ) * (Real.log X : ℂ) * Complex.I) * moebiusPoly H ω ^ 2) =
      ∫ ω : ℝ, (∑ p ∈ smallPairs, b17Integrand δ X H p.1 p.2 ω) +
        (∑ p ∈ largePairs, b17Integrand δ X H p.1 p.2 ω) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoly)
  dsimp only [δ, H] at hint_eq ⊢
  rw [hint_eq]
  rw [MeasureTheory.integral_add hint_small hint_large, hsplit_large]
  unfold smallBlocksIntegralComplex reducedDirectedIntegralComplex highFreqTailComplex
  dsimp only [δ, T, H, smallPairs, largePairs, allPairs]
  ring

/-- B17.8: Unconditional reduction of `-elemT X` to the real-valued `reducedDirectedIntegral X`:
`∀ ε > 0, ∃ C_ε > 0, ∀ X ≥ 256, |-elemT X - reducedDirectedIntegral X| ≤ C_ε * X^(-1/2 + ε)`. -/
theorem elemT_eq_reduced_directed_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 256 ≤ X →
      |-elemT X - reducedDirectedIntegral X| ≤ C_ε * X ^ (-(1 : ℝ) / 2 + ε) := by
  obtain ⟨C_sm, hC_sm, hsm_bd⟩ := small_blocks_bound
  obtain ⟨C_hf, hC_hf, hhf_bd⟩ := critical_five_eighth_cutoff_eps hε
  obtain ⟨C_s, hC_s, hs_bd⟩ := elemTSmooth_sqrt_diff_le
  let K : ℝ := (1 + 1 / ε) * (2 : ℝ) ^ ε
  refine ⟨C_s + C_sm * K + C_hf, by positivity, fun X hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  set δ : ℝ := X ^ (-(1 : ℝ) / 2)
  set T : ℝ := X ^ ((5 : ℝ) / 8)
  have hdec := congrArg Complex.re (neg_elemTSmooth_decomp hX)
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re] at hdec
  change -elemTSmooth δ X = smallBlocksIntegral X + reducedDirectedIntegral X +
    (highFreqTailComplex X T).re at hdec
  have heq : -elemT X - reducedDirectedIntegral X =
      (elemTSmooth δ X - elemT X) + smallBlocksIntegral X + (highFreqTailComplex X T).re := by
    linarith
  have h1 : |elemTSmooth δ X - elemT X| ≤ C_s * X ^ (-(1 : ℝ) / 2 + ε) := by
    have h := hs_bd X (by linarith)
    have hle : X ^ (-(1 : ℝ) / 2) ≤ X ^ (-(1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact h.trans (mul_le_mul_of_nonneg_left hle hC_s.le)
  have h2 : |smallBlocksIntegral X| ≤ C_sm * K * X ^ (-(1 : ℝ) / 2 + ε) := by
    have h := hsm_bd X (by linarith)
    have hlog : 1 + Real.log (2 * X) ≤ K * X ^ ε :=
      one_add_log_two_mul_le_rpow (by linarith) hε
    have hcomb : X ^ (-(1 : ℝ) / 2) * X ^ ε = X ^ (-(1 : ℝ) / 2 + ε) :=
      (Real.rpow_add hX_pos _ _).symm
    calc |smallBlocksIntegral X|
        ≤ C_sm * X ^ (-(1 : ℝ) / 2) * (1 + Real.log (2 * X)) := h
      _ ≤ C_sm * X ^ (-(1 : ℝ) / 2) * (K * X ^ ε) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_sm * K * (X ^ (-(1 : ℝ) / 2) * X ^ ε) := by ring
      _ = C_sm * K * X ^ (-(1 : ℝ) / 2 + ε) := by rw [hcomb]
  have h3 : |(highFreqTailComplex X T).re| ≤ C_hf * X ^ (-(1 : ℝ) / 2 + ε) :=
    (Complex.abs_re_le_norm _).trans (hhf_bd X hX)
  rw [heq]
  calc |(elemTSmooth δ X - elemT X) + smallBlocksIntegral X + (highFreqTailComplex X T).re|
      ≤ |elemTSmooth δ X - elemT X| + |smallBlocksIntegral X| + |(highFreqTailComplex X T).re| :=
        by linarith [abs_add_le ((elemTSmooth δ X - elemT X) + smallBlocksIntegral X) (highFreqTailComplex X T).re, abs_add_le (elemTSmooth δ X - elemT X) (smallBlocksIntegral X)]
    _ ≤ C_s * X ^ (-(1 : ℝ) / 2 + ε) + C_sm * K * X ^ (-(1 : ℝ) / 2 + ε) +
          C_hf * X ^ (-(1 : ℝ) / 2 + ε) := by linarith
    _ = (C_s + C_sm * K + C_hf) * X ^ (-(1 : ℝ) / 2 + ε) := by ring

end CasuCasu.B17HighFrequencyShield
