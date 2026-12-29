import Mathlib
import B19DyadicVaughan
import B19SawtoothKernel
import BaselSpectralEnergy

/-!
# B19TwoThirdSectorClosure — Unconditional 2/3-Sector Closure (B19.7–B19.19, B19.21, B19.23, B19.27)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib (`56a00585`) + `B19DyadicVaughan` + `B19SawtoothKernel`
+ `BaselSpectralEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `RiemannHypothesis`, zero `riemannZeta_two`,
zero `hasSum_zeta_two`, zero `sorry`, zero custom axioms).

**Scientific honesty notice:**
This module proves unconditionally:
- B19.7 (`sawtoothStd_trunc_L2_le`): truncated Fourier `L²([0, 1])` tail `≤ 1 / (2 π² L)`
  via `BaselSpectralEnergy.basel_hasSum_inv_sq` and Parseval (`hasSum_sq_fourierCoeffOn`).
- B19.8 (`b19U_fourier_err_L2_le` & `subset_fourier_err_L2_le`): `L²([Y, 2Y])` truncation error.
- B19.9–B19.12 (`channel_eq_compressed_rat_sum`, `ratFreqCoeff_norm_le`, `sum_sq_ratFreqCoeff_le`):
  exact Farey rational compression and coefficient energy `≤ (Z / 12) * (1 + log Z)⁷`.
- B19.13 (`farey_freq_separation`): `|a/b - a'/b'| ≥ 1 / Z²`.
- B19.14 (`elem_large_sieve_le`): elementary Hilbert-inequality large sieve on `[Y, 2Y]`.
- B19.17 (`b19_two_third_sector_L2_closure`): `∫_Y^{2Y} U(Y^(2/3), X)² ≤ C (1 + log Y)⁸`.
- B19.18 (`b19_two_third_sector_L1_closure` + `b19_two_third_sector_L1_closure_rpow`).
- B19.19 (`b19_pos_part_reduction`): reduces `∫_Y^{2Y} max 0 (-elemT X)` to `max 0 (b19V ...)`.
- B19.21 (`b19_mid_sawtooth_err_L2_le`): mid-band error `≤ C (1 + log Y)²` at `Z₀ = Y^(2/3), Z₁ = Y^(3/4)`.
- B19.23 (`b19_common_channel_diag_le`): diagonal coefficient energy `≤ C Y^(-1/4) (1 + log Y)⁷`.
- B19.27 (`b19V_decomp_mid_high`, `b19V_high_support`): high-band support bounds.

**Strictly open (NOT proved here):** `B19.25` (near-frequency cancellation) and `B19.28`
(high-band / full one-sided Casu–Casu closure, hence standalone RH) remain **`STRICTLY OPEN`**.
-/

open scoped BigOperators
open Finset Real MeasureTheory Set Complex intervalIntegral

set_option autoImplicit false

namespace CasuCasu.B19TwoThirdSectorClosure

open CasuCasu.B15ProductCompression CasuCasu.B19DyadicVaughan CasuCasu.B19SawtoothKernel
open CasuCasu.BaselSpectralEnergy
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge RH.A11.Dirichlet RH.A11.Elem

/-! ## Definitions -/

/-- Truncated complex Fourier series (real part) of the standard sawtooth `ψ(v) = {v} - 1/2`. -/
noncomputable def sawtoothTrunc (L : ℕ) (v : ℝ) : ℝ :=
  -(∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ)) /
      (2 * Real.pi * Complex.I * (h : ℂ))).re

/-- Three-channel A11 sawtooth kernel using `sawtoothTrunc L`. -/
noncomputable def b19SawtoothTrunc (L : ℕ) (v : ℝ) : ℝ :=
  sawtoothTrunc L (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
    2 * sawtoothTrunc L (RH.A11.Elem.eB * v) / RH.A11.Elem.eB +
    sawtoothTrunc L (RH.A11.Elem.eC * v) / RH.A11.Elem.eC

/-- Reduced nonzero rational frequency set `{(a, b) : 1 ≤ |a| ≤ L, 1 ≤ b ≤ ⌊Z⌋, gcd(|a|, b) = 1}`. -/
noncomputable def ratFreqSet (Z : ℝ) (L : ℕ) : Finset (ℤ × ℕ) :=
  (((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)) ×ˢ Finset.Icc 1 (Nat.floor Z)).filter
    (fun p => Nat.Coprime p.1.natAbs p.2)

/-- B19.10: Compressed rational-frequency coefficient `A_{H,Z,L}(a, b)`. -/
noncomputable def ratFreqCoeff (H : ℕ) (Z : ℝ) (L : ℕ) (a : ℤ) (b : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (Nat.floor Z / b),
    if m * a.natAbs ≤ L then
      -((vaughanCoeff H (m * b) : ℤ) : ℂ) / (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)))
    else 0

/-- Mid-sector compressed rational-frequency coefficient restricted to `⌊Z₀⌋ < m * b ≤ ⌊Z₁⌋`. -/
noncomputable def ratFreqCoeffMid (H : ℕ) (Z₀ Z₁ : ℝ) (L : ℕ) (a : ℤ) (b : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (Nat.floor Z₁ / b),
    if Nat.floor Z₀ < m * b ∧ m * a.natAbs ≤ L then
      -((vaughanCoeff H (m * b) : ℤ) : ℂ) / (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)))
    else 0

/-- Mid compressed Vaughan sum `V_mid(Z₀, Z₁, X) = ∑_{⌊Z₀⌋ < n ≤ ⌊Z₁⌋} (c_H(n)/n) K_*(n/X)`. -/
noncomputable def b19V_mid (H : ℕ) (Z₀ Z₁ X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor Z₀) (Nat.floor Z₁),
    (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)

/-- High compressed Vaughan sum `V_high(Z₁, X) = ∑_{⌊Z₁⌋ < n ≤ H²} (c_H(n)/n) K_*(n/X)`. -/
noncomputable def b19V_high (H : ℕ) (Z₁ X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor Z₁) (H ^ 2),
    (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)

/-! ## B19.7: Truncated Fourier `L²([0, 1])` Error of the Sawtooth -/

private noncomputable def sawtoothTruncC (L : ℕ) (v : ℝ) : ℂ :=
  ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))

private lemma sawtoothTrunc_eq_re (L : ℕ) (v : ℝ) :
    sawtoothTrunc L v = (sawtoothTruncC L v).re := by
  unfold sawtoothTrunc sawtoothTruncC
  rw [← Complex.neg_re, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun h hh => ?_
  have hne : h ≠ 0 := (Finset.mem_filter.mp hh).2
  rw [basel_fourierCoeffOn_ne_zero hne]
  have hden : (2 : ℂ) * ↑π * Complex.I * (h : ℂ) ≠ 0 := by
    have h1 : (h : ℂ) ≠ 0 := by exact_mod_cast hne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) h1
  field_simp [hden]

private lemma sawtoothTrunc_periodic (L : ℕ) : Function.Periodic (sawtoothTrunc L) 1 := by
  intro v
  unfold sawtoothTrunc
  congr 2; refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  have : 2 * Real.pi * Complex.I * (h : ℂ) * ((v + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ) + (h : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sawtoothStd_periodic : Function.Periodic sawtoothStd 1 := by
  intro v; unfold sawtoothStd; rw [Int.fract_add_one]

private lemma sawtoothTrunc_continuous (L : ℕ) : Continuous (sawtoothTrunc L) := by
  unfold sawtoothTrunc
  refine (Complex.continuous_re.comp (continuous_finsetSum _ fun h _ => ?_)).neg
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const _

private lemma sawtoothTrunc_abs_le (L : ℕ) (v : ℝ) : |sawtoothTrunc L v| ≤ (L : ℝ) := by
  unfold sawtoothTrunc
  rw [abs_neg]
  calc |(∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ)) /
            (2 * Real.pi * Complex.I * (h : ℂ))).re|
      ≤ ‖∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ)) /
            (2 * Real.pi * Complex.I * (h : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ)) /
            (2 * Real.pi * Complex.I * (h : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0), (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hne : h ≠ 0 := (Finset.mem_filter.mp hh).2
          have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [norm_div]
          have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))‖ = 1 := by
            have : 2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ) =
                (((2 * Real.pi * (h : ℝ) * v : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hden : ‖2 * Real.pi * Complex.I * (h : ℂ)‖ = 2 * Real.pi * |(h : ℝ)| := by
            rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
                Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                Complex.norm_I, mul_one, Complex.norm_intCast]
          rw [hnum, hden]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          nlinarith [Real.pi_gt_three]
    _ = (((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)).card : ℝ) * (1 / 2) := by simp
    _ ≤ (L : ℝ) := by
          have hcard : ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)).card ≤ 2 * L := by
            have h0 : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hsub : (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0) = (Finset.Icc (-(L : ℤ)) L).erase 0 := by
              ext x; simp [and_comm]
            rw [hsub, Finset.card_erase_of_mem h0, Int.card_Icc]; omega
          have hcr : (((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)).card : ℝ) ≤ 2 * (L : ℝ) := by
            exact_mod_cast hcard
          linarith

private lemma b19SawtoothTrunc_measurable (L : ℕ) : Measurable (b19SawtoothTrunc L) :=
  ((((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul measurable_id)).div_const _).sub
    ((measurable_const.mul ((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul measurable_id))).div_const _)).add
    (((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul measurable_id)).div_const _)

private lemma b19SawtoothStd_abs_le (v : ℝ) : |b19SawtoothStd v| ≤ 27 / 20 := by
  unfold b19SawtoothStd
  have htri : |sawtoothStd (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
      2 * sawtoothStd (RH.A11.Elem.eB * v) / RH.A11.Elem.eB +
      sawtoothStd (RH.A11.Elem.eC * v) / RH.A11.Elem.eC| ≤
      |sawtoothStd (RH.A11.Elem.eA * v) / RH.A11.Elem.eA| +
      |2 * sawtoothStd (RH.A11.Elem.eB * v) / RH.A11.Elem.eB| +
      |sawtoothStd (RH.A11.Elem.eC * v) / RH.A11.Elem.eC| := by
    linarith [abs_add_le (sawtoothStd (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
        2 * sawtoothStd (RH.A11.Elem.eB * v) / RH.A11.Elem.eB)
        (sawtoothStd (RH.A11.Elem.eC * v) / RH.A11.Elem.eC),
      abs_sub (sawtoothStd (RH.A11.Elem.eA * v) / RH.A11.Elem.eA)
        (2 * sawtoothStd (RH.A11.Elem.eB * v) / RH.A11.Elem.eB)]
  rw [abs_div, abs_of_pos eA_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos eB_pos, abs_div, abs_of_pos eC_pos] at htri
  have sA := sawtoothStd_abs_le (RH.A11.Elem.eA * v)
  have sB := sawtoothStd_abs_le (RH.A11.Elem.eB * v)
  have sC := sawtoothStd_abs_le (RH.A11.Elem.eC * v)
  unfold RH.A11.Elem.eA at htri sA ⊢
  unfold RH.A11.Elem.eB at htri sB ⊢
  unfold RH.A11.Elem.eC at htri sC ⊢
  linarith

private lemma b19SawtoothTrunc_abs_le (L : ℕ) (v : ℝ) :
    |b19SawtoothTrunc L v| ≤ (L : ℝ) * (1 / RH.A11.Elem.eA + 2 / RH.A11.Elem.eB + 1 / RH.A11.Elem.eC) := by
  unfold b19SawtoothTrunc
  have htri : |sawtoothTrunc L (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
      2 * sawtoothTrunc L (RH.A11.Elem.eB * v) / RH.A11.Elem.eB +
      sawtoothTrunc L (RH.A11.Elem.eC * v) / RH.A11.Elem.eC| ≤
      |sawtoothTrunc L (RH.A11.Elem.eA * v) / RH.A11.Elem.eA| +
      |2 * sawtoothTrunc L (RH.A11.Elem.eB * v) / RH.A11.Elem.eB| +
      |sawtoothTrunc L (RH.A11.Elem.eC * v) / RH.A11.Elem.eC| := by
    linarith [abs_add_le (sawtoothTrunc L (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
        2 * sawtoothTrunc L (RH.A11.Elem.eB * v) / RH.A11.Elem.eB)
        (sawtoothTrunc L (RH.A11.Elem.eC * v) / RH.A11.Elem.eC),
      abs_sub (sawtoothTrunc L (RH.A11.Elem.eA * v) / RH.A11.Elem.eA)
        (2 * sawtoothTrunc L (RH.A11.Elem.eB * v) / RH.A11.Elem.eB)]
  rw [abs_div, abs_of_pos eA_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos eB_pos, abs_div, abs_of_pos eC_pos] at htri
  have tA := div_le_div_of_nonneg_right (sawtoothTrunc_abs_le L (RH.A11.Elem.eA * v)) eA_pos.le
  have tB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sawtoothTrunc_abs_le L (RH.A11.Elem.eB * v)) (by norm_num : (0 : ℝ) ≤ 2)) eB_pos.le
  have tC := div_le_div_of_nonneg_right (sawtoothTrunc_abs_le L (RH.A11.Elem.eC * v)) eC_pos.le
  rw [show (L : ℝ) * (1 / RH.A11.Elem.eA + 2 / RH.A11.Elem.eB + 1 / RH.A11.Elem.eC) =
      (L : ℝ) / RH.A11.Elem.eA + 2 * (L : ℝ) / RH.A11.Elem.eB + (L : ℝ) / RH.A11.Elem.eC by ring]
  linarith

private lemma fourierCoeffOn_exp_ortho (h m : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (fun v : ℝ => Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) m =
    if h = m then 1 else 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hrew : (fun v : ℝ => fourier (-m) (v : AddCircle (1 : ℝ)) •
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) =
      fun v : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((h - m : ℤ) : ℂ) * (v : ℂ)) := by
    funext v
    rw [smul_eq_mul, fourier_coe_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcongr_int : (∫ v in (0 : ℝ)..1, (fourier (-m)) ((v : ℝ) : AddCircle (1 : ℝ)) •
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) =
      ∫ v in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((h - m : ℤ) : ℂ) * (v : ℂ)) :=
    intervalIntegral.integral_congr fun v _ => by
      rw [smul_eq_mul, fourier_coe_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  have hgoal_eq : (∫ v in (0 : ℝ)..1, (fourier (-m)) (↑v : AddCircle ((1 : ℝ) - 0)) •
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) =
      ∫ v in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((h - m : ℤ) : ℂ) * (v : ℂ)) := by
    simpa [sub_zero] using hcongr_int
  rw [hgoal_eq]
  by_cases heq : h = m
  · subst heq; simp
  · rw [ite_eq_right heq]
    set α : ℂ := 2 * Real.pi * Complex.I * ((h - m : ℤ) : ℂ)
    have hα_ne : α ≠ 0 := by
      have : ((h - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr heq
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) this
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (Complex.exp (α * (v : ℂ))) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul α
      exact (h1.cexp.div_const α).congr_deriv (by field_simp [hα_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
      dsimp only [α]
      rw [mul_one, show 2 * ↑π * Complex.I * ((h - m : ℤ) : ℂ) =
          ((h - m : ℤ) : ℂ) * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I (h - m)
    rw [Complex.ofReal_one, Complex.ofReal_zero, hexp1, mul_zero, Complex.exp_zero, sub_self]

private lemma fourierCoeffOn_sawtoothTruncC (L : ℕ) (m : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (sawtoothTruncC L) m =
    if m.natAbs ≤ L then fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC m else 0 := by
  unfold sawtoothTruncC
  have hlin :
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun v : ℝ => ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) m =
      ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
            (fun v : ℝ => Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (v : ℂ))) m := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    have hcongr :
        (∫ x in (0 : ℝ)..1, fourier (-m) ((x : ℝ) : AddCircle (1 : ℝ)) *
          ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
            fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1, ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
            (fourier (-m) ((x : ℝ) : AddCircle (1 : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ))) :=
      intervalIntegral.integral_congr fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
    trans ∫ x in (0 : ℝ)..1, ∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h *
          (fourier (-m) ((x : ℝ) : AddCircle (1 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)))
    · simpa [sub_zero] using hcongr
    rw [intervalIntegral.integral_finsetSum fun h _ => Continuous.intervalIntegrable (by fun_prop) 0 1]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_const_mul]
    refine congrArg (fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC h * ·) ?_
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  rw [hlin]
  simp_rw [fourierCoeffOn_exp_ortho]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.natAbs_zero, Nat.zero_le, ite_true, basel_fourierCoeffOn_zero]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [ite_eq_right (Finset.mem_filter.mp hh).2, mul_zero]
  · by_cases hmL : m.natAbs ≤ L
    · have hmem : m ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm0⟩
      rw [ite_eq_left hmL, Finset.sum_eq_single m]
      · simp
      · intro h _ hne; rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hmL]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne : h ≠ m := fun heq => by
        subst heq; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1; omega
      rw [ite_eq_right hne, mul_zero]

private lemma inv_sq_tail_le {L : ℕ} (hL : 1 ≤ L) :
    ∑' k : ℕ, (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun M => ?_
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ) := by
    intro k _
    have h1_pos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k)
    have h2_pos : (0 : ℝ) < ((L + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k + 1)
    have hsub : 1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ) =
        1 / (((L + k : ℕ) : ℝ) * ((L + k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [h1_pos.ne', h2_pos.ne']; ring
    rw [hsub, show L + 1 + k = L + k + 1 by omega]
    exact one_div_le_one_div_of_le (mul_pos h1_pos h2_pos) (by push_cast; nlinarith)
  have htele : ∀ J : ℕ, ∑ k ∈ Finset.range J,
      (1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ)) =
      1 / (L : ℝ) - 1 / ((L + J : ℕ) : ℝ) := by
    intro J; induction J with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show L + j + 1 = L + (j + 1) by omega]; ring
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range M, (1 / ((L + k : ℕ) : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 1 / (L : ℝ) - 1 / ((L + M : ℕ) : ℝ) := htele M
    _ ≤ 1 / (L : ℝ) := by linarith [show 0 ≤ 1 / ((L + M : ℕ) : ℝ) by positivity]

/-- B19.7: Truncated Fourier `L²([0, 1])` error of the sawtooth `ψ(v) = {v} - 1/2`. -/
theorem sawtoothStd_trunc_L2_le {L : ℕ} (hL : 1 ≤ L) :
    (∫ v in (0 : ℝ)..1, (sawtoothStd v - sawtoothTrunc L v) ^ 2) ≤
      1 / (2 * Real.pi ^ 2 * (L : ℝ)) := by
  let g : ℝ → ℂ := fun v => sawtoothC v - sawtoothTruncC L v
  have hg_cont : Continuous g := by
    dsimp only [g]; unfold sawtoothC sawtoothTruncC
    refine (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).sub ?_
    exact continuous_finsetSum _ fun h _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Set.Icc 0 1))
    refine MemLp.of_bound hg_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hP := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hg_L2
  simp only [sub_zero, inv_one, one_smul] at hP
  have hcoeff : ∀ m : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g m =
      if m.natAbs ≤ L then 0 else fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC m := by
    intro m
    have hsub : fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g m =
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC m -
          fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (sawtoothTruncC L) m := by
      simp only [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, smul_eq_mul, g]
      have hcongr : (∫ x in (0 : ℝ)..1, fourier (-m) (↑x : AddCircle ((1 : ℝ) - 0)) * (sawtoothC x - sawtoothTruncC L x)) =
          ∫ x in (0 : ℝ)..1, (fourier (-m) (↑x : AddCircle ((1 : ℝ) - 0)) * sawtoothC x -
            fourier (-m) (↑x : AddCircle ((1 : ℝ) - 0)) * sawtoothTruncC L x) :=
        intervalIntegral.integral_congr fun _ _ => mul_sub _ _ _
      rw [hcongr, intervalIntegral.integral_sub]
      · exact Continuous.intervalIntegrable (by unfold sawtoothC; fun_prop) 0 1
      · refine Continuous.intervalIntegrable ?_ 0 1
        have hf1 : Continuous (fun x : ℝ => fourier (-m) (↑x : AddCircle ((1 : ℝ) - 0))) :=
          (fourier (-m)).continuous.comp continuous_quotient_mk'
        have hf2 : Continuous (sawtoothTruncC L) := by
          unfold sawtoothTruncC
          exact continuous_finsetSum _ fun h _ =>
            continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        exact hf1.mul hf2
    rw [hsub, fourierCoeffOn_sawtoothTruncC]
    split_ifs <;> ring
  have hparseval : (∫ v in (0 : ℝ)..1, ‖g v‖ ^ 2) ≤ 1 / (2 * Real.pi ^ 2 * (L : ℝ)) := by
    have hS : Summable (fun i : ℤ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g i‖ ^ 2) :=
      hP.summable
    have hht := hP.tsum_eq.symm
    rw [tsum_int_eq_zero_add_tsum_pnat hS] at hht
    have hzero : ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g 0‖ ^ 2 = 0 := by
      rw [hcoeff 0]; simp
    rw [hzero, zero_add] at hht
    have hpos_eq : (∑' n : ℕ+, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g (n : ℤ)‖ ^ 2) =
        ∑' k : ℕ, 1 / (4 * Real.pi ^ 2 * ((L + 1 + k : ℕ) : ℝ) ^ 2) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      have hterm : (fun n : ℕ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g ((n + 1 : ℕ) : ℤ)‖ ^ 2) =
          fun n : ℕ => if n < L then 0 else 1 / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        funext n
        rw [hcoeff ((n + 1 : ℕ) : ℤ)]
        by_cases hlt : n < L
        · rw [ite_eq_left (by simp; omega), ite_eq_left hlt]; simp
        · rw [ite_eq_right (by simp; omega), ite_eq_right hlt,
              basel_fourierCoeffOn_norm_sq (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)]
          push_cast; rfl
      change (∑' n : ℕ, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g ((n + 1 : ℕ) : ℤ)‖ ^ 2) = _
      rw [hterm]
      have hs_t : Summable (fun n : ℕ => if n < L then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        refine (basel_hasSum_inv_sq.summable.comp_injective Nat.succ_injective).mul_left (1 / (4 * Real.pi ^ 2))
          |>.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun n => ?_
        split_ifs
        · exact mul_nonneg (one_div_nonneg.mpr (by positivity)) (one_div_nonneg.mpr (sq_nonneg _))
        · simp only [Function.comp_apply, Nat.succ_eq_add_one]
          rw [show 1 / (4 * Real.pi ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) =
              1 / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
      rw [← hs_t.sum_add_tsum_nat_add L]
      have hhead : ∑ n ∈ Finset.range L,
          (if n < L then (0 : ℝ) else 1 / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) = 0 :=
        Finset.sum_eq_zero fun n hn => ite_eq_left (Finset.mem_range.mp hn)
      rw [hhead, zero_add]
      refine tsum_congr fun k => ?_
      rw [ite_eq_right (by omega : ¬ k + L < L)]
      congr 2; push_cast; ring
    have hneg_eq : (∑' n : ℕ+, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g (-(n : ℤ))‖ ^ 2) =
        ∑' k : ℕ, 1 / (4 * Real.pi ^ 2 * ((L + 1 + k : ℕ) : ℝ) ^ 2) := by
      have hsym : ∀ n : ℕ+, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g (-(n : ℤ))‖ ^ 2 =
          ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g (n : ℤ)‖ ^ 2 := by
        intro n
        rw [hcoeff (-(n : ℤ)), hcoeff (n : ℤ), Int.natAbs_neg]
        split_ifs
        · rfl
        · rw [basel_fourierCoeffOn_norm_sq (by omega), basel_fourierCoeffOn_norm_sq (by omega)]
          push_cast; ring
      simp_rw [hsym]; exact hpos_eq
    rw [hht, hpos_eq, hneg_eq, ← two_mul]
    have hpull : 2 * ∑' k : ℕ, 1 / (4 * Real.pi ^ 2 * ((L + 1 + k : ℕ) : ℝ) ^ 2) =
        (1 / (2 * Real.pi ^ 2)) * ∑' k : ℕ, (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext k; field_simp [Real.pi_ne_zero]; ring
    rw [hpull]
    calc (1 / (2 * Real.pi ^ 2)) * ∑' k : ℕ, (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ^ 2
        ≤ (1 / (2 * Real.pi ^ 2)) * (1 / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_sq_tail_le hL) (by positivity)
      _ = 1 / (2 * Real.pi ^ 2 * (L : ℝ)) := by ring
  have hre_le :
      (∫ v in (0 : ℝ)..1, (sawtoothStd v - sawtoothTrunc L v) ^ 2) ≤
      ∫ v in (0 : ℝ)..1, ‖g v‖ ^ 2 := by
    have hInt1 : IntervalIntegrable (fun v : ℝ => (sawtoothStd v - sawtoothTrunc L v) ^ 2) volume 0 1 := by
      refine (intervalIntegrable_const (c := ((1 / 2 + (L : ℝ)) ^ 2))).mono_fun
        (((sawtoothStd_measurable.sub (sawtoothTrunc_continuous L).measurable).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := sawtoothStd_abs_le v
      have h2 := sawtoothTrunc_abs_le L v
      have h3 : |sawtoothStd v - sawtoothTrunc L v| ≤ 1 / 2 + (L : ℝ) := (abs_sub _ _).trans (by linarith)
      calc (sawtoothStd v - sawtoothTrunc L v) ^ 2 = |sawtoothStd v - sawtoothTrunc L v| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 2 + (L : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hInt2 : IntervalIntegrable (fun v : ℝ => ‖g v‖ ^ 2) volume 0 1 :=
      (hg_cont.norm.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_mono_ae (hInt1.1) (hInt2.1) ?_
    have hne1 : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), v ∈ Set.Ioo (0 : ℝ) 1 := by
      have : volume ({(1 : ℝ)} : Set ℝ) = 0 := MeasureTheory.measure_singleton 1
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [measure_mono_null (s := {(1 : ℝ)}) (t := {(1 : ℝ)}) Set.Subset.rfl this |> compl_mem_ae_iff.mpr] with v hv hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hv⟩
    filter_upwards [hne1] with v hv
    have hs : sawtoothStd v = (sawtoothC v).re := by
      unfold sawtoothStd sawtoothC
      rw [Int.fract_eq_self.mpr ⟨hv.1.le, hv.2⟩, Complex.ofReal_re]
    rw [hs, sawtoothTrunc_eq_re, ← Complex.sub_re]
    calc ((g v).re) ^ 2 = |(g v).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖g v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact hre_le.trans hparseval

/-! ## B19.8: Period Scaling & Truncated Fourier `L²([Y, 2Y])` Error -/

private lemma periodic_sq_integral_le {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hmeas : Measurable f) {M : ℝ} (hbd : ∀ v : ℝ, |f v| ≤ M)
    {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (∫ X in Y..(2 * Y), f (c * X / (n : ℝ)) ^ 2) ≤
      (Y + (n : ℝ) / c) * ∫ v in (0 : ℝ)..1, f v ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := c / (n : ℝ)
  have hα_pos : 0 < α := div_pos hc hn_pos
  have hsub : (∫ X in Y..(2 * Y), f (c * X / (n : ℝ)) ^ 2) =
      (1 / α) * ∫ u in (α * Y)..(2 * α * Y), f u ^ 2 := by
    have heq : (fun X : ℝ => f (c * X / (n : ℝ)) ^ 2) = fun X => f (α * X) ^ 2 := by
      funext X; dsimp only [α]; congr 2; ring
    rw [heq, intervalIntegral.integral_comp_mul_left (fun u => f u ^ 2) hα_pos.ne']
    rw [smul_eq_mul, show α * (2 * Y) = 2 * α * Y by ring]
    congr 1; ring
  rw [hsub]
  have hInt_f2 : ∀ a b : ℝ, IntervalIntegrable (fun u => f u ^ 2) volume a b := fun a b => by
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (hmeas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    calc f u ^ 2 = |f u| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd u) 2
  set K : ℕ := Nat.ceil (α * Y)
  have hK_ge : α * Y ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ α * Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hcover : (∫ u in (α * Y)..(2 * α * Y), f u ^ 2) ≤
      ∫ u in (α * Y)..(α * Y + (K : ℝ)), f u ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hInt_f2 (α * Y) (2 * α * Y)) (hInt_f2 (2 * α * Y) (α * Y + (K : ℝ)))
    have hnn : 0 ≤ ∫ u in (2 * α * Y)..(α * Y + (K : ℝ)), f u ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    linarith
  have hper_sq : Function.Periodic (fun u => f u ^ 2) 1 := fun u => by simp [hper u]
  have hK_int : (∫ u in (α * Y)..(α * Y + (K : ℝ)), f u ^ 2) =
      (K : ℝ) * ∫ v in (0 : ℝ)..1, f v ^ 2 := by
    have hsum : (∫ u in (α * Y)..(α * Y + (K : ℝ)), f u ^ 2) =
        ∑ j ∈ Finset.range K, ∫ u in (α * Y + (j : ℝ))..(α * Y + ((j + 1 : ℕ) : ℝ)), f u ^ 2 := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => α * Y + (j : ℝ)) (f := fun u => f u ^ 2) (n := K)
        (fun k _ => hInt_f2 _ _)
      simpa using this.symm
    rw [hsum]
    have hterm : ∀ j ∈ Finset.range K,
        (∫ u in (α * Y + (j : ℝ))..(α * Y + ((j + 1 : ℕ) : ℝ)), f u ^ 2) =
        ∫ v in (0 : ℝ)..1, f v ^ 2 := by
      intro j _
      rw [show α * Y + ((j + 1 : ℕ) : ℝ) = (α * Y + (j : ℝ)) + 1 by push_cast; ring]
      exact hper_sq.intervalIntegral_add_eq (α * Y + (j : ℝ)) 0 |>.trans (by simp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hI0_nn : 0 ≤ ∫ v in (0 : ℝ)..1, f v ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  calc (1 / α) * ∫ u in (α * Y)..(2 * α * Y), f u ^ 2
      ≤ (1 / α) * ((K : ℝ) * ∫ v in (0 : ℝ)..1, f v ^ 2) :=
          mul_le_mul_of_nonneg_left (hcover.trans_eq hK_int) (by positivity)
    _ ≤ (1 / α) * ((α * Y + 1) * ∫ v in (0 : ℝ)..1, f v ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_le hI0_nn) (by positivity)
    _ = (Y + (n : ℝ) / c) * ∫ v in (0 : ℝ)..1, f v ^ 2 := by
          dsimp only [α]; field_simp [hc.ne', hn_pos.ne']

/-- General subset version of B19.8 (reused for `b19U` and `b19V_mid`). -/
theorem subset_fourier_err_L2_le :
    ∃ C > 0, ∀ (Y Z : ℝ) (H L : ℕ) (S : Finset ℕ),
      4 ≤ Y → 1 ≤ Z → Z ≤ Y → 1 ≤ L → S ⊆ Finset.Icc 1 (Nat.floor Z) →
      (∫ X in Y..(2 * Y),
        ((1 / X) * ∑ n ∈ S,
          (vaughanCoeff H n : ℝ) * (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ)))) ^ 2) ≤
      C * Z ^ 2 * (1 + Real.log Z) ^ 2 / (Y * (L : ℝ)) := by
  let K : ℝ := 3 * (1 / RH.A11.Elem.eA ^ 2 + 4 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2) / Real.pi ^ 2
  have hK_pos : 0 < K := by
    dsimp only [K]
    exact div_pos (mul_pos (by norm_num) (by have := eA_pos; have := eB_pos; have := eC_pos; positivity)) (sq_pos_of_pos Real.pi_pos)
  refine ⟨K, hK_pos, fun Y Z H L S hY hZ hZY hL hS => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM1 : 1 ≤ Nat.floor Z := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hZ).ne'
  let δ : ℝ → ℝ := fun v => sawtoothStd v - sawtoothTrunc L v
  let Δ : ℕ → ℝ → ℝ := fun n X => b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ))
  have hδ_per : Function.Periodic δ 1 := fun v => by
    dsimp only [δ]; rw [sawtoothStd_periodic v, sawtoothTrunc_periodic L v]
  have hδ_meas : Measurable δ := sawtoothStd_measurable.sub (sawtoothTrunc_continuous L).measurable
  have hδ_bd : ∀ v : ℝ, |δ v| ≤ 1 / 2 + (L : ℝ) := fun v =>
    (abs_sub _ _).trans (add_le_add (sawtoothStd_abs_le v) (sawtoothTrunc_abs_le L v))
  have hδ_L2 : (∫ v in (0 : ℝ)..1, δ v ^ 2) ≤ 1 / (2 * Real.pi ^ 2 * (L : ℝ)) :=
    sawtoothStd_trunc_L2_le hL
  have hΔ_int : ∀ n ∈ S, IntervalIntegrable (fun X => Δ n X ^ 2) volume Y (2 * Y) := by
    intro n _
    have hmeas : Measurable (fun X => Δ n X ^ 2) :=
      ((b19SawtoothStd_measurable.comp (measurable_id.div_const _)).sub
        (((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _))).div_const _
          |>.sub (((measurable_const.mul ((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _)))).div_const _))
          |>.add (((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _))).div_const _))).pow_const 2
    let B₀ : ℝ := (1 / 2 + (L : ℝ)) * (1 / RH.A11.Elem.eA + 2 / RH.A11.Elem.eB + 1 / RH.A11.Elem.eC)
    refine (intervalIntegrable_const (c := B₀ ^ 2)).mono_fun hmeas.aestronglyMeasurable ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hΔ_eq : Δ n X = δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA -
        2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB +
        δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC := by
      dsimp only [Δ, δ, b19SawtoothStd, b19SawtoothTrunc]
      have e1 : RH.A11.Elem.eA * (X / (n : ℝ)) = RH.A11.Elem.eA * X / (n : ℝ) := by ring
      have e2 : RH.A11.Elem.eB * (X / (n : ℝ)) = RH.A11.Elem.eB * X / (n : ℝ) := by ring
      have e3 : RH.A11.Elem.eC * (X / (n : ℝ)) = RH.A11.Elem.eC * X / (n : ℝ) := by ring
      rw [e1, e2, e3]; ring
    have htri : |Δ n X| ≤ B₀ := by
      rw [hΔ_eq]
      have h1 : |δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA -
          2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB +
          δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC| ≤
          |δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA| +
          |2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB| +
          |δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC| := by
        linarith [abs_add_le (δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA -
            2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB)
            (δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC),
          abs_sub (δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA)
            (2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB)]
      rw [abs_div, abs_of_pos eA_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos eB_pos, abs_div, abs_of_pos eC_pos] at h1
      have b1 := hδ_bd (RH.A11.Elem.eA * X / (n : ℝ))
      have b2 := hδ_bd (RH.A11.Elem.eB * X / (n : ℝ))
      have b3 := hδ_bd (RH.A11.Elem.eC * X / (n : ℝ))
      have hB : B₀ = (1 / 2 + (L : ℝ)) / RH.A11.Elem.eA +
          2 * (1 / 2 + (L : ℝ)) / RH.A11.Elem.eB +
          (1 / 2 + (L : ℝ)) / RH.A11.Elem.eC := by dsimp only [B₀]; ring
      rw [hB]
      have := div_le_div_of_nonneg_right b1 eA_pos.le
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 2)) eB_pos.le
      have := div_le_div_of_nonneg_right b3 eC_pos.le
      linarith
    calc Δ n X ^ 2 = |Δ n X| ^ 2 := (sq_abs _).symm
      _ ≤ B₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hΔ_L2 : ∀ n ∈ S, (∫ X in Y..(2 * Y), Δ n X ^ 2) ≤ K * Y / (L : ℝ) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (hS hn)
    have hn1 : 1 ≤ n := hnI.1
    have hn_le_Y : (n : ℝ) ≤ Y :=
      ((by exact_mod_cast hnI.2 : (n : ℝ) ≤ (Nat.floor Z : ℝ)).trans (Nat.floor_le (by linarith))).trans hZY
    have hch : ∀ {c : ℝ}, 1 ≤ c →
        (∫ X in Y..(2 * Y), δ (c * X / (n : ℝ)) ^ 2) ≤ Y / (Real.pi ^ 2 * (L : ℝ)) := by
      intro c hc
      have h1 := periodic_sq_integral_le hδ_per hδ_meas hδ_bd hY_pos (by linarith : 0 < c) hn1
      have h2 : Y + (n : ℝ) / c ≤ 2 * Y := by
        have : (n : ℝ) / c ≤ Y := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        linarith
      calc (∫ X in Y..(2 * Y), δ (c * X / (n : ℝ)) ^ 2)
          ≤ (Y + (n : ℝ) / c) * ∫ v in (0 : ℝ)..1, δ v ^ 2 := h1
        _ ≤ (2 * Y) * (1 / (2 * Real.pi ^ 2 * (L : ℝ))) :=
            mul_le_mul h2 hδ_L2 (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
              (by linarith)
        _ = Y / (Real.pi ^ 2 * (L : ℝ)) := by field_simp [Real.pi_ne_zero, hL_pos.ne']
    have hpw : ∀ X : ℝ, Δ n X ^ 2 ≤
        3 * (δ (RH.A11.Elem.eA * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eA ^ 2 +
          4 * δ (RH.A11.Elem.eB * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eB ^ 2 +
          δ (RH.A11.Elem.eC * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eC ^ 2) := by
      intro X
      have hΔ_eq : Δ n X = δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA -
          2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB +
          δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC := by
        dsimp only [Δ, δ, b19SawtoothStd, b19SawtoothTrunc]
        have e1 : RH.A11.Elem.eA * (X / (n : ℝ)) = RH.A11.Elem.eA * X / (n : ℝ) := by ring
        have e2 : RH.A11.Elem.eB * (X / (n : ℝ)) = RH.A11.Elem.eB * X / (n : ℝ) := by ring
        have e3 : RH.A11.Elem.eC * (X / (n : ℝ)) = RH.A11.Elem.eC * X / (n : ℝ) := by ring
        rw [e1, e2, e3]; ring
      rw [hΔ_eq]
      have h3 : ∀ u v w : ℝ, (u - v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := fun u v w => by
        nlinarith [sq_nonneg (u + v), sq_nonneg (u - w), sq_nonneg (v + w)]
      have := h3 (δ (RH.A11.Elem.eA * X / (n : ℝ)) / RH.A11.Elem.eA)
        (2 * δ (RH.A11.Elem.eB * X / (n : ℝ)) / RH.A11.Elem.eB)
        (δ (RH.A11.Elem.eC * X / (n : ℝ)) / RH.A11.Elem.eC)
      calc _ ≤ _ := this
        _ = _ := by ring
    have hδ_int : ∀ c : ℝ, IntervalIntegrable (fun X => δ (c * X / (n : ℝ)) ^ 2) volume Y (2 * Y) := fun c => by
      refine (intervalIntegrable_const (c := (1 / 2 + (L : ℝ)) ^ 2)).mono_fun
        ((hδ_meas.comp ((measurable_const.mul measurable_id).div_const _)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with X
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      calc δ _ ^ 2 = |δ _| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (hδ_bd _) 2
    have hI_rhs : IntervalIntegrable (fun X =>
        3 * (δ (RH.A11.Elem.eA * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eA ^ 2 +
          4 * δ (RH.A11.Elem.eB * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eB ^ 2 +
          δ (RH.A11.Elem.eC * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eC ^ 2)) volume Y (2 * Y) :=
      ((((hδ_int _).div_const _).add (((hδ_int _).const_mul 4).div_const _)).add
        ((hδ_int _).div_const _)).const_mul 3
    calc (∫ X in Y..(2 * Y), Δ n X ^ 2)
        ≤ ∫ X in Y..(2 * Y),
            3 * (δ (RH.A11.Elem.eA * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eA ^ 2 +
              4 * δ (RH.A11.Elem.eB * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eB ^ 2 +
              δ (RH.A11.Elem.eC * X / (n : ℝ)) ^ 2 / RH.A11.Elem.eC ^ 2) :=
            intervalIntegral.integral_mono_on hY_le (hΔ_int n hn) hI_rhs (fun X _ => hpw X)
      _ = 3 * ((∫ X in Y..(2 * Y), δ (RH.A11.Elem.eA * X / (n : ℝ)) ^ 2) / RH.A11.Elem.eA ^ 2 +
            4 * (∫ X in Y..(2 * Y), δ (RH.A11.Elem.eB * X / (n : ℝ)) ^ 2) / RH.A11.Elem.eB ^ 2 +
            (∫ X in Y..(2 * Y), δ (RH.A11.Elem.eC * X / (n : ℝ)) ^ 2) / RH.A11.Elem.eC ^ 2) := by
            rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_add (((hδ_int _).div_const _).add (((hδ_int _).const_mul 4).div_const _))
                  ((hδ_int _).div_const _),
                intervalIntegral.integral_add ((hδ_int _).div_const _) (((hδ_int _).const_mul 4).div_const _),
                intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
                intervalIntegral.integral_const_mul]
      _ ≤ 3 * ((Y / (Real.pi ^ 2 * (L : ℝ))) / RH.A11.Elem.eA ^ 2 +
            4 * (Y / (Real.pi ^ 2 * (L : ℝ))) / RH.A11.Elem.eB ^ 2 +
            (Y / (Real.pi ^ 2 * (L : ℝ))) / RH.A11.Elem.eC ^ 2) := by
            have bA := hch (c := RH.A11.Elem.eA) (by unfold RH.A11.Elem.eA; norm_num)
            have bB := hch (c := RH.A11.Elem.eB) (by unfold RH.A11.Elem.eB; norm_num)
            have bC := hch (c := RH.A11.Elem.eC) (by unfold RH.A11.Elem.eC; norm_num)
            have dA := div_le_div_of_nonneg_right bA (sq_nonneg RH.A11.Elem.eA)
            have dB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bB (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg RH.A11.Elem.eB)
            have dC := div_le_div_of_nonneg_right bC (sq_nonneg RH.A11.Elem.eC)
            linarith
      _ = K * Y / (L : ℝ) := by dsimp only [K]; ring
  -- Weighted Cauchy-Schwarz: (∑ τ(n) |Δ n X|)² ≤ (∑ τ(n)) * (∑ τ(n) * Δ n X²)
  set T : ℝ := ∑ n ∈ S, (n.divisors.card : ℝ)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcs : ∀ X ∈ Set.Icc Y (2 * Y),
      ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X) ^ 2 ≤
      (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2 := by
    intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    have h1 : |(1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X| ≤
        (1 / Y) * ∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X| := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
      calc (1 / X) * |∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X|
          ≤ (1 / Y) * ∑ n ∈ S, |(vaughanCoeff H n : ℝ) * Δ n X| :=
            mul_le_mul (one_div_le_one_div_of_le hY_pos hX.1) (Finset.abs_sum_le_sum_abs _ _)
              (abs_nonneg _) (by positivity)
        _ ≤ (1 / Y) * ∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) (abs_nonneg _))
              (by positivity)
    have hsq1 : ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X) ^ 2 ≤
        (1 / Y ^ 2) * (∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X|) ^ 2 := by
      calc _ = |((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X)| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / Y) * ∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by ring
    have hwcs : (∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X|) ^ 2 ≤
        T * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun n => Real.sqrt (n.divisors.card : ℝ))
        (fun n => Real.sqrt (n.divisors.card : ℝ) * |Δ n X|)
      have hl : (∑ n ∈ S, Real.sqrt (n.divisors.card : ℝ) * (Real.sqrt (n.divisors.card : ℝ) * |Δ n X|)) =
          ∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X| := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hr1 : ∑ n ∈ S, Real.sqrt (n.divisors.card : ℝ) ^ 2 = T := by
        dsimp only [T]; refine Finset.sum_congr rfl fun n _ => Real.sq_sqrt (Nat.cast_nonneg _)
      have hr2 : ∑ n ∈ S, (Real.sqrt (n.divisors.card : ℝ) * |Δ n X|) ^ 2 =
          ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
      rwa [hl, hr1, hr2] at h
    calc _ ≤ (1 / Y ^ 2) * (∑ n ∈ S, (n.divisors.card : ℝ) * |Δ n X|) ^ 2 := hsq1
      _ ≤ (1 / Y ^ 2) * (T * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2) :=
          mul_le_mul_of_nonneg_left hwcs (by positivity)
      _ = (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2 := by ring
  have hT_le : T ≤ Z * (1 + Real.log Z) := by
    have h1 : T ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)
    have h2 := sum_divisors_card_le hM1
    have hM_le : (Nat.floor Z : ℝ) ≤ Z := Nat.floor_le (by linarith)
    have hM_pos : (0 : ℝ) < (Nat.floor Z : ℝ) := by exact_mod_cast hM1
    have hlog_le : 1 + Real.log (Nat.floor Z : ℝ) ≤ 1 + Real.log Z := by
      linarith [Real.log_le_log hM_pos hM_le]
    have hlogM_nn : 0 ≤ 1 + Real.log (Nat.floor Z : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Nat.floor Z : ℝ) by exact_mod_cast hM1)]
    exact h1.trans (h2.trans (mul_le_mul hM_le hlog_le hlogM_nn (by linarith)))
  have hsum_int : ∀ s : Finset ℕ,
      (∀ n ∈ s, IntervalIntegrable (fun X => (n.divisors.card : ℝ) * Δ n X ^ 2) volume Y (2 * Y)) →
      IntervalIntegrable (fun X => ∑ n ∈ s, (n.divisors.card : ℝ) * Δ n X ^ 2) volume Y (2 * Y) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      have ha := hs a (Finset.mem_cons_self a t)
      have ht := ih fun n hn => hs n (Finset.mem_cons_of_mem hn)
      have heq : (fun X => ∑ n ∈ Finset.cons a t hat, (n.divisors.card : ℝ) * Δ n X ^ 2) =
          fun X => (a.divisors.card : ℝ) * Δ a X ^ 2 + ∑ n ∈ t, (n.divisors.card : ℝ) * Δ n X ^ 2 := by
        funext X; exact Finset.sum_cons hat
      rw [heq]; exact ha.add ht
  have hInt_rhs : IntervalIntegrable (fun X => (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2)
      volume Y (2 * Y) :=
    (hsum_int S fun n hn => (hΔ_int n hn).const_mul (n.divisors.card : ℝ)).const_mul (T / Y ^ 2)
  have hInt_lhs : IntervalIntegrable (fun X =>
      ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X) ^ 2) volume Y (2 * Y) := by
    have hm : Measurable (fun X : ℝ => ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X) ^ 2) :=
      ((measurable_const.div measurable_id).mul (Finset.measurable_sum S fun n _ =>
        measurable_const.mul ((b19SawtoothStd_measurable.comp (measurable_id.div_const _)).sub
          ((b19SawtoothTrunc_measurable L).comp (measurable_id.div_const _))))).pow_const 2
    refine hInt_rhs.mono_fun hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (div_nonneg hT_nn (sq_nonneg Y))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact hcs X ⟨hX.1.le, hX.2⟩
  calc ∫ X in Y..(2 * Y), ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * Δ n X) ^ 2
      ≤ ∫ X in Y..(2 * Y), (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * Δ n X ^ 2 :=
          intervalIntegral.integral_mono_on hY_le hInt_lhs hInt_rhs hcs
    _ = (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * ∫ X in Y..(2 * Y), Δ n X ^ 2 := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_finsetSum (fun n hn => (hΔ_int n hn).const_mul _)]
          congr 1; refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
    _ ≤ (T / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) * (K * Y / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (hΔ_L2 n hn) (Nat.cast_nonneg _)) (div_nonneg hT_nn (sq_nonneg Y))
    _ = (K / (Y * (L : ℝ))) * T ^ 2 := by
          have hY_ne : Y ≠ 0 := hY_pos.ne'
          have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
          rw [← Finset.sum_mul]
          calc (T / Y ^ 2) * (T * (K * Y / (L : ℝ)))
              = (K / (Y * (L : ℝ))) * (Y / Y) * T ^ 2 := by ring
            _ = (K / (Y * (L : ℝ))) * T ^ 2 := by rw [div_self hY_ne, mul_one]
    _ ≤ (K / (Y * (L : ℝ))) * (Z * (1 + Real.log Z)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_nn hT_le 2) (div_nonneg hK_pos.le (mul_nonneg hY_pos.le hL_pos.le))
    _ = K * Z ^ 2 * (1 + Real.log Z) ^ 2 / (Y * (L : ℝ)) := by ring

/-- B19.8: Fourier truncation `L²([Y, 2Y])` error for `b19U`. -/
theorem b19U_fourier_err_L2_le :
    ∃ C > 0, ∀ (Y Z : ℝ) (L : ℕ),
      4 ≤ Y → 1 ≤ Z → Z ≤ Y → 1 ≤ L →
      (∫ X in Y..(2 * Y),
        ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff (dyadicCutoff Y) n : ℝ) *
            (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ)))) ^ 2) ≤
      C * Z ^ 2 * (1 + Real.log Z) ^ 2 / (Y * (L : ℝ)) := by
  obtain ⟨C, hC_pos, hbd⟩ := subset_fourier_err_L2_le
  exact ⟨C, hC_pos, fun Y Z L hY hZ hZY hL =>
    hbd Y Z (dyadicCutoff Y) L (Finset.Icc 1 (Nat.floor Z)) hY hZ hZY hL Finset.Subset.rfl⟩

/-! ## B19.9–B19.12: Rational Frequency Compression & Coefficient Energy -/

/-- B19.9 (general predicate version): exact grouping `h / n = a / b` in lowest terms. -/
theorem channel_eq_compressed_rat_sum_pred (H : ℕ) (Z : ℝ) (L : ℕ) (x : ℝ)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Icc 1 (Nat.floor Z)).filter P,
      ((vaughanCoeff H n : ℤ) : ℂ) *
        (-(∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ)) /
            (2 * Real.pi * Complex.I * (h : ℂ))))) =
    ∑ p ∈ ratFreqSet Z L,
      (∑ m ∈ Finset.Icc 1 (Nat.floor Z / p.2),
        if P (m * p.2) ∧ m * p.1.natAbs ≤ L then
          -((vaughanCoeff H (m * p.2) : ℤ) : ℂ) /
            (2 * Real.pi * Complex.I * ((m : ℂ) * (p.1 : ℂ)))
        else 0) *
      Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
  set S_nh := ((Finset.Icc 1 (Nat.floor Z)).filter P) ×ˢ ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0))
  let F : ℕ × ℤ → ℂ := fun q =>
    -((vaughanCoeff H q.1 : ℤ) : ℂ) / (2 * Real.pi * Complex.I * (q.2 : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (q.2 : ℂ) * ((x / (q.1 : ℝ) : ℝ) : ℂ))
  have hLHS :
      (∑ n ∈ (Finset.Icc 1 (Nat.floor Z)).filter P,
        ((vaughanCoeff H n : ℤ) : ℂ) *
          (-(∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ)) /
              (2 * Real.pi * Complex.I * (h : ℂ))))) =
      ∑ q ∈ S_nh, F q := by
    rw [show S_nh = ((Finset.Icc 1 (Nat.floor Z)).filter P) ×ˢ ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)) from rfl,
        Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only [F]; ring
  rw [hLHS]
  let red : ℕ × ℤ → ℤ × ℕ := fun q =>
    let g := Nat.gcd q.2.natAbs q.1
    (q.2 / (g : ℤ), q.1 / g)
  have hmaps : ∀ q ∈ S_nh, red q ∈ ratFreqSet Z L := by
    rintro ⟨n, h⟩ hq
    rcases Finset.mem_product.mp hq with ⟨hn_f, hh_f⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn_f).1 with ⟨hn1, hnZ⟩
    rcases Finset.mem_filter.mp hh_f with ⟨hhI, hh0⟩
    set g := Nat.gcd h.natAbs n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right h.natAbs hn1
    have hg_h : g ∣ h.natAbs := Nat.gcd_dvd_left h.natAbs n
    have hg_n : g ∣ n := Nat.gcd_dvd_right h.natAbs n
    have hgZ_h : (g : ℤ) ∣ h := Int.natCast_dvd.mpr hg_h
    have ha_abs : (h / (g : ℤ)).natAbs = h.natAbs / g := Int.natAbs_ediv_of_dvd hgZ_h
    have hcop : Nat.Coprime (h / (g : ℤ)).natAbs (n / g) := by
      rw [ha_abs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
    have ha_ne : h / (g : ℤ) ≠ 0 := fun h0 => by
      have hmul := Int.mul_ediv_cancel' hgZ_h
      rw [h0, mul_zero] at hmul; exact hh0 hmul.symm
    have hL_abs : (h / (g : ℤ)).natAbs ≤ L := by
      rw [ha_abs]
      have : h.natAbs ≤ L := by
        have := Finset.mem_Icc.mp hhI; omega
      exact (Nat.div_le_self _ _).trans this
    have haI : h / (g : ℤ) ∈ Finset.Icc (-(L : ℤ)) L :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbI : n / g ∈ Finset.Icc 1 (Nat.floor Z) :=
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hg_n) hg_pos, (Nat.div_le_self _ _).trans hnZ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨haI, ha_ne⟩, hbI⟩, hcop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_prod, hcop⟩
  rcases Finset.mem_product.mp hp_prod with ⟨ha_f, hbI⟩
  rcases Finset.mem_filter.mp ha_f with ⟨_, ha0⟩
  rcases Finset.mem_Icc.mp hbI with ⟨hb1, _⟩
  have hfilt :
      ∑ m ∈ Finset.Icc 1 (Nat.floor Z / p.2),
        (if P (m * p.2) ∧ m * p.1.natAbs ≤ L then
          -((vaughanCoeff H (m * p.2) : ℤ) : ℂ) /
            (2 * Real.pi * Complex.I * ((m : ℂ) * (p.1 : ℂ)))
        else 0) *
        Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * (x : ℂ)) =
      ∑ m ∈ (Finset.Icc 1 (Nat.floor Z / p.2)).filter (fun m => P (m * p.2) ∧ m * p.1.natAbs ≤ L),
        (-((vaughanCoeff H (m * p.2) : ℤ) : ℂ) /
          (2 * Real.pi * Complex.I * ((m : ℂ) * (p.1 : ℂ)))) *
        Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [Finset.sum_mul]
  refine Eq.trans ?_ hfilt.symm
  refine Finset.sum_nbij' (fun q => q.1 / p.2) (fun m => (m * p.2, (m : ℤ) * p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, h⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hred⟩
    rcases Finset.mem_product.mp hqS with ⟨hn_f, hh_f⟩
    have hPn : P n := (Finset.mem_filter.mp hn_f).2
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn_f).1 with ⟨hn1, hnZ⟩
    have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh_f).1
    set g := Nat.gcd h.natAbs n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right h.natAbs hn1
    have hg_n : g ∣ n := Nat.gcd_dvd_right h.natAbs n
    have hgZ_h : (g : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.gcd_dvd_left h.natAbs n)
    have hpa : h / (g : ℤ) = p.1 := congrArg Prod.fst hred
    have hpb : n / g = p.2 := congrArg Prod.snd hred
    have hn_eq : n = g * p.2 := by rw [← hpb, Nat.mul_div_cancel' hg_n]
    have hh_eq : h = (g : ℤ) * p.1 := by rw [← hpa, Int.mul_ediv_cancel' hgZ_h]
    have hdiv : n / p.2 = g := by rw [hn_eq, Nat.mul_div_cancel g hb1]
    have hg_le : g ≤ Nat.floor Z / p.2 := (Nat.le_div_iff_mul_le hb1).mpr (by rw [← hn_eq]; exact hnZ)
    have hga_le : g * p.1.natAbs ≤ L := by
      have : h.natAbs = g * p.1.natAbs := by rw [hh_eq, Int.natAbs_mul, Int.natAbs_natCast]
      omega
    rw [hdiv]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, ⟨by rwa [← hn_eq], hga_le⟩⟩
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hPm, hmaL⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmZ⟩
    have hmb_le : m * p.2 ≤ Nat.floor Z := (Nat.le_div_iff_mul_le hb1).mp hmZ
    have hmb_pos : 1 ≤ m * p.2 := Nat.mul_pos hm1 hb1
    have hma_ne : (m : ℤ) * p.1 ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) ha0
    have hma_abs : ((m : ℤ) * p.1).natAbs = m * p.1.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hmaI : (m : ℤ) * p.1 ∈ Finset.Icc (-(L : ℤ)) L :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hgcd : Nat.gcd ((m : ℤ) * p.1).natAbs (m * p.2) = m := by
      rw [hma_abs, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hred_eq : red (m * p.2, (m : ℤ) * p.1) = p := by
      dsimp only [red]; rw [hgcd]
      exact Prod.ext (Int.mul_ediv_cancel_left p.1 (by exact_mod_cast (by omega : m ≠ 0)))
        (Nat.mul_div_cancel_left p.2 hm1)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmb_pos, hmb_le⟩, hPm⟩,
         Finset.mem_filter.mpr ⟨hmaI, hma_ne⟩⟩, hred_eq⟩
  · rintro ⟨n, h⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hred⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqS).1).1).1
    set g := Nat.gcd h.natAbs n
    have hg_n : g ∣ n := Nat.gcd_dvd_right h.natAbs n
    have hgZ_h : (g : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.gcd_dvd_left h.natAbs n)
    have hpa : h / (g : ℤ) = p.1 := congrArg Prod.fst hred
    have hpb : n / g = p.2 := congrArg Prod.snd hred
    have hn_eq : n = g * p.2 := by rw [← hpb, Nat.mul_div_cancel' hg_n]
    have hh_eq : h = (g : ℤ) * p.1 := by rw [← hpa, Int.mul_ediv_cancel' hgZ_h]
    have hdiv : n / p.2 = g := by rw [hn_eq, Nat.mul_div_cancel g hb1]
    rw [hdiv]
    exact Prod.ext hn_eq.symm hh_eq.symm
  · intro m _; exact Nat.mul_div_cancel m hb1
  · rintro ⟨n, h⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hred⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqS).1).1).1
    set g := Nat.gcd h.natAbs n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right h.natAbs hn1
    have hg_n : g ∣ n := Nat.gcd_dvd_right h.natAbs n
    have hgZ_h : (g : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.gcd_dvd_left h.natAbs n)
    have hpa : h / (g : ℤ) = p.1 := congrArg Prod.fst hred
    have hpb : n / g = p.2 := congrArg Prod.snd hred
    have hn_eq : n = g * p.2 := by rw [← hpb, Nat.mul_div_cancel' hg_n]
    have hh_eq : h = (g : ℤ) * p.1 := by rw [← hpa, Int.mul_ediv_cancel' hgZ_h]
    have hdiv : n / p.2 = g := by rw [hn_eq, Nat.mul_div_cancel g hb1]
    dsimp only [F]
    rw [hdiv, hn_eq, hh_eq]
    congr 1
    · push_cast; rfl
    · congr 1
      have hg_c : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hb_c : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.2 ≠ 0)
      push_cast; field_simp [hg_c, hb_c]

/-- B19.9: Exact rational frequency compression for the full low sum `Icc 1 ⌊Z⌋₊`. -/
theorem channel_eq_compressed_rat_sum (H : ℕ) (Z : ℝ) (L : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
      ((vaughanCoeff H n : ℤ) : ℂ) *
        (-(∑ h ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ)) /
            (2 * Real.pi * Complex.I * (h : ℂ))))) =
    ∑ p ∈ ratFreqSet Z L,
      ratFreqCoeff H Z L p.1 p.2 *
      Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * (x : ℂ)) := by
  have h := channel_eq_compressed_rat_sum_pred H Z L x (fun _ => True)
  simpa [ratFreqCoeff] using h

/-- General coefficient norm bound (for both `ratFreqCoeff` and `ratFreqCoeffMid`). -/
private lemma ratFreqCoeff_pred_norm_le (H : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) (_L : ℕ)
    {a : ℤ} (ha : a ≠ 0) {b : ℕ} (_hb : 1 ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ m ∈ Finset.Icc 1 (Nat.floor Z / b),
      if P m then
        -((vaughanCoeff H (m * b) : ℤ) : ℂ) / (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)))
      else 0‖ ≤
    ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * (1 + Real.log Z) ^ 2 := by
  have ha_pos : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hlog_nn : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ]
  set M := Nat.floor Z / b
  have hsum_bd : ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) ≤ (1 + Real.log Z) ^ 2 := by
    by_cases hM : 1 ≤ M
    · have h1 := sum_divisors_card_div_le hM
      have hM_le : (M : ℝ) ≤ Z :=
        (by exact_mod_cast Nat.div_le_self (Nat.floor Z) b : (M : ℝ) ≤ (Nat.floor Z : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hlogM_nn : 0 ≤ 1 + Real.log (M : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)]
      exact h1.trans (pow_le_pow_left₀ hlogM_nn (by linarith [Real.log_le_log hM_pos hM_le]) 2)
    · have hempty : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; positivity
  calc ‖∑ m ∈ Finset.Icc 1 M, _‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖if P m then
          -((vaughanCoeff H (m * b) : ℤ) : ℂ) / (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)))
        else 0‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M,
          ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * ((m.divisors.card : ℝ) / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          split_ifs
          · rw [norm_div, norm_neg, Complex.norm_intCast,
                norm_mul, norm_mul, norm_mul, norm_mul,
                show ‖(2 : ℂ)‖ = 2 by norm_num,
                Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                Complex.norm_I, mul_one,
                Complex.norm_natCast, Complex.norm_intCast]
            have hc : |(vaughanCoeff H (m * b) : ℝ)| ≤ (m.divisors.card : ℝ) * (b.divisors.card : ℝ) :=
              (vaughanCoeff_abs_le_divisors H (m * b)).trans (by exact_mod_cast divisors_card_mul_le m b)
            have hc_eq : (‖(vaughanCoeff H (m * b) : ℤ)‖ : ℝ) = |(vaughanCoeff H (m * b) : ℝ)| := by
              rw [← Int.cast_abs]; push_cast; rfl
            calc (|(vaughanCoeff H (m * b) : ℝ)|) / (2 * Real.pi * ((m : ℝ) * |(a : ℝ)|))
                ≤ ((m.divisors.card : ℝ) * (b.divisors.card : ℝ)) / (2 * Real.pi * ((m : ℝ) * |(a : ℝ)|)) :=
                    div_le_div_of_nonneg_right hc (by positivity)
              _ = ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * ((m.divisors.card : ℝ) / (m : ℝ)) := by
                    field_simp [Real.pi_ne_zero, hm_pos.ne', ha_pos.ne']
          · rw [norm_zero]; positivity
    _ = ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) *
          ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * (1 + Real.log Z) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)

/-- B19.11: Pointwise bound on `‖ratFreqCoeff H Z L a b‖`. -/
theorem ratFreqCoeff_norm_le (H : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) (L : ℕ)
    {a : ℤ} (ha : a ≠ 0) {b : ℕ} (hb : 1 ≤ b) :
    ‖ratFreqCoeff H Z L a b‖ ≤
      ((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * (1 + Real.log Z) ^ 2 :=
  ratFreqCoeff_pred_norm_le H hZ L ha hb (fun m => m * a.natAbs ≤ L)

private lemma sum_inv_sq_int_le (L : ℕ) :
    ∑ a ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0), (1 : ℝ) / (a : ℝ) ^ 2 ≤ Real.pi ^ 2 / 3 := by
  have hbasel : ∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum (Finset.Icc 1 L) (fun _ _ => by positivity) basel_hasSum_inv_sq
  have hsplit :
      (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0) =
      (Finset.Icc 1 L).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 L).image (fun k : ℕ => -(k : ℤ)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      by_cases hpos : 0 < a
      · exact Or.inl ⟨a.toNat, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨(-a).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkL⟩, rfl⟩ | ⟨k, ⟨hk1, hkL⟩, rfl⟩) <;>
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 L).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 L).image (fun k : ℕ => -(k : ℤ))) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
      have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
  rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => by omega),
      Finset.sum_image (fun _ _ _ _ h => by omega)]
  have heq : (∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / ((-(k : ℤ) : ℤ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / (k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have heq' : (∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / (((k : ℤ) : ℤ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / (k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [heq, heq']; linarith

private lemma sum_sq_ratFreqCoeff_bound_le {Z : ℝ} (hZ : 1 ≤ Z) (L : ℕ) :
    ∑ p ∈ ratFreqSet Z L,
      (((p.2.divisors.card : ℝ) / (2 * Real.pi * |(p.1 : ℝ)|)) * (1 + Real.log Z) ^ 2) ^ 2 ≤
    (Z / 12) * (1 + Real.log Z) ^ 7 := by
  have hM1 : 1 ≤ Nat.floor Z := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hZ).ne'
  have hsub : ratFreqSet Z L ⊆ ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)) ×ˢ Finset.Icc 1 (Nat.floor Z) :=
    Finset.filter_subset _ _
  have htau : ∑ b ∈ Finset.Icc 1 (Nat.floor Z), (b.divisors.card : ℝ) ^ 2 ≤ Z * (1 + Real.log Z) ^ 3 := by
    have h1 := sum_tau4_le hM1
    have hM_le : (Nat.floor Z : ℝ) ≤ Z := Nat.floor_le (by linarith)
    have hM_pos : (0 : ℝ) < (Nat.floor Z : ℝ) := by exact_mod_cast hM1
    have hlogM_nn : 0 ≤ 1 + Real.log (Nat.floor Z : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Nat.floor Z : ℝ) by exact_mod_cast hM1)]
    exact h1.trans (mul_le_mul hM_le
      (pow_le_pow_left₀ hlogM_nn (by linarith [Real.log_le_log hM_pos hM_le]) 3)
      (pow_nonneg hlogM_nn 3) (by linarith))
  calc ∑ p ∈ ratFreqSet Z L, _
      ≤ ∑ p ∈ ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)) ×ˢ Finset.Icc 1 (Nat.floor Z),
          (((p.2.divisors.card : ℝ) / (2 * Real.pi * |(p.1 : ℝ)|)) * (1 + Real.log Z) ^ 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ((1 + Real.log Z) ^ 4 / (4 * Real.pi ^ 2)) *
          (∑ a ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0), (1 : ℝ) / (a : ℝ) ^ 2) *
          (∑ b ∈ Finset.Icc 1 (Nat.floor Z), (b.divisors.card : ℝ) ^ 2) := by
          rw [Finset.sum_product]
          calc ∑ a ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
                ∑ b ∈ Finset.Icc 1 (Nat.floor Z),
                  (((b.divisors.card : ℝ) / (2 * Real.pi * |(a : ℝ)|)) * (1 + Real.log Z) ^ 2) ^ 2
              = ∑ a ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0),
                  (((1 + Real.log Z) ^ 4 / (4 * Real.pi ^ 2)) * ((1 : ℝ) / (a : ℝ) ^ 2)) *
                    ∑ b ∈ Finset.Icc 1 (Nat.floor Z), (b.divisors.card : ℝ) ^ 2 := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [mul_pow, div_pow, mul_pow, mul_pow, sq_abs]; ring
            _ = ((1 + Real.log Z) ^ 4 / (4 * Real.pi ^ 2)) *
                  (∑ a ∈ (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0), (1 : ℝ) / (a : ℝ) ^ 2) *
                  (∑ b ∈ Finset.Icc 1 (Nat.floor Z), (b.divisors.card : ℝ) ^ 2) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ((1 + Real.log Z) ^ 4 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 3) * (Z * (1 + Real.log Z) ^ 3) := by
          have hlog_nn : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (sum_inv_sq_int_le L) (by positivity))
            htau
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)
    _ = (Z / 12) * (1 + Real.log Z) ^ 7 := by field_simp [Real.pi_ne_zero]; ring

/-- B19.12: Total rational-frequency coefficient energy `≤ (Z / 12) * (1 + log Z)⁷`
(derived anti-circularly from `BaselSpectralEnergy.basel_hasSum_inv_sq` + `sum_tau4_le`). -/
theorem sum_sq_ratFreqCoeff_le (H : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) (L : ℕ) :
    ∑ p ∈ ratFreqSet Z L, ‖ratFreqCoeff H Z L p.1 p.2‖ ^ 2 ≤
      (Z / 12) * (1 + Real.log Z) ^ 7 := by
  refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_sq_ratFreqCoeff_bound_le hZ L)
  rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha_f, hbI⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ratFreqCoeff_norm_le H hZ L (Finset.mem_filter.mp ha_f).2 (Finset.mem_Icc.mp hbI).1) 2

/-! ## B19.13: Farey Frequency Separation -/

/-- B19.13: Distinct reduced fractions with denominators `≤ ⌊Z⌋` are separated by `≥ 1 / Z²`. -/
theorem farey_freq_separation {Z : ℝ} (hZ : 1 ≤ Z) {L : ℕ}
    {p₁ p₂ : ℤ × ℕ} (hp₁ : p₁ ∈ ratFreqSet Z L) (hp₂ : p₂ ∈ ratFreqSet Z L) (hne : p₁ ≠ p₂) :
    1 / Z ^ 2 ≤ |(p₁.1 : ℝ) / (p₁.2 : ℝ) - (p₂.1 : ℝ) / (p₂.2 : ℝ)| := by
  rcases Finset.mem_filter.mp hp₁ with ⟨h1p, hcop1⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨h2p, hcop2⟩
  rcases Finset.mem_Icc.mp (Finset.mem_product.mp h1p).2 with ⟨hb1, hb1Z⟩
  rcases Finset.mem_Icc.mp (Finset.mem_product.mp h2p).2 with ⟨hb2, hb2Z⟩
  have hnum_ne : p₁.1 * (p₂.2 : ℤ) - p₂.1 * (p₁.2 : ℤ) ≠ 0 := by
    intro h0
    have heq : p₁.1 * (p₂.2 : ℤ) = p₂.1 * (p₁.2 : ℤ) := sub_eq_zero.mp h0
    have hnat : p₁.1.natAbs * p₂.2 = p₂.1.natAbs * p₁.2 := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hd1 : p₁.2 ∣ p₂.2 := hcop1.symm.dvd_of_dvd_mul_left ⟨p₂.1.natAbs, by linarith⟩
    have hd2 : p₂.2 ∣ p₁.2 := hcop2.symm.dvd_of_dvd_mul_left ⟨p₁.1.natAbs, by linarith⟩
    have hb_eq : p₁.2 = p₂.2 := Nat.dvd_antisymm hd1 hd2
    rw [hb_eq] at heq
    have ha_eq : p₁.1 = p₂.1 := mul_right_cancel₀ (by exact_mod_cast (by omega : p₂.2 ≠ 0)) heq
    exact hne (Prod.ext ha_eq hb_eq)
  have hnum_ge : (1 : ℝ) ≤ |((p₁.1 * (p₂.2 : ℤ) - p₂.1 * (p₁.2 : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have hb1_r : (0 : ℝ) < (p₁.2 : ℝ) := by exact_mod_cast hb1
  have hb2_r : (0 : ℝ) < (p₂.2 : ℝ) := by exact_mod_cast hb2
  have hb1_le : (p₁.2 : ℝ) ≤ Z := (by exact_mod_cast hb1Z : (p₁.2 : ℝ) ≤ (Nat.floor Z : ℝ)).trans (Nat.floor_le (by linarith))
  have hb2_le : (p₂.2 : ℝ) ≤ Z := (by exact_mod_cast hb2Z : (p₂.2 : ℝ) ≤ (Nat.floor Z : ℝ)).trans (Nat.floor_le (by linarith))
  have hdiff : (p₁.1 : ℝ) / (p₁.2 : ℝ) - (p₂.1 : ℝ) / (p₂.2 : ℝ) =
      ((p₁.1 * (p₂.2 : ℤ) - p₂.1 * (p₁.2 : ℤ) : ℤ) : ℝ) / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) := by
    push_cast; field_simp [hb1_r.ne', hb2_r.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hb1_r hb2_r)]
  calc 1 / Z ^ 2 ≤ 1 / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hb1_r hb2_r) (by nlinarith)
    _ ≤ |((p₁.1 * (p₂.2 : ℤ) - p₂.1 * (p₁.2 : ℤ) : ℤ) : ℝ)| / ((p₁.2 : ℝ) * (p₂.2 : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge (mul_pos hb1_r hb2_r).le

/-! ## B19.14: Elementary Large Sieve on `[Y, 2Y]` -/

private lemma norm_integral_exp_freq_le {Y ω : ℝ} (_hY : 0 ≤ Y) (hω : ω ≠ 0) :
    ‖∫ X in Y..(2 * Y), Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (X : ℂ))‖ ≤
      1 / (Real.pi * |ω|) := by
  set α : ℂ := 2 * Real.pi * Complex.I * (ω : ℂ)
  have hα_ne : α ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hω)
  have hd : ∀ X ∈ Set.uIcc Y (2 * Y),
      HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) / α) (Complex.exp (α * (X : ℂ))) X := by
    intro X _
    have h1 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α X := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := X)).const_mul α
    exact (h1.cexp.div_const α).congr_deriv (by field_simp [hα_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← sub_div, norm_div]
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (α * (t : ℂ))‖ = 1 := fun t => by
    have : α * (t : ℂ) = (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) := by
      dsimp only [α]; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (α * ((2 * Y : ℝ) : ℂ)) - Complex.exp (α * (Y : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hnorm_exp, hnorm_exp]; norm_num)
  have hden : ‖α‖ = 2 * Real.pi * |ω| := by
    dsimp only [α]
    rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  calc ‖Complex.exp (α * ((2 * Y : ℝ) : ℂ)) - Complex.exp (α * (Y : ℂ))‖ / (2 * Real.pi * |ω|)
      ≤ 2 / (2 * Real.pi * |ω|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |ω|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hω]

private lemma linear_sep_of_strictMono {N : ℕ} {Δ : ℝ} (_hΔ : 0 < Δ)
    {lam : Fin N → ℝ} (hmono : StrictMono lam)
    (hsep : ∀ i j : Fin N, i ≠ j → Δ ≤ |lam i - lam j|) :
    ∀ i j : Fin N, Δ * |(i.val : ℝ) - (j.val : ℝ)| ≤ |lam i - lam j| := by
  have hstep : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < N),
      Δ * ((b - a : ℕ) : ℝ) ≤ lam ⟨b, hb⟩ - lam ⟨a, lt_of_le_of_lt hab hb⟩ := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ k ih =>
      by_cases heq : a = k + 1
      · subst heq; simp
      · have hak : a ≤ k := by omega
        have hk : k < N := by omega
        have h1 := ih hak hk
        have hne : (⟨k + 1, hb⟩ : Fin N) ≠ ⟨k, hk⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hlt : lam ⟨k, hk⟩ < lam ⟨k + 1, hb⟩ := hmono (show (⟨k, hk⟩ : Fin N) < ⟨k + 1, hb⟩ by simp [Fin.lt_def])
        have h2 : Δ ≤ lam ⟨k + 1, hb⟩ - lam ⟨k, hk⟩ := by
          have := hsep ⟨k + 1, hb⟩ ⟨k, hk⟩ hne
          rwa [abs_of_pos (sub_pos.mpr hlt)] at this
        have hsubN : k + 1 - a = (k - a) + 1 := by omega
        have hsub : ((k + 1 - a : ℕ) : ℝ) = ((k - a : ℕ) : ℝ) + 1 := by rw [hsubN, Nat.cast_add, Nat.cast_one]
        rw [hsub]; linarith
  intro i j
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · have hlt : lam i < lam j := hmono (show i < j from hij)
    rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hij : (i.val : ℝ) < (j.val : ℝ))),
        abs_of_neg (sub_neg.mpr hlt)]
    have h1 := hstep hij.le j.isLt
    have hcast : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
      exact_mod_cast Nat.cast_sub hij.le
    rw [hcast] at h1; linarith
  · have : i = j := Fin.ext heq; subst this; simp
  · have hlt : lam j < lam i := hmono (show j < i from hji)
    rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hji : (j.val : ℝ) < (i.val : ℝ))),
        abs_of_pos (sub_pos.mpr hlt)]
    have h1 := hstep hji.le i.isLt
    have hcast : ((i.val - j.val : ℕ) : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
      exact_mod_cast Nat.cast_sub hji.le
    rw [hcast] at h1; linarith

private lemma sum_inv_dist_fin_le {N : ℕ} (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| ≤
      2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) := by
  set M := max 1 N
  have hM1 : 1 ≤ M := le_max_left 1 N
  have hgt : ∑ j ∈ (Finset.univ.erase i).filter (fun j => i.val < j.val),
        (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
    have hinj : ∀ j₁ ∈ (Finset.univ.erase i).filter (fun j => i.val < j.val),
        ∀ j₂ ∈ (Finset.univ.erase i).filter (fun j => i.val < j.val),
        j₁.val - i.val = j₂.val - i.val → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 heq
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact Fin.ext (by omega)
    have hrew : ∑ j ∈ (Finset.univ.erase i).filter (fun j => i.val < j.val),
          (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => i.val < j.val),
          (1 : ℝ) / ((j.val - i.val : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt := (Finset.mem_filter.mp hj).2
      rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt : (i.val : ℝ) < (j.val : ℝ)))]
      congr 1; rw [neg_sub, ← Nat.cast_sub hlt.le]
    rw [hrew, ← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hlt := (Finset.mem_filter.mp hj).2
    have hle : j.val - i.val ≤ M := by have := j.isLt; omega
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hlt : ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ i.val < j.val),
        (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
    have hinj : ∀ j₁ ∈ (Finset.univ.erase i).filter (fun j => ¬ i.val < j.val),
        ∀ j₂ ∈ (Finset.univ.erase i).filter (fun j => ¬ i.val < j.val),
        i.val - j₁.val = i.val - j₂.val → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 heq
      have hne1 : j₁ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
      have hne2 : j₂ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).1
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      have hv1 : j₁.val < i.val := by have : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h); omega
      have hv2 : j₂.val < i.val := by have : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h); omega
      exact Fin.ext (by omega)
    have hrew : ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ i.val < j.val),
          (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ i.val < j.val),
          (1 : ℝ) / ((i.val - j.val : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hle := (Finset.mem_filter.mp hj).2
      have hv : j.val < i.val := by have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
      rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hv : (j.val : ℝ) < (i.val : ℝ)))]
      congr 1; rw [← Nat.cast_sub hv.le]
    rw [hrew, ← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hle := (Finset.mem_filter.mp hj).2
    have hv : j.val < i.val := by have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
    exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => i.val < j.val)]
  linarith [sum_inv_Icc_le hM1]

/-- B19.14: Elementary large sieve on `[Y, 2Y]` via Hilbert's inequality / Schur's test. -/
theorem elem_large_sieve_le {N : ℕ} {Y Δ : ℝ} (hY : 0 ≤ Y) (hΔ : 0 < Δ)
    (lam : Fin N → ℝ) (hmono : StrictMono lam)
    (hsep : ∀ i j : Fin N, i ≠ j → Δ ≤ |lam i - lam j|)
    (a : Fin N → ℂ) :
    (∫ X in Y..(2 * Y),
      ‖∑ j : Fin N, a j * Complex.exp (2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ))‖ ^ 2) ≤
    (Y + 2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ)) * ∑ j : Fin N, ‖a j‖ ^ 2 := by
  let S : ℝ → ℂ := fun X =>
    ∑ j : Fin N, a j * Complex.exp (2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ))
  have hexp : ∀ X : ℝ, ((‖S X‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        (a i * starRingEnd ℂ (a j)) *
          Complex.exp (2 * Real.pi * Complex.I * ((lam i - lam j : ℝ) : ℂ) * (X : ℂ)) := by
    intro X
    rw [show ((‖S X‖ ^ 2 : ℝ) : ℂ) = S X * starRingEnd ℂ (S X) from by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ)) =
        -(2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ)) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]
    calc a i * Complex.exp (2 * Real.pi * Complex.I * (lam i : ℂ) * (X : ℂ)) *
          (starRingEnd ℂ (a j) * Complex.exp (-(2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ))))
        = (a i * starRingEnd ℂ (a j)) *
          (Complex.exp (2 * Real.pi * Complex.I * (lam i : ℂ) * (X : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (lam j : ℂ) * (X : ℂ)))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hI_eq :
      ((∫ X in Y..(2 * Y), ‖S X‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        (a i * starRingEnd ℂ (a j)) *
          ∫ X in Y..(2 * Y),
            Complex.exp (2 * Real.pi * Complex.I * ((lam i - lam j : ℝ) : ℂ) * (X : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  have hlin := linear_sep_of_strictMono hΔ hmono hsep
  have hnorm_le :
      (∫ X in Y..(2 * Y), ‖S X‖ ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (‖a i‖ * ‖a j‖) * (if i = j then Y else 1 / (Real.pi * Δ * |(i.val : ℝ) - (j.val : ℝ)|)) := by
    calc (∫ X in Y..(2 * Y), ‖S X‖ ^ 2)
        = ‖((∫ X in Y..(2 * Y), ‖S X‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg
              (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)]
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            ‖(a i * starRingEnd ℂ (a j)) *
              ∫ X in Y..(2 * Y),
                Complex.exp (2 * Real.pi * Complex.I * ((lam i - lam j : ℝ) : ℂ) * (X : ℂ))‖ := by
            rw [hI_eq]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ _ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl, sub_self, Complex.ofReal_zero, mul_zero]
              simp only [zero_mul, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one,
                show 2 * Y - Y = Y by ring, Complex.norm_real, Real.norm_of_nonneg hY, le_refl]
            · rw [ite_eq_right hij]
              have hω_ne : lam i - lam j ≠ 0 := by
                have := hsep i j hij
                intro h0; rw [h0, abs_zero] at this; linarith
              refine (norm_integral_exp_freq_le hY hω_ne).trans ?_
              exact one_div_le_one_div_of_le (by
                have hpos : 0 < |(i.val : ℝ) - (j.val : ℝ)| := abs_pos.mpr
                  (sub_ne_zero.mpr (by intro h; exact hij (Fin.ext (by exact_mod_cast h))))
                positivity)
                (by have := hlin i j; nlinarith [Real.pi_pos])
  have hdiag :
      ∑ i : Fin N, ∑ j : Fin N, (‖a i‖ * ‖a j‖) * (if i = j then Y else 0) =
      Y * ∑ i : Fin N, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]; ring
  have hoff :
      ∑ i : Fin N, ∑ j : Fin N,
        (‖a i‖ * ‖a j‖) * (if i = j then 0 else 1 / (Real.pi * Δ * |(i.val : ℝ) - (j.val : ℝ)|)) ≤
      (2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ)) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
    let w : Fin N → Fin N → ℝ := fun i j =>
      if i = j then 0 else 1 / (Real.pi * Δ * |(i.val : ℝ) - (j.val : ℝ)|)
    have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => by
      dsimp only [w]; split_ifs <;> positivity
    have hw_sym : ∀ i j, w i j = w j i := fun i j => by
      dsimp only [w]; by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun hh => h hh.symm
        rw [ite_eq_right h, ite_eq_right h', abs_sub_comm]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, w i j ≤
        2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ) := by
      intro i
      have hrew : ∑ j : Fin N, w i j =
          (1 / (Real.pi * Δ)) * ∑ j ∈ Finset.univ.erase i, (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)| := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => w i j) (Finset.mem_univ i)]
        have hi0 : w i i = 0 := by simp [w]
        rw [hi0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        dsimp only [w]; rw [ite_eq_right hne]; ring
      rw [hrew]
      calc (1 / (Real.pi * Δ)) * ∑ j ∈ Finset.univ.erase i, (1 : ℝ) / |(i.val : ℝ) - (j.val : ℝ)|
          ≤ (1 / (Real.pi * Δ)) * (2 * (1 + Real.log ((max 1 N : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_inv_dist_fin_le i) (by positivity)
        _ = 2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ) := by ring
    calc ∑ i : Fin N, ∑ j : Fin N, (‖a i‖ * ‖a j‖) * w i j
        ≤ ∑ i : Fin N, ∑ j : Fin N, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) * w i j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]) (hw_nn i j)
      _ = (1 / 2) * (∑ i : Fin N, ‖a i‖ ^ 2 * ∑ j : Fin N, w i j) +
            (1 / 2) * (∑ j : Fin N, ‖a j‖ ^ 2 * ∑ i : Fin N, w i j) := by
            have h1 : ∀ i j : Fin N, ((‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2) * w i j =
                (1 / 2) * (‖a i‖ ^ 2 * w i j) + (1 / 2) * (‖a j‖ ^ 2 * w i j) := fun _ _ => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = ∑ i : Fin N, ‖a i‖ ^ 2 * ∑ j : Fin N, w i j := by
            have hswap : ∑ j : Fin N, ‖a j‖ ^ 2 * ∑ i : Fin N, w i j =
                ∑ i : Fin N, ‖a i‖ ^ 2 * ∑ j : Fin N, w i j :=
              Finset.sum_congr rfl fun j _ => by
                congr 1; refine Finset.sum_congr rfl fun i _ => hw_sym i j
            rw [hswap]; ring
      _ ≤ ∑ i : Fin N, ‖a i‖ ^ 2 * (2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = (2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) / (Real.pi * Δ)) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
            rw [← Finset.sum_mul]; ring
  have hsplit :
      ∑ i : Fin N, ∑ j : Fin N,
        (‖a i‖ * ‖a j‖) * (if i = j then Y else 1 / (Real.pi * Δ * |(i.val : ℝ) - (j.val : ℝ)|)) =
      (∑ i : Fin N, ∑ j : Fin N, (‖a i‖ * ‖a j‖) * (if i = j then Y else 0)) +
      (∑ i : Fin N, ∑ j : Fin N, (‖a i‖ * ‖a j‖) *
        (if i = j then 0 else 1 / (Real.pi * Δ * |(i.val : ℝ) - (j.val : ℝ)|))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  linarith [hnorm_le, hsplit, hdiag, hoff]

/-- Corollary of B19.13 + B19.14 applied to `ratFreqSet Z L` on a scaled interval `[c*Y, 2*c*Y]`. -/
private lemma ratFreq_channel_L2_le {Y Z c : ℝ} (hY : 0 < Y) (hZ : 1 ≤ Z) (hc : 0 < c) (L : ℕ)
    (coeff : ℤ × ℕ → ℂ) :
    (∫ X in Y..(2 * Y),
      ‖∑ p ∈ ratFreqSet Z L,
        coeff p * Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * ((c * X : ℝ) : ℂ))‖ ^ 2) ≤
    (Y + 2 * Z ^ 2 * (1 + Real.log ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ)) / (Real.pi * c)) *
      ∑ p ∈ ratFreqSet Z L, ‖coeff p‖ ^ 2 := by
  let freq : ℤ × ℕ → ℝ := fun p => (p.1 : ℝ) / (p.2 : ℝ)
  have hinj : Set.InjOn freq (ratFreqSet Z L) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hsep := farey_freq_separation hZ hp₁ hp₂ hne
    have : freq p₁ - freq p₂ = 0 := sub_eq_zero.mpr heq
    dsimp only [freq] at this; rw [this, abs_zero] at hsep
    linarith [show 0 < 1 / Z ^ 2 by positivity]
  let Fset : Finset ℝ := (ratFreqSet Z L).image freq
  have hcard : Fset.card = (ratFreqSet Z L).card := Finset.card_image_of_injOn hinj
  let e : Fin Fset.card ↪o ℝ := Fset.orderEmbOfFin rfl
  let coeff' : Fin Fset.card → ℂ := fun j =>
    ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = e j), coeff p
  have hsum_eq : ∀ u : ℝ,
      (∑ p ∈ ratFreqSet Z L, coeff p * Complex.exp (2 * Real.pi * Complex.I * (freq p : ℂ) * (u : ℂ))) =
      ∑ j : Fin Fset.card, coeff' j * Complex.exp (2 * Real.pi * Complex.I * (e j : ℂ) * (u : ℂ)) := by
    intro u
    have hpart : ∀ j : Fin Fset.card,
        ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = e j),
          coeff p * Complex.exp (2 * Real.pi * Complex.I * (freq p : ℂ) * (u : ℂ)) =
        coeff' j * Complex.exp (2 * Real.pi * Complex.I * (e j : ℂ) * (u : ℂ)) := by
      intro j; dsimp only [coeff']; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    calc _ = ∑ r ∈ Fset, ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = r),
              coeff p * Complex.exp (2 * Real.pi * Complex.I * (freq p : ℂ) * (u : ℂ)) :=
            (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem freq hp) _).symm
      _ = ∑ j : Fin Fset.card, ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = e j),
              coeff p * Complex.exp (2 * Real.pi * Complex.I * (freq p : ℂ) * (u : ℂ)) := by
            refine (Finset.sum_bij (fun j _ => e j) (fun j _ => Fset.orderEmbOfFin_mem rfl j)
              (fun _ _ _ _ h => e.injective h)
              (fun r hr => by
                have hmem : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
                rcases hmem with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩)
              (fun _ _ => rfl)).symm
      _ = _ := Finset.sum_congr rfl fun j _ => hpart j
  have hnorm_eq : ∑ j : Fin Fset.card, ‖coeff' j‖ ^ 2 = ∑ p ∈ ratFreqSet Z L, ‖coeff p‖ ^ 2 := by
    have hpt : ∀ j : Fin Fset.card,
        ‖coeff' j‖ ^ 2 = ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = e j), ‖coeff p‖ ^ 2 := by
      intro j
      have hmem : e j ∈ Fset := Fset.orderEmbOfFin_mem rfl j
      rcases Finset.mem_image.mp hmem with ⟨p₀, hp₀, hp₀_eq⟩
      have hsing : (ratFreqSet Z L).filter (fun p => freq p = e j) = {p₀} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hfe⟩; exact hinj hp hp₀ (hfe.trans hp₀_eq.symm)
        · rintro rfl; exact ⟨hp₀, hp₀_eq⟩
      rw [show coeff' j = ∑ p ∈ {p₀}, coeff p by dsimp only [coeff']; rw [hsing], hsing]; simp
    calc ∑ j : Fin Fset.card, ‖coeff' j‖ ^ 2
        = ∑ j : Fin Fset.card, ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = e j), ‖coeff p‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => hpt j
      _ = ∑ r ∈ Fset, ∑ p ∈ (ratFreqSet Z L).filter (fun p => freq p = r), ‖coeff p‖ ^ 2 :=
            Finset.sum_bij (fun j _ => e j) (fun j _ => Fset.orderEmbOfFin_mem rfl j)
              (fun _ _ _ _ h => e.injective h)
              (fun r hr => by
                have hmem : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
                rcases hmem with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩)
              (fun _ _ => rfl)
      _ = ∑ p ∈ ratFreqSet Z L, ‖coeff p‖ ^ 2 :=
            Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem freq hp) _
  have hsep : ∀ i j : Fin Fset.card, i ≠ j → 1 / Z ^ 2 ≤ |e i - e j| := by
    intro i j hij
    rcases Finset.mem_image.mp (Fset.orderEmbOfFin_mem rfl i) with ⟨p₁, hp₁, h1⟩
    rcases Finset.mem_image.mp (Fset.orderEmbOfFin_mem rfl j) with ⟨p₂, hp₂, h2⟩
    have hne : p₁ ≠ p₂ := fun h => hij (e.injective (by rw [← h1, ← h2, h]))
    rw [← h1, ← h2]; exact farey_freq_separation hZ hp₁ hp₂ hne
  have hchg :
      (∫ X in Y..(2 * Y),
        ‖∑ p ∈ ratFreqSet Z L, coeff p * Complex.exp (2 * Real.pi * Complex.I * (freq p : ℂ) * ((c * X : ℝ) : ℂ))‖ ^ 2) =
      (1 / c) * ∫ u in (c * Y)..(2 * (c * Y)),
        ‖∑ j : Fin Fset.card, coeff' j * Complex.exp (2 * Real.pi * Complex.I * (e j : ℂ) * (u : ℂ))‖ ^ 2 := by
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => ‖∑ j : Fin Fset.card, coeff' j * Complex.exp (2 * Real.pi * Complex.I * (e j : ℂ) * (u : ℂ))‖ ^ 2)
      hc.ne']
    rw [smul_eq_mul, one_div, show c * (2 * Y) = 2 * (c * Y) by ring]
  rw [hchg]
  have hls := elem_large_sieve_le (Y := c * Y) (Δ := 1 / Z ^ 2) (by positivity) (by positivity)
    e e.strictMono hsep coeff'
  rw [hnorm_eq] at hls
  have hmax_eq : ((max 1 Fset.card : ℕ) : ℝ) = ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ) := by rw [hcard]
  rw [hmax_eq] at hls
  calc (1 / c) * _
      ≤ (1 / c) * ((c * Y + 2 * (1 + Real.log ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ)) /
          (Real.pi * (1 / Z ^ 2))) * ∑ p ∈ ratFreqSet Z L, ‖coeff p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hls (by positivity)
    _ = (Y + 2 * Z ^ 2 * (1 + Real.log ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ)) / (Real.pi * c)) *
          ∑ p ∈ ratFreqSet Z L, ‖coeff p‖ ^ 2 := by
          field_simp [hc.ne', Real.pi_ne_zero]

private lemma ratFreqSet_card_le {Z : ℝ} (hZ : 1 ≤ Z) (L : ℕ) :
    ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ) ≤ max 1 (2 * (L : ℝ) * Z) := by
  have hcard : (ratFreqSet Z L).card ≤ 2 * L * Nat.floor Z := by
    have hsub : ratFreqSet Z L ⊆ ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)) ×ˢ Finset.Icc 1 (Nat.floor Z) :=
      Finset.filter_subset _ _
    have hc1 : ((Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0)).card ≤ 2 * L := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : (Finset.Icc (-(L : ℤ)) L).filter (· ≠ 0) = (Finset.Icc (-(L : ℤ)) L).erase 0 := by
        ext x; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem h0, Int.card_Icc]; omega
    have hc2 : (Finset.Icc 1 (Nat.floor Z)).card = Nat.floor Z := by rw [Nat.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, hc2]; exact Nat.mul_le_mul_right _ hc1)
  have hcr : ((ratFreqSet Z L).card : ℝ) ≤ 2 * (L : ℝ) * Z := by
    calc ((ratFreqSet Z L).card : ℝ) ≤ ((2 * L * Nat.floor Z : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = 2 * (L : ℝ) * (Nat.floor Z : ℝ) := by push_cast; ring
      _ ≤ 2 * (L : ℝ) * Z := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by positivity)
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le_max_left (1 : ℝ) hcr

/-! ## B19.17–B19.19: Unconditional 2/3-Sector Closure & Positive-Part Reduction -/

private lemma b19U_trunc_channel_L2_le {Y Z c : ℝ} {H L : ℕ}
    (hY : 4 ≤ Y) (hZ1 : 1 ≤ Z) (hZ_le_Y : Z ≤ Y) (hZ3 : Z ^ 3 = Y ^ 2)
    (hL_le : (L : ℝ) ≤ 2 * Z) (hc : RH.A11.Elem.eA ≤ c) :
    (∫ X in Y..(2 * Y),
      ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))) ^ 2) ≤
    (1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA)) * (1 + Real.log Y) ^ 8 := by
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hc_pos : 0 < c := lt_of_lt_of_le eA_pos hc
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlog1_ge : 1 ≤ 1 + Real.log Y := by linarith
  have hlogZ_nn : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ1]
  have hlogZ_le : 1 + Real.log Z ≤ 1 + Real.log Y := by linarith [Real.log_le_log (by linarith) hZ_le_Y]
  have hpw : ∀ X ∈ Set.Icc Y (2 * Y),
      ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))) ^ 2 ≤
      (1 / Y ^ 2) * ‖∑ p ∈ ratFreqSet Z L,
        ratFreqCoeff H Z L p.1 p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * ((c * X : ℝ) : ℂ))‖ ^ 2 := by
    intro X hX
    have hre : (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))) =
        (∑ p ∈ ratFreqSet Z L, ratFreqCoeff H Z L p.1 p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * ((c * X : ℝ) : ℂ))).re := by
      rw [← channel_eq_compressed_rat_sum H Z L (c * X), Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold sawtoothTrunc
      rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]; simp
    have hinv : (1 / X) ^ 2 ≤ 1 / Y ^ 2 := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hY_pos) (by nlinarith [hX.1])
    rw [hre, mul_pow]
    refine mul_le_mul hinv ?_ (sq_nonneg _) (by positivity)
    calc ((_ : ℂ).re) ^ 2 = |(_ : ℂ).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖_‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hInt_l : IntervalIntegrable (fun X : ℝ =>
      ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))) ^ 2) volume Y (2 * Y) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hY_le]
    intro X hX
    have hX_ne : X ≠ 0 := (lt_of_lt_of_le hY_pos hX.1).ne'
    have hsum_cont : Continuous (fun x : ℝ => ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * x / (n : ℝ))) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul
        ((sawtoothTrunc_continuous L).comp ((continuous_const.mul continuous_id).div_const _))
    exact (((continuousAt_const.div continuousAt_id hX_ne).mul hsum_cont.continuousAt).pow 2).continuousWithinAt
  have hInt_r : IntervalIntegrable (fun X : ℝ =>
      (1 / Y ^ 2) * ‖∑ p ∈ ratFreqSet Z L,
        ratFreqCoeff H Z L p.1 p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : ℂ) * ((c * X : ℝ) : ℂ))‖ ^ 2)
      volume Y (2 * Y) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hls := ratFreq_channel_L2_le hY_pos hZ1 hc_pos L (fun p => ratFreqCoeff H Z L p.1 p.2)
  have hcoeff := sum_sq_ratFreqCoeff_le H hZ1 L
  have hlogN : 1 + Real.log ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ) ≤ 3 * (1 + Real.log Y) := by
    have hc_le : ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ) ≤ 4 * Y ^ 2 := by
      refine (ratFreqSet_card_le hZ1 L).trans (max_le (by nlinarith) ?_)
      calc 2 * (L : ℝ) * Z ≤ 2 * (2 * Z) * Z := by nlinarith
        _ = 4 * Z ^ 2 := by ring
        _ ≤ 4 * Y ^ 2 := by nlinarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; linarith
    have hposN : (0 : ℝ) < ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
    have := Real.log_le_log hposN hc_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [Nat.cast_ofNat] at this; linarith
  have hpiA : 0 < Real.pi * RH.A11.Elem.eA := mul_pos Real.pi_pos eA_pos
  have hZ_pos : 0 < Z := by linarith
  calc ∫ X in Y..(2 * Y), _
      ≤ (1 / Y ^ 2) * ∫ X in Y..(2 * Y), _ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hY_le hInt_l hInt_r hpw
    _ ≤ (1 / Y ^ 2) * ((Y + 2 * Z ^ 2 * (1 + Real.log ((max 1 (ratFreqSet Z L).card : ℕ) : ℝ)) /
          (Real.pi * c)) * ((Z / 12) * (1 + Real.log Z) ^ 7)) := by
          refine mul_le_mul_of_nonneg_left (hls.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))) (by positivity)
    _ ≤ (1 / Y ^ 2) * ((Y + 2 * Z ^ 2 * (3 * (1 + Real.log Y)) /
          (Real.pi * RH.A11.Elem.eA)) * ((Z / 12) * (1 + Real.log Y) ^ 7)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (add_le_add_right (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hlogN (by positivity))
              hpiA (mul_le_mul_of_nonneg_left hc Real.pi_pos.le)) Y)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogZ_nn hlogZ_le 7) (by positivity))
            (by positivity) (by positivity)) (by positivity)
    _ = (Z / (12 * Y)) * (1 + Real.log Y) ^ 7 +
          (1 / (2 * Real.pi * RH.A11.Elem.eA)) * (Z ^ 3 / Y ^ 2) * (1 + Real.log Y) ^ 8 := by
          field_simp [hY_pos.ne', Real.pi_ne_zero, eA_pos.ne']; ring
    _ ≤ (1 / 12) * (1 + Real.log Y) ^ 8 +
          (1 / (2 * Real.pi * RH.A11.Elem.eA)) * 1 * (1 + Real.log Y) ^ 8 := by
          have h1 : Z / (12 * Y) ≤ 1 / 12 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have h2 : (1 + Real.log Y) ^ 7 ≤ (1 + Real.log Y) ^ 8 :=
            pow_le_pow_right₀ hlog1_ge (by norm_num)
          rw [hZ3, div_self (by positivity)]
          exact add_le_add (mul_le_mul h1 h2 (by positivity) (by norm_num)) le_rfl
    _ = (1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA)) * (1 + Real.log Y) ^ 8 := by ring

/-- B19.17 (UNCONDITIONAL): `∫_Y^{2Y} U(Y^(2/3), X)² ≤ C * (1 + log Y)⁸` for all `Y ≥ 4`. -/
theorem b19_two_third_sector_L2_closure :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      (∫ X in Y..(2 * Y), (b19U (dyadicCutoff Y) (Y ^ ((2 : ℝ) / 3)) X) ^ 2) ≤
        C * (1 + Real.log Y) ^ 8 := by
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := b19U_sawtoothStd_err_L2_le
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := b19U_fourier_err_L2_le
  let W : ℝ := 3 * (1 / RH.A11.Elem.eA ^ 2 + 4 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2)
  let C₃ : ℝ := W * (1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA))
  have hW_pos : 0 < W := by
    dsimp only [W]; have := eA_pos; have := eB_pos; have := eC_pos; positivity
  have hC₃_pos : 0 < C₃ := by
    dsimp only [C₃]; have := eA_pos; have := Real.pi_pos; positivity
  refine ⟨3 * C₁ + 3 * C₂ + 3 * C₃, by linarith, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  set H := dyadicCutoff Y
  set Z : ℝ := Y ^ ((2 : ℝ) / 3)
  set L : ℕ := Nat.ceil (Y ^ ((2 : ℝ) / 3))
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hY1 (by norm_num)
  have hZ_le_34 : Z ≤ Y ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hZ_le_Y : Z ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one Y)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith : 0 < Z)).ne'
  have hL_ge : Z ≤ (L : ℝ) := Nat.le_ceil Z
  have hL_le : (L : ℝ) ≤ 2 * Z := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ Z); linarith
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlog1_ge : 1 ≤ 1 + Real.log Y := by linarith
  have hlogZ_nn : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ1]
  have hlogZ_le : 1 + Real.log Z ≤ 1 + Real.log Y := by linarith [Real.log_le_log (by linarith) hZ_le_Y]
  have hZ3 : Z ^ 3 = Y ^ 2 := by
    dsimp only [Z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
  have hZ4 : Z ^ 4 ≤ Y ^ 3 := by
    have h1 : Z ^ 4 = Y ^ ((8 : ℝ) / 3) := by
      dsimp only [Z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
    rw [h1]; exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (8 : ℝ) / 3 ≤ 3)).trans_eq (by
      rw [← Real.rpow_natCast]; norm_num)
  let E₁ : ℝ → ℝ := fun X => b19U H Z X -
    (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))
  let E₂ : ℝ → ℝ := fun X => (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
    (vaughanCoeff H n : ℝ) * (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ)))
  let T : ℝ → ℝ := fun X => (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
    (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))
  have hdecomp : ∀ X : ℝ, b19U H Z X = E₁ X + E₂ X + T X := fun X => by
    dsimp only [E₁, E₂, T]
    have hsum :
        (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ)))) +
        (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hmul := congrArg (fun u : ℝ => (1 / X) * u) hsum
    rw [mul_add] at hmul
    linarith
  -- Bound Term 1
  have hT1 : (∫ X in Y..(2 * Y), E₁ X ^ 2) ≤ C₁ * (1 + Real.log Y) ^ 8 := by
    refine (hbd₁ Y Z hY hZ1 hZ_le_34).trans ?_
    have hpow : (1 + Real.log Z) ^ 2 ≤ (1 + Real.log Y) ^ 8 :=
      (pow_le_pow_left₀ hlogZ_nn hlogZ_le 2).trans (pow_le_pow_right₀ hlog1_ge (by norm_num))
    calc C₁ * Z ^ 4 * (1 + Real.log Z) ^ 2 / Y ^ 3
        = C₁ * (Z ^ 4 / Y ^ 3) * (1 + Real.log Z) ^ 2 := by ring
      _ ≤ C₁ * 1 * (1 + Real.log Y) ^ 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hZ4) hC₁_pos.le)
            hpow (sq_nonneg _) (by positivity)
      _ = C₁ * (1 + Real.log Y) ^ 8 := by ring
  -- Bound Term 2
  have hT2 : (∫ X in Y..(2 * Y), E₂ X ^ 2) ≤ C₂ * (1 + Real.log Y) ^ 8 := by
    refine (hbd₂ Y Z L hY hZ1 hZ_le_Y hL1).trans ?_
    have hfrac : Z ^ 2 / (Y * (L : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc Z ^ 2 ≤ Y * Z := mul_le_mul_of_nonneg_right hZ_le_Y (by linarith) |>.trans_eq' (by ring)
        _ ≤ Y * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge hY_pos.le
    have hpow : (1 + Real.log Z) ^ 2 ≤ (1 + Real.log Y) ^ 8 :=
      (pow_le_pow_left₀ hlogZ_nn hlogZ_le 2).trans (pow_le_pow_right₀ hlog1_ge (by norm_num))
    calc C₂ * Z ^ 2 * (1 + Real.log Z) ^ 2 / (Y * (L : ℝ))
        = C₂ * (Z ^ 2 / (Y * (L : ℝ))) * (1 + Real.log Z) ^ 2 := by ring
      _ ≤ C₂ * 1 * (1 + Real.log Y) ^ 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac hC₂_pos.le) hpow (sq_nonneg _) (by positivity)
      _ = C₂ * (1 + Real.log Y) ^ 8 := by ring
  -- Bound Term 3 via rational frequency compression + large sieve
  have hT3 : (∫ X in Y..(2 * Y), T X ^ 2) ≤ C₃ * (1 + Real.log Y) ^ 8 := by
    let ch : ℝ → ℝ → ℝ := fun c X =>
      (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))
    have hT_pw : ∀ X : ℝ, T X ^ 2 ≤
        3 * (ch RH.A11.Elem.eA X ^ 2 / RH.A11.Elem.eA ^ 2 +
          4 * ch RH.A11.Elem.eB X ^ 2 / RH.A11.Elem.eB ^ 2 +
          ch RH.A11.Elem.eC X ^ 2 / RH.A11.Elem.eC ^ 2) := by
      intro X
      have hT_eq : T X = ch RH.A11.Elem.eA X / RH.A11.Elem.eA -
          2 * ch RH.A11.Elem.eB X / RH.A11.Elem.eB +
          ch RH.A11.Elem.eC X / RH.A11.Elem.eC := by
        dsimp only [T, ch, b19SawtoothTrunc]
        have hrew : ∀ c : ℝ,
            (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (c * (X / (n : ℝ))) / c) =
            ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * X / (n : ℝ))) / c := fun c => by
          rw [mul_div_assoc, Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun n _ => by rw [show c * (X / (n : ℝ)) = c * X / (n : ℝ) by ring]; ring
        have hsum_split :
            ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) *
                (sawtoothTrunc L (RH.A11.Elem.eA * (X / (n : ℝ))) / RH.A11.Elem.eA -
                  2 * sawtoothTrunc L (RH.A11.Elem.eB * (X / (n : ℝ))) / RH.A11.Elem.eB +
                  sawtoothTrunc L (RH.A11.Elem.eC * (X / (n : ℝ))) / RH.A11.Elem.eC) =
            (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (RH.A11.Elem.eA * (X / (n : ℝ))) / RH.A11.Elem.eA)) -
            2 * (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (RH.A11.Elem.eB * (X / (n : ℝ))) / RH.A11.Elem.eB)) +
            (∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (RH.A11.Elem.eC * (X / (n : ℝ))) / RH.A11.Elem.eC)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum_split, mul_add, mul_sub, hrew RH.A11.Elem.eA, hrew RH.A11.Elem.eC,
            show (1 / X) * (2 * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (RH.A11.Elem.eB * (X / (n : ℝ))) / RH.A11.Elem.eB)) =
              2 * ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
              (vaughanCoeff H n : ℝ) * (sawtoothTrunc L (RH.A11.Elem.eB * (X / (n : ℝ))) / RH.A11.Elem.eB)) by ring,
            hrew RH.A11.Elem.eB]
        ring
      rw [hT_eq]
      have h3 : ∀ u v w : ℝ, (u - v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := fun u v w => by
        nlinarith [sq_nonneg (u + v), sq_nonneg (u - w), sq_nonneg (v + w)]
      calc _ ≤ _ := h3 _ _ _
        _ = _ := by ring
    have hch_int : ∀ c : ℝ, IntervalIntegrable (fun X => ch c X ^ 2) volume Y (2 * Y) := fun c => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hY_le]
      intro X hX
      have hX_ne : X ≠ 0 := (lt_of_lt_of_le hY_pos hX.1).ne'
      have hsum_cont : Continuous (fun x : ℝ => ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * sawtoothTrunc L (c * x / (n : ℝ))) :=
        continuous_finsetSum _ fun n _ => continuous_const.mul
          ((sawtoothTrunc_continuous L).comp ((continuous_const.mul continuous_id).div_const _))
      exact (((continuousAt_const.div continuousAt_id hX_ne).mul hsum_cont.continuousAt).pow 2).continuousWithinAt
    have hI_T : IntervalIntegrable (fun X => T X ^ 2) volume Y (2 * Y) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hY_le]
      intro X hX
      have hX_ne : X ≠ 0 := (lt_of_lt_of_le hY_pos hX.1).ne'
      have hsum_cont : Continuous (fun x : ℝ => ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
          (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (x / (n : ℝ))) :=
        continuous_finsetSum _ fun n _ => continuous_const.mul <| by
          unfold b19SawtoothTrunc
          exact ((((sawtoothTrunc_continuous L).comp (continuous_const.mul (continuous_id.div_const _))).div_const _).sub
            ((continuous_const.mul ((sawtoothTrunc_continuous L).comp (continuous_const.mul (continuous_id.div_const _)))).div_const _)).add
            (((sawtoothTrunc_continuous L).comp (continuous_const.mul (continuous_id.div_const _))).div_const _)
      exact (((continuousAt_const.div continuousAt_id hX_ne).mul hsum_cont.continuousAt).pow 2).continuousWithinAt
    have hA_int : IntervalIntegrable (fun X => ch RH.A11.Elem.eA X ^ 2 / RH.A11.Elem.eA ^ 2) volume Y (2 * Y) :=
      (hch_int RH.A11.Elem.eA).div_const _
    have hB_int : IntervalIntegrable (fun X => 4 * ch RH.A11.Elem.eB X ^ 2 / RH.A11.Elem.eB ^ 2) volume Y (2 * Y) :=
      ((hch_int RH.A11.Elem.eB).const_mul 4).div_const _
    have hC_int : IntervalIntegrable (fun X => ch RH.A11.Elem.eC X ^ 2 / RH.A11.Elem.eC ^ 2) volume Y (2 * Y) :=
      (hch_int RH.A11.Elem.eC).div_const _
    have hI_rhs : IntervalIntegrable (fun X =>
        3 * (ch RH.A11.Elem.eA X ^ 2 / RH.A11.Elem.eA ^ 2 +
          4 * ch RH.A11.Elem.eB X ^ 2 / RH.A11.Elem.eB ^ 2 +
          ch RH.A11.Elem.eC X ^ 2 / RH.A11.Elem.eC ^ 2)) volume Y (2 * Y) :=
      ((hA_int.add hB_int).add hC_int).const_mul 3
    have bA := b19U_trunc_channel_L2_le (H := H) hY hZ1 hZ_le_Y hZ3 hL_le (c := RH.A11.Elem.eA) le_rfl
    have bB := b19U_trunc_channel_L2_le (H := H) hY hZ1 hZ_le_Y hZ3 hL_le (c := RH.A11.Elem.eB) elem_order.2.1.le
    have bC := b19U_trunc_channel_L2_le (H := H) hY hZ1 hZ_le_Y hZ3 hL_le (c := RH.A11.Elem.eC) (elem_order.2.1.le.trans elem_order.2.2.1.le)
    have dA := div_le_div_of_nonneg_right bA (sq_nonneg RH.A11.Elem.eA)
    have dB := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bB (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg RH.A11.Elem.eB)
    have dC := div_le_div_of_nonneg_right bC (sq_nonneg RH.A11.Elem.eC)
    calc ∫ X in Y..(2 * Y), T X ^ 2
        ≤ ∫ X in Y..(2 * Y), 3 * (ch RH.A11.Elem.eA X ^ 2 / RH.A11.Elem.eA ^ 2 +
            4 * ch RH.A11.Elem.eB X ^ 2 / RH.A11.Elem.eB ^ 2 +
            ch RH.A11.Elem.eC X ^ 2 / RH.A11.Elem.eC ^ 2) :=
            intervalIntegral.integral_mono_on hY_le hI_T hI_rhs (fun X _ => hT_pw X)
      _ = 3 * ((∫ X in Y..(2 * Y), ch RH.A11.Elem.eA X ^ 2) / RH.A11.Elem.eA ^ 2 +
            4 * (∫ X in Y..(2 * Y), ch RH.A11.Elem.eB X ^ 2) / RH.A11.Elem.eB ^ 2 +
            (∫ X in Y..(2 * Y), ch RH.A11.Elem.eC X ^ 2) / RH.A11.Elem.eC ^ 2) := by
            rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_add (hA_int.add hB_int) hC_int,
                intervalIntegral.integral_add hA_int hB_int,
                intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
                intervalIntegral.integral_const_mul]
      _ ≤ 3 * (((1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA)) * (1 + Real.log Y) ^ 8) / RH.A11.Elem.eA ^ 2 +
            4 * ((1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA)) * (1 + Real.log Y) ^ 8) / RH.A11.Elem.eB ^ 2 +
            ((1 / 12 + 1 / (2 * Real.pi * RH.A11.Elem.eA)) * (1 + Real.log Y) ^ 8) / RH.A11.Elem.eC ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add dA dB) dC) (by norm_num)
      _ = C₃ * (1 + Real.log Y) ^ 8 := by dsimp only [C₃, W]; ring
  -- Combine E₁ + E₂ + T via (u + v + w)² ≤ 3 (u² + v² + w²)
  have hInt_bd : ∀ (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ),
      (∀ X ∈ Set.Icc Y (2 * Y), |f X| ≤ M) → IntervalIntegrable (fun X => f X ^ 2) volume Y (2 * Y) := by
    intro f hf M hM
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    calc f X ^ 2 = |f X| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM X ⟨hX.1.le, hX.2⟩) 2
  have hsum_bd : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ) (K : ℝ),
      (∀ n ∈ S, ∀ X ∈ Set.Icc Y (2 * Y), |g n X| ≤ K) →
      ∀ X ∈ Set.Icc Y (2 * Y), |∑ n ∈ S, (vaughanCoeff H n : ℝ) * g n X| ≤
        (∑ n ∈ S, (n.divisors.card : ℝ)) * K := by
    intro S g K hK X hX
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => by
      rw [abs_mul]; exact mul_le_mul (vaughanCoeff_abs_le_divisors H n) (hK n hn X hX) (abs_nonneg _) (Nat.cast_nonneg _))
  have hmeasU : Measurable (b19U H Z) :=
    Finset.measurable_sum _ fun n _ => measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))
  have hmeasS : Measurable (fun X : ℝ => (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
      (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) :=
    (measurable_const.div measurable_id).mul (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul (b19SawtoothStd_measurable.comp (measurable_id.div_const _)))
  have hmeasT : Measurable T :=
    (measurable_const.div measurable_id).mul (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul ((b19SawtoothTrunc_measurable L).comp (measurable_id.div_const _)))
  set BU : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ) * (3 / (2 * Y))
  have hIU_bd : ∀ X ∈ Set.Icc Y (2 * Y), |b19U H Z X| ≤ BU := fun X hX => by
    unfold b19U
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    rw [abs_mul, abs_div, abs_of_pos hn_pos]
    have h1 := elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)
    have h2 := div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le
    have h3 : (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) =
        (n.divisors.card : ℝ) * (3 / (2 * X)) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X))
          = (n.divisors.card : ℝ) * ((n : ℝ) / (n : ℝ)) * (3 / (2 * X)) := by ring
        _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by rw [div_self hn_ne, mul_one]
    have h4 : 3 / (2 * X) ≤ 3 / (2 * Y) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hY_pos) (by linarith [hX.1])
    exact (mul_le_mul h2 h1 (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)).trans
      (h3.le.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)))
  have hIU : IntervalIntegrable (fun X => b19U H Z X ^ 2) volume Y (2 * Y) :=
    hInt_bd _ hmeasU BU hIU_bd
  let BS : ℝ := (1 / Y) * ((∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ)) * (27 / 20))
  let BT : ℝ := (1 / Y) * ((∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ)) * ((L : ℝ) * (1 / RH.A11.Elem.eA + 2 / RH.A11.Elem.eB + 1 / RH.A11.Elem.eC)))
  have hIS_bd : ∀ X ∈ Set.Icc Y (2 * Y),
      |(1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))| ≤ BS := fun X hX => by
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
    exact mul_le_mul (one_div_le_one_div_of_le hY_pos hX.1)
      (hsum_bd _ (fun n x => b19SawtoothStd (x / (n : ℝ))) (27 / 20) (fun _ _ x _ => b19SawtoothStd_abs_le _) X hX)
      (abs_nonneg _) (one_div_nonneg.mpr hY_pos.le)
  have hIT_bd : ∀ X ∈ Set.Icc Y (2 * Y), |T X| ≤ BT := fun X hX => by
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    dsimp only [T]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
    exact mul_le_mul (one_div_le_one_div_of_le hY_pos hX.1)
      (hsum_bd _ (fun n x => b19SawtoothTrunc L (x / (n : ℝ))) _ (fun _ _ x _ => b19SawtoothTrunc_abs_le L _) X hX)
      (abs_nonneg _) (one_div_nonneg.mpr hY_pos.le)
  have hIE₁ : IntervalIntegrable (fun X => E₁ X ^ 2) volume Y (2 * Y) :=
    hInt_bd E₁ (hmeasU.sub hmeasS) (BU + BS) fun X hX =>
      (abs_sub _ _).trans (add_le_add (hIU_bd X hX) (hIS_bd X hX))
  have hIE₂ : IntervalIntegrable (fun X => E₂ X ^ 2) volume Y (2 * Y) := by
    have hE₂_eq : E₂ = fun X => ((1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
        (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) - T X := by
      funext X; dsimp only [E₂, T]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hE₂_eq]
    exact hInt_bd _ (hmeasS.sub hmeasT) (BS + BT) fun X hX => (abs_sub _ _).trans (add_le_add (hIS_bd X hX) (hIT_bd X hX))
  have hIT : IntervalIntegrable (fun X => T X ^ 2) volume Y (2 * Y) :=
    hInt_bd T hmeasT BT hIT_bd
  calc ∫ X in Y..(2 * Y), b19U H Z X ^ 2
      ≤ ∫ X in Y..(2 * Y), 3 * (E₁ X ^ 2 + E₂ X ^ 2 + T X ^ 2) :=
          intervalIntegral.integral_mono_on hY_le hIU (((hIE₁.add hIE₂).add hIT).const_mul 3) fun X _ => by
            rw [hdecomp X]; nlinarith [sq_nonneg (E₁ X - E₂ X), sq_nonneg (E₁ X - T X), sq_nonneg (E₂ X - T X)]
    _ = 3 * (∫ X in Y..(2 * Y), E₁ X ^ 2) + 3 * (∫ X in Y..(2 * Y), E₂ X ^ 2) +
          3 * (∫ X in Y..(2 * Y), T X ^ 2) := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hIE₁.add hIE₂) hIT,
              intervalIntegral.integral_add hIE₁ hIE₂]; ring
    _ ≤ 3 * (C₁ * (1 + Real.log Y) ^ 8) + 3 * (C₂ * (1 + Real.log Y) ^ 8) +
          3 * (C₃ * (1 + Real.log Y) ^ 8) := by linarith
    _ = (3 * C₁ + 3 * C₂ + 3 * C₃) * (1 + Real.log Y) ^ 8 := by ring

private lemma intervalIntegrable_abs_b19U (H : ℕ) {Y Z : ℝ} (hY : 0 < Y) :
    IntervalIntegrable (fun X => |b19U H Z X|) volume Y (2 * Y) := by
  have hmeas : Measurable (fun X => |b19U H Z X|) :=
    (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))).abs
  let M : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ) * (3 / (2 * Y))
  refine (intervalIntegrable_const (c := M)).mono_fun hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
  rw [Set.uIoc_of_le (by linarith : Y ≤ 2 * Y)] at hX
  rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  unfold b19U
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hX_pos : 0 < X := lt_trans hY hX.1
  rw [abs_mul, abs_div, abs_of_pos hn_pos]
  calc |(vaughanCoeff H n : ℝ)| / (n : ℝ) * |elemKStar ((n : ℝ) / X)|
      ≤ (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) :=
        mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le)
          (elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)) (abs_nonneg _) (by positivity)
    _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by field_simp [hn_pos.ne', hX_pos.ne']
    _ ≤ (n.divisors.card : ℝ) * (3 / (2 * Y)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hX.1])) (Nat.cast_nonneg _)

/-- B19.18 (UNCONDITIONAL): `∫_Y^{2Y} |U(Y^(2/3), X)| ≤ C * √Y * (1 + log Y)⁴`. -/
theorem b19_two_third_sector_L1_closure :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      (∫ X in Y..(2 * Y), |b19U (dyadicCutoff Y) (Y ^ ((2 : ℝ) / 3)) X|) ≤
        C * Real.sqrt Y * (1 + Real.log Y) ^ 4 := by
  obtain ⟨C₀, hC₀_pos, hL2⟩ := b19_two_third_sector_L2_closure
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hlog_pos : 0 < 1 + Real.log Y := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]
  set H := dyadicCutoff Y
  set Z : ℝ := Y ^ ((2 : ℝ) / 3)
  set t : ℝ := Real.sqrt C₀ * (1 + Real.log Y) ^ 4 / Real.sqrt Y
  have ht_pos : 0 < t := by positivity
  have hIU1 := intervalIntegrable_abs_b19U H (Z := Z) hY_pos
  have hIU2 : IntervalIntegrable (fun X => b19U H Z X ^ 2) volume Y (2 * Y) := by
    have hmeas : Measurable (fun X => b19U H Z X ^ 2) :=
      (Finset.measurable_sum _ fun n _ =>
        measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))).pow_const 2
    let M : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ) * (3 / (2 * Y))
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |b19U H Z X| ≤ M := by
      unfold b19U
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hX_pos : 0 < X := lt_trans hY_pos hX.1
      rw [abs_mul, abs_div, abs_of_pos hn_pos]
      calc |(vaughanCoeff H n : ℝ)| / (n : ℝ) * |elemKStar ((n : ℝ) / X)|
          ≤ (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) :=
            mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le)
              (elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)) (abs_nonneg _) (by positivity)
        _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            calc (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X))
                = (n.divisors.card : ℝ) * ((n : ℝ) / (n : ℝ)) * (3 / (2 * X)) := by ring
              _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by rw [div_self hn_ne, mul_one]
        _ ≤ (n.divisors.card : ℝ) * (3 / (2 * Y)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hX.1])) (Nat.cast_nonneg _)
    calc b19U H Z X ^ 2 = |b19U H Z X| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hamgm : ∀ X : ℝ, |b19U H Z X| ≤ (t + b19U H Z X ^ 2 / t) / 2 := fun X => by
    have hnn : 0 ≤ (t - |b19U H Z X|) ^ 2 / (2 * t) := by positivity
    have hrew : (t - |b19U H Z X|) ^ 2 / (2 * t) = (t + b19U H Z X ^ 2 / t) / 2 - |b19U H Z X| := by
      have hab : |b19U H Z X| ^ 2 = b19U H Z X ^ 2 := sq_abs _
      field_simp [ht_pos.ne']; linarith [hab]
    linarith
  calc ∫ X in Y..(2 * Y), |b19U H Z X|
      ≤ ∫ X in Y..(2 * Y), (t + b19U H Z X ^ 2 / t) / 2 :=
          intervalIntegral.integral_mono_on hY_le hIU1 (((intervalIntegrable_const).add (hIU2.div_const t)).div_const 2)
            (fun X _ => hamgm X)
    _ = (t * Y + (∫ X in Y..(2 * Y), b19U H Z X ^ 2) / t) / 2 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const (hIU2.div_const t),
              intervalIntegral.integral_div, intervalIntegral.integral_const]
          simp [smul_eq_mul]; ring
    _ ≤ (t * Y + (C₀ * (1 + Real.log Y) ^ 8) / t) / 2 := by
          have := div_le_div_of_nonneg_right (hL2 Y hY) ht_pos.le; linarith
    _ = Real.sqrt C₀ * Real.sqrt Y * (1 + Real.log Y) ^ 4 := by
          dsimp only [t]
          have hsY : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr hY_pos).ne'
          have hsC : Real.sqrt C₀ ≠ 0 := (Real.sqrt_pos.mpr hC₀_pos).ne'
          field_simp [hsY, hsC, hlog_pos.ne']
          rw [Real.sq_sqrt hY_pos.le, Real.sq_sqrt hC₀_pos.le]; ring

/-- Epsilon corollary of B19.18: for every `ε > 0`, `∫_Y^{2Y} |U(Y^(2/3), X)| ≤ C_ε * Y^(1/2 + ε)`. -/
theorem b19_two_third_sector_L1_closure_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      (∫ X in Y..(2 * Y), |b19U (dyadicCutoff Y) (Y ^ ((2 : ℝ) / 3)) X|) ≤
        C * Y ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := b19_two_third_sector_L1_closure
  refine ⟨C₀ * (1 + 4 / ε) ^ 4, by positivity, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlog_bd : 1 + Real.log Y ≤ (1 + 4 / ε) * Y ^ (ε / 4) := by
    have h1 : ε / 4 * Real.log Y ≤ Real.exp (ε / 4 * Real.log Y) :=
      (by linarith : ε / 4 * Real.log Y ≤ ε / 4 * Real.log Y + 1).trans (Real.add_one_le_exp _)
    have hexp : Real.exp (ε / 4 * Real.log Y) = Y ^ (ε / 4) := by
      rw [Real.rpow_def_of_pos hY_pos, mul_comm]
    rw [hexp] at h1
    have hlog_le : Real.log Y ≤ (4 / ε) * Y ^ (ε / 4) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / ε)
      rwa [show 4 / ε * (ε / 4 * Real.log Y) = Real.log Y by field_simp [hε.ne']] at this
    have h1_le : 1 ≤ Y ^ (ε / 4) := Real.one_le_rpow hY1 (by positivity)
    linarith
  have hpow4 : (1 + Real.log Y) ^ 4 ≤ (1 + 4 / ε) ^ 4 * Y ^ ε := by
    have hnn : 0 ≤ 1 + Real.log Y := by linarith [Real.log_nonneg hY1]
    calc (1 + Real.log Y) ^ 4 ≤ ((1 + 4 / ε) * Y ^ (ε / 4)) ^ 4 := pow_le_pow_left₀ hnn hlog_bd 4
      _ = (1 + 4 / ε) ^ 4 * (Y ^ (ε / 4)) ^ 4 := mul_pow _ _ 4
      _ = (1 + 4 / ε) ^ 4 * Y ^ ε := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; congr 1; ring
  calc ∫ X in Y..(2 * Y), |b19U (dyadicCutoff Y) (Y ^ ((2 : ℝ) / 3)) X|
      ≤ C₀ * Real.sqrt Y * (1 + Real.log Y) ^ 4 := hbd Y hY
    _ ≤ C₀ * Real.sqrt Y * ((1 + 4 / ε) ^ 4 * Y ^ ε) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = C₀ * (1 + 4 / ε) ^ 4 * (Real.sqrt Y * Y ^ ε) := by ring
    _ = C₀ * (1 + 4 / ε) ^ 4 * Y ^ ((1 : ℝ) / 2 + ε) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]

/-- B19.19 (UNCONDITIONAL): reduces `∫_Y^{2Y} max 0 (-elemT X)` to `∫_Y^{2Y} max 0 (b19V ...)`. -/
theorem b19_pos_part_reduction :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      |(∫ X in Y..(2 * Y), max 0 (-elemT X)) -
        (∫ X in Y..(2 * Y), max 0 (b19V (dyadicCutoff Y) (Y ^ ((2 : ℝ) / 3)) X))| ≤
      C * Real.sqrt Y * (1 + Real.log Y) ^ 4 := by
  obtain ⟨C, hC_pos, hL1⟩ := b19_two_third_sector_L1_closure
  refine ⟨C, hC_pos, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  set H := dyadicCutoff Y
  set Z : ℝ := Y ^ ((2 : ℝ) / 3)
  have hInt_sum : ∀ (S : Finset ℕ), (∀ n ∈ S, 1 ≤ n) →
      IntervalIntegrable (fun X => ∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X))
        volume Y (2 * Y) := fun S hS => by
    have hm : Measurable (fun X => ∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) :=
      Finset.measurable_sum _ fun n _ =>
        measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))
    let M : ℝ := ∑ n ∈ S, (n.divisors.card : ℝ) * (3 / (2 * Y))
    refine (intervalIntegrable_const (c := M)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hS n hn
    have hX_pos : 0 < X := lt_trans hY_pos hX.1
    rw [abs_mul, abs_div, abs_of_pos hn_pos]
    calc |(vaughanCoeff H n : ℝ)| / (n : ℝ) * |elemKStar ((n : ℝ) / X)|
        ≤ (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) :=
          mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le)
            (elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            calc (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X))
                = (n.divisors.card : ℝ) * ((n : ℝ) / (n : ℝ)) * (3 / (2 * X)) := by ring
              _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by rw [div_self hn_ne, mul_one]
      _ ≤ (n.divisors.card : ℝ) * (3 / (2 * Y)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hY_pos) (by linarith [hX.1])) (Nat.cast_nonneg _)
  have hIU : IntervalIntegrable (b19U H Z) volume Y (2 * Y) :=
    hInt_sum _ fun _ hn => (Finset.mem_Icc.mp hn).1
  have hIV : IntervalIntegrable (b19V H Z) volume Y (2 * Y) :=
    hInt_sum _ fun _ hn => Nat.one_le_iff_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
  have hmeas_sum : ∀ (S : Finset ℕ),
      Measurable (fun X => ∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) :=
    fun S => Finset.measurable_sum _ fun n _ =>
      measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))
  have hImaxU : IntervalIntegrable (fun X => max 0 (-elemT X)) volume Y (2 * Y) := by
    have h1 : IntervalIntegrable (fun X => max 0 (b19U H Z X + b19V H Z X)) volume Y (2 * Y) :=
      (hIU.add hIV).norm.mono_fun
        (measurable_const.max ((hmeas_sum _).add (hmeas_sum _))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun X => by
          dsimp only
          rw [Real.norm_eq_abs, norm_norm, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [le_max_left 0 (b19U H Z X + b19V H Z X), abs_nonneg (b19U H Z X + b19V H Z X)],
            max_le (abs_nonneg _) (le_abs_self _)⟩)
    refine h1.congr ?_
    intro X hX; rw [Set.uIoc_of_le hY_le] at hX
    dsimp only
    rw [neg_elemT_eq_compressed_dyadic hY hX.1.le hX.2 (Real.rpow_nonneg hY_pos.le _)]
  have hImaxV : IntervalIntegrable (fun X => max 0 (b19V H Z X)) volume Y (2 * Y) :=
    hIV.norm.mono_fun (measurable_const.max (hmeas_sum _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => by
        dsimp only
        rw [Real.norm_eq_abs, norm_norm, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [le_max_left 0 (b19V H Z X), abs_nonneg (b19V H Z X)],
          max_le (abs_nonneg _) (le_abs_self _)⟩)
  have hlip : ∀ u v : ℝ, |max 0 (u + v) - max 0 v| ≤ |u| := fun u v => by
    have h1 : max 0 (u + v) ≤ max 0 v + |u| := max_le (by linarith [le_max_left 0 v, abs_nonneg u])
      (by linarith [le_max_right 0 v, le_abs_self u])
    have h2 : max 0 v ≤ max 0 (u + v) + |u| := max_le (by linarith [le_max_left 0 (u + v), abs_nonneg u])
      (by linarith [le_max_right 0 (u + v), neg_le_abs u])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_sub hImaxU hImaxV]
  calc |∫ X in Y..(2 * Y), (max 0 (-elemT X) - max 0 (b19V H Z X))|
      ≤ ∫ X in Y..(2 * Y), |max 0 (-elemT X) - max 0 (b19V H Z X)| :=
          intervalIntegral.abs_integral_le_integral_abs hY_le
    _ ≤ ∫ X in Y..(2 * Y), |b19U H Z X| :=
          intervalIntegral.integral_mono_on hY_le (hImaxU.sub hImaxV).abs (intervalIntegrable_abs_b19U H hY_pos)
            fun X hX => by
              rw [neg_elemT_eq_compressed_dyadic hY hX.1 hX.2 (Real.rpow_nonneg hY_pos.le _)]
              exact hlip (b19U H Z X) (b19V H Z X)
    _ ≤ C * Real.sqrt Y * (1 + Real.log Y) ^ 4 := hL1 Y hY

/-! ## B19.21, B19.23, B19.27: Mid/High Decomposition, Error, Diagonal & Support -/

/-- Exact decomposition `b19V H Z₀ X = b19V_mid H Z₀ Z₁ X + b19V_high H Z₁ X`. -/
theorem b19V_decomp_mid_high (H : ℕ) {Z₀ Z₁ : ℝ} (X : ℝ)
    (h01 : Nat.floor Z₀ ≤ Nat.floor Z₁) (h1H : Nat.floor Z₁ ≤ H ^ 2) :
    b19V H Z₀ X = b19V_mid H Z₀ Z₁ X + b19V_high H Z₁ X := by
  unfold b19V b19V_mid b19V_high
  have hunion : Finset.Ioc (Nat.floor Z₀) (H ^ 2) =
      Finset.Ioc (Nat.floor Z₀) (Nat.floor Z₁) ∪ Finset.Ioc (Nat.floor Z₁) (H ^ 2) :=
    (Finset.Ioc_union_Ioc_eq_Ioc h01 h1H).symm
  rw [hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- B19.27: Support constraints on the high-band sum `b19V_high` at `Z₁ = Y^(3/4)`. -/
theorem b19V_high_support {Y X : ℝ} {d e m : ℕ}
    (hY : 4 ≤ Y) (hXY2 : X ≤ 2 * Y)
    (hd1 : 1 ≤ d) (hdH : d ≤ dyadicCutoff Y)
    (he1 : 1 ≤ e) (heH : e ≤ dyadicCutoff Y)
    (hde : Nat.floor (Y ^ ((3 : ℝ) / 4)) < d * e)
    (hw : elemWStar (((m * (d * e) : ℕ) : ℝ) / X) ≠ 0) :
    (m : ℝ) ≤ 2 * PTATGKernelAndHybridBridge.eC * Y ^ ((1 : ℝ) / 4) ∧
    Y ^ ((1 : ℝ) / 4) / Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) < (d : ℝ) ∧
    Y ^ ((1 : ℝ) / 4) / Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) < (e : ℝ) := by
  have hY_pos : 0 < Y := by linarith
  have hX_pos : 0 < X := by
    by_contra hle; push Not at hle
    have hnp : ((m * (d * e) : ℕ) : ℝ) / X ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    unfold elemWStar at hw
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1])] at hw
    exact hw rfl
  have hde_gt : Y ^ ((3 : ℝ) / 4) < (d : ℝ) * (e : ℝ) := by
    have := (Nat.floor_lt (Real.rpow_nonneg hY_pos.le _)).mp hde
    push_cast at this; exact this
  have hlt_C : ((m * (d * e) : ℕ) : ℝ) / X < PTATGKernelAndHybridBridge.eC := by
    by_contra hge; push Not at hge
    unfold PTATGKernelAndHybridBridge.eC at hge
    unfold elemWStar at hw
    rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2])] at hw
    exact hw rfl
  have hH_le : (dyadicCutoff Y : ℝ) ≤ Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have h2C_pos : 0 < 2 * PTATGKernelAndHybridBridge.eC := by unfold PTATGKernelAndHybridBridge.eC; norm_num
  have hpow_split : Y ^ ((3 : ℝ) / 4) = Y ^ ((1 : ℝ) / 4) * Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]; norm_num
  have hm_le : (m : ℝ) ≤ 2 * PTATGKernelAndHybridBridge.eC * Y ^ ((1 : ℝ) / 4) := by
    have h1 : (m : ℝ) * ((d : ℝ) * (e : ℝ)) < PTATGKernelAndHybridBridge.eC * X := by
      have := (div_lt_iff₀ hX_pos).mp hlt_C; push_cast at this; linarith
    have h2 : (m : ℝ) * Y ^ ((3 : ℝ) / 4) ≤ 2 * PTATGKernelAndHybridBridge.eC * Y := by
      have : (m : ℝ) * Y ^ ((3 : ℝ) / 4) ≤ (m : ℝ) * ((d : ℝ) * (e : ℝ)) :=
        mul_le_mul_of_nonneg_left hde_gt.le (Nat.cast_nonneg m)
      have : PTATGKernelAndHybridBridge.eC * X ≤ 2 * PTATGKernelAndHybridBridge.eC * Y := by
        unfold PTATGKernelAndHybridBridge.eC; nlinarith
      linarith
    have hY_eq : Y = Y ^ ((1 : ℝ) / 4) * Y ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    rw [hY_eq] at h2
    have hpos34 : 0 < Y ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hY_pos _
    nlinarith
  have hd_gt : Y ^ ((1 : ℝ) / 4) / Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) < (d : ℝ) := by
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have he_le : (e : ℝ) ≤ Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) * Real.sqrt Y := by
      have := (by exact_mod_cast heH : (e : ℝ) ≤ (dyadicCutoff Y : ℝ)).trans hH_le
      rwa [Real.sqrt_mul h2C_pos.le] at this
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr h2C_pos)]
    have h1 : Y ^ ((1 : ℝ) / 4) * Real.sqrt Y < (d : ℝ) * (e : ℝ) := by rwa [← hpow_split]
    have h2 : (d : ℝ) * (e : ℝ) ≤ (d : ℝ) * (Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg d)
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    nlinarith
  have he_gt : Y ^ ((1 : ℝ) / 4) / Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) < (e : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd_le : (d : ℝ) ≤ Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) * Real.sqrt Y := by
      have := (by exact_mod_cast hdH : (d : ℝ) ≤ (dyadicCutoff Y : ℝ)).trans hH_le
      rwa [Real.sqrt_mul h2C_pos.le] at this
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr h2C_pos)]
    have h1 : Y ^ ((1 : ℝ) / 4) * Real.sqrt Y < (d : ℝ) * (e : ℝ) := by rwa [← hpow_split]
    have h2 : (d : ℝ) * (e : ℝ) ≤ (Real.sqrt (2 * PTATGKernelAndHybridBridge.eC) * Real.sqrt Y) * (e : ℝ) :=
      mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg e)
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    nlinarith
  exact ⟨hm_le, hd_gt, he_gt⟩

/-- B19.21 (UNCONDITIONAL): Mid-band sawtooth+Fourier `L²([Y, 2Y])` approximation error
is `≤ C * (1 + log Y)²` at `Z₀ = Y^(2/3)`, `Z₁ = Y^(3/4)`, `L = ⌈Y^(1/2)⌉₊`. -/
theorem b19_mid_sawtooth_err_L2_le :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      let H := dyadicCutoff Y
      let Z₀ := Y ^ ((2 : ℝ) / 3)
      let Z₁ := Y ^ ((3 : ℝ) / 4)
      let L := Nat.ceil (Y ^ ((1 : ℝ) / 2))
      (∫ X in Y..(2 * Y),
        (b19V_mid H Z₀ Z₁ X -
          (1 / X) * ∑ n ∈ Finset.Ioc (Nat.floor Z₀) (Nat.floor Z₁),
            (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) ^ 2) ≤
      C * (1 + Real.log Y) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := subset_sawtooth_err_L2_le
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := subset_fourier_err_L2_le
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun Y hY => ?_⟩
  intro H Z₀ Z₁ L
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hZ₁_1 : 1 ≤ Z₁ := Real.one_le_rpow hY1 (by norm_num)
  have hZ₁_Y : Z₁ ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one Y)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hY_pos _)).ne'
  have hL_ge : Y ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := Nat.le_ceil _
  have hZ₁_4 : Z₁ ^ 4 = Y ^ 3 := by
    dsimp only [Z₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
  have hZ₁_2 : Z₁ ^ 2 = Y * Y ^ ((1 : ℝ) / 2) := by
    dsimp only [Z₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le,
      show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
      ← Real.rpow_add hY_pos]; norm_num
  have hlogZ_nn : 0 ≤ 1 + Real.log Z₁ := by linarith [Real.log_nonneg hZ₁_1]
  have hlogZ_le : 1 + Real.log Z₁ ≤ 1 + Real.log Y := by linarith [Real.log_le_log (by linarith) hZ₁_Y]
  set S : Finset ℕ := Finset.Ioc (Nat.floor Z₀) (Nat.floor Z₁)
  have hS_sub : S ⊆ Finset.Icc 1 (Nat.floor Z₁) := fun n hn => by
    rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
    have hfl0 : 1 ≤ Nat.floor Z₀ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (Real.one_le_rpow hY1 (by norm_num))).ne'
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  let E₁ : ℝ → ℝ := fun X => b19V_mid H Z₀ Z₁ X -
    (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))
  let E₂ : ℝ → ℝ := fun X => (1 / X) * ∑ n ∈ S,
    (vaughanCoeff H n : ℝ) * (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ)))
  have hT1 : (∫ X in Y..(2 * Y), E₁ X ^ 2) ≤ C₁ * (1 + Real.log Y) ^ 2 := by
    have hae := b19Sawtooth_sum_ae_eq_std H S (fun n hn => (Finset.mem_Icc.mp (hS_sub hn)).1) hY_pos.le
    have heq : (∫ X in Y..(2 * Y), E₁ X ^ 2) =
        ∫ X in Y..(2 * Y),
          ((∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) -
            (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19Sawtooth (X / (n : ℝ))) ^ 2 := by
      rw [intervalIntegral.integral_of_le hY_le, intervalIntegral.integral_of_le hY_le]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hae] with X hX
      dsimp only [E₁, b19V_mid]; rw [hX]
    rw [heq]
    calc _ ≤ C₁ * Z₁ ^ 4 * (1 + Real.log Z₁) ^ 2 / Y ^ 3 := hbd₁ Y Z₁ H S hY hZ₁_1 hS_sub
      _ = C₁ * (1 + Real.log Z₁) ^ 2 := by rw [hZ₁_4]; field_simp [hY_pos.ne']
      _ ≤ C₁ * (1 + Real.log Y) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogZ_nn hlogZ_le 2) hC₁_pos.le
  have hT2 : (∫ X in Y..(2 * Y), E₂ X ^ 2) ≤ C₂ * (1 + Real.log Y) ^ 2 := by
    calc _ ≤ C₂ * Z₁ ^ 2 * (1 + Real.log Z₁) ^ 2 / (Y * (L : ℝ)) :=
            hbd₂ Y Z₁ H L S hY hZ₁_1 hZ₁_Y hL1 hS_sub
      _ = C₂ * (Y ^ ((1 : ℝ) / 2) / (L : ℝ)) * (1 + Real.log Z₁) ^ 2 := by
            rw [hZ₁_2]; field_simp [hY_pos.ne', (by exact_mod_cast (by omega : L ≠ 0) : (L : ℝ) ≠ 0)]
      _ ≤ C₂ * 1 * (1 + Real.log Y) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one (by exact_mod_cast hL1)).mpr hL_ge) hC₂_pos.le)
              (pow_le_pow_left₀ hlogZ_nn hlogZ_le 2) (sq_nonneg _) (by positivity)
      _ = C₂ * (1 + Real.log Y) ^ 2 := by ring
  have hdecomp : ∀ X : ℝ,
      b19V_mid H Z₀ Z₁ X - (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ)) =
      E₁ X + E₂ X := fun X => by
    dsimp only [E₁, E₂]
    have : ∑ n ∈ S, (vaughanCoeff H n : ℝ) * (b19SawtoothStd (X / (n : ℝ)) - b19SawtoothTrunc L (X / (n : ℝ))) =
        (∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) -
        (∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have hmeas_V : Measurable (b19V_mid H Z₀ Z₁) :=
    Finset.measurable_sum _ fun n _ => measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))
  have hmeas_S : Measurable (fun X : ℝ => (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) :=
    (measurable_const.div measurable_id).mul (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul (b19SawtoothStd_measurable.comp (measurable_id.div_const _)))
  have hmeas_T : Measurable (fun X : ℝ => (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) :=
    (measurable_const.div measurable_id).mul (Finset.measurable_sum _ fun n _ =>
      measurable_const.mul ((((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _))).div_const _
        |>.sub (((measurable_const.mul ((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _)))).div_const _))
        |>.add (((sawtoothTrunc_continuous L).measurable.comp (measurable_const.mul (measurable_id.div_const _))).div_const _))))
  have hInt_bd : ∀ (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ),
      (∀ X ∈ Set.Icc Y (2 * Y), |f X| ≤ M) → IntervalIntegrable (fun X => f X ^ 2) volume Y (2 * Y) := by
    intro f hf M hM
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    calc f X ^ 2 = |f X| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM X ⟨hX.1.le, hX.2⟩) 2
  set BV : ℝ := ∑ n ∈ S, (n.divisors.card : ℝ) * (3 / (2 * Y))
  set BS : ℝ := (1 / Y) * ((∑ n ∈ S, (n.divisors.card : ℝ)) * (27 / 20))
  set BT : ℝ := (1 / Y) * ((∑ n ∈ S, (n.divisors.card : ℝ)) * ((L : ℝ) * (1 / RH.A11.Elem.eA + 2 / RH.A11.Elem.eB + 1 / RH.A11.Elem.eC)))
  have hbV : ∀ X ∈ Set.Icc Y (2 * Y), |b19V_mid H Z₀ Z₁ X| ≤ BV := fun X hX => by
    unfold b19V_mid
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS_sub hn)).1
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    rw [abs_mul, abs_div, abs_of_pos hn_pos]
    calc |(vaughanCoeff H n : ℝ)| / (n : ℝ) * |elemKStar ((n : ℝ) / X)|
        ≤ (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) :=
          mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le)
            (elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            calc (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X))
                = (n.divisors.card : ℝ) * ((n : ℝ) / (n : ℝ)) * (3 / (2 * X)) := by ring
              _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by rw [div_self hn_ne, mul_one]
      _ ≤ (n.divisors.card : ℝ) * (3 / (2 * Y)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hY_pos) (by linarith [hX.1])) (Nat.cast_nonneg _)
  have hbS : ∀ X ∈ Set.Icc Y (2 * Y),
      |(1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))| ≤ BS := fun X hX => by
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
    refine mul_le_mul (one_div_le_one_div_of_le hY_pos hX.1) ?_ (abs_nonneg _) (by positivity)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]; refine mul_le_mul (vaughanCoeff_abs_le_divisors H n) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
    exact b19SawtoothStd_abs_le _
  have hbT : ∀ X ∈ Set.Icc Y (2 * Y),
      |(1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))| ≤ BT := fun X hX => by
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hX_pos)]
    refine mul_le_mul (one_div_le_one_div_of_le hY_pos hX.1) ?_ (abs_nonneg _) (one_div_nonneg.mpr hY_pos.le)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]; exact mul_le_mul (vaughanCoeff_abs_le_divisors H n) (b19SawtoothTrunc_abs_le L _) (abs_nonneg _) (Nat.cast_nonneg _)
  have hIL : IntervalIntegrable (fun X => (b19V_mid H Z₀ Z₁ X -
      (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) ^ 2) volume Y (2 * Y) :=
    hInt_bd _ (hmeas_V.sub hmeas_T) (BV + BT) fun X hX => (abs_sub _ _).trans (add_le_add (hbV X hX) (hbT X hX))
  have hIE₁ : IntervalIntegrable (fun X => E₁ X ^ 2) volume Y (2 * Y) :=
    hInt_bd E₁ (hmeas_V.sub hmeas_S) (BV + BS) fun X hX => (abs_sub _ _).trans (add_le_add (hbV X hX) (hbS X hX))
  have hIE₂ : IntervalIntegrable (fun X => E₂ X ^ 2) volume Y (2 * Y) := by
    have heq : E₂ = fun X => ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) -
        ((1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothTrunc L (X / (n : ℝ))) := by
      funext X; dsimp only [E₂]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    exact hInt_bd _ (hmeas_S.sub hmeas_T) (BS + BT) fun X hX => (abs_sub _ _).trans (add_le_add (hbS X hX) (hbT X hX))
  calc ∫ X in Y..(2 * Y), _
      ≤ ∫ X in Y..(2 * Y), 2 * (E₁ X ^ 2 + E₂ X ^ 2) :=
          intervalIntegral.integral_mono_on hY_le hIL ((hIE₁.add hIE₂).const_mul 2) fun X _ => by
            rw [hdecomp X]; nlinarith [sq_nonneg (E₁ X - E₂ X)]
    _ = 2 * (∫ X in Y..(2 * Y), E₁ X ^ 2) + 2 * (∫ X in Y..(2 * Y), E₂ X ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIE₁ hIE₂]; ring
    _ ≤ (2 * C₁ + 2 * C₂) * (1 + Real.log Y) ^ 2 := by linarith

/-- B19.23 (UNCONDITIONAL): Mid-sector common-channel diagonal energy
`(1 / Y) * ∑ ‖ratFreqCoeffMid‖² ≤ (1 / 12) * Y^(-1/4) * (1 + log Y)⁷`.
(Note: `B19.25` near-frequency cancellation and `B19.28` remain `STRICTLY OPEN`.) -/
theorem b19_common_channel_diag_le :
    ∃ C > 0, ∀ Y : ℝ, 4 ≤ Y →
      let H := dyadicCutoff Y
      let Z₀ := Y ^ ((2 : ℝ) / 3)
      let Z₁ := Y ^ ((3 : ℝ) / 4)
      let L := Nat.ceil (Y ^ ((1 : ℝ) / 2))
      (1 / Y) * ∑ p ∈ ratFreqSet Z₁ L, ‖ratFreqCoeffMid H Z₀ Z₁ L p.1 p.2‖ ^ 2 ≤
        C * Y ^ (-(1 : ℝ) / 4) * (1 + Real.log Y) ^ 7 := by
  refine ⟨1 / 12, by norm_num, fun Y hY => ?_⟩
  intro H Z₀ Z₁ L
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hZ₁_1 : 1 ≤ Z₁ := Real.one_le_rpow hY1 (by norm_num)
  have hZ₁_Y : Z₁ ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one Y)
  have hlogZ_nn : 0 ≤ 1 + Real.log Z₁ := by linarith [Real.log_nonneg hZ₁_1]
  have hlogZ_le : 1 + Real.log Z₁ ≤ 1 + Real.log Y := by linarith [Real.log_le_log (by linarith) hZ₁_Y]
  have hsum : ∑ p ∈ ratFreqSet Z₁ L, ‖ratFreqCoeffMid H Z₀ Z₁ L p.1 p.2‖ ^ 2 ≤
      (Z₁ / 12) * (1 + Real.log Z₁) ^ 7 := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_sq_ratFreqCoeff_bound_le hZ₁_1 L)
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha_f, hbI⟩
    exact pow_le_pow_left₀ (norm_nonneg _)
      (ratFreqCoeff_pred_norm_le H hZ₁_1 L (Finset.mem_filter.mp ha_f).2 (Finset.mem_Icc.mp hbI).1
        (fun m => Nat.floor Z₀ < m * p.2 ∧ m * p.1.natAbs ≤ L)) 2
  have hratio : Z₁ / Y = Y ^ (-(1 : ℝ) / 4) := by
    dsimp only [Z₁]
    rw [show Y ^ ((3 : ℝ) / 4) / Y = Y ^ ((3 : ℝ) / 4) / Y ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hY_pos]; norm_num
  calc (1 / Y) * ∑ p ∈ ratFreqSet Z₁ L, ‖ratFreqCoeffMid H Z₀ Z₁ L p.1 p.2‖ ^ 2
      ≤ (1 / Y) * ((Z₁ / 12) * (1 + Real.log Z₁) ^ 7) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 12) * (Z₁ / Y) * (1 + Real.log Z₁) ^ 7 := by ring
    _ ≤ (1 / 12) * Y ^ (-(1 : ℝ) / 4) * (1 + Real.log Y) ^ 7 := by
          rw [hratio]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogZ_nn hlogZ_le 7) (by positivity)

end CasuCasu.B19TwoThirdSectorClosure
