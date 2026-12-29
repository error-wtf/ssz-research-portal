import Mathlib
import A11CoprimeReduction

/-!
# B15VaughanExact — Exact Finite Vaughan Möbius Identity & Pointwise Term Bounds

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `sorry`, zero extra axioms).

Proves:
1. `moebiusLow H` and `moebiusHigh H`: low/high truncation of `ArithmeticFunction.moebius`
   at cutoff `H`.
2. `moebius_eq_low_add_high`: `μ = moebiusLow H + moebiusHigh H`.
3. `moebius_vaughan_conv_id`: exact Dirichlet-convolution identity
   `μ = 2 • moebiusLow H - moebiusLow H * moebiusLow H * ζ + moebiusHigh H * moebiusHigh H * ζ`.
4. `elemT_eq_neg_vaughan_full`: exact finite Vaughan identity on `[1, H]²` with
   `H = ⌊√(eC * X)⌋₊` for `X ≥ 2`, wrapping `A11CoprimeReduction.elemT_eq_neg_full_vaughan_sum`.
5. `vaughan_single_term_abs_le`: `|vaughanTerm X (d, e)| ≤ 3 / (2 * X)` for `X > 0`, `1 ≤ d`,
   `1 ≤ e`, and corollary `vaughan_single_term_abs_le_three_div` (`≤ 3 / X`).
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B15VaughanExact

open CasuCasu.EnergyToA11 CasuCasu.A11CoprimeReduction
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge RH.A11.Dirichlet

/-- Low truncation of the Möbius function: `μ n` for `n ≤ H`, and `0` otherwise. -/
def moebiusLow (H : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ H then μ n else 0, by simp⟩

/-- High truncation of the Möbius function: `μ n` for `H < n`, and `0` otherwise. -/
def moebiusHigh (H : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if H < n then μ n else 0, by simp⟩

@[simp]
lemma moebiusLow_apply (H n : ℕ) : moebiusLow H n = if n ≤ H then μ n else 0 := rfl

@[simp]
lemma moebiusHigh_apply (H n : ℕ) : moebiusHigh H n = if H < n then μ n else 0 := rfl

/-- Exact additive splitting `μ = moebiusLow H + moebiusHigh H`. -/
theorem moebius_eq_low_add_high (H : ℕ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) = moebiusLow H + moebiusHigh H := by
  ext n
  simp only [ArithmeticFunction.add_apply, moebiusLow_apply, moebiusHigh_apply]
  by_cases h : n ≤ H
  · have hgt : ¬ H < n := by omega
    rw [ite_eq_left h, ite_eq_right hgt, add_zero]
  · have hgt : H < n := by omega
    rw [ite_eq_right h, ite_eq_left hgt, zero_add]

/-- Exact Vaughan Dirichlet-convolution identity:
`μ = 2 • μ_{≤H} - μ_{≤H} * μ_{≤H} * ζ + μ_{>H} * μ_{>H} * ζ`. -/
theorem moebius_vaughan_conv_id (H : ℕ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) =
      2 • moebiusLow H -
        moebiusLow H * moebiusLow H * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) +
        moebiusHigh H * moebiusHigh H * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  set m : ArithmeticFunction ℤ := ArithmeticFunction.moebius
  set L : ArithmeticFunction ℤ := moebiusLow H
  set G : ArithmeticFunction ℤ := moebiusHigh H
  set z : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hm_split : m = L + G := moebius_eq_low_add_high H
  have hG : G = m - L := eq_sub_of_add_eq' hm_split.symm
  have hmz : m * z = 1 := ArithmeticFunction.moebius_mul_coe_zeta
  have hsq : G * G * z = m - 2 • L + L * L * z := by
    rw [hG]
    calc (m - L) * (m - L) * z
        = m * z * m - (m * z * L + m * z * L) + L * L * z := by ring
      _ = 1 * m - (1 * L + 1 * L) + L * L * z := by rw [hmz]
      _ = m - 2 • L + L * L * z := by rw [one_mul, one_mul, two_nsmul]
  rw [hsq]
  abel

/-- Exact full finite Vaughan identity on `[1, H]²` with `H = ⌊√(eC * X)⌋₊` for `X ≥ 2`,
re-exporting `A11CoprimeReduction.elemT_eq_neg_full_vaughan_sum`. -/
theorem elemT_eq_neg_vaughan_full {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    elemT X = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x :=
  elemT_eq_neg_full_vaughan_sum hX

/-- Sharp pointwise upper bound on a single Vaughan term:
`|vaughanTerm X (d, e)| ≤ 3 / (2 * X)` for `X > 0` and `d, e ≥ 1`. -/
theorem vaughan_single_term_abs_le {X : ℝ} (hX : 0 < X) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    |vaughanTerm X (d, e)| ≤ 3 / (2 * X) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := mul_pos hd_pos he_pos
  have hmu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast this
  unfold vaughanTerm
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
  calc (|(μ d : ℝ)| * |(μ e : ℝ)|) / ((d : ℝ) * (e : ℝ)) * |elemKStar ((d : ℝ) * (e : ℝ) / X)|
      ≤ (1 / ((d : ℝ) * (e : ℝ))) * ((3 / 2) * ((d : ℝ) * (e : ℝ) / X)) :=
        mul_le_mul
          (div_le_div_of_nonneg_right
            (by nlinarith [hmu d, hmu e, abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)])
            hde_pos.le)
          (elemKStar_abs_le_three_halves_mul (div_pos hde_pos hX))
          (abs_nonneg _)
          (by positivity)
    _ = 3 / (2 * X) := by field_simp [hde_pos.ne', hX.ne']

/-- Coarse pointwise upper bound `|vaughanTerm X (d, e)| ≤ 3 / X` for `X > 0` and `d, e ≥ 1`. -/
theorem vaughan_single_term_abs_le_three_div {X : ℝ} (hX : 0 < X) {d e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    |vaughanTerm X (d, e)| ≤ 3 / X := by
  have h1 := vaughan_single_term_abs_le hX hd he
  have h2 : 3 / (2 * X) ≤ 3 / X :=
    div_le_div_of_nonneg_left (by norm_num) hX (by linarith)
  exact h1.trans h2

end CasuCasu.B15VaughanExact
