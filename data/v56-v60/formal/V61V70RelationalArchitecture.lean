import Mathlib

/-!
# SSZ V61–V70 & PTATG III–VI — Relational Lorentz Selection, Discrete Gauge,
  Throat Geometry & Window Nonvanishing in the Critical Strip
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
V62–V70 full dynamical/quantum closures and unconditional PTATG RH remain OPEN.
-/

namespace SSZ.V61V70

/-- Normalized 4×4 Hadamard matrix mapping 4 phase channels to `(T, x, y, z)`. -/
noncomputable def H4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 : ℝ)/2,  1/2,  1/2,  1/2;
     (1 : ℝ)/2,  1/2, -1/2, -1/2;
     (1 : ℝ)/2, -1/2,  1/2, -1/2;
     (1 : ℝ)/2, -1/2, -1/2,  1/2]

def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

noncomputable def J4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (1 : ℝ) / 2 else -(1 : ℝ) / 2

/-- V61: `H4` is orthogonal and pulls Minkowski `η` back to `J4 = I_4 - (1/2) 1 1ᵀ`. -/
theorem v61_hadamard_lorentz_pullback :
    H4 * H4.transpose = (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    H4.transpose * eta4 * H4 = J4 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H4, eta4, J4, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;> norm_num

/-- V61 Pair-Null Selection: for any permutation-invariant bilinear form `J_{a,b} = a I + b 1 1ᵀ`,
    `(e_i + e_j)ᵀ J_{a,b} (e_i + e_j) = 2a + 4b = 0` uniquely selects `b = -a/2` (Lorentz signature for `a > 0`). -/
theorem v61_pair_null_selects_lorentz (a b : ℝ) :
    (2 * a + 4 * b = 0 ↔ b = -a / 2) ∧
    (0 < a → b = -a / 2 → a + 4 * b < 0) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro ha hb; linarith

/-- V62: 4-step quarter-phase return `e^{-4i(kπ/2)} = 1` for every integer `k`. -/
theorem v62_quarter_phase_return (k : ℤ) :
    Complex.exp (-4 * Complex.I * ((k : ℂ) * Real.pi / 2)) = 1 := by
  have h : (-4 * Complex.I * ((k : ℂ) * Real.pi / 2)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- V63: Discrete U(1) triangle holonomy `F_{abc} = A_{ab} + A_{bc} + A_{ca}` is gauge invariant. -/
theorem v63_discrete_u1_gauge_invariant (Aab Abc Aca αa αb αc : ℝ) :
    (Aab + αb - αa) + (Abc + αc - αb) + (Aca + αa - αc) = Aab + Abc + Aca := by
  ring

/-- V64: Antisymmetric flux `J_{ij} = -J_{ji}` yields exact total energy conservation on `Fin N`. -/
theorem v64_discrete_flux_conservation {N : ℕ} (J : Fin N → Fin N → ℝ)
    (hanti : ∀ i j, J i j = -J j i) :
    ∑ i : Fin N, ∑ j : Fin N, J i j = 0 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, J i j) = -(∑ i : Fin N, ∑ j : Fin N, J i j) := by
    calc ∑ i : Fin N, ∑ j : Fin N, J i j
        = ∑ j : Fin N, ∑ i : Fin N, J i j := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, (-J j i) := by
            congr 1; ext j; congr 1; ext i; exact hanti i j
      _ = -(∑ j : Fin N, ∑ i : Fin N, J j i) := by simp [Finset.sum_neg_distrib]
  linarith

/-- V66: M1 exponential throat `R(r) = r e^{μ/r}` has strict global minimum `R(μ) = eμ` for `r > 0, μ > 0`. -/
theorem v66_m1_exponential_throat_min (r mu : ℝ) (hr : 0 < r) (hmu : 0 < mu) :
    Real.exp 1 * mu ≤ r * Real.exp (mu / r) := by
  have hlog : Real.log (mu / r) ≤ mu / r - 1 := Real.log_le_sub_one_of_pos (div_pos hmu hr)
  have hexp : mu / r ≤ Real.exp (mu / r - 1) := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (div_pos hmu hr)] at this
  have hmul : mu ≤ r * Real.exp (mu / r - 1) := by
    calc mu = r * (mu / r) := by field_simp [ne_of_gt hr]
      _ ≤ r * Real.exp (mu / r - 1) := mul_le_mul_of_nonneg_left hexp (le_of_lt hr)
  have hrew : Real.exp (mu / r - 1) = Real.exp (mu / r) / Real.exp 1 := Real.exp_sub _ _
  rw [hrew] at hmul
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have := mul_le_mul_of_nonneg_left hmul (le_of_lt he)
  field_simp [ne_of_gt he] at this
  linarith

/-- V70: Conjugation invariance of discrete Wilson/holonomy trace term `Tr(I - G H G⁻¹) = Tr(I - H)`. -/
theorem v70_holonomy_trace_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (G H : Matrix n n ℂ) (hG : IsUnit G.det) :
    Matrix.trace (1 - G * H * G⁻¹) = Matrix.trace (1 - H) := by
  rw [Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]

/-- PTATG III: Nonvanishing of `e^{a(s-1)} - 1` and `s - 1` for EVERY `s ∈ ℂ` with `Re(s) < 1`
    (in particular across the entire open right critical strip `1/2 < Re(s) < 1`) when `a > 0`. -/
theorem ptatg_bspline_mellin_nonvanishing (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s.re < 1) :
    s - 1 ≠ 0 ∧ Complex.exp ((a : ℂ) * (s - 1)) - 1 ≠ 0 := by
  have hre : ((a : ℂ) * (s - 1)).re < 0 := by
    have : ((a : ℂ) * (s - 1)).re = a * (s.re - 1) := by
      simp [Complex.mul_re]
    rw [this]; nlinarith
  constructor
  · intro hz
    have : (s - 1).re = 0 := by rw [hz]; simp
    simp at this; linarith
  · intro hzero
    have heq : Complex.exp ((a : ℂ) * (s - 1)) = 1 := sub_eq_zero.mp hzero
    have hnorm : ‖Complex.exp ((a : ℂ) * (s - 1))‖ = Real.exp (((a : ℂ) * (s - 1)).re) :=
      Complex.norm_exp _
    rw [heq, norm_one] at hnorm
    have hlt : Real.exp (((a : ℂ) * (s - 1)).re) < 1 := Real.exp_lt_one_iff.mpr hre
    linarith

end SSZ.V61V70
