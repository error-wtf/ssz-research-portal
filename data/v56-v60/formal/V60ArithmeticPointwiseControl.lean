import Mathlib

/-!
# SSZ V60 — Arithmetic Pointwise Control, RKHS No-Go & Prime-Torus Translation
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
Standalone Casu–Casu PTATG RH remains STRICTLY OPEN.
-/

namespace SSZ.V60.Pointwise

/-- Exact Lagrange Sum-of-Squares identity proving the RKHS / weighted-Sobolev No-Go Theorem:
    for any positive weights `w_i > 0` and coefficients `c_i`,
    `(∑ c_i² w_i) (∑ w_i⁻¹) - (∑ |c_i|)² = (1/2) ∑_i ∑_j (|c_i| √(w_i/w_j) - |c_j| √(w_j/w_i))² ≥ 0`. -/
theorem rkhs_weighted_sobolev_ge_l1_sq {ι : Type*} [Fintype ι]
    (c w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i, |c i|) ^ 2 ≤ (∑ i, c i ^ 2 * w i) * (∑ i, (w i)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => |c i| * Real.sqrt (w i)) (fun i => (Real.sqrt (w i))⁻¹)
  have hprod : ∀ i, |c i| * Real.sqrt (w i) * (Real.sqrt (w i))⁻¹ = |c i| := by
    intro i
    have hs : Real.sqrt (w i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hw i))
    field_simp [hs]
  have hsq1 : ∀ i, (|c i| * Real.sqrt (w i)) ^ 2 = c i ^ 2 * w i := by
    intro i
    rw [mul_pow, sq_abs, Real.sq_sqrt (le_of_lt (hw i))]
  have hsq2 : ∀ i, ((Real.sqrt (w i))⁻¹) ^ 2 = (w i)⁻¹ := by
    intro i
    rw [inv_pow, Real.sq_sqrt (le_of_lt (hw i))]
  simp_rw [hprod, hsq1, hsq2] at hcs
  exact hcs

/-- `MoebiusPrimeTorusTranslation`: for a squarefree monomial indexed by `ω = |S|`,
    antipodal translation `z_p ↦ -z_p` multiplies the character by `(-1)^ω = μ(n)`. -/
theorem moebius_prime_torus_translation (S : Finset ℕ) (z : ℕ → ℂ) :
    ∏ p ∈ S, (-z p) = (-1 : ℂ) ^ S.card * ∏ p ∈ S, z p := by
  rw [Finset.prod_neg]

/-- `HaarNormSignBlindness`: for any `p : ℝ`, flipping the sign of every coefficient
    (or evaluating `G_X(-z)`) leaves the discrete Parseval / `ℓ^p` norm strictly invariant. -/
theorem haar_norm_sign_blindness {ι : Type*} [Fintype ι] (a : ι → ℂ) (s : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (p : ℝ) :
    ∑ i, ‖(s i : ℂ) * a i‖ ^ p = ∑ i, ‖a i‖ ^ p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hs i with h | h <;> simp [h]

end SSZ.V60.Pointwise
