import Mathlib
/-!
# SSZ V45 — Canonical DOF Counting, EH+M1 Hamiltonian Obstruction, and Relational Time
Human research originators: Carmen Casu & Lino Casu.
-/
namespace SSZ.V45

/-- Regular canonical DOF count formula (in doubled phase-space count `2*Nq - 2*Nf - Ns`). -/
def dof2 (Nq Nfirst Nsecond : ℕ) : ℕ := 2 * Nq - 2 * Nfirst - Nsecond

theorem dof_counts :
    dof2 6 4 0 = 4 ∧ dof2 1 0 0 = 2 ∧ dof2 7 4 0 = 6 := by
  decide

/-- Hamiltonian constraint obstruction: adding ordinary Einstein-Hilbert for the auxiliary
metric cannot leave a nontrivial static flat-auxiliary M1 profile unchanged, because
`E_y = (1/8πG)(s + ℓ² e^{2y} s²) > 0` for every `s > 0`, whereas `³R̄ = 0, K̄_ij = 0`. -/
theorem eh_m1_hamiltonian_obstruction {G ℓ y s : ℝ} (hG : 0 < G) (hs : 0 < s) :
    0 < (s + ℓ ^ 2 * Real.exp (2 * y) * s ^ 2) / (8 * Real.pi * G) := by
  have ha : 0 ≤ ℓ ^ 2 * Real.exp (2 * y) * s ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)
  have hnum : 0 < s + ℓ ^ 2 * Real.exp (2 * y) * s ^ 2 := by linarith
  have hden : 0 < 8 * Real.pi * G := by have := Real.pi_pos; positivity
  exact div_pos hnum hden

/-- Normalization of a relational timelike unit normal `U_μ = -∂_μ τ / √(-ḡ^{αβ}∂_α τ ∂_β τ)`. -/
theorem relational_time_unit_norm {N2 : ℝ} (hN2 : 0 < N2) :
    (-N2) / (Real.sqrt N2) ^ 2 = -1 := by
  rw [Real.sq_sqrt hN2.le]
  field_simp [hN2.ne']

end SSZ.V45
