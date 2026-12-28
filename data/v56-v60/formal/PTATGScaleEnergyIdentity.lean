import Mathlib

/-!
# PTATG — Exact Finite Arithmetic Scale-Energy Diagonal / Off-Diagonal Decomposition
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.ScaleEnergy

/-- Exact finite expansion `E = D + O` for any symmetric kernel `K(i,j) = K(j,i)`
    and weighted Möbius vector `a : Fin N → ℝ`. -/
theorem exact_diag_offdiag_split {N : ℕ} (a : Fin N → ℝ) (K : Fin N → Fin N → ℝ)
    (_hK : ∀ i j, K i j = K j i) :
    (∑ i : Fin N, ∑ j : Fin N, a i * a j * K i j) =
      (∑ i : Fin N, a i ^ 2 * K i i) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), a i * a j * K i j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => i = j)
    (fun j => a i * a j * K i j)
  have hdiag : (∑ j ∈ Finset.univ.filter (fun j : Fin N => i = j), a i * a j * K i j) =
      a i ^ 2 * K i i := by
    have : Finset.univ.filter (fun j : Fin N => i = j) = {i} := by
      ext j; simp [eq_comm]
    rw [this, Finset.sum_singleton]; ring
  rw [← h, hdiag]

/-- Nonnegativity of any finite autocorrelation energy `∑_t (∑_i a_i V_{i,t})^2 ≥ 0`. -/
theorem finite_scale_energy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (V : ι → κ → ℝ) :
    0 ≤ ∑ t : κ, (∑ i : ι, a i * V i t) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- One-sided upper bound suffices: if `D ≤ C_D` and `O ≤ C_O`, then `E = D + O ≤ C_D + C_O`. -/
theorem one_sided_offdiag_suffices (D O C_D C_O : ℝ) (hD : D ≤ C_D) (hO : O ≤ C_O) :
    D + O ≤ C_D + C_O :=
  add_le_add hD hO

end PTATG.ScaleEnergy
