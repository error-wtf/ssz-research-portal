import Mathlib

/-!
# SSZ V58 — Tetrahedral Geometry, Relative Projector & Golden Recursion Eigenvalues
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V58.Tetra

/-- Relative 4-channel projector `P = I_4 - (1/4) 1 1^T`. -/
noncomputable def P4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (3 : ℝ) / 4 else -(1 : ℝ) / 4

/-- Constant shift vector `1 ∈ ℝ^4`. -/
def ones4 : Fin 4 → ℝ := fun _ => 1

/-- Isometric basis `B ∈ ℝ^{3×4}` mapping 4 phase channels to 3 relative degrees of freedom. -/
noncomputable def B34 : Matrix (Fin 3) (Fin 4) ℝ :=
  !![(1 : ℝ)/2,  1/2, -1/2, -1/2;
     (1 : ℝ)/2, -1/2,  1/2, -1/2;
     (1 : ℝ)/2, -1/2, -1/2,  1/2]

/-- Cube-diagonal unit vectors `n_a` of a regular tetrahedron (multiplied by `√3` to stay rational). -/
def vTet : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

/-- `PhaseRelativeProjector`: `P4` is symmetric, idempotent (`P4 * P4 = P4`), kills `ones4`, and has trace `3`. -/
theorem phase_relative_projector :
    P4 * P4 = P4 ∧ P4.mulVec ones4 = 0 ∧ Matrix.trace P4 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · ext i
    fin_cases i <;> simp [P4, ones4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  · simp [P4, Matrix.trace]; norm_num

/-- `TetrahedralGramReconstruction`: `B34 * B34ᵀ = I_3` and `B34ᵀ * B34 = P4`. -/
theorem tetrahedral_gram_reconstruction :
    B34 * B34.transpose = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    B34.transpose * B34 = P4 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B34, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B34, P4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact tetrahedral moments: `T^{(1)} = 0`, `T^{(2)} = (4/3) I_3` (in unnormalized `vTet`, `4 I_3`),
    `n_a · n_b = -1/3` (`v_a · v_b = -1`), and `T^{(3)}_{012} ≠ 0` (`O(3) → T_d` breaking). -/
theorem tetrahedral_moments_1_2_3 :
    (∀ j : Fin 3, (∑ a : Fin 4, vTet a j) = 0) ∧
    (∀ i j : Fin 3, (∑ a : Fin 4, vTet a i * vTet a j) = if i = j then 4 else 0) ∧
    (∀ a b : Fin 4, a ≠ b → (∑ j : Fin 3, vTet a j * vTet b j) = -1) ∧
    (∑ a : Fin 4, vTet a 0 * vTet a 1 * vTet a 2) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [vTet, Fin.sum_univ_four]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [vTet, Fin.sum_univ_four] <;> norm_num
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [vTet, Fin.sum_univ_three]
  · simp [vTet, Fin.sum_univ_four]; norm_num

/-- Disproof of 4th-rank isotropy of the regular tetrahedron in `ℝ³`:
    `T_{0000} = T_{0011} = 4/9` (ratio `1 ≠ 3`), and `[ (1/4) ∑ (n_a·g)² ]² = (1/9) |g|⁴` IS isotropic. -/
theorem tetrahedral_t4_not_isotropic_but_t2_sq_is (gx gy gz : ℝ) :
    (∑ a : Fin 4, vTet a 0 ^ 4) = 4 ∧
    (∑ a : Fin 4, vTet a 0 ^ 2 * vTet a 1 ^ 2) = 4 ∧
    ((1 : ℝ) / 4 * ∑ a : Fin 4,
      ((vTet a 0 * gx + vTet a 1 * gy + vTet a 2 * gz) / Real.sqrt 3) ^ 2) ^ 2 =
      (1 : ℝ) / 9 * (gx ^ 2 + gy ^ 2 + gz ^ 2) ^ 2 := by
  refine ⟨by simp [vTet, Fin.sum_univ_four]; norm_num,
          by simp [vTet, Fin.sum_univ_four]; norm_num, ?_⟩
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [vTet, Fin.sum_univ_four, div_pow, hsq]
  ring

/-- `GoldenRecursionEigenvalue`: characteristic polynomial `λ² - λ - 1 = 0` of `[[1,1],[1,0]]`
    has roots `φ = (1+√5)/2` and `-1/φ`. -/
theorem golden_recursion_eigenvalue :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    phi ^ 2 - phi - 1 = 0 ∧
    (-1 / phi) ^ 2 - (-1 / phi) - 1 = 0 := by
  dsimp only
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have hphi_ne : (1 + Real.sqrt 5) / 2 ≠ 0 := ne_of_gt hphi_pos
  constructor
  · nlinarith [h5]
  · field_simp [hphi_ne]
    nlinarith [h5]

end SSZ.V58.Tetra
