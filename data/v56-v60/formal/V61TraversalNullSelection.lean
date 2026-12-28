import Mathlib

/-!
# SSZ V61 — Six Pair-Null Directions & Uniqueness of Lorentz Form
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V61.PairNull

/-- Permutation-invariant 4-channel bilinear form `J_{a,b} = a I_4 + b 1 1ᵀ`. -/
def Jab (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then a + b else b

def pairVec (i j : Fin 4) : Fin 4 → ℝ :=
  fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)

/-- Any distinct channel pair `(e_i + e_j)` evaluates `J_{a,b}` to `2a + 4b`. -/
theorem pair_eval_eq_2a_plus_4b (a b : ℝ) (i j : Fin 4) (hij : i ≠ j) :
    dotProduct (pairVec i j) ((Jab a b).mulVec (pairVec i j)) = 2 * a + 4 * b := by
  fin_cases i <;> fin_cases j <;> simp_all [pairVec, Jab, dotProduct, Matrix.mulVec, Fin.sum_univ_four] <;> ring

/-- Unique Lorentz selection: vanishing on all 6 pairs iff `b = -a/2`,
    which yields eigenvalue `-a < 0` on `1` and `+a > 0` on `1⊥` for `a > 0`. -/
theorem pair_null_uniquely_selects_lorentz (a b : ℝ) (_ha : 0 < a) :
    (∀ i j : Fin 4, i ≠ j → dotProduct (pairVec i j) ((Jab a b).mulVec (pairVec i j)) = 0) ↔
      b = -a / 2 := by
  constructor
  · intro h
    have h01 := h 0 1 (by decide)
    rw [pair_eval_eq_2a_plus_4b a b 0 1 (by decide)] at h01
    linarith
  · intro hb i j hij
    rw [pair_eval_eq_2a_plus_4b a b i j hij, hb]
    ring

/-- All 6 Hadamard-transformed pair-null images `(1,±1,0,0), (1,0,±1,0), (1,0,0,±1)` are Minkowski-null. -/
theorem six_hadamard_pair_images_null :
    let mink (t x y z : ℝ) := -t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2
    mink 1 1 0 0 = 0 ∧ mink 1 (-1) 0 0 = 0 ∧
    mink 1 0 1 0 = 0 ∧ mink 1 0 (-1) 0 = 0 ∧
    mink 1 0 0 1 = 0 ∧ mink 1 0 0 (-1) = 0 := by
  dsimp only; norm_num

end SSZ.V61.PairNull
