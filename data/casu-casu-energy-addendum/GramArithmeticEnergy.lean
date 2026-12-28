import Mathlib
import CasuCasuEnergyCore

/-!
# GramArithmeticEnergy — Exact Gram Realization, Determinant, Haar Average & Short Rational Directions
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms).

Implements §4 of `FORMALIZATION.md`:
- Bochner-integral Gram realization `f_n(x) = √2 · x^(-3/2) · 1_{[n,∞)}(x)` with
  `∫_{0}^{∞} f_n(x) f_m(x) dx = 1 / max(n, m)²`
- Exact determinant formula `det G = n_k⁻² ∏_{j<k} (n_j⁻² - n_{j+1}⁻²)` and strict positive definiteness
- Exact finite Haar phase average on `(Fin r → AddCircle 1)` (character orthogonality)
- Rational direction cross-energy factorization & unconditional bound
  `∑_{1 ≤ a < b ≤ Q} |rationalDirCoeff H B a b| ≤ 2 * Q / H` for `Q ≤ H`
-/

open scoped BigOperators
open Finset Real MeasureTheory Set
set_option autoImplicit false

namespace CasuCasu.GramArithmeticEnergy

open CasuCasu.EnergyCore

/-- Gram basis function `f_n(x) = √2 · x^(-3/2) · 1_{[n, ∞)}(x)`. -/
noncomputable def gramFun (n : ℕ) (x : ℝ) : ℝ :=
  if (n : ℝ) ≤ x then Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) else 0

/-- Exact `L²` inner product `∫_{x > 0} f_n(x) f_m(x) dx = 1 / max(n, m)²` for `n, m ≥ 1`. -/
theorem integral_gramFun_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ x in Ioi (0 : ℝ), gramFun n x * gramFun m x = 1 / ((max n m : ℕ) : ℝ) ^ 2 := by
  have _ := hm
  let M : ℕ := max n m
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_max_of_le_left hn
    exact_mod_cast this
  have hprod : ∀ x ∈ Ioi (0 : ℝ), gramFun n x * gramFun m x =
      Set.indicator (Ici (M : ℝ)) (fun t : ℝ => 2 * t ^ (-(3 : ℝ))) x := by
    intro x hx
    unfold gramFun
    simp only [Set.indicator_apply, Set.mem_Ici]
    have hiff : ((n : ℝ) ≤ x ∧ (m : ℝ) ≤ x) ↔ (M : ℝ) ≤ x := by
      simp [M, Nat.cast_max]
    by_cases hM : (M : ℝ) ≤ x
    · have ⟨h1, h2⟩ := hiff.mpr hM
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hM]
      have hx0 : 0 < x := hx
      calc
        Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) * (Real.sqrt 2 * x ^ (-(3 : ℝ) / 2))
            = (Real.sqrt 2 * Real.sqrt 2) * (x ^ (-(3 : ℝ) / 2) * x ^ (-(3 : ℝ) / 2)) := by ring
        _ = 2 * x ^ (-(3 : ℝ) / 2 + -(3 : ℝ) / 2) := by
            rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add hx0]
        _ = 2 * x ^ (-(3 : ℝ)) := by norm_num
    · have : ¬((n : ℝ) ≤ x ∧ (m : ℝ) ≤ x) := fun h => hM (hiff.mp h)
      rw [ite_eq_right hM]
      by_cases h1 : (n : ℝ) ≤ x
      · have h2 : ¬((m : ℝ) ≤ x) := fun h => this ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hprod]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hinter : Ioi (0 : ℝ) ∩ Ici (M : ℝ) = Ici (M : ℝ) :=
    Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le hM_pos hx)
  rw [hinter, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [MeasureTheory.integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hM_pos]
  have hpow : (M : ℝ) ^ (-(3 : ℝ) + 1) = 1 / ((M : ℝ) ^ 2) := by
    rw [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hM_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [hpow]
  simp only [M, Nat.cast_max]
  norm_num
  ring

/-- Exact max-kernel Gram matrix `G_{i,j} = 1 / max(n_i, n_j)²`. -/
noncomputable def maxGramMatrix {k : ℕ} (n : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => 1 / ((max (n i) (n j) : ℕ) : ℝ) ^ 2

/-- Unit upper-triangular difference matrix `U`: `U_{i,i} = 1`, `U_{i,i+1} = -1`, else `0`. -/
def diffUpper {k : ℕ} : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    if i = j then 1
    else if i.val + 1 = j.val then -1
    else 0

theorem diffUpper_upperTriangular {k : ℕ} : (diffUpper (k := k)).BlockTriangular id := by
  intro i j hij
  unfold diffUpper
  have hne : i ≠ j := ne_of_gt hij
  have hns : ¬(i.val + 1 = j.val) := by
    have : j.val < i.val := hij; omega
  simp [hne, hns]

theorem det_diffUpper {k : ℕ} : (diffUpper (k := k)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular diffUpper_upperTriangular]
  apply Finset.prod_eq_one
  intro i _
  simp [diffUpper]

/-- Orthogonalized diagonal weights `w_j = n_j⁻² - n_{j+1}⁻²` for `j < k-1`, and `w_{k-1} = n_{k-1}⁻²`. -/
noncomputable def gramDiagWeight {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then
    1 / ((n i : ℝ) ^ 2) - 1 / ((n ⟨i.val + 1, h⟩ : ℝ) ^ 2)
  else
    1 / ((n i : ℝ) ^ 2)

/-- Exact congruence `U * G * Uᵀ = diagonal (gramDiagWeight n)` for monotone `n`. -/
theorem diffUpper_mul_maxGram_mul_transpose {k : ℕ} (n : Fin k → ℕ) (hmono : Monotone n) :
    diffUpper (k := k) * maxGramMatrix n * (diffUpper (k := k)).transpose =
      Matrix.diagonal (gramDiagWeight n) := by
  let M : Matrix (Fin k) (Fin k) ℝ := diffUpper (k := k) * maxGramMatrix n
  change M * (diffUpper (k := k)).transpose = Matrix.diagonal (gramDiagWeight n)
  ext i j
  have hUG : ∀ r c : Fin k,
      M r c =
        if hr : r.val + 1 < k then
          maxGramMatrix n r c - maxGramMatrix n ⟨r.val + 1, hr⟩ c
        else
          maxGramMatrix n r c := by
    intro r c
    change (diffUpper (k := k) * maxGramMatrix n) r c = _
    rw [Matrix.mul_apply]
    by_cases hr : r.val + 1 < k
    · rw [dite_eq_left hr]
      have hsub : ∀ l : Fin k, l ≠ r → l ≠ ⟨r.val + 1, hr⟩ →
          diffUpper r l * maxGramMatrix n l c = 0 := by
        intro l hl1 hl2
        unfold diffUpper
        have h1 : r ≠ l := hl1.symm
        have h2 : ¬(r.val + 1 = l.val) := fun heq => hl2 (Fin.ext heq.symm)
        simp [h1, h2]
      have hne : r ≠ ⟨r.val + 1, hr⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [← Finset.sum_subset (s₁ := {r, ⟨r.val + 1, hr⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        unfold diffUpper
        simp [hne]; ring
      · intro l _ hl
        have h1 : l ≠ r := fun h => hl (by simp [h])
        have h2 : l ≠ ⟨r.val + 1, hr⟩ := fun h => hl (by simp [h])
        exact hsub l h1 h2
    · rw [dite_eq_right hr]
      rw [Finset.sum_eq_single r]
      · simp [diffUpper]
      · intro l _ hl
        unfold diffUpper
        have h2 : ¬(r.val + 1 = l.val) := by have := l.isLt; omega
        simp [hl.symm, h2]
      · intro h; exfalso; exact h (Finset.mem_univ r)
  rw [Matrix.mul_apply]
  have hrow : ∀ c : Fin k,
      M i c * diffUpper j c =
        if hc : j.val + 1 < k then
          if c = j then M i j
          else if c = ⟨j.val + 1, hc⟩ then -(M i ⟨j.val + 1, hc⟩)
          else 0
        else if c = j then M i j else 0 := by
    intro c
    by_cases hj : j.val + 1 < k
    · rw [dite_eq_left hj]
      by_cases h1 : c = j
      · subst h1; simp [diffUpper]
      · by_cases h2 : c = ⟨j.val + 1, hj⟩
        · subst h2
          have hne : j ≠ ⟨j.val + 1, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [diffUpper, hne, hne.symm]
        · unfold diffUpper
          have h3 : ¬(j.val + 1 = c.val) := fun heq => h2 (Fin.ext heq.symm)
          simp [h1, h2, Ne.symm h1, h3]
    · rw [dite_eq_right hj]
      by_cases h1 : c = j
      · subst h1; simp [diffUpper]
      · unfold diffUpper
        have h3 : ¬(j.val + 1 = c.val) := by have := c.isLt; omega
        simp [h1, Ne.symm h1, h3]
  simp only [Matrix.transpose_apply]
  by_cases hj : j.val + 1 < k
  · have hne : j ≠ ⟨j.val + 1, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hsum : (∑ c : Fin k, M i c * diffUpper j c) = M i j - M i ⟨j.val + 1, hj⟩ := by
      rw [← Finset.sum_subset (s₁ := {j, ⟨j.val + 1, hj⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne, hrow j, hrow ⟨j.val + 1, hj⟩]
        simp [hj, hne.symm, sub_eq_add_neg]
      · intro c _ hc
        rw [hrow c, dite_eq_left hj]
        have h1 : c ≠ j := fun h => hc (by simp [h])
        have h2 : c ≠ ⟨j.val + 1, hj⟩ := fun h => hc (by simp [h])
        simp [h1, h2]
    rw [hsum, hUG i j, hUG i ⟨j.val + 1, hj⟩]
    by_cases hi : i.val + 1 < k
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, gramDiagWeight, dite_eq_left hi, maxGramMatrix]
        have hle : n i ≤ n ⟨i.val + 1, hi⟩ := hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
        simp only [max_eq_right hle, max_self]
        rw [max_eq_left hle]; ring
      · rw [Matrix.diagonal_apply_ne _ hij]
        unfold maxGramMatrix
        rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with hlt | hgt
        · have h1 : (⟨i.val + 1, hi⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr (by omega)
          have h2 : i ≤ j := Fin.mk_le_mk.mpr (by omega)
          have h3 : (⟨i.val + 1, hi⟩ : Fin k) ≤ ⟨j.val + 1, hj⟩ := Fin.mk_le_mk.mpr (by omega)
          have h4 : i ≤ ⟨j.val + 1, hj⟩ := Fin.mk_le_mk.mpr (by omega)
          simp [max_eq_right (hmono h1), max_eq_right (hmono h2),
                max_eq_right (hmono h3), max_eq_right (hmono h4)]
        · have h1 : (⟨j.val + 1, hj⟩ : Fin k) ≤ i := Fin.mk_le_mk.mpr (by omega)
          have h2 : j ≤ i := Fin.mk_le_mk.mpr (by omega)
          have h3 : (⟨j.val + 1, hj⟩ : Fin k) ≤ ⟨i.val + 1, hi⟩ := Fin.mk_le_mk.mpr (by omega)
          have h4 : j ≤ ⟨i.val + 1, hi⟩ := Fin.mk_le_mk.mpr (by omega)
          simp [max_eq_left (hmono h1), max_eq_left (hmono h2),
                max_eq_left (hmono h3), max_eq_left (hmono h4)]
    · rw [dite_eq_right hi, dite_eq_right hi]
      have hij : i ≠ j := fun h => by subst h; exact hi hj
      rw [Matrix.diagonal_apply_ne _ hij]
      unfold maxGramMatrix
      have h1 : (⟨j.val + 1, hj⟩ : Fin k) ≤ i := Fin.mk_le_mk.mpr (by have := i.isLt; omega)
      have h2 : j ≤ i := Fin.mk_le_mk.mpr (by omega)
      simp [max_eq_left (hmono h1), max_eq_left (hmono h2)]
  · have hsum : (∑ c : Fin k, M i c * diffUpper j c) = M i j := by
      rw [Finset.sum_eq_single j]
      · rw [hrow j, dite_eq_right hj]; simp
      · intro c _ hc; rw [hrow c, dite_eq_right hj]; simp [hc]
      · intro h; exfalso; exact h (Finset.mem_univ j)
    rw [hsum, hUG i j]
    by_cases hi : i.val + 1 < k
    · rw [dite_eq_left hi]
      have hij : i ≠ j := fun h => by subst h; exact hj hi
      rw [Matrix.diagonal_apply_ne _ hij]
      unfold maxGramMatrix
      have h1 : (⟨i.val + 1, hi⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr (by have := j.isLt; omega)
      have h2 : i ≤ j := Fin.mk_le_mk.mpr (by omega)
      simp [max_eq_right (hmono h1), max_eq_right (hmono h2)]
    · rw [dite_eq_right hi]
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      subst hij
      simp [Matrix.diagonal_apply_eq, gramDiagWeight, dite_eq_right hi, maxGramMatrix]

/-- Exact determinant formula `det G = ∏_i gramDiagWeight n i`. -/
theorem det_maxGramMatrix_eq_prod {k : ℕ} (n : Fin k → ℕ) (hmono : Monotone n) :
    (maxGramMatrix n).det = ∏ i : Fin k, gramDiagWeight n i := by
  have h := congrArg Matrix.det (diffUpper_mul_maxGram_mul_transpose n hmono)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_diffUpper, Matrix.det_diagonal] at h
  simpa using h

/-- Strict positive definiteness (`0 < det G`) for strictly increasing positive indices. -/
theorem det_maxGramMatrix_pos {k : ℕ} (n : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ n i) (hstrict : StrictMono n) :
    0 < (maxGramMatrix n).det := by
  rw [det_maxGramMatrix_eq_prod n hstrict.monotone]
  apply Finset.prod_pos
  intro i _
  unfold gramDiagWeight
  by_cases hi : i.val + 1 < k
  · rw [dite_eq_left hi, sub_pos]
    have hlt : n i < n ⟨i.val + 1, hi⟩ := hstrict (by show i.val < i.val + 1; omega)
    have hp : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast hpos i
    have hltR : (n i : ℝ) < (n ⟨i.val + 1, hi⟩ : ℝ) := by exact_mod_cast hlt
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · rw [dite_eq_right hi]
    have hp : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast hpos i
    positivity

/-- Tail integral bound `∑_{g ∈ Ioc k0 M} 1/g² ≤ 2/t` for `1 ≤ t` and `t < k0 + 1`. -/
theorem sum_inv_sq_Ioc_le {t : ℝ} (ht : 1 ≤ t) (M : ℕ) :
    (∑ g ∈ Finset.Ioc ⌊t⌋₊ M, (1 : ℝ) / (g : ℝ) ^ 2) ≤ 2 / t := by
  set k0 : ℕ := ⌊t⌋₊
  have hk0_pos : 1 ≤ k0 := Nat.le_floor (by exact_mod_cast ht)
  have ht_lt : t < (k0 : ℝ) + 1 := Nat.lt_floor_add_one t
  -- Telescoping: for g ≥ 2, 1/g² ≤ 1/(g-1) - 1/g
  have htel : ∀ g ∈ Finset.Ioc k0 M, (1 : ℝ) / (g : ℝ) ^ 2 ≤
      1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ) := by
    intro g hg
    have hg2 : 2 ≤ g := by have := (Finset.mem_Ioc.mp hg).1; omega
    have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hsub : (g : ℝ) - ((g - 1 : ℕ) : ℝ) = 1 := by
      have : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ g)
      linarith
    rw [div_sub_div _ _ hg1_pos.ne' hg_pos.ne', one_mul, mul_one, hsub]
    apply one_div_le_one_div_of_le (mul_pos hg1_pos hg_pos)
    have : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
    nlinarith
  have hsum_tel : ∀ m : ℕ, k0 ≤ m →
      (∑ g ∈ Finset.Ioc k0 m, (1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ))) = 1 / (k0 : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsub : Finset.Ioc k0 (m + 1) = insert (m + 1) (Finset.Ioc k0 m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp [Finset.mem_Ioc]), ih]
      simp only [Nat.add_sub_cancel]; ring
  by_cases hM : k0 ≤ M
  · calc (∑ g ∈ Finset.Ioc k0 M, (1 : ℝ) / (g : ℝ) ^ 2)
        ≤ ∑ g ∈ Finset.Ioc k0 M, (1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ)) := Finset.sum_le_sum htel
      _ = 1 / (k0 : ℝ) - 1 / (M : ℝ) := hsum_tel M hM
      _ ≤ 1 / (k0 : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
      _ ≤ 2 / t := by
          have hk0R : (1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_pos
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
  · have : Finset.Ioc k0 M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

/-- Rational-direction coefficient `C_{H,B}(a,b) = (2 μ(a) μ(b) / b²) ∑_{H/a < g ≤ B/b, gcd(g,ab)=1} μ(g)²/g²`. -/
noncomputable def rationalDirCoeff (H B a b : ℕ) : ℝ :=
  (2 * ((ArithmeticFunction.moebius a : ℤ) : ℝ) * ((ArithmeticFunction.moebius b : ℤ) : ℝ) / ((b : ℝ) ^ 2)) *
    ∑ g ∈ (Finset.Ioc (H / a) (B / b)).filter (fun g => Nat.Coprime g (a * b)),
      (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2)

/-- Unconditional bound `∑_{b=1..Q} ∑_{a=1..b-1} |C_{H,B}(a,b)| ≤ 2 * Q / H` for `1 ≤ Q ≤ H`. -/
theorem short_rational_directions_bound (H B Q : ℕ) (hH : 1 ≤ H) (hQH : Q ≤ H) :
    (∑ b ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.Ico 1 b, |rationalDirCoeff H B a b|) ≤ 2 * (Q : ℝ) / (H : ℝ) := by
  have hmu_abs : ∀ n : ℕ, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    intro n
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast h
  have hterm : ∀ b ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Ico 1 b,
      |rationalDirCoeff H B a b| ≤ 4 * (a : ℝ) / ((H : ℝ) * (b : ℝ) ^ 2) := by
    intro b hb a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have hab : a < b := (Finset.mem_Ico.mp ha).2
    have hbQ : b ≤ Q := (Finset.mem_Icc.mp hb).2
    have haH : a ≤ H := by omega
    have hsum_nn : 0 ≤ ∑ g ∈ (Finset.Ioc (H / a) (B / b)).filter (fun g => Nat.Coprime g (a * b)),
        (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2) :=
      Finset.sum_nonneg fun g _ => by positivity
    have hsum_le : (∑ g ∈ (Finset.Ioc (H / a) (B / b)).filter (fun g => Nat.Coprime g (a * b)),
        (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2)) ≤ 2 * (a : ℝ) / (H : ℝ) := by
      have h1 : (∑ g ∈ (Finset.Ioc (H / a) (B / b)).filter (fun g => Nat.Coprime g (a * b)),
          (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2)) ≤
          ∑ g ∈ Finset.Ioc (H / a) (B / b), (1 : ℝ) / (g : ℝ) ^ 2 := by
        calc _ ≤ ∑ g ∈ Finset.Ioc (H / a) (B / b),
              (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ ≤ ∑ g ∈ Finset.Ioc (H / a) (B / b), (1 : ℝ) / (g : ℝ) ^ 2 := by
              apply Finset.sum_le_sum; intro g _
              have hsq : (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) ≤ 1 := by
                have := hmu_abs g; nlinarith [abs_nonneg ((ArithmeticFunction.moebius g : ℤ) : ℝ),
                  sq_abs ((ArithmeticFunction.moebius g : ℤ) : ℝ)]
              exact div_le_div_of_nonneg_right hsq (by positivity)
      have ht : 1 ≤ (H : ℝ) / (a : ℝ) := by
        rw [one_le_div (by exact_mod_cast ha1)]; exact_mod_cast haH
      have hfl : ⌊(H : ℝ) / (a : ℝ)⌋₊ = H / a := Nat.floor_div_eq_div H a
      have h2 := sum_inv_sq_Ioc_le ht (B / b)
      rw [hfl] at h2
      calc _ ≤ 2 / ((H : ℝ) / (a : ℝ)) := h1.trans h2
        _ = 2 * (a : ℝ) / (H : ℝ) := by field_simp
    unfold rationalDirCoeff
    rw [abs_mul, abs_of_nonneg hsum_nn, abs_div, abs_of_nonneg (sq_nonneg (b : ℝ)),
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hnum : 2 * |((ArithmeticFunction.moebius a : ℤ) : ℝ)| *
        |((ArithmeticFunction.moebius b : ℤ) : ℝ)| ≤ 2 := by
      have ha' := hmu_abs a; have hb' := hmu_abs b
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius a : ℤ) : ℝ),
                 abs_nonneg ((ArithmeticFunction.moebius b : ℤ) : ℝ)]
    calc 2 * |((ArithmeticFunction.moebius a : ℤ) : ℝ)| *
          |((ArithmeticFunction.moebius b : ℤ) : ℝ)| / (b : ℝ) ^ 2 *
          (∑ g ∈ (Finset.Ioc (H / a) (B / b)).filter (fun g => Nat.Coprime g (a * b)),
            (((ArithmeticFunction.moebius g : ℤ) : ℝ) ^ 2) / ((g : ℝ) ^ 2))
        ≤ (2 / (b : ℝ) ^ 2) * (2 * (a : ℝ) / (H : ℝ)) := by
            apply mul_le_mul (div_le_div_of_nonneg_right hnum (sq_nonneg _)) hsum_le hsum_nn (by positivity)
      _ = 4 * (a : ℝ) / ((H : ℝ) * (b : ℝ) ^ 2) := by ring
  have hinner : ∀ b ∈ Finset.Icc 1 Q,
      (∑ a ∈ Finset.Ico 1 b, 4 * (a : ℝ) / ((H : ℝ) * (b : ℝ) ^ 2)) ≤ 2 / (H : ℝ) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hsum_nat : 2 * ∑ a ∈ Finset.Ico 1 b, a = b * (b - 1) := by
      have h1 : Finset.Ico 1 b = (Finset.range b).erase 0 := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
      have h2 : ∑ a ∈ (Finset.range b).erase 0, a = ∑ a ∈ Finset.range b, a := by
        have := Finset.add_sum_erase (Finset.range b) (fun a : ℕ => a) (Finset.mem_range.mpr (by omega : 0 < b))
        linarith
      rw [h1, h2, mul_comm, Finset.sum_range_id_mul_two]
    have hsum_r : (∑ a ∈ Finset.Ico 1 b, (a : ℝ)) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
      have : (2 : ℝ) * ∑ a ∈ Finset.Ico 1 b, (a : ℝ) = (b : ℝ) * ((b : ℝ) - 1) := by
        have h := congrArg (fun k : ℕ => (k : ℝ)) hsum_nat
        push_cast [Nat.cast_sub hb1] at h
        exact h
      linarith
    calc (∑ a ∈ Finset.Ico 1 b, 4 * (a : ℝ) / ((H : ℝ) * (b : ℝ) ^ 2))
        = 4 / ((H : ℝ) * (b : ℝ) ^ 2) * ∑ a ∈ Finset.Ico 1 b, (a : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = 4 / ((H : ℝ) * (b : ℝ) ^ 2) * ((b : ℝ) * ((b : ℝ) - 1) / 2) := by rw [hsum_r]
      _ = (2 / (H : ℝ)) * (((b : ℝ) - 1) / (b : ℝ)) := by field_simp; ring
      _ ≤ (2 / (H : ℝ)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hbpos]; linarith
      _ = 2 / (H : ℝ) := mul_one _
  calc (∑ b ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.Ico 1 b, |rationalDirCoeff H B a b|)
      ≤ ∑ b ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.Ico 1 b, 4 * (a : ℝ) / ((H : ℝ) * (b : ℝ) ^ 2) :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => hterm b hb a ha
    _ ≤ ∑ _b ∈ Finset.Icc 1 Q, (2 : ℝ) / (H : ℝ) := Finset.sum_le_sum hinner
    _ = (Q : ℝ) * (2 / (H : ℝ)) := by simp [Nat.card_Icc]
    _ = 2 * (Q : ℝ) / (H : ℝ) := by ring

/-- Exact finite torus Haar orthogonality for prime-power-free characters on `Fin k → AddCircle (2 * π)`.
For distinct exponent vectors `e₁ ≠ e₂` (as `ℤ` tuples), `∫ θ, exp(i ⟨e₁ - e₂, θ⟩) = 0`. -/
theorem finite_torus_haar_orthogonal {k : ℕ} (e₁ e₂ : Fin k → ℤ)
    (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) :
    (∫ θ : Fin k → ℝ in Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π)),
      Complex.exp (Complex.I * ∑ i : Fin k, ((e₁ i - e₂ i : ℤ) : ℂ) * (θ i : ℂ))) /
      ((2 * π : ℂ) ^ k) = if e₁ = e₂ then 1 else 0 := by
  have _ := hm
  have h1d : ∀ d : ℤ,
      (∫ t in Set.Ioc (0 : ℝ) (2 * π), Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))) / (2 * π : ℂ) =
        if d = 0 then 1 else 0 := by
    intro d
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    by_cases hd : d = 0
    · subst hd
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π), Complex.real_smul, mul_one]
      have h2piC : (2 * π : ℂ) ≠ 0 := by
        exact_mod_cast h2pi
      push_cast; exact div_self h2piC
    · rw [ite_eq_right hd]
      have hdC : (Complex.I * (d : ℂ)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hd)
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
          HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (d : ℂ) * (s : ℂ)) / (Complex.I * (d : ℂ)))
            (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => Complex.I * (d : ℂ) * (s : ℂ)) (Complex.I * (d : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (d : ℂ))
        have h2 := h1.cexp.div_const (Complex.I * (d : ℂ))
        simpa [mul_div_cancel_right₀ _ hdC] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
      have hexp : Complex.exp (Complex.I * (d : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
        have h : Complex.I * (d : ℂ) * ((2 * π : ℝ) : ℂ) = (d : ℂ) * (2 * ↑π * Complex.I) := by
          push_cast; ring
        rw [h, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp]; simp
  -- Fubini on product box
  have hfac : ∀ θ : Fin k → ℝ,
      Complex.exp (Complex.I * ∑ i : Fin k, ((e₁ i - e₂ i : ℤ) : ℂ) * (θ i : ℂ)) =
        ∏ i : Fin k, Complex.exp (Complex.I * ((e₁ i - e₂ i : ℤ) : ℂ) * (θ i : ℂ)) := by
    intro θ
    rw [Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl; intro i _; ring_nf
  simp_rw [hfac]
  have hvol : (volume : Measure (Fin k → ℝ)).restrict (Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π))) =
      Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * π))) := by
    have h1 : (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) := rfl
    rw [h1, Measure.restrict_pi_pi]
  rw [hvol]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i (t : ℝ) =>
    Complex.exp (Complex.I * ((e₁ i - e₂ i : ℤ) : ℂ) * (t : ℂ)))]
  have hpow_prod : (2 * (π : ℂ)) ^ k = ∏ _i : Fin k, (2 * (π : ℂ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow_prod, ← Finset.prod_div_distrib]
  simp_rw [h1d]
  by_cases h : e₁ = e₂
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, e₁ i ≠ e₂ i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_eq_zero, hi])

/-- Finite Haar phase average of the squared Möbius-tail Dirichlet sum over `P`-smooth-free/finite torus
equals the exact diagonal energy `∑_{H < n ≤ H+N} μ(n)² / n²`. -/
theorem finite_haar_average_eq_diagonal {k N : ℕ} (H : ℕ) (expVec : Fin N → (Fin k → ℤ))
    (hinj : Function.Injective expVec) :
    (∫ θ : Fin k → ℝ in Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π)),
      ‖∑ a : Fin N, ((mobiusTail H a.val : ℂ) / ((H + a.val + 1 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * ∑ i : Fin k, (expVec a i : ℂ) * (θ i : ℂ))‖ ^ 2) /
      ((2 * π : ℝ) ^ k) =
    ∑ a : Fin N, (mobiusTail H a.val) ^ 2 / (((H + a.val + 1 : ℕ) : ℝ) ^ 2) := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Expand ‖∑ c_a e_a‖² = Re ∑_{a,b} c_a c_b e(e_a - e_b)
  have hexp_pt : ∀ θ : Fin k → ℝ,
      ‖∑ a : Fin N, ((mobiusTail H a.val : ℂ) / ((H + a.val + 1 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * ∑ i : Fin k, (expVec a i : ℂ) * (θ i : ℂ))‖ ^ 2 =
      (∑ a : Fin N, ∑ b : Fin N,
        (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
          (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ))).re := by
    intro θ
    rw [hnorm_sq, map_sum, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ∑ i : Fin k, (expVec b i : ℂ) * (θ i : ℂ))) =
        Complex.exp (-(Complex.I * ∑ i : Fin k, (expVec b i : ℂ) * (θ i : ℂ))) := by
      rw [← Complex.exp_conj]; congr 1
      simp [map_sum, mul_comm]
    rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, hconj]
    have hcombine : Complex.exp (Complex.I * ∑ i : Fin k, (expVec a i : ℂ) * (θ i : ℂ)) *
        Complex.exp (-(Complex.I * ∑ i : Fin k, (expVec b i : ℂ) * (θ i : ℂ))) =
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      rw [← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _; push_cast; ring
    have hcast : (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
        (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) =
        ((mobiusTail H a.val : ℂ) / ((H + a.val + 1 : ℕ) : ℂ)) *
        ((mobiusTail H b.val : ℂ) / ((H + b.val + 1 : ℕ) : ℂ)) := by
      simp [Complex.ofReal_natCast]
    rw [hcast]
    calc ((mobiusTail H a.val : ℂ) / ((H + a.val + 1 : ℕ) : ℂ)) *
          Complex.exp (Complex.I * ∑ i : Fin k, (expVec a i : ℂ) * (θ i : ℂ)) *
          (((mobiusTail H b.val : ℂ) / ((H + b.val + 1 : ℕ) : ℂ)) *
            Complex.exp (-(Complex.I * ∑ i : Fin k, (expVec b i : ℂ) * (θ i : ℂ))))
        = ((mobiusTail H a.val : ℂ) / ((H + a.val + 1 : ℕ) : ℂ)) *
          ((mobiusTail H b.val : ℂ) / ((H + b.val + 1 : ℕ) : ℂ)) *
          (Complex.exp (Complex.I * ∑ i : Fin k, (expVec a i : ℂ) * (θ i : ℂ)) *
            Complex.exp (-(Complex.I * ∑ i : Fin k, (expVec b i : ℂ) * (θ i : ℂ)))) := by ring
      _ = _ := by rw [hcombine]
  simp_rw [hexp_pt]
  have hint_box : IsCompact (Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) (2 * π))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmeas_int : ∀ a b : Fin N,
      IntegrableOn (fun θ : Fin k → ℝ =>
        (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
          (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ)))
        (Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π))) := by
    intro a b
    have hcont : ContinuousOn (fun θ : Fin k → ℝ =>
        (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
          (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ)))
        (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 * π))) := (by fun_prop : Continuous _).continuousOn
    exact (hcont.integrableOn_compact hint_box).mono_set
      (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
  have hre : (∫ θ : Fin k → ℝ in Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π)),
      (∑ a : Fin N, ∑ b : Fin N,
        (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
          (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ))).re) =
      (∫ θ : Fin k → ℝ in Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (2 * π)),
      ∑ a : Fin N, ∑ b : Fin N,
        (((mobiusTail H a.val / ((H + a.val + 1 : ℕ) : ℝ)) *
          (mobiusTail H b.val / ((H + b.val + 1 : ℕ) : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin k, ((expVec a i - expVec b i : ℤ) : ℂ) * (θ i : ℂ))).re := by
    exact Complex.reCLM.integral_comp_comm
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hmeas_int a b)
  rw [hre]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hmeas_int a b]
  have hdiv_re : ∀ z : ℂ, z.re / ((2 * π : ℝ) ^ k) = (z / ((2 * π : ℂ) ^ k)).re := by
    intro z
    have hr : ((2 * π : ℂ) ^ k) = (((2 * π : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hr, Complex.div_ofReal_re]
  rw [hdiv_re, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [integral_finsetSum _ fun b _ => hmeas_int a b, Finset.sum_div, Complex.re_sum]
  rw [Finset.sum_eq_single a]
  · rw [MeasureTheory.integral_const_mul, mul_div_assoc]
    have horth := finite_torus_haar_orthogonal (expVec a) (expVec a) (fun _ => 1) (fun _ => one_pos)
    rw [horth, ite_eq_left rfl, mul_one]
    norm_cast
    push_cast
    field_simp
  · intro b _ hba
    rw [MeasureTheory.integral_const_mul, mul_div_assoc]
    have hne : expVec a ≠ expVec b := fun h => hba (hinj h).symm
    have horth := finite_torus_haar_orthogonal (expVec a) (expVec b) (fun _ => 1) (fun _ => one_pos)
    rw [horth, ite_eq_right hne, mul_zero, Complex.zero_re]
  · intro h; exfalso; exact h (Finset.mem_univ a)

end CasuCasu.GramArithmeticEnergy
