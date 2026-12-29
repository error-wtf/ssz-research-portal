import Mathlib
import SawtoothFareyGram

/-!
# NaturalCutoffGreenInverse — Exact Green Inverse on the Natural Cutoff `1 ≤ d, e ≤ b`

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `SawtoothFareyGram`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Overcomes the product-grid restriction of `PrimeTensorGreenOperator.lean`: because the natural
cutoff `1 ≤ d, e ≤ b` is downward-closed under divisibility, finite Möbius inversion yields the
exact inverse of `G_{d,e} = gcd(d, e)² / (12 d e)` directly on `Fin b`:

- Matrix factorization `G = (1/12) • (D⁻¹ * Z * J * Zᵀ * D⁻¹)`.
- Exact finite Möbius inversion `Z * Z⁻¹ = 1` and `Z⁻¹ * Z = 1`.
- Exact Green inverse formula:
  `(G⁻¹)_{d,e} = 12 d e ∑_{k ≤ b, d ∣ k, e ∣ k} μ(k / d) μ(k / e) / J₂(k)`.
- Both two-sided inverse identities `G * G⁻¹ = 1` and `G⁻¹ * G = 1`, symmetry, and strict
  positive definiteness of `G` for every `b : ℕ`.
-/

open scoped BigOperators Matrix ArithmeticFunction.Moebius
open Finset Matrix

set_option autoImplicit false

namespace CasuCasu.NaturalCutoffGreenInverse

open CasuCasu.SawtoothFareyGram

/-- Helper: `J₂(k) > 0` for all `k ≥ 1`. -/
theorem jordanTotient2_pos {k : ℕ} (hk : 1 ≤ k) : 0 < jordanTotient2 k := by
  have hlo := jordanTotient2_lower_bound hk
  have hpi : 0 < 6 / Real.pi ^ 2 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  linarith [mul_pos hpi hk2]

/-- Natural-cutoff sawtooth Gram matrix `G_{i,j} = gcd(i+1, j+1)² / (12 (i+1)(j+1))`. -/
noncomputable def natGreenMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j =>
    let d := i.1 + 1
    let e := j.1 + 1
    (Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ))

/-- Lower-triangular divisibility zeta matrix `Z_{i,j} = 1_{(j+1) ∣ (i+1)}`. -/
def divisorZetaMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => if (j.1 + 1) ∣ (i.1 + 1) then 1 else 0

/-- Lower-triangular finite Möbius matrix `(Z⁻¹)_{i,j} = μ((i+1)/(j+1)) · 1_{(j+1) ∣ (i+1)}`. -/
def divisorMoebiusMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => if (j.1 + 1) ∣ (i.1 + 1) then (μ ((i.1 + 1) / (j.1 + 1)) : ℝ) else 0

/-- Diagonal scaling matrix `D = diag(1, ..., b)`. -/
def diagD (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.diagonal fun i => ((i.1 + 1 : ℕ) : ℝ)

/-- Inverse diagonal scaling matrix `D⁻¹ = diag(1/1, ..., 1/b)`. -/
noncomputable def diagDInv (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.diagonal fun i => (((i.1 + 1 : ℕ) : ℝ))⁻¹

/-- Jordan totient diagonal matrix `J = diag(J₂(1), ..., J₂(b))`. -/
def diagJ (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.diagonal fun i => jordanTotient2 (i.1 + 1)

/-- Inverse Jordan totient diagonal matrix `J⁻¹ = diag(1/J₂(1), ..., 1/J₂(b))`. -/
noncomputable def diagJInv (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.diagonal fun i => (jordanTotient2 (i.1 + 1))⁻¹

/-- Exact inverse matrix `(G⁻¹)_{d,e} = 12 d e ∑_{k ≤ b, d ∣ k, e ∣ k} μ(k/d) μ(k/e) / J₂(k)`. -/
noncomputable def natGreenInvMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j =>
    let d := i.1 + 1
    let e := j.1 + 1
    12 * (d : ℝ) * (e : ℝ) *
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => d ∣ k ∧ e ∣ k),
        (μ (k / d) : ℝ) * (μ (k / e) : ℝ) / jordanTotient2 k

theorem diagD_mul_diagDInv (b : ℕ) : diagD b * diagDInv b = 1 := by
  unfold diagD diagDInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i
  exact mul_inv_cancel₀ (by positivity : ((i.1 + 1 : ℕ) : ℝ) ≠ 0)

theorem diagDInv_mul_diagD (b : ℕ) : diagDInv b * diagD b = 1 := by
  unfold diagD diagDInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i
  exact inv_mul_cancel₀ (by positivity : ((i.1 + 1 : ℕ) : ℝ) ≠ 0)

theorem diagJ_mul_diagJInv (b : ℕ) : diagJ b * diagJInv b = 1 := by
  unfold diagJ diagJInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i
  exact mul_inv_cancel₀ (jordanTotient2_pos (Nat.succ_pos i.1)).ne'

theorem diagJInv_mul_diagJ (b : ℕ) : diagJInv b * diagJ b = 1 := by
  unfold diagJ diagJInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i
  exact inv_mul_cancel₀ (jordanTotient2_pos (Nat.succ_pos i.1)).ne'

private lemma sum_moebius_divisors (q : ℕ) :
    (∑ m ∈ q.divisors, (μ m : ℝ)) = if q = 1 then 1 else 0 := by
  have hq : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q) = (1 : ArithmeticFunction ℤ) q :=
    congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hq
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hq
    have hsum : (∑ k ∈ q.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q / k)) =
        ∑ k ∈ q.divisors, μ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv : q / k ≠ 0 := by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        intro h0; rw [h0, mul_zero] at this; exact hq0 this.symm
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hdiv]
    rw [hsum] at hq; exact_mod_cast hq

/-- Helper: reindex a sum over `Fin b` with divisibility condition to `(m).divisors`. -/
private lemma sum_fin_divisors_eq {b m : ℕ} (hm1 : 1 ≤ m) (hmb : m ≤ b) (g : ℕ → ℝ) :
    (∑ k : Fin b, if (k.1 + 1) ∣ m then g (k.1 + 1) else 0) =
      ∑ r ∈ m.divisors, g r := by
  have h1 : (∑ k : Fin b, if (k.1 + 1) ∣ m then g (k.1 + 1) else 0) =
      ∑ r ∈ Finset.Icc 1 b, if r ∣ m then g r else 0 := by
    refine Finset.sum_bij (fun k _ => k.1 + 1)
      (fun k _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ _ k₂ _ heq => Fin.ext (by omega))
      (fun r hr => by
        have := Finset.mem_Icc.mp hr
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ => rfl)
  rw [h1, ← Finset.sum_filter]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hd (by omega)
    have hrm : r ≤ m := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨hr1, le_trans hrm hmb⟩, hd⟩

/-- Finite Möbius inversion on the natural cutoff: `Z * Z⁻¹ = 1`. -/
theorem divisorZeta_mul_divisorMoebius (b : ℕ) :
    divisorZetaMatrix b * divisorMoebiusMatrix b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  set d := i.1 + 1
  set e := j.1 + 1
  have hd1 : 1 ≤ d := Nat.succ_pos i.1
  have he1 : 1 ≤ e := Nat.succ_pos j.1
  have hdb : d ≤ b := i.isLt
  have hrew : (∑ k : Fin b, divisorZetaMatrix b i k * divisorMoebiusMatrix b k j) =
      ∑ k : Fin b, if (k.1 + 1) ∣ d then (fun r => if e ∣ r then (μ (r / e) : ℝ) else 0) (k.1 + 1) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold divisorZetaMatrix divisorMoebiusMatrix
    dsimp only [d, e]
    by_cases h1 : (k.1 + 1) ∣ (i.1 + 1) <;> by_cases h2 : (j.1 + 1) ∣ (k.1 + 1) <;> simp [h1, h2]
  rw [hrew, sum_fin_divisors_eq hd1 hdb (fun r => if e ∣ r then (μ (r / e) : ℝ) else 0)]
  by_cases hed : e ∣ d
  · have hq1 : 1 ≤ d / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) (by omega)
    have hreindex : (∑ k ∈ d.divisors, if e ∣ k then (μ (k / e) : ℝ) else 0) =
        ∑ m ∈ (d / e).divisors, (μ m : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k => k / e) (fun m => e * m) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
        rcases hk.1 with ⟨hkd, _⟩
        refine ⟨?_, by omega⟩
        obtain ⟨q, rfl⟩ := hk.2
        have hq : q ∣ d / e := by
          obtain ⟨t, ht⟩ := hkd
          refine ⟨t, ?_⟩
          have hd_eq : d = e * (q * t) := by linarith
          rw [hd_eq, Nat.mul_div_cancel_left _ (by omega)]
        rwa [Nat.mul_div_cancel_left q (by omega)]
      · intro m hm
        simp only [Finset.mem_filter, Nat.mem_divisors] at hm ⊢
        obtain ⟨t, ht⟩ := hm.1
        have hd_eq : e * m * t = d := by
          have := Nat.mul_div_cancel' hed
          calc e * m * t = e * (m * t) := by ring
            _ = e * (d / e) := by rw [← ht]
            _ = d := this
        exact ⟨⟨⟨t, hd_eq.symm⟩, by omega⟩, ⟨m, rfl⟩⟩
      · intro k hk
        have h2 := (Finset.mem_filter.mp hk).2
        exact Nat.mul_div_cancel' h2
      · intro m _; exact Nat.mul_div_cancel_left m (by omega)
      · intro k _; rfl
    rw [hreindex, sum_moebius_divisors]
    by_cases hij : i = j
    · subst hij
      simp [show d / e = 1 from Nat.div_self hd1]
    · have hne : d / e ≠ 1 := by
        intro h1
        have : d = e := by
          have := Nat.mul_div_cancel' hed; rw [h1, mul_one] at this; exact this.symm
        exact hij (Fin.ext (by omega))
      simp [hij, hne]
  · have hzero : (∑ k ∈ d.divisors, if e ∣ k then (μ (k / e) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hnot : ¬ e ∣ k := fun hek => hed (dvd_trans hek (Nat.dvd_of_mem_divisors hk))
        simp [hnot]
    have hij : i ≠ j := fun h => hed (by subst h; exact dvd_rfl)
    simp [hzero, hij]

/-- Finite Möbius inversion on the natural cutoff: `Z⁻¹ * Z = 1`. -/
theorem divisorMoebius_mul_divisorZeta (b : ℕ) :
    divisorMoebiusMatrix b * divisorZetaMatrix b = 1 :=
  mul_eq_one_comm.mp (divisorZeta_mul_divisorMoebius b)

/-- Exact matrix factorization `G = (1/12) • (D⁻¹ * Z * J * Zᵀ * D⁻¹)`. -/
theorem natGreenMatrix_eq_factorization (b : ℕ) :
    natGreenMatrix b =
      (1 / 12 : ℝ) •
        (diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ * diagDInv b) := by
  ext i j
  set d := i.1 + 1
  set e := j.1 + 1
  have hd1 : 1 ≤ d := Nat.succ_pos i.1
  have hdb : d ≤ b := i.isLt
  have hmat :
      (diagDInv b * (divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ) * diagDInv b) i j =
      ((d : ℝ)⁻¹ * (e : ℝ)⁻¹) *
        ∑ k : Fin b, (if (k.1 + 1) ∣ d then (1 : ℝ) else 0) * jordanTotient2 (k.1 + 1) *
          (if (k.1 + 1) ∣ e then (1 : ℝ) else 0) := by
    calc (diagDInv b * (divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ) * diagDInv b) i j
        = (d : ℝ)⁻¹ * (divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ) i j * (e : ℝ)⁻¹ := by
            unfold diagDInv; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      _ = ((d : ℝ)⁻¹ * (e : ℝ)⁻¹) *
            ∑ k : Fin b, (divisorZetaMatrix b * diagJ b) i k * (divisorZetaMatrix b)ᵀ k j := by
            rw [Matrix.mul_apply]; ring
      _ = ((d : ℝ)⁻¹ * (e : ℝ)⁻¹) *
            ∑ k : Fin b, (if (k.1 + 1) ∣ d then (1 : ℝ) else 0) * jordanTotient2 (k.1 + 1) *
              (if (k.1 + 1) ∣ e then (1 : ℝ) else 0) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            unfold diagJ; rw [Matrix.mul_diagonal]; rfl
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hassoc :
      diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ * diagDInv b =
      diagDInv b * (divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ) * diagDInv b := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hmat]
  have hsum :
      (∑ k : Fin b, (if (k.1 + 1) ∣ d then (1 : ℝ) else 0) * jordanTotient2 (k.1 + 1) *
        (if (k.1 + 1) ∣ e then (1 : ℝ) else 0)) =
      (Nat.gcd d e : ℝ) ^ 2 := by
    have hrew :
        (∑ k : Fin b, (if (k.1 + 1) ∣ d then (1 : ℝ) else 0) * jordanTotient2 (k.1 + 1) *
          (if (k.1 + 1) ∣ e then (1 : ℝ) else 0)) =
        ∑ k : Fin b, if (k.1 + 1) ∣ Nat.gcd d e then jordanTotient2 (k.1 + 1) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : (k.1 + 1) ∣ d <;> by_cases h2 : (k.1 + 1) ∣ e <;>
        simp [h1, h2, Nat.dvd_gcd_iff]
    rw [hrew, sum_fin_divisors_eq (Nat.gcd_pos_of_pos_left e hd1)
        (le_trans (Nat.gcd_le_left e hd1) hdb)]
    exact sum_divisors_jordanTotient2 (Nat.gcd_pos_of_pos_left e hd1)
  rw [hsum]
  unfold natGreenMatrix; dsimp only
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have he_ne : (e : ℝ) ≠ 0 := by positivity
  change (Nat.gcd d e : ℝ) ^ 2 / (12 * (d : ℝ) * (e : ℝ)) =
    (1 / 12 : ℝ) * (((d : ℝ)⁻¹ * (e : ℝ)⁻¹) * (Nat.gcd d e : ℝ) ^ 2)
  field_simp [hd_ne, he_ne]

/-- Exact matrix factorization of the inverse: `G⁻¹ = 12 • (D * Z⁻ᵀ * J⁻¹ * Z⁻¹ * D)`. -/
theorem natGreenInvMatrix_eq_factorization (b : ℕ) :
    natGreenInvMatrix b =
      (12 : ℝ) •
        (diagD b * (divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b * diagD b) := by
  ext i j
  set d := i.1 + 1
  set e := j.1 + 1
  have hmat :
      (diagD b * ((divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b) * diagD b) i j =
      ((d : ℝ) * (e : ℝ)) *
        ∑ k : Fin b,
          (if d ∣ (k.1 + 1) then (μ ((k.1 + 1) / d) : ℝ) else 0) *
          (jordanTotient2 (k.1 + 1))⁻¹ *
          (if e ∣ (k.1 + 1) then (μ ((k.1 + 1) / e) : ℝ) else 0) := by
    calc (diagD b * ((divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b) * diagD b) i j
        = (d : ℝ) * ((divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b) i j * (e : ℝ) := by
            unfold diagD; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      _ = ((d : ℝ) * (e : ℝ)) *
            ∑ k : Fin b, ((divisorMoebiusMatrix b)ᵀ * diagJInv b) i k * divisorMoebiusMatrix b k j := by
            rw [Matrix.mul_apply]; ring
      _ = ((d : ℝ) * (e : ℝ)) *
            ∑ k : Fin b,
              (if d ∣ (k.1 + 1) then (μ ((k.1 + 1) / d) : ℝ) else 0) *
              (jordanTotient2 (k.1 + 1))⁻¹ *
              (if e ∣ (k.1 + 1) then (μ ((k.1 + 1) / e) : ℝ) else 0) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            unfold diagJInv; rw [Matrix.mul_diagonal]; rfl
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hassoc :
      diagD b * (divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b * diagD b =
      diagD b * ((divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b) * diagD b := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hmat]
  have hsum :
      (∑ k : Fin b,
        (if d ∣ (k.1 + 1) then (μ ((k.1 + 1) / d) : ℝ) else 0) *
        (jordanTotient2 (k.1 + 1))⁻¹ *
        (if e ∣ (k.1 + 1) then (μ ((k.1 + 1) / e) : ℝ) else 0)) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => d ∣ k ∧ e ∣ k),
        (μ (k / d) : ℝ) * (μ (k / e) : ℝ) / jordanTotient2 k := by
    have h1 :
        (∑ k : Fin b,
          (if d ∣ (k.1 + 1) then (μ ((k.1 + 1) / d) : ℝ) else 0) *
          (jordanTotient2 (k.1 + 1))⁻¹ *
          (if e ∣ (k.1 + 1) then (μ ((k.1 + 1) / e) : ℝ) else 0)) =
        ∑ k ∈ Finset.Icc 1 b,
          if d ∣ k ∧ e ∣ k then (μ (k / d) : ℝ) * (μ (k / e) : ℝ) / jordanTotient2 k else 0 := by
      refine Finset.sum_bij (fun k _ => k.1 + 1)
        (fun k _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun k₁ _ k₂ _ heq => Fin.ext (by omega))
        (fun k hk => by
          have := Finset.mem_Icc.mp hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
        (fun k _ => by
          by_cases h1 : d ∣ (k.1 + 1) <;> by_cases h2 : e ∣ (k.1 + 1) <;> simp [h1, h2]
          ring)
    rw [h1, ← Finset.sum_filter]
  rw [hsum]; unfold natGreenInvMatrix; dsimp only; ring

/-- Exact right inverse on the natural cutoff: `G * G⁻¹ = I`. -/
theorem natGreenMatrix_mul_inv (b : ℕ) :
    natGreenMatrix b * natGreenInvMatrix b = 1 := by
  rw [natGreenMatrix_eq_factorization, natGreenInvMatrix_eq_factorization]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 12 : ℝ) * 12 = 1 by norm_num, one_smul]
  have hZT : (divisorZetaMatrix b)ᵀ * (divisorMoebiusMatrix b)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, divisorMoebius_mul_divisorZeta, Matrix.transpose_one]
  calc diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ * diagDInv b *
        (diagD b * (divisorMoebiusMatrix b)ᵀ * diagJInv b * divisorMoebiusMatrix b * diagD b)
      = diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ *
          (diagDInv b * diagD b) * (divisorMoebiusMatrix b)ᵀ * diagJInv b *
          divisorMoebiusMatrix b * diagD b := by simp only [Matrix.mul_assoc]
    _ = diagDInv b * divisorZetaMatrix b * diagJ b *
          ((divisorZetaMatrix b)ᵀ * (divisorMoebiusMatrix b)ᵀ) * diagJInv b *
          divisorMoebiusMatrix b * diagD b := by
        rw [diagDInv_mul_diagD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = diagDInv b * divisorZetaMatrix b * (diagJ b * diagJInv b) *
          divisorMoebiusMatrix b * diagD b := by
        rw [hZT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = diagDInv b * (divisorZetaMatrix b * divisorMoebiusMatrix b) * diagD b := by
        rw [diagJ_mul_diagJInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = diagDInv b * diagD b := by rw [divisorZeta_mul_divisorMoebius, Matrix.mul_one]
    _ = 1 := diagDInv_mul_diagD b

/-- Exact left inverse on the natural cutoff: `G⁻¹ * G = I`. -/
theorem natGreenInv_mul_matrix (b : ℕ) :
    natGreenInvMatrix b * natGreenMatrix b = 1 :=
  mul_eq_one_comm.mp (natGreenMatrix_mul_inv b)

theorem natGreenMatrix_isSymm (b : ℕ) : (natGreenMatrix b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, natGreenMatrix, Nat.gcd_comm]
  ring

theorem natGreenInvMatrix_isSymm (b : ℕ) : (natGreenInvMatrix b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, natGreenInvMatrix]
  have hfilt : (Finset.Icc 1 b).filter (fun k => j.1 + 1 ∣ k ∧ i.1 + 1 ∣ k) =
      (Finset.Icc 1 b).filter (fun k => i.1 + 1 ∣ k ∧ j.1 + 1 ∣ k) := by
    ext k; simp [and_comm]
  rw [hfilt]
  have hsum :
      (∑ k ∈ (Finset.Icc 1 b).filter (fun k => i.1 + 1 ∣ k ∧ j.1 + 1 ∣ k),
        (μ (k / (j.1 + 1)) : ℝ) * (μ (k / (i.1 + 1)) : ℝ) / jordanTotient2 k) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => i.1 + 1 ∣ k ∧ j.1 + 1 ∣ k),
        (μ (k / (i.1 + 1)) : ℝ) * (μ (k / (j.1 + 1)) : ℝ) / jordanTotient2 k :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]; ring

/-- Quadratic form representation via Jordan totient squares. -/
theorem natGreenMatrix_quad_eq (b : ℕ) (x : Fin b → ℝ) :
    dotProduct x (natGreenMatrix b *ᵥ x) =
      (1 / 12 : ℝ) * ∑ k : Fin b, jordanTotient2 (k.1 + 1) *
        (∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0) ^ 2 := by
  rw [natGreenMatrix_eq_factorization]
  let y : Fin b → ℝ := (divisorZetaMatrix b)ᵀ *ᵥ (diagDInv b *ᵥ x)
  have hsym : dotProduct x
      (((1 / 12 : ℝ) •
        (diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ * diagDInv b)) *ᵥ x) =
      (1 / 12 : ℝ) * dotProduct y (diagJ b *ᵥ y) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hmul :
        (diagDInv b * divisorZetaMatrix b * diagJ b * (divisorZetaMatrix b)ᵀ * diagDInv b) *ᵥ x =
        (diagDInv b * divisorZetaMatrix b) *ᵥ (diagJ b *ᵥ y) := by
      dsimp only [y]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec]
    have htr : x ᵥ* (diagDInv b * divisorZetaMatrix b) = y := by
      dsimp only [y]
      rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, show (diagDInv b)ᵀ = diagDInv b from
        Matrix.diagonal_transpose _, Matrix.mulVec_mulVec]
    rw [htr]
  rw [hsym]
  congr 1
  simp only [dotProduct, diagJ, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hyk : y k = ∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0 := by
    dsimp only [y]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, divisorZetaMatrix, diagDInv, Matrix.mulVec_diagonal]
    by_cases h : (k.1 + 1) ∣ (i.1 + 1) <;> simp [h, div_eq_inv_mul]
  rw [hyk]; ring

/-- Strict positive definiteness of `natGreenMatrix b` (real symmetric). -/
theorem natGreenMatrix_posDef (b : ℕ) : (natGreenMatrix b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (natGreenMatrix_isSymm b) fun x hx => ?_
  change 0 < dotProduct x (natGreenMatrix b *ᵥ x)
  rw [natGreenMatrix_quad_eq]
  have hnonneg : ∀ k : Fin b, 0 ≤ jordanTotient2 (k.1 + 1) *
      (∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0) ^ 2 :=
    fun k => mul_nonneg (jordanTotient2_pos (Nat.succ_pos k.1)).le (sq_nonneg _)
  have hex : ∃ k : Fin b,
      (∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    let w : Fin b → ℝ := diagDInv b *ᵥ x
    have hZw : (divisorZetaMatrix b)ᵀ *ᵥ w = 0 := by
      ext k
      have hk := hall k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, divisorZetaMatrix, w,
        diagDInv, Matrix.mulVec_diagonal, Pi.zero_apply]
      convert hk using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : (k.1 + 1) ∣ (i.1 + 1) <;> simp [h, div_eq_inv_mul]
    have hZTinv : (divisorMoebiusMatrix b)ᵀ * (divisorZetaMatrix b)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, divisorZeta_mul_divisorMoebius, Matrix.transpose_one]
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin b) (Fin b) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = ((divisorMoebiusMatrix b)ᵀ * (divisorZetaMatrix b)ᵀ) *ᵥ w := by rw [hZTinv]
        _ = (divisorMoebiusMatrix b)ᵀ *ᵥ ((divisorZetaMatrix b)ᵀ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hZw, Matrix.mulVec_zero]
    calc x = (1 : Matrix (Fin b) (Fin b) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (diagD b * diagDInv b) *ᵥ x := by rw [diagD_mul_diagDInv]
      _ = diagD b *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  rcases hex with ⟨k₀, hk₀⟩
  have hpos_term : 0 < jordanTotient2 (k₀.1 + 1) *
      (∑ i : Fin b, if (k₀.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0) ^ 2 :=
    mul_pos (jordanTotient2_pos (Nat.succ_pos k₀.1)) (sq_pos_of_ne_zero hk₀)
  have hsum_pos : 0 < ∑ k : Fin b, jordanTotient2 (k.1 + 1) *
      (∑ i : Fin b, if (k.1 + 1) ∣ (i.1 + 1) then x i / ((i.1 + 1 : ℕ) : ℝ) else 0) ^ 2 :=
    lt_of_lt_of_le hpos_term (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k₀))
  linarith

end CasuCasu.NaturalCutoffGreenInverse
