import Mathlib

/-!
# Casu–Casu: additional arithmetic energy identities
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted source draft, 2026-12-29.
Status: COMPILED MATHLIB-ONLY (Lean v4.35.0, -DwarningAsError=true); see addendum receipt.
No external hybrid imports, no RH claim, no axioms or proof placeholders.

The generic finite max-kernel is specialized by q k = 1/(H+k+1)^2
and a k = μ(H+k+1). All indices in `range N` are zero-based.
-/

open scoped BigOperators
set_option autoImplicit false

namespace CasuCasu.EnergyCore

def prefixSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, a i

def gramEnergy (q a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    a i * a j * q (max i j)

def localEnergy (q a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N,
    (prefixSum a (k+1))^2 * (q k - q (k+1))) +
  (prefixSum a N)^2 * q N

@[simp] theorem prefixSum_zero (a : ℕ → ℝ) : prefixSum a 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (a : ℕ → ℝ) (N : ℕ) :
    prefixSum a (N+1) = prefixSum a N + a N := by
  simp only [prefixSum, Finset.sum_range_succ]

@[simp] theorem gramEnergy_zero (q a : ℕ → ℝ) : gramEnergy q a 0 = 0 := by
  simp [gramEnergy]

/-- The diagonal increment and the signed interaction with the preceding prefix. -/
theorem gramEnergy_succ (q a : ℕ → ℝ) (N : ℕ) :
    gramEnergy q a (N+1) = gramEnergy q a N +
      q N * (2 * a N * prefixSum a N + (a N)^2) := by
  classical
  unfold gramEnergy
  rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (N+1),
    a i * a j * q (max i j)) N]
  have hrow : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range (N+1), a i * a j * q (max i j)) =
      (∑ j ∈ Finset.range N, a i * a j * q (max i j)) + a i * a N * q N := by
    intro i hi
    rw [Finset.sum_range_succ, max_eq_right (Nat.le_of_lt (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_range_succ]
  have ha : (∑ i ∈ Finset.range N, a i * a N * q N) =
      prefixSum a N * a N * q N := by
    simp only [prefixSum, Finset.sum_mul]
  have hb : (∑ j ∈ Finset.range N, a N * a j * q (max N j)) =
      a N * prefixSum a N * q N := by
    calc
      _ = ∑ j ∈ Finset.range N, a N * a j * q N := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [max_eq_left (Nat.le_of_lt (Finset.mem_range.mp hj))]
      _ = _ := by simp only [prefixSum, Finset.sum_mul, Finset.mul_sum]
  rw [ha, hb, max_self]
  ring

/-- Finite discrete Stieltjes / Gram identity including the terminal tail. -/
theorem gramEnergy_eq_localEnergy (q a : ℕ → ℝ) (N : ℕ) :
    gramEnergy q a N = localEnergy q a N := by
  induction N with
  | zero => simp [localEnergy]
  | succ N ih =>
    rw [gramEnergy_succ, ih]
    unfold localEnergy
    rw [Finset.sum_range_succ]
    rw [prefixSum_succ a N]
    ring

/-- The max-kernel is positive for a nonnegative decreasing weight. -/
theorem gramEnergy_nonneg (q a : ℕ → ℝ) (N : ℕ)
    (hq : ∀ k, 0 ≤ q k) (hdec : ∀ k, q (k+1) ≤ q k) :
    0 ≤ gramEnergy q a N := by
  rw [gramEnergy_eq_localEnergy]
  unfold localEnergy
  exact add_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hdec k)))
    (mul_nonneg (sq_nonneg _) (hq N))

/-- Actual arithmetic coefficients, indexed from H+1. -/
def mobiusTail (H k : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius (H+k+1) : ℤ) : ℝ)

noncomputable def inverseSquareWeight (H k : ℕ) : ℝ :=
  1 / (((H+k+1 : ℕ) : ℝ)^2)

noncomputable def finiteMertensEnergy (H N : ℕ) : ℝ :=
  gramEnergy (inverseSquareWeight H) (mobiusTail H) N

theorem inverseSquareWeight_nonneg (H k : ℕ) :
    0 ≤ inverseSquareWeight H k := by
  unfold inverseSquareWeight
  positivity

theorem inverseSquareWeight_decreasing (H k : ℕ) :
    inverseSquareWeight H (k+1) ≤ inverseSquareWeight H k := by
  unfold inverseSquareWeight
  have hle : ((H+k+1 : ℕ) : ℝ) ≤ ((H+(k+1)+1 : ℕ) : ℝ) := by
    exact_mod_cast (show H+k+1 ≤ H+(k+1)+1 by omega)
  have hsq : (((H+k+1 : ℕ) : ℝ)^2) ≤ (((H+(k+1)+1 : ℕ) : ℝ)^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ ((H+k+1 : ℕ) : ℝ) + ((H+(k+1)+1 : ℕ) : ℝ) by positivity)]
  exact one_div_le_one_div_of_le (by positivity : 0 < (((H+k+1 : ℕ) : ℝ)^2)) hsq

theorem finiteMertensEnergy_eq_local (H N : ℕ) :
    finiteMertensEnergy H N = localEnergy (inverseSquareWeight H) (mobiusTail H) N := by
  exact gramEnergy_eq_localEnergy _ _ _

theorem finiteMertensEnergy_nonneg (H N : ℕ) :
    0 ≤ finiteMertensEnergy H N := by
  exact gramEnergy_nonneg _ _ _ (inverseSquareWeight_nonneg H)
    (inverseSquareWeight_decreasing H)

/-- Cross energy of two ordered finite index sets. -/
def gramCross (q a b : ℕ → ℝ) (s t : Finset ℕ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, a i * b j * q (max i j)

/-- The off-diagonal block between separated index sets has rank at most one. -/
theorem gramCross_ordered (q a b : ℕ → ℝ) (s t : Finset ℕ)
    (horder : ∀ i ∈ s, ∀ j ∈ t, i ≤ j) :
    gramCross q a b s t = (∑ i ∈ s, a i) * (∑ j ∈ t, b j * q j) := by
  classical
  unfold gramCross
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [max_eq_right (horder i hi j hj)]
  ring

/-- Scalar form of B14's exact energy update; no sign assumption on the cross term. -/
theorem signed_update (f g w : ℝ) :
    (f-w*g)^2-f^2 = w^2*g^2-2*w*f*g := by ring

/-- The local two-coordinate Euler stencil. -/
theorem euler_stencil (p f0 f1 f2 : ℝ) :
    f0 - f1/p - f1/p + f2/p^2 = f0 - 2*f1/p + f2/p^2 := by
  ring

/-- Three-coordinate prime allocation coefficients, including the two cutoffs. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

def slotCoeff (α β : Bool) (t : ℕ) : ℝ :=
  1 - (if 1 ≤ t then bit α + bit β else 0) +
    (if 2 ≤ t then bit α * bit β else 0)

@[simp] theorem slotCoeff_zero (α β : Bool) : slotCoeff α β 0 = 1 := by
  simp [slotCoeff]

theorem slotCoeff_one (α β : Bool) : slotCoeff α β 1 = 1-bit α-bit β := by
  simp [slotCoeff]; ring

theorem slotCoeff_ge_two (α β : Bool) (t : ℕ) (ht : 2 ≤ t) :
    slotCoeff α β t = (1-bit α)*(1-bit β) := by
  have h1 : 1 ≤ t := by omega
  simp only [slotCoeff, ite_eq_left h1, ite_eq_left ht]
  ring

/-- The double occupation cannot survive if both cutoff tests fail. -/
theorem outside_square_cutoff (H a b p N : ℕ)
    (ha : H < p*a) (hb : H < p*b) (hN : N < (H+1)^2) :
    N < p^2*a*b := by
  have ha' : H+1 ≤ p*a := by omega
  have hb' : H+1 ≤ p*b := by omega
  have hprod := Nat.mul_le_mul ha' hb'
  have heq : p^2*a*b = (p*a)*(p*b) := by ring
  rw [heq]
  exact lt_of_lt_of_le hN (by simpa [pow_two] using hprod)

end CasuCasu.EnergyCore
