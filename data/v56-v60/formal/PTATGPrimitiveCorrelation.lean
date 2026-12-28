import Mathlib

/-!
# PTATG IX.2–IX.3 — Primitive Coprime Correlation Reduction (`d = gcd(n, m)`)
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Primitive

/-- Factoring out `d = gcd(n, m)` leaves the frequency ratio invariant (`db / da = b / a`)
    and splits `μ(da) * μ(db) = μ(d)² * μ(a * b)` when `d, a, b` are pairwise coprime. -/
theorem primitive_ratio_and_sign (d a b : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hda : Nat.Coprime d a) (hdb : Nat.Coprime d b) (hab : Nat.Coprime a b) :
    ((d * b : ℝ) / (d * a : ℝ) = (b : ℝ) / (a : ℝ)) ∧
    ArithmeticFunction.moebius (d * a) * ArithmeticFunction.moebius (d * b) =
      (ArithmeticFunction.moebius d) ^ 2 * ArithmeticFunction.moebius (a * b) := by
  constructor
  · have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    field_simp [hd_ne, ha_ne]
  · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hda,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdb,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]
    ring

/-- Common prime factor `d` yields a strictly nonnegative weight `μ(d)² / d^{2σ} ≥ 0`. -/
theorem common_factor_weight_nonneg (d : ℕ) (sigma : ℝ) :
    0 ≤ (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) ^ (2 * sigma) := by
  positivity

end PTATG.Primitive
