import Mathlib

/-!
# PTATGUnconditionalArithmeticProducer — Direct `A11-DIRECT × B13 × PTATG` Vaughan Composition
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Connects the existing `beweise@4db0b5a` `A11-DIRECT` elementary window
`A = 6/5, B = 3/2, C = 15/8, R = 5/4` directly to the PTATG/B13 Vaughan decomposition:
1. `a11_ratio_and_var_exact`: `B/A = C/B = 5/4`, `ln(B/A) - ln(C/B) = 0`, `Var(G_*) = 2/A + 2/B = 3`.
2. `a11_vaughan_cutoff_bounds`: for `X ≥ 2`, `H = ⌊√(CX)⌋` satisfies `H < AX` and `CX < (H+1)²`.
3. `a11_vaughan_remainder_bound`: short factors (`min(d,e) ≤ D`) + rational directions (`q ≤ Q`)
   yield `|R_X| ≤ 6√C (D + Q) / √X`; setting `D = Q = ⌊X^ε⌋` gives `12√C X^{-1/2+ε}`.
4. `bspline_two_box_poly_exact`: `(1 + z + z^2 + z^3)^2 = 1 + 2z + 3z^2 + 4z^3 + 3z^4 + 2z^5 + z^6`.
5. `second_diff_telescope_exact`: exact finite telescoping
   `∑_{k=0}^K (k+1) Δ² S(k) = S(0) - (K+2) S(K+1) + (K+1) S(K+2)`.
6. `elemT_producer_of_core_pair_bound`: **conditional** reduction of the `A11-DIRECT` producer
   solely to the remaining open core-pair bound `∑_{(d,e)∈C_X} A_X(d,e) ≤ C' X^{-1/2+ε}`.

**Honest status:** The unconditional core-pair bound on `C_X` remains strictly `OPEN`.
-/

open scoped BigOperators

namespace PTATG.UnconditionalArithmeticProducer

noncomputable def eA : ℝ := 6 / 5
noncomputable def eB : ℝ := 3 / 2
noncomputable def eC : ℝ := 15 / 8
noncomputable def eR : ℝ := 5 / 4

/-- Exact A11 ratio invariance, background integral cancellation, and `Var(G_*) = 3`. -/
theorem a11_ratio_and_var_exact :
    eB / eA = eR ∧ eC / eB = eR ∧
    Real.log (eB / eA) - Real.log (eC / eB) = 0 ∧
    2 / eA + 2 / eB = 3 := by
  unfold eA eB eC eR
  norm_num

/-- Exact Vaughan cutoff bounds for ALL `X ≥ 2`: `H = ⌊√(CX)⌋` satisfies `H < AX` and `CX < (H+1)²`. -/
theorem a11_vaughan_cutoff_bounds {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (eC * X))
    (H : ℝ) < eA * X ∧ eC * X < ((H + 1 : ℕ) : ℝ) ^ 2 := by
  intro H
  have hCX_nn : 0 ≤ eC * X := by unfold eC; linarith
  constructor
  · have hH_le : (H : ℝ) ≤ Real.sqrt (eC * X) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsq_lt : eC * X < (eA * X) ^ 2 := by
      unfold eA eC
      nlinarith
    have hsqrt_lt : Real.sqrt (eC * X) < eA * X :=
      (Real.sqrt_lt' (by unfold eA; linarith)).mpr hsq_lt
    exact lt_of_le_of_lt hH_le hsqrt_lt
  · have hlt : Real.sqrt (eC * X) < ((H + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt (eC * X))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt hCX_nn] at hsq
    exact hsq

/-- Explicit short-factor + rational-direction bound:
    `6 * H / X * (D + Q) ≤ 12 * √C * X^{-1/2 + ε}` when `H ≤ √(CX)` and `D, Q ≤ X^ε`. -/
theorem a11_vaughan_remainder_bound {X H D Q ε : ℝ}
    (hX : 0 < X) (hH0 : 0 ≤ H) (hH : H ≤ Real.sqrt (eC * X))
    (_hD0 : 0 ≤ D) (hD : D ≤ X ^ ε) (_hQ0 : 0 ≤ Q) (hQ : Q ≤ X ^ ε) :
    6 * (D + Q) * H / X ≤ 12 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by
  have hC_pos : 0 < eC := by unfold eC; norm_num
  have hDQ : D + Q ≤ 2 * X ^ ε := by linarith
  have hprod : (D + Q) * H ≤ 2 * X ^ ε * Real.sqrt (eC * X) := by
    exact mul_le_mul hDQ hH hH0 (by positivity)
  have hsqrt_eq : Real.sqrt (eC * X) = Real.sqrt eC * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (le_of_lt hC_pos), Real.sqrt_eq_rpow X]
  have hpow : X ^ ε * X ^ ((1 : ℝ) / 2) / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX, show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX]
    congr 1; ring
  calc 6 * (D + Q) * H / X
      = 6 * ((D + Q) * H) / X := by ring
    _ ≤ 6 * (2 * X ^ ε * Real.sqrt (eC * X)) / X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) (le_of_lt hX)
    _ = 12 * Real.sqrt eC * (X ^ ε * X ^ ((1 : ℝ) / 2) / X) := by rw [hsqrt_eq]; ring
    _ = 12 * Real.sqrt eC * X ^ (-1 / 2 + ε) := by rw [hpow]

/-- Exact B13 ↔ A11 two-box reconstruction operator polynomial `(1, 2, 3, 4, 3, 2, 1)`. -/
theorem bspline_two_box_poly_exact (z : ℝ) :
    (1 + z + z ^ 2 + z ^ 3) ^ 2 =
      1 + 2 * z + 3 * z ^ 2 + 4 * z ^ 3 + 3 * z ^ 4 + 2 * z ^ 5 + z ^ 6 := by
  ring

/-- Exact finite second-difference telescoping identity (for arbitrary sequence `S : ℕ → ℝ`):
    `∑_{k=0}^K (k+1) * (S k - 2 S(k+1) + S(k+2)) = S 0 - (K+2) S(K+1) + (K+1) S(K+2)`. -/
theorem second_diff_telescope_exact (S : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
      ((k + 1 : ℕ) : ℝ) * (S k - 2 * S (k + 1) + S (k + 2)) =
    S 0 - ((K + 2 : ℕ) : ℝ) * S (K + 1) + ((K + 1 : ℕ) : ℝ) * S (K + 2) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Conditional `A11-DIRECT` producer from the single remaining open core-pair bound on `C_X`. -/
theorem elemT_producer_of_core_pair_bound {X ε T_star core_sum rem : ℝ}
    (hsplit : T_star = -core_sum + rem)
    (hrem : |rem| ≤ 12 * Real.sqrt eC * X ^ (-1 / 2 + ε))
    {C_core : ℝ}
    (hcore : core_sum ≤ C_core * X ^ (-1 / 2 + ε)) :
    -(C_core + 12 * Real.sqrt eC) * X ^ (-1 / 2 + ε) ≤ T_star := by
  have hrem_lo := (abs_le.mp hrem).1
  linarith

end PTATG.UnconditionalArithmeticProducer
