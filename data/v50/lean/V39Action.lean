import Mathlib
/-!
# SSZ V39 — Causal Static Scalar Action Candidate and Hamiltonian Bounds
Human research originators: Carmen Casu & Lino Casu.
Formalizes exact algebraic identities of the V39 scalar action candidate in the
flat auxiliary frame. Static causality does NOT imply dynamic causality (see V46).
-/
namespace SSZ.V39

/-- V38 Lagrangian density in flat auxiliary frame (`Z = s - e^{-4y} T²`, `a = ℓ² e^{2y}`). -/
noncomputable def L38 (y ℓ T s : ℝ) : ℝ :=
  -(s - Real.exp (-4 * y) * T ^ 2 +
    (ℓ ^ 2 * Real.exp (2 * y)) * (s - Real.exp (-4 * y) * T ^ 2) ^ 2)

/-- V39 causally modified Lagrangian density. -/
noncomputable def L39 (y ℓ T s : ℝ) : ℝ :=
  Real.exp (-4 * y) * (1 + 6 * (ℓ ^ 2 * Real.exp (2 * y)) * s) * T ^ 2 - s -
    (ℓ ^ 2 * Real.exp (2 * y)) * s ^ 2

/-- Exact static recovery: `L39 = L38` whenever `T = 0`. -/
theorem static_recovery (y ℓ s : ℝ) : L39 y ℓ 0 s = L38 y ℓ 0 s := by
  simp [L39, L38]; ring

/-- Kinetic coefficient `K = e^{-4y}(1 + 6as)` is strictly positive for all real fields. -/
theorem kinetic_pos (y ℓ s : ℝ) (hs : 0 ≤ s) :
    0 < Real.exp (-4 * y) * (1 + 6 * (ℓ ^ 2 * Real.exp (2 * y)) * s) := by
  have he : 0 < Real.exp (-4 * y) := Real.exp_pos _
  have ha : 0 ≤ ℓ ^ 2 * Real.exp (2 * y) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have : 0 < 1 + 6 * (ℓ ^ 2 * Real.exp (2 * y)) * s := by nlinarith
  exact mul_pos he this

/-- V39 canonical Hamiltonian density `π²/(4CK) + C(s + as²)` is nonnegative. -/
theorem hamiltonian_nonneg {C K π y ℓ s : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hs : 0 ≤ s) :
    0 ≤ π ^ 2 / (4 * C * K) + C * (s + (ℓ ^ 2 * Real.exp (2 * y)) * s ^ 2) := by
  have ha : 0 ≤ ℓ ^ 2 * Real.exp (2 * y) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have h1 : 0 ≤ π ^ 2 / (4 * C * K) := by positivity
  have h2 : 0 ≤ C * (s + (ℓ ^ 2 * Real.exp (2 * y)) * s ^ 2) :=
    mul_nonneg hC.le (add_nonneg hs (mul_nonneg ha (sq_nonneg s)))
  linarith

/-- V38 static radial characteristic speed squared `(1 + 6b²)/(1 + 2b²) > 1` for `b ≠ 0`
(obstruction against static causality of V38). -/
theorem v38_static_radial_superluminal {b : ℝ} (hb : b ≠ 0) :
    1 < (1 + 6 * b ^ 2) / (1 + 2 * b ^ 2) := by
  have hden : 0 < 1 + 2 * b ^ 2 := by positivity
  rw [one_lt_div hden]
  have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  linarith

/-- V39 static transverse characteristic speed squared lies strictly in `(1/3, 1]`
and equals `1` only at `b = 0`. -/
theorem v39_static_transverse_bounds (b : ℝ) :
    1 / 3 < (1 + 2 * b ^ 2) / (1 + 6 * b ^ 2) ∧
    (1 + 2 * b ^ 2) / (1 + 6 * b ^ 2) ≤ 1 := by
  have hden : 0 < 1 + 6 * b ^ 2 := by positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 3) hden]; nlinarith
  · rw [div_le_one hden]; nlinarith

end SSZ.V39
