import Mathlib

/-!
# LittlewoodSpectralGeometry — Reciprocal Symmetry, Horner Scaling, Sign-Averaged Covariance & Anisotropy

Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Formalizes the discrete spectral-interference geometry of Littlewood polynomials
`P_N(z) = ∑_{k=0}^N a_k z^k`, `a_k ∈ {-1, +1}`:
- Exact reciprocal transformation `P_N^*(z) = z^N P_N(1/z)` and root bijection (`z ≠ 0`).
- Horner recursion `w_{k+1} = z w_k + a_{k+1}` and scaling regimes (`‖z‖ < 1`, `‖z‖ = 1`, `‖z‖ > 1`).
- Analytical similarity/Hausdorff upper-bound function `min 2 (log 2 / (-log r))`,
  critical radii `r_min = 1/2` and `r_dim = 1/√2`. (Note: the dynamical convergence of
  rescaled root clusters to dragon curves is an external theorem of Michelen & Yakir,
  `arXiv:2606.25440`, NOT re-proved here.)
- Uniform sign orthogonality over `Fin (N + 1) → Bool`.
- Exact scalar energy `K_N(z) = ⟨|P_N(z)|²⟩ = ∑_{k=0}^N ‖z‖^{2k}` and complex second moment
  `C_N(z) = ⟨P_N(z)²⟩ = ∑_{k=0}^N z^{2k}` with closed geometric sums.
- Exact `2 × 2` real covariance matrix `Σ_N(z)`, trace, determinant, eigenvalues
  `(K ± |C|)/2`, positive semidefiniteness, and principal eigenvector direction.
- Exact normalized anisotropy `A_N(z) = (λ_+ - λ_-) / (λ_+ + λ_-) = |C_N(z)| / K_N(z)`
  and interior limit `A_∞(z) = (1 - ‖z‖²) / |1 - z²|` for `‖z‖ < 1`, bounded in `(0, 1]`.
- Exact tail-extension root-shift linearization connecting `P_{N+m}(α+h)` to `P_N'(α) h`.

**Honesty note:** This establishes an exact algebraic model of emergent directional covariance
from discrete complex phase recursion. It does not derive a physical spacetime metric and
does not resolve the standalone Casu–Casu RH obligation.
-/

open scoped BigOperators Matrix
open Finset Real Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.LittlewoodSpectralGeometry

/-- Map `Bool` to the Littlewood sign `±1 ∈ ℂ`. -/
def signC (b : Bool) : ℂ := if b then 1 else -1

/-- Map `Bool` to the Littlewood sign `±1 ∈ ℝ`. -/
def signR (b : Bool) : ℝ := if b then 1 else -1

@[simp]
lemma signC_ofReal (b : Bool) : (signR b : ℂ) = signC b := by
  cases b <;> simp [signR, signC]

lemma signR_sq (b : Bool) : signR b ^ 2 = 1 := by
  cases b <;> norm_num [signR]

lemma signC_sq (b : Bool) : signC b ^ 2 = 1 := by
  cases b <;> norm_num [signC]

lemma norm_signC (b : Bool) : ‖signC b‖ = 1 := by
  cases b <;> simp [signC]

/-- Littlewood polynomial `P_N(z) = ∑_{k=0}^N a_k z^k` with `a_k ∈ {-1, +1}`. -/
def littlewoodPoly (N : ℕ) (a : Fin (N + 1) → Bool) (z : ℂ) : ℂ :=
  ∑ k : Fin (N + 1), signC (a k) * z ^ (k : ℕ)

/-- Coefficient-reversed Littlewood polynomial `P_N^*(z)`. -/
def littlewoodRecip (N : ℕ) (a : Fin (N + 1) → Bool) (z : ℂ) : ℂ :=
  littlewoodPoly N (fun k => a k.rev) z

/-- Exact reciprocal identity `z^N * P_N(z⁻¹) = P_N^*(z)` for `z ≠ 0`. -/
theorem littlewoodRecip_eq (N : ℕ) (a : Fin (N + 1) → Bool) {z : ℂ} (hz : z ≠ 0) :
    z ^ N * littlewoodPoly N a z⁻¹ = littlewoodRecip N a z := by
  unfold littlewoodPoly littlewoodRecip
  rw [Finset.mul_sum]
  refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
  have hsub : N - (k : ℕ) + (k : ℕ) = N := Nat.sub_add_cancel hk
  have hpow : z ^ N * (z⁻¹) ^ (k : ℕ) = z ^ (N - (k : ℕ)) := by
    rw [inv_pow]
    calc z ^ N * (z ^ (k : ℕ))⁻¹
        = z ^ (N - (k : ℕ)) * z ^ (k : ℕ) * (z ^ (k : ℕ))⁻¹ := by rw [← pow_add, hsub]
      _ = z ^ (N - (k : ℕ)) := mul_inv_cancel_right₀ (pow_ne_zero _ hz) _
  have hrev_rev : (k.rev).rev = k := Fin.rev_rev k
  rw [hrev_rev]
  calc z ^ N * (signC (a k) * (z⁻¹) ^ (k : ℕ))
      = signC (a k) * (z ^ N * (z⁻¹) ^ (k : ℕ)) := by ring
    _ = signC (a k) * z ^ (N - (k : ℕ)) := by rw [hpow]
    _ = signC (a k) * z ^ (N + 1 - ((k : ℕ) + 1)) := by rw [Nat.succ_sub_succ_eq_sub]

/-- Exact reciprocal root bijection for `z ≠ 0`. -/
theorem littlewoodRecip_eq_zero_iff (N : ℕ) (a : Fin (N + 1) → Bool) {z : ℂ} (hz : z ≠ 0) :
    littlewoodRecip N a z = 0 ↔ littlewoodPoly N a z⁻¹ = 0 := by
  rw [← littlewoodRecip_eq N a hz, mul_eq_zero]
  simp [pow_ne_zero N hz]

/-- Single Horner recursion step `w_{k+1} = z * w_k + a_{k+1}`. -/
def hornerStep (z w a : ℂ) : ℂ := z * w + a

/-- Exact scaling/rotation law for adjacent states under identical translation `a`. -/
theorem hornerStep_diff (z w₁ w₂ a : ℂ) :
    hornerStep z w₁ a - hornerStep z w₂ a = z * (w₁ - w₂) := by
  unfold hornerStep; ring

/-- Distance scaling law `‖w₁' - w₂'‖ = ‖z‖ * ‖w₁ - w₂‖`. -/
theorem hornerStep_diff_norm (z w₁ w₂ a : ℂ) :
    ‖hornerStep z w₁ a - hornerStep z w₂ a‖ = ‖z‖ * ‖w₁ - w₂‖ := by
  rw [hornerStep_diff, norm_mul]

/-- The three exact scaling regimes (`‖z‖ < 1`, `‖z‖ = 1`, `‖z‖ > 1`). -/
theorem horner_regimes (z w₁ w₂ a : ℂ) (hne : w₁ ≠ w₂) :
    (‖z‖ < 1 → ‖hornerStep z w₁ a - hornerStep z w₂ a‖ < ‖w₁ - w₂‖) ∧
    (‖z‖ = 1 → ‖hornerStep z w₁ a - hornerStep z w₂ a‖ = ‖w₁ - w₂‖) ∧
    (1 < ‖z‖ → ‖w₁ - w₂‖ < ‖hornerStep z w₁ a - hornerStep z w₂ a‖) := by
  have hd : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hornerStep_diff_norm]; nlinarith
  · rw [hornerStep_diff_norm, h, one_mul]
  · rw [hornerStep_diff_norm]; nlinarith

/-- Recursive Horner evaluation of `P_N(z)` starting from the highest-degree coefficient. -/
def hornerEval : (N : ℕ) → (Fin (N + 1) → Bool) → ℂ → ℂ
  | 0, a, _ => signC (a 0)
  | N + 1, a, z =>
      hornerStep z (hornerEval N (fun k => a k.succ) z) (signC (a 0))

/-- Horner recursion computes `littlewoodPoly N a z` identically. -/
theorem hornerEval_eq_littlewoodPoly :
    ∀ (N : ℕ) (a : Fin (N + 1) → Bool) (z : ℂ),
      hornerEval N a z = littlewoodPoly N a z
  | 0, a, z => by simp [hornerEval, littlewoodPoly]
  | N + 1, a, z => by
      change z * hornerEval N (fun k => a k.succ) z + signC (a 0) =
        ∑ k : Fin (N + 2), signC (a k) * z ^ (k : ℕ)
      rw [hornerEval_eq_littlewoodPoly N (fun k => a k.succ) z, littlewoodPoly, Finset.mul_sum,
          add_comm]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one]
      exact congrArg (signC (a 0) + ·) (Finset.sum_congr rfl fun k _ => by
        simp only [Fin.val_succ, pow_succ']; ring)

/-- Analytical upper dimension bound function `min(2, log 2 / (-log r))` for binary IFS attractors. -/
noncomputable def dragonUpperDim (r : ℝ) : ℝ :=
  min 2 (Real.log 2 / (-Real.log r))

/-- At `r_min = 1/2`, the similarity dimension equals `1`. -/
theorem dragonUpperDim_half : dragonUpperDim (1 / 2) = 1 := by
  unfold dragonUpperDim
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  norm_num

/-- At `r_dim = 1/√2`, the similarity dimension reaches `2`. -/
theorem dragonUpperDim_inv_sqrt_two : dragonUpperDim (1 / Real.sqrt 2) = 2 := by
  unfold dragonUpperDim
  have hlog : -Real.log (1 / Real.sqrt 2) = Real.log 2 / 2 := by
    rw [one_div, Real.log_inv, neg_neg, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [hlog]
  have hdiv : Real.log 2 / (Real.log 2 / 2) = 2 := by field_simp [hpos]
  rw [hdiv, min_self]

/-- For `0 < r < 1`, `dragonUpperDim r < 2 ↔ r < 1 / √2`. -/
theorem dragonUpperDim_lt_two_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    dragonUpperDim r < 2 ↔ r < 1 / Real.sqrt 2 := by
  unfold dragonUpperDim
  have hneg_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [min_lt_iff]
  constructor
  · rintro (h | h)
    · norm_num at h
    · rw [div_lt_iff₀ hneg_pos] at h
      have hrlog : Real.log r < Real.log (1 / Real.sqrt 2) := by
        rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      exact (Real.log_lt_log_iff hr0 (by positivity)).mp hrlog
  · intro hlt
    right
    rw [div_lt_iff₀ hneg_pos]
    have hrlog : Real.log r < Real.log (1 / Real.sqrt 2) :=
      Real.log_lt_log hr0 hlt
    rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hrlog
    linarith

/-- For `0 < r < 1`, `dragonUpperDim r = 2 ↔ 1 / √2 ≤ r`. -/
theorem dragonUpperDim_eq_two_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    dragonUpperDim r = 2 ↔ 1 / Real.sqrt 2 ≤ r := by
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have := (dragonUpperDim_lt_two_iff hr0 hr1).mpr hlt
    linarith
  · intro hle
    unfold dragonUpperDim
    apply min_eq_left
    have hneg_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    rw [le_div_iff₀ hneg_pos]
    have hrlog : Real.log (1 / Real.sqrt 2) ≤ Real.log r :=
      Real.log_le_log (by positivity) hle
    rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hrlog
    linarith

/-- Uniform average over all `2^(N+1)` Littlewood sign vectors. -/
noncomputable def signAvgC (N : ℕ) (F : (Fin (N + 1) → Bool) → ℂ) : ℂ :=
  ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ a : Fin (N + 1) → Bool, F a

/-- Uniform real average over all `2^(N+1)` Littlewood sign vectors. -/
noncomputable def signAvgR (N : ℕ) (F : (Fin (N + 1) → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (N + 1))⁻¹ * ∑ a : Fin (N + 1) → Bool, F a

private lemma sum_signR_mul_eq_zero {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) :
    (∑ a : Fin (N + 1) → Bool, signR (a i) * signR (a j)) = 0 := by
  let flip : (Fin (N + 1) → Bool) ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun a k => if k = i then !a k else a k
      invFun := fun a k => if k = i then !a k else a k
      left_inv := fun a => by funext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun a => by funext k; by_cases hk : k = i <;> simp [hk] }
  have hneg : ∑ a : Fin (N + 1) → Bool, signR (a i) * signR (a j) =
      -(∑ a : Fin (N + 1) → Bool, signR (a i) * signR (a j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv flip (fun _ => by simp) fun a _ => ?_
    simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hij.symm]
    cases a i <;> cases a j <;> norm_num [signR]
  linarith

/-- Exact uniform sign orthogonality over `{-1, +1}^(N+1)`. -/
theorem sign_orthogonality (N : ℕ) (i j : Fin (N + 1)) :
    signAvgR N (fun a => signR (a i) * signR (a j)) = if i = j then 1 else 0 := by
  unfold signAvgR
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have h1 : ∀ a : Fin (N + 1) → Bool, signR (a i) * signR (a i) = 1 := fun a => by
      rw [← sq]; exact signR_sq (a i)
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hpos : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
    push_cast
    exact inv_mul_cancel₀ hpos
  · rw [ite_eq_right hij, sum_signR_mul_eq_zero hij, mul_zero]

/-- Complex sign orthogonality. -/
theorem sign_orthogonality_complex (N : ℕ) (i j : Fin (N + 1)) :
    signAvgC N (fun a => signC (a i) * signC (a j)) = if i = j then 1 else 0 := by
  have h := sign_orthogonality N i j
  unfold signAvgC
  have hcast : ((signAvgR N (fun a => signR (a i) * signR (a j)) : ℝ) : ℂ) =
      ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ a : Fin (N + 1) → Bool, signC (a i) * signC (a j) := by
    unfold signAvgR
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp [signC_ofReal]
  rw [← hcast, h]
  split_ifs <;> simp

/-- Scalar rotation-invariant energy `K_N(z) = ∑_{k=0}^N ‖z‖^{2k}`. -/
noncomputable def scalarEnergy (N : ℕ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ‖z‖ ^ (2 * k)

/-- Complex second moment `C_N(z) = ∑_{k=0}^N z^{2k}`. -/
def complexSecondMoment (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), z ^ (2 * k)

/-- Exact scalar energy identity `⟨|P_N(z)|²⟩ = K_N(z)`. -/
theorem avg_norm_sq_eq_scalarEnergy (N : ℕ) (z : ℂ) :
    signAvgC N (fun a => (‖littlewoodPoly N a z‖ ^ 2 : ℂ)) = (scalarEnergy N z : ℂ) := by
  have hpt : ∀ a : Fin (N + 1) → Bool,
      ((‖littlewoodPoly N a z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) := by
    intro a
    have hmul : ((‖littlewoodPoly N a z‖ ^ 2 : ℝ) : ℂ) =
        littlewoodPoly N a z * star (littlewoodPoly N a z) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul]
    unfold littlewoodPoly
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstar : star (signC (a j)) = signC (a j) := by cases a j <;> simp [signC]
    rw [star_mul', hstar]; ring
  unfold signAvgC
  dsimp only
  have hsum_eq : (∑ a : Fin (N + 1) → Bool, (‖littlewoodPoly N a z‖ : ℂ) ^ 2) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ a : Fin (N + 1) → Bool,
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) := by
    have h1 : (∑ a : Fin (N + 1) → Bool, (‖littlewoodPoly N a z‖ : ℂ) ^ 2) =
        ∑ a : Fin (N + 1) → Bool, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) :=
      Finset.sum_congr rfl fun a _ => by rw [← Complex.ofReal_pow]; exact hpt a
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum_eq, Finset.mul_sum]
  have hinner : ∀ i : Fin (N + 1),
      ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ j : Fin (N + 1), ∑ a : Fin (N + 1) → Bool,
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) =
      ((‖z‖ ^ (2 * (i : ℕ)) : ℝ) : ℂ) := by
    intro i
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin (N + 1),
        ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ a : Fin (N + 1) → Bool,
          (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) =
        if i = j then ((‖z‖ ^ (2 * (i : ℕ)) : ℝ) : ℂ) else 0 := by
      intro j
      rw [← Finset.sum_mul, ← mul_assoc]
      change signAvgC N (fun a => signC (a i) * signC (a j)) * (z ^ (i : ℕ) * star (z ^ (j : ℕ))) = _
      rw [sign_orthogonality_complex]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_comm, Complex.star_def,
          Complex.conj_mul', norm_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm (i : ℕ) 2]
      · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq Finset.univ i]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold scalarEnergy
  rw [Finset.sum_range]
  push_cast
  rfl

/-- Exact complex second-moment identity `⟨P_N(z)²⟩ = C_N(z)`. -/
theorem avg_sq_eq_complexSecondMoment (N : ℕ) (z : ℂ) :
    signAvgC N (fun a => littlewoodPoly N a z ^ 2) = complexSecondMoment N z := by
  have hpt : ∀ a : Fin (N + 1) → Bool,
      littlewoodPoly N a z ^ 2 =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * z ^ (j : ℕ)) := by
    intro a
    rw [sq]
    unfold littlewoodPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold signAvgC
  have hsum_eq : (∑ a : Fin (N + 1) → Bool, littlewoodPoly N a z ^ 2) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ a : Fin (N + 1) → Bool,
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * z ^ (j : ℕ)) := by
    rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum_eq, Finset.mul_sum]
  have hinner : ∀ i : Fin (N + 1),
      ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ j : Fin (N + 1), ∑ a : Fin (N + 1) → Bool,
        (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * z ^ (j : ℕ)) =
      z ^ (2 * (i : ℕ)) := by
    intro i
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin (N + 1),
        ((2 : ℂ) ^ (N + 1))⁻¹ * ∑ a : Fin (N + 1) → Bool,
          (signC (a i) * signC (a j)) * (z ^ (i : ℕ) * z ^ (j : ℕ)) =
        if i = j then z ^ (2 * (i : ℕ)) else 0 := by
      intro j
      rw [← Finset.sum_mul, ← mul_assoc]
      change signAvgC N (fun a => signC (a i) * signC (a j)) * (z ^ (i : ℕ) * z ^ (j : ℕ)) = _
      rw [sign_orthogonality_complex]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, ← pow_add, ← two_mul]
      · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq Finset.univ i]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold complexSecondMoment
  rw [Finset.sum_range]

/-- Closed geometric form of `K_N(z)` for `‖z‖ ≠ 1`. -/
theorem scalarEnergy_closed_form (N : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    scalarEnergy N z = (1 - ‖z‖ ^ (2 * (N + 1))) / (1 - ‖z‖ ^ 2) := by
  unfold scalarEnergy
  have hr2 : ‖z‖ ^ 2 ≠ 1 := by
    intro h
    have hn : 0 ≤ ‖z‖ := norm_nonneg z
    have : ‖z‖ = 1 := by nlinarith
    exact hz this
  have hsum : (∑ k ∈ Finset.range (N + 1), ‖z‖ ^ (2 * k)) =
      ∑ k ∈ Finset.range (N + 1), (‖z‖ ^ 2) ^ k :=
    Finset.sum_congr rfl fun k _ => pow_mul ‖z‖ 2 k
  rw [hsum, geom_sum_eq hr2, ← pow_mul]
  have hne : ‖z‖ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2
  have hne' : 1 - ‖z‖ ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  field_simp [hne, hne']
  ring

/-- Closed geometric form of `C_N(z)` for `z² ≠ 1`. -/
theorem complexSecondMoment_closed_form (N : ℕ) {z : ℂ} (hz : z ^ 2 ≠ 1) :
    complexSecondMoment N z = (1 - z ^ (2 * (N + 1))) / (1 - z ^ 2) := by
  unfold complexSecondMoment
  have hsum : (∑ k ∈ Finset.range (N + 1), z ^ (2 * k)) =
      ∑ k ∈ Finset.range (N + 1), (z ^ 2) ^ k :=
    Finset.sum_congr rfl fun k _ => pow_mul z 2 k
  rw [hsum, geom_sum_eq hz, ← pow_mul]
  have hne : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hne' : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hne, hne']
  ring

/-- Triangle inequality `‖C_N(z)‖ ≤ K_N(z)`. -/
theorem norm_complexSecondMoment_le_scalarEnergy (N : ℕ) (z : ℂ) :
    ‖complexSecondMoment N z‖ ≤ scalarEnergy N z := by
  unfold complexSecondMoment scalarEnergy
  calc ‖∑ k ∈ Finset.range (N + 1), z ^ (2 * k)‖
      ≤ ∑ k ∈ Finset.range (N + 1), ‖z ^ (2 * k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (N + 1), ‖z‖ ^ (2 * k) :=
        Finset.sum_congr rfl fun k _ => norm_pow z (2 * k)

/-- `K_N(z) ≥ 1 > 0` for all `N` and `z` (from the `k = 0` term). -/
theorem scalarEnergy_pos (N : ℕ) (z : ℂ) : 0 < scalarEnergy N z := by
  unfold scalarEnergy
  have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have hnn : ∀ k ∈ Finset.range (N + 1), 0 ≤ ‖z‖ ^ (2 * k) := fun k _ => by positivity
  calc (0 : ℝ) < 1 := by norm_num
    _ = ‖z‖ ^ (2 * 0) := by simp
    _ ≤ ∑ k ∈ Finset.range (N + 1), ‖z‖ ^ (2 * k) := Finset.single_le_sum hnn h0

/-- The `2 × 2` real covariance matrix `Σ(K, C) = (1/2) [[K + Re C, Im C], [Im C, K - Re C]]`. -/
noncomputable def covMatrix (K : ℝ) (C : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(K + C.re) / 2, C.im / 2; C.im / 2, (K - C.re) / 2]

/-- Exact entrywise identity: sign-averaged real covariance matrix equals `covMatrix K_N C_N`. -/
theorem avg_covMatrix_eq (N : ℕ) (z : ℂ) :
    !![signAvgR N (fun a => (littlewoodPoly N a z).re ^ 2),
       signAvgR N (fun a => (littlewoodPoly N a z).re * (littlewoodPoly N a z).im);
       signAvgR N (fun a => (littlewoodPoly N a z).re * (littlewoodPoly N a z).im),
       signAvgR N (fun a => (littlewoodPoly N a z).im ^ 2)] =
    covMatrix (scalarEnergy N z) (complexSecondMoment N z) := by
  have hK : signAvgR N (fun a => ‖littlewoodPoly N a z‖ ^ 2) = scalarEnergy N z := by
    have h := congrArg Complex.re (avg_norm_sq_eq_scalarEnergy N z)
    have hre : (signAvgC N (fun a => (‖littlewoodPoly N a z‖ ^ 2 : ℂ))).re =
        signAvgR N (fun a => ‖littlewoodPoly N a z‖ ^ 2) := by
      unfold signAvgC signAvgR
      have h1 : ((2 : ℂ) ^ (N + 1))⁻¹ = ((((2 : ℝ) ^ (N + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [hre] using h
  have hCre : signAvgR N (fun a => (littlewoodPoly N a z ^ 2).re) = (complexSecondMoment N z).re := by
    have h := congrArg Complex.re (avg_sq_eq_complexSecondMoment N z)
    have hre : (signAvgC N (fun a => littlewoodPoly N a z ^ 2)).re =
        signAvgR N (fun a => (littlewoodPoly N a z ^ 2).re) := by
      unfold signAvgC signAvgR
      have h1 : ((2 : ℂ) ^ (N + 1))⁻¹ = ((((2 : ℝ) ^ (N + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre] at h; exact h
  have hCim : signAvgR N (fun a => (littlewoodPoly N a z ^ 2).im) = (complexSecondMoment N z).im := by
    have h := congrArg Complex.im (avg_sq_eq_complexSecondMoment N z)
    have him : (signAvgC N (fun a => littlewoodPoly N a z ^ 2)).im =
        signAvgR N (fun a => (littlewoodPoly N a z ^ 2).im) := by
      unfold signAvgC signAvgR
      have h1 : ((2 : ℂ) ^ (N + 1))⁻¹ = ((((2 : ℝ) ^ (N + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.im_ofReal_mul, Complex.im_sum]
    rw [him] at h; exact h
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_sq : ∀ w : ℂ, (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := fun w => by
    rw [sq, Complex.mul_re]; ring
  have him_sq : ∀ w : ℂ, (w ^ 2).im = 2 * (w.re * w.im) := fun w => by
    rw [sq, Complex.mul_im]; ring
  have h00 : signAvgR N (fun a => (littlewoodPoly N a z).re ^ 2) =
      (scalarEnergy N z + (complexSecondMoment N z).re) / 2 := by
    rw [← hK, ← hCre]; unfold signAvgR
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hpt : ∀ a, (littlewoodPoly N a z).re ^ 2 =
        (‖littlewoodPoly N a z‖ ^ 2 + (littlewoodPoly N a z ^ 2).re) / 2 := fun a => by
      rw [hnorm_sq, hre_sq]; ring
    rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_div]; ring
  have h11 : signAvgR N (fun a => (littlewoodPoly N a z).im ^ 2) =
      (scalarEnergy N z - (complexSecondMoment N z).re) / 2 := by
    rw [← hK, ← hCre]; unfold signAvgR
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ a, (littlewoodPoly N a z).im ^ 2 =
        (‖littlewoodPoly N a z‖ ^ 2 - (littlewoodPoly N a z ^ 2).re) / 2 := fun a => by
      rw [hnorm_sq, hre_sq]; ring
    rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_div]; ring
  have h01 : signAvgR N (fun a => (littlewoodPoly N a z).re * (littlewoodPoly N a z).im) =
      (complexSecondMoment N z).im / 2 := by
    rw [← hCim]; unfold signAvgR
    have hpt : ∀ a, (littlewoodPoly N a z).re * (littlewoodPoly N a z).im =
        (littlewoodPoly N a z ^ 2).im / 2 := fun a => by rw [him_sq]; ring
    rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_div]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [covMatrix, h00, h01, h11]

/-- Trace identity `tr Σ(K, C) = K`. -/
theorem covMatrix_trace (K : ℝ) (C : ℂ) : Matrix.trace (covMatrix K C) = K := by
  simp [covMatrix, Matrix.trace, Fin.sum_univ_two]; ring

/-- Determinant identity `det Σ(K, C) = (K² - |C|²) / 4`. -/
theorem covMatrix_det (K : ℝ) (C : ℂ) :
    Matrix.det (covMatrix K C) = (K ^ 2 - ‖C‖ ^ 2) / 4 := by
  simp only [covMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Exact characteristic equation at both eigenvalues `λ_± = (K ± ‖C‖) / 2`. -/
theorem covMatrix_eigenvalue_det (K : ℝ) (C : ℂ) (s : ℝ) (hs : s ^ 2 = 1) :
    Matrix.det (covMatrix K C - ((K + s * ‖C‖) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  simp only [covMatrix, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_one, mul_zero,
    sub_zero]
  have hnorm : ‖C‖ ^ 2 = C.re ^ 2 + C.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith

/-- Explicit principal eigenvector at angle `θ = (arg C) / 2` for `C ≠ 0`. -/
theorem covMatrix_principal_eigenvector (K : ℝ) {C : ℂ} (hC : C ≠ 0) :
    let θ := Complex.arg C / 2
    let v : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
    covMatrix K C *ᵥ v = ((K + ‖C‖) / 2) • v := by
  intro θ v
  have hcos2 : Real.cos (2 * θ) = C.re / ‖C‖ := by
    rw [show 2 * θ = Complex.arg C by dsimp [θ]; ring]
    exact Complex.cos_arg hC
  have hsin2 : Real.sin (2 * θ) = C.im / ‖C‖ := by
    rw [show 2 * θ = Complex.arg C by dsimp [θ]; ring]
    exact Complex.sin_arg C
  have hn_ne : ‖C‖ ≠ 0 := norm_ne_zero_iff.mpr hC
  have hre : C.re = ‖C‖ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    have htrig : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [← htrig, hcos2]; field_simp [hn_ne]
  have him : C.im = ‖C‖ * (2 * Real.sin θ * Real.cos θ) := by
    rw [← Real.sin_two_mul, hsin2]; field_simp [hn_ne]
  have hpyth := Real.sin_sq_add_cos_sq θ
  ext i; fin_cases i
  · simp [covMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hre, him]
    linear_combination (‖C‖ * Real.cos θ / 2) * hpyth
  · simp [covMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hre, him]
    linear_combination (‖C‖ * Real.sin θ / 2) * hpyth

/-- Positive semidefiniteness of `Σ_N(z)` via `xᵀ Σ_N(z) x ≥ 0`. -/
theorem covMatrix_posSemidef (N : ℕ) (z : ℂ) (v : Fin 2 → ℝ) :
    0 ≤ dotProduct v (covMatrix (scalarEnergy N z) (complexSecondMoment N z) *ᵥ v) := by
  set K := scalarEnergy N z
  set C := complexSecondMoment N z
  have hle : ‖C‖ ≤ K := norm_complexSecondMoment_le_scalarEnergy N z
  have hK : 0 ≤ K := (scalarEnergy_pos N z).le
  have hquad : dotProduct v (covMatrix K C *ᵥ v) =
      (K * (v 0 ^ 2 + v 1 ^ 2) + (C.re * (v 0 ^ 2 - v 1 ^ 2) + 2 * C.im * (v 0 * v 1))) / 2 := by
    simp [covMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  have hcs : |C.re * (v 0 ^ 2 - v 1 ^ 2) + 2 * C.im * (v 0 * v 1)| ≤
      ‖C‖ * (v 0 ^ 2 + v 1 ^ 2) := by
    have hsq : (C.re * (v 0 ^ 2 - v 1 ^ 2) + 2 * C.im * (v 0 * v 1)) ^ 2 ≤
        (‖C‖ * (v 0 ^ 2 + v 1 ^ 2)) ^ 2 := by
      have hnorm : ‖C‖ ^ 2 = C.re ^ 2 + C.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hring : (v 0 ^ 2 - v 1 ^ 2) ^ 2 + (2 * (v 0 * v 1)) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by ring
      rw [mul_pow, hnorm, ← hring]
      nlinarith [sq_nonneg (C.re * (2 * (v 0 * v 1)) - C.im * (v 0 ^ 2 - v 1 ^ 2))]
    have hrhs_nn : 0 ≤ ‖C‖ * (v 0 ^ 2 + v 1 ^ 2) := by positivity
    exact abs_le_of_sq_le_sq hsq hrhs_nn
  have h1 := (abs_le.mp hcs).1
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Normalized anisotropy measure `A(K, C) = ‖C‖ / K`. -/
noncomputable def anisotropy (K : ℝ) (C : ℂ) : ℝ := ‖C‖ / K

/-- Exact equality `(λ_+ - λ_-) / (λ_+ + λ_-) = ‖C‖ / K`. -/
theorem anisotropy_eq_eig_ratio (K : ℝ) (C : ℂ) :
    ((K + ‖C‖) / 2 - (K - ‖C‖) / 2) / ((K + ‖C‖) / 2 + (K - ‖C‖) / 2) = anisotropy K C := by
  unfold anisotropy
  have hnum : (K + ‖C‖) / 2 - (K - ‖C‖) / 2 = ‖C‖ := by ring
  have hden : (K + ‖C‖) / 2 + (K - ‖C‖) / 2 = K := by ring
  rw [hnum, hden]

/-- Interior limit of scalar energy: `K_N(z) → 1 / (1 - ‖z‖²)` for `‖z‖ < 1`. -/
theorem scalarEnergy_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N => scalarEnergy N z) atTop (𝓝 (1 / (1 - ‖z‖ ^ 2))) := by
  have hr2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hpow : Tendsto (fun N : ℕ => (‖z‖ ^ 2) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr2).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N : ℕ => (1 - (‖z‖ ^ 2) ^ (N + 1)) / (1 - ‖z‖ ^ 2)) atTop
      (𝓝 ((1 - 0) / (1 - ‖z‖ ^ 2))) :=
    (tendsto_const_nhds.sub hpow).div_const (1 - ‖z‖ ^ 2)
  rw [sub_zero] at hlim
  refine hlim.congr fun N => ?_
  rw [scalarEnergy_closed_form N hz.ne, pow_mul]

/-- Interior limit of complex second moment: `C_N(z) → 1 / (1 - z²)` for `‖z‖ < 1`. -/
theorem complexSecondMoment_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N => complexSecondMoment N z) atTop (𝓝 (1 / (1 - z ^ 2))) := by
  have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz2_ne : z ^ 2 ≠ 1 := by intro h; rw [h, norm_one] at hz2_lt; norm_num at hz2_lt
  have hpow : Tendsto (fun N : ℕ => (z ^ 2) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz2_lt).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N : ℕ => (1 - (z ^ 2) ^ (N + 1)) / (1 - z ^ 2)) atTop
      (𝓝 ((1 - 0) / (1 - z ^ 2))) :=
    (tendsto_const_nhds.sub hpow).div_const (1 - z ^ 2)
  rw [sub_zero] at hlim
  refine hlim.congr fun N => ?_
  rw [complexSecondMoment_closed_form N hz2_ne, pow_mul]

/-- Interior limit of anisotropy: `A_N(z) → (1 - ‖z‖²) / ‖1 - z²‖` for `‖z‖ < 1`. -/
theorem anisotropy_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N => anisotropy (scalarEnergy N z) (complexSecondMoment N z)) atTop
      (𝓝 ((1 - ‖z‖ ^ 2) / ‖1 - z ^ 2‖)) := by
  have hK := scalarEnergy_tendsto hz
  have hC := (complexSecondMoment_tendsto hz).norm
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hlim := hC.div hK (by positivity)
  have hval : ‖1 / (1 - z ^ 2)‖ / (1 / (1 - ‖z‖ ^ 2)) = (1 - ‖z‖ ^ 2) / ‖1 - z ^ 2‖ := by
    rw [norm_div, norm_one, one_div, one_div, div_inv_eq_mul, inv_mul_eq_div]
  rw [hval] at hlim
  exact hlim

/-- Exact bounds `0 < (1 - ‖z‖²) / ‖1 - z²‖ ≤ 1` for `‖z‖ < 1`. -/
theorem anisotropy_inf_bounds {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (1 - ‖z‖ ^ 2) / ‖1 - z ^ 2‖ ∧ (1 - ‖z‖ ^ 2) / ‖1 - z ^ 2‖ ≤ 1 := by
  have hnum : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have htri : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z ^ 2)
    simpa [norm_pow] using h
  have hden : 0 < ‖1 - z ^ 2‖ := lt_of_lt_of_le hnum htri
  exact ⟨div_pos hnum hden, (div_le_one hden).mpr htri⟩

/-- Exact tail-extension root-shift decomposition connecting `P_{N+m}(α + h)` to `P_N'(α) * h`. -/
theorem littlewood_tail_shift_decomp (P : Polynomial ℂ) (α h : ℂ) (tail : ℂ → ℂ)
    (hroot : P.eval α = 0) :
    ∃ Q : ℂ,
      P.eval (α + h) + (α + h) * tail (α + h) =
      P.derivative.eval α * h + h ^ 2 * Q + (α + h) * tail (α + h) := by
  have htaylor : ∀ R : Polynomial ℂ, ∃ Q : ℂ,
      R.eval (α + h) = R.eval α + R.derivative.eval α * h + h ^ 2 * Q := by
    intro R
    induction R using Polynomial.induction_on' with
    | add r s hr hs =>
        rcases hr with ⟨Qr, hQr⟩
        rcases hs with ⟨Qs, hQs⟩
        refine ⟨Qr + Qs, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.derivative_add]
        linear_combination hQr + hQs
    | monomial n c =>
        have hdirect : ∀ m : ℕ, ∃ Q : ℂ,
            (α + h) ^ m = α ^ m + (m : ℂ) * α ^ (m - 1) * h + h ^ 2 * Q := by
          intro m
          induction m with
          | zero => exact ⟨0, by simp⟩
          | succ m ihm =>
              rcases ihm with ⟨Qm, hQm⟩
              cases m with
              | zero => exact ⟨0, by simp⟩
              | succ r =>
                  refine ⟨α * Qm + (r + 1 : ℂ) * α ^ r + h * Qm, ?_⟩
                  rw [pow_succ, hQm]
                  simp only [Nat.add_sub_cancel, pow_succ]
                  push_cast; ring
        rcases hdirect n with ⟨Qd, hQd⟩
        refine ⟨c * Qd, ?_⟩
        simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
        linear_combination c * hQd
  rcases htaylor P with ⟨Q, hQ⟩
  exact ⟨Q, by rw [hQ, hroot, zero_add]⟩

end CasuCasu.LittlewoodSpectralGeometry
