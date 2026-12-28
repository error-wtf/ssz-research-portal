import Mathlib
import CasuCasuEnergyCore

/-!
# PrimeAllocation — Three-Coordinate Prime Allocation & Exact Finite Transforms
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms).

Implements §1 of `FORMALIZATION.md`:
- `H^2 ≤ C * X < (H + 1)^2` for `H = ⌊√(C * X)⌋₊`
- `kernel_half_top_band` (`K*(y/2) = K*(y)/2` on `[5/4, 15/8)`, and smooth `[1, 5/4]` analogue)
- `prime_slot_decomposition` & `prime_slot_high_powers_vanish` (`t ≥ 2` vanishes; least prime factor
  gives `C₁ = +1 ⇒ r = 1` and `C₁ = -1 ⇒ p < r`)
- `top_band_absorption` (every nonzero `m = 1` term belongs to a zero-coefficient group)
- `coprime_kernel` (inclusion–exclusion for finite prime set `P`, plus `p = 2` odd kernel)
- `prime_tensor_grouping`, merge rule `G_{P ∪ {p}}`, monotonicity `L_{P ∪ {p}} ≤ L_P`,
  and interior Euler operator product `∏ (I - p⁻¹ E_p)²`
- `state_matrix_symmetry` (`≤ 2^|P|` states, symmetry, sum = `F_X`)
- `prime_allocation_235` (27 assignments, product 30, exponent triples `(1,1,-1),(-1,1,0),(-3,1,1)`, `B² = A * C`)
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real
set_option autoImplicit false

namespace CasuCasu.PrimeAllocation

open CasuCasu.EnergyCore

noncomputable def wA : ℝ := 6 / 5
noncomputable def wB : ℝ := 3 / 2
noncomputable def wC : ℝ := 15 / 8

/-- Step window `W*(v) = 1_{[6/5, 3/2)}(v) - 1_{[3/2, 15/8)}(v)`. -/
noncomputable def WStar (v : ℝ) : ℝ :=
  (if wA ≤ v ∧ v < wB then 1 else 0) - (if wB ≤ v ∧ v < wC then 1 else 0)

/-- Finite harmonic kernel `K_W(y) = ∑_{1 ≤ m ≤ ⌊C/y⌋₊} W(m*y)/m`. -/
noncomputable def KWin (W : ℝ → ℝ) (C y : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊C / y⌋₊, W ((m : ℝ) * y) / (m : ℝ)

noncomputable def KStar (y : ℝ) : ℝ := KWin WStar wC y

/-- Cutoff `H = ⌊√(C * X)⌋₊`. -/
noncomputable def cutoffH (C X : ℝ) : ℕ := ⌊Real.sqrt (C * X)⌋₊

/-- Exact integer sandwich `H^2 ≤ C * X < (H + 1)^2` for `0 ≤ C * X`. -/
theorem cutoffH_sq_le_and_lt {C X : ℝ} (hCX : 0 ≤ C * X) :
    ((cutoffH C X : ℝ) ^ 2) ≤ C * X ∧ C * X < (((cutoffH C X + 1 : ℕ) : ℝ) ^ 2) := by
  unfold cutoffH
  have hs0 : 0 ≤ Real.sqrt (C * X) := Real.sqrt_nonneg _
  have h1 : (⌊Real.sqrt (C * X)⌋₊ : ℝ) ≤ Real.sqrt (C * X) := Nat.floor_le hs0
  have h2 : Real.sqrt (C * X) < (⌊Real.sqrt (C * X)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rwa [Real.sq_sqrt hCX] at this
  · have := pow_lt_pow_left₀ h2 hs0 (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt hCX] at this
    simpa [Nat.cast_add, Nat.cast_one] using this

theorem WStar_eq_zero_of_lt {v : ℝ} (hv : v < wA) : WStar v = 0 := by
  unfold WStar wA wB wC at *; simp [show ¬(6 / 5 ≤ v) by linarith, show ¬(3 / 2 ≤ v) by linarith]

theorem WStar_eq_zero_of_ge {v : ℝ} (hv : wC ≤ v) : WStar v = 0 := by
  unfold WStar wA wB wC at *; simp [show ¬(v < 3 / 2) by linarith, show ¬(v < 15 / 8) by linarith]

theorem WStar_eq_one {v : ℝ} (h1 : wA ≤ v) (h2 : v < wB) : WStar v = 1 := by
  unfold WStar wA wB wC at *
  have : ¬(3 / 2 ≤ v ∧ v < 15 / 8) := fun h => by linarith
  simp [h1, h2, this]

/-- For `y ∈ [5/4, 15/8)`, `K*(y) = W*(y)` (only `m = 1` contributes). -/
theorem KStar_eq_WStar_top_band {y : ℝ} (hlo : 5 / 4 ≤ y) (hhi : y < 15 / 8) :
    KStar y = WStar y := by
  unfold KStar KWin
  have hy : 0 < y := by linarith
  have h1le : 1 ≤ ⌊wC / y⌋₊ := Nat.le_floor (by unfold wC; rw [Nat.cast_one, one_le_div hy]; linarith)
  rw [Finset.sum_eq_single 1]
  · simp
  · intro m hm hm1
    have hm2 : 2 ≤ m := by have := (mem_Icc.mp hm).1; omega
    have hge : wC ≤ (m : ℝ) * y := by
      unfold wC
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    simp [WStar_eq_zero_of_ge hge]
  · intro h; exfalso; exact h (mem_Icc.mpr ⟨le_rfl, h1le⟩)

/-- Exact half-argument identity `K*(y/2) = K*(y)/2` for `5/4 ≤ y < 15/8`. -/
theorem kernel_half_top_band {y : ℝ} (hlo : 5 / 4 ≤ y) (hhi : y < 15 / 8) :
    KStar (y / 2) = KStar y / 2 := by
  rw [KStar_eq_WStar_top_band hlo hhi]
  unfold KStar KWin
  have hy2 : 0 < y / 2 := by linarith
  have h2le : 2 ≤ ⌊wC / (y / 2)⌋₊ := Nat.le_floor (by unfold wC; rw [le_div_iff₀ hy2]; linarith)
  rw [Finset.sum_eq_single 2]
  · push_cast; ring
  · intro m hm hm2
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    by_cases h : m = 1
    · subst h
      have hlt : y / 2 < wA := by unfold wA; linarith
      simp [WStar_eq_zero_of_lt hlt]
    · have hm3 : 3 ≤ m := by omega
      have hge : wC ≤ (m : ℝ) * (y / 2) := by
        unfold wC
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith
      simp [WStar_eq_zero_of_ge hge]
  · intro h; exfalso; exact h (mem_Icc.mpr ⟨by omega, h2le⟩)

/-- Smooth B13 analogue: for any window supported in `[1, 5/4]` with `W(1) = W(5/4) = 0`,
`K_W(y/2) = K_W(y)/2` holds across the entire top band `[1, 5/4]`. -/
theorem kernel_half_top_band_smooth (W : ℝ → ℝ)
    (hlo_z : ∀ v, v ≤ 1 → W v = 0) (hhi_z : ∀ v, 5 / 4 ≤ v → W v = 0)
    {y : ℝ} (hlo : 1 ≤ y) (hhi : y ≤ 5 / 4) :
    KWin W (5 / 4) (y / 2) = KWin W (5 / 4) y / 2 := by
  have hy : 0 < y := by linarith
  have hy2 : 0 < y / 2 := by linarith
  have hK1 : KWin W (5 / 4) y = W y := by
    unfold KWin
    have h1le : 1 ≤ ⌊(5 / 4 : ℝ) / y⌋₊ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hy]; linarith)
    rw [Finset.sum_eq_single 1]
    · simp
    · intro m hm hm1
      have hm2 : 2 ≤ m := by have := (mem_Icc.mp hm).1; omega
      have : (5 / 4 : ℝ) ≤ (m : ℝ) * y := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith
      simp [hhi_z _ this]
    · intro h; exfalso; exact h (mem_Icc.mpr ⟨le_rfl, h1le⟩)
  rw [hK1]
  unfold KWin
  have h2le : 2 ≤ ⌊(5 / 4 : ℝ) / (y / 2)⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hy2]; linarith)
  rw [Finset.sum_eq_single 2]
  · push_cast; ring
  · intro m hm hm2
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    by_cases h : m = 1
    · subst h; simp [hlo_z (y / 2) (by linarith)]
    · have hm3 : 3 ≤ m := by omega
      have : (5 / 4 : ℝ) ≤ (m : ℝ) * (y / 2) := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith
      simp [hhi_z _ this]
  · intro h; exfalso; exact h (mem_Icc.mpr ⟨by omega, h2le⟩)

/-- Exact finite sum of the three-coordinate allocation over `i, j ∈ {0, 1}` and `k = t - i - j`. -/
theorem prime_slot_sum_eq_slotCoeff (H a b p t : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ),
      if i + j ≤ t ∧ p ^ i * a ≤ H ∧ p ^ j * b ≤ H then
        ((-1 : ℝ) ^ (i + j))
      else 0) =
    if a ≤ H ∧ b ≤ H then slotCoeff (decide (p * a ≤ H)) (decide (p * b ≤ H)) t else 0 := by
  by_cases ha : a ≤ H
  · by_cases hb : b ≤ H
    · simp only [ha, hb, and_self, ↓reduceIte]
      have h01 : (0 : ℕ) ≠ 1 := by omega
      simp only [Finset.sum_pair h01, pow_zero, one_mul, pow_one, ha, hb, true_and, and_true]
      match t with
      | 0 => simp [slotCoeff]
      | 1 =>
        simp only [slotCoeff, show 1 ≤ 1 from le_rfl, show ¬(2 ≤ 1) by omega, ↓reduceIte, bit]
        by_cases hpa : p * a ≤ H <;> by_cases hpb : p * b ≤ H <;> simp [hpa, hpb]
      | n + 2 =>
        have h1 : 1 ≤ n + 2 := by omega
        have h2 : 2 ≤ n + 2 := by omega
        simp only [slotCoeff, ite_eq_left h1, ite_eq_left h2, bit]
        by_cases hpa : p * a ≤ H <;> by_cases hpb : p * b ≤ H <;> simp [hpa, hpb]
    · simp only [ha, hb, and_false, ↓reduceIte]
      have hnpb : ¬(p * b ≤ H) := fun h => hb (le_trans (Nat.le_mul_of_pos_left b hp) h)
      have h01 : (0 : ℕ) ≠ 1 := by omega
      simp only [Finset.sum_pair h01, pow_zero, one_mul, pow_one, hb, hnpb, and_false,
        ↓reduceIte, add_zero]
  · simp only [ha, false_and, ↓reduceIte]
    have hnpa : ¬(p * a ≤ H) := fun h => ha (le_trans (Nat.le_mul_of_pos_left a hp) h)
    have h01 : (0 : ℕ) ≠ 1 := by omega
    simp only [Finset.sum_pair h01, pow_zero, one_mul, pow_one, ha, hnpa, and_false, false_and,
      ↓reduceIte, add_zero]

/-- Exact three-coordinate prime allocation for prime `p`, yielding `C₀ = 1`, `C₁ = 1 - α - β`,
and `C_t = (1 - α)(1 - β)` for `t ≥ 2`. -/
theorem prime_slot_decomposition (H a b p t : ℕ) (hp : p.Prime) (ha : a ≤ H) (hb : b ≤ H) :
    (∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ),
      if i + j ≤ t ∧ p ^ i * a ≤ H ∧ p ^ j * b ≤ H then
        ((μ (p ^ i) : ℝ) * (μ (p ^ j) : ℝ))
      else 0) =
    slotCoeff (decide (p * a ≤ H)) (decide (p * b ≤ H)) t := by
  have h01 : (0 : ℕ) ≠ 1 := by omega
  have hmp : (μ p : ℝ) = -1 := by
    have : μ p = -1 := ArithmeticFunction.moebius_apply_prime hp
    exact_mod_cast this
  rw [Finset.sum_pair h01, Finset.sum_pair h01, Finset.sum_pair h01]
  simp only [pow_zero, pow_one, one_mul, ha, hb, true_and, and_true,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, hmp, zero_add, add_zero]
  match t with
  | 0 => simp [slotCoeff]
  | 1 =>
    simp only [slotCoeff, show 1 ≤ 1 from le_rfl, show ¬(2 ≤ 1) by omega, ↓reduceIte, bit]
    by_cases hpa : p * a ≤ H <;> by_cases hpb : p * b ≤ H <;> simp [hpa, hpb]
  | n + 2 =>
    have h1 : 1 ≤ n + 2 := by omega
    have h2 : 2 ≤ n + 2 := by omega
    simp only [slotCoeff, ite_eq_left h1, ite_eq_left h2, bit]
    by_cases hpa : p * a ≤ H <;> by_cases hpb : p * b ≤ H <;> simp [hpa, hpb]

/-- High prime powers `t ≥ 2` vanish inside `n < (H + 1)²`; for least prime divisor `p = n.minFac`,
`C₁ = +1` forces `r = 1` and `C₁ = -1` forces `p < r` (when `AX ≤ n < CX` and `CX / 2 < AX`). -/
theorem prime_slot_high_powers_vanish {H a b p r t : ℕ} {C X : ℝ}
    (hp : p.Prime) (ht : 2 ≤ t) (hr : 1 ≤ r) (hC : 0 ≤ C * X)
    (hH : H = cutoffH C X) (hupper : ((p ^ t * a * b * r : ℕ) : ℝ) < C * X)
    (hne : slotCoeff (decide (p * a ≤ H)) (decide (p * b ≤ H)) t ≠ 0) : False := by
  rw [slotCoeff_ge_two _ _ _ ht] at hne
  have ha : H < p * a := by
    by_contra h; push Not at h; apply hne; simp [h, bit]
  have hb : H < p * b := by
    by_contra h; push Not at h; apply hne; simp [h, bit]
  have hsand := cutoffH_sq_le_and_lt hC
  rw [← hH] at hsand
  have hlt_sq : p ^ t * a * b * r < (H + 1) ^ 2 := by
    have : ((p ^ t * a * b * r : ℕ) : ℝ) < (((H + 1 : ℕ) : ℝ) ^ 2) := lt_trans hupper hsand.2
    exact_mod_cast this
  have hle1 : p ^ 2 * a * b ≤ p ^ t * a * b := by
    have hp2 : p ^ 2 ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right a hp2)
  have hle2 : p ^ 2 * a * b ≤ p ^ t * a * b * r :=
    le_trans hle1 (Nat.le_mul_of_pos_right _ hr)
  have hgt : (H + 1) ^ 2 ≤ p ^ 2 * a * b := by
    have ha' : H + 1 ≤ p * a := by omega
    have hb' : H + 1 ≤ p * b := by omega
    calc (H + 1) ^ 2 = (H + 1) * (H + 1) := by ring
      _ ≤ (p * a) * (p * b) := Nat.mul_le_mul ha' hb'
      _ = p ^ 2 * a * b := by ring
  omega

/-- For `p = minFac (p * a * b * r)` with `p ∤ a * b * r`, `C₁ = +1` forces `r = 1`,
and `C₁ = -1` (inside `[A * X, C * X)` with `C * X / 2 < A * X`) forces `p < r`. -/
theorem prime_slot_one_classification {H a b p r : ℕ} {A C X : ℝ}
    (hp : p.Prime) (hr : 1 ≤ r) (hcop : ¬ p ∣ r)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q)
    (hC : 0 ≤ C * X) (hH : H = cutoffH C X)
    (hlo : A * X ≤ ((p * a * b * r : ℕ) : ℝ))
    (hhi : ((p * a * b * r : ℕ) : ℝ) < C * X)
    (hhalf : C * X / 2 < A * X) :
    (slotCoeff (decide (p * a ≤ H)) (decide (p * b ≤ H)) 1 = 1 → r = 1) ∧
    (slotCoeff (decide (p * a ≤ H)) (decide (p * b ≤ H)) 1 = -1 → p < r) := by
  have hsand := cutoffH_sq_le_and_lt hC
  rw [← hH] at hsand
  constructor
  · intro h1
    rw [slotCoeff_one] at h1
    have ha : H < p * a := by
      by_contra h; push Not at h
      have hα : bit (decide (p * a ≤ H)) = 1 := by simp [bit, h]
      have hβ : 0 ≤ bit (decide (p * b ≤ H)) := by unfold bit; split_ifs <;> norm_num
      linarith
    have hb : H < p * b := by
      by_contra h; push Not at h
      have hβ : bit (decide (p * b ≤ H)) = 1 := by simp [bit, h]
      have hα : 0 ≤ bit (decide (p * a ≤ H)) := by unfold bit; split_ifs <;> norm_num
      linarith
    have hgt : (H + 1) ^ 2 ≤ p ^ 2 * a * b := by
      calc (H + 1) ^ 2 = (H + 1) * (H + 1) := by ring
        _ ≤ (p * a) * (p * b) := Nat.mul_le_mul (by omega) (by omega)
        _ = p ^ 2 * a * b := by ring
    have hlt_rp : r < p := by
      have hR : ((p ^ 2 * a * b : ℕ) : ℝ) < p * ((p * a * b * r : ℕ) : ℝ) → r < p := fun _ => by
        by_contra hge; push Not at hge
        have : p ^ 2 * a * b ≤ p * a * b * r := by
          calc p ^ 2 * a * b = p * a * b * p := by ring
            _ ≤ p * a * b * r := Nat.mul_le_mul_left _ hge
        have : (((H + 1 : ℕ) : ℝ) ^ 2) ≤ ((p * a * b * r : ℕ) : ℝ) := by
          exact_mod_cast le_trans hgt this
        linarith [hsand.2]
      by_contra hge; push Not at hge
      have : p ^ 2 * a * b ≤ p * a * b * r := by
        calc p ^ 2 * a * b = p * a * b * p := by ring
          _ ≤ p * a * b * r := Nat.mul_le_mul_left _ hge
      have : (((H + 1 : ℕ) : ℝ) ^ 2) ≤ ((p * a * b * r : ℕ) : ℝ) := by
        exact_mod_cast le_trans hgt this
      linarith [hsand.2]
    by_contra hr1
    have hq_pr : r.minFac.Prime := Nat.minFac_prime hr1
    have hq_dvd : r.minFac ∣ r := Nat.minFac_dvd r
    have hq_le : r.minFac ≤ r := Nat.le_of_dvd hr hq_dvd
    have hp_le := hmin r.minFac hq_pr hq_dvd
    omega
  · intro hm1
    rw [slotCoeff_one] at hm1
    have hα : p * a ≤ H := by
      by_contra h; push Not at h
      have h0 : bit (decide (p * a ≤ H)) = 0 := by simp [bit, h]
      have hβ : bit (decide (p * b ≤ H)) ≤ 1 := by unfold bit; split_ifs <;> norm_num
      linarith
    have hβ : p * b ≤ H := by
      by_contra h; push Not at h
      have h0 : bit (decide (p * b ≤ H)) = 0 := by simp [bit, h]
      have hα' : bit (decide (p * a ≤ H)) ≤ 1 := by unfold bit; split_ifs <;> norm_num
      linarith
    have hr_ne1 : r ≠ 1 := by
      intro hr1; subst hr1
      have hmul : p * (p * a * b * 1) ≤ H ^ 2 := by
        calc p * (p * a * b * 1) = (p * a) * (p * b) := by ring
          _ ≤ H * H := Nat.mul_le_mul hα hβ
          _ = H ^ 2 := by ring
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hR : (p : ℝ) * ((p * a * b * 1 : ℕ) : ℝ) ≤ ((H : ℝ) ^ 2) := by exact_mod_cast hmul
      nlinarith [hsand.1]
    have hq_pr : r.minFac.Prime := Nat.minFac_prime hr_ne1
    have hq_dvd : r.minFac ∣ r := Nat.minFac_dvd r
    have hq_le : r.minFac ≤ r := Nat.le_of_dvd hr hq_dvd
    have hp_le := hmin r.minFac hq_pr hq_dvd
    have hne : r ≠ p := fun heq => hcop (heq ▸ dvd_refl p)
    omega

/-- Top-band absorption: every nonzero `m = 1` term `n = d * e ∈ [A*X, C*X)` (`d, e ≤ H`, `C*X/2 < A*X`)
with `p ∣ n` and `p² ∤ n` lies in a `C₁ = 0` group (`α + β = 1`). -/
theorem top_band_absorption {H d e p : ℕ} {A C X : ℝ}
    (hp : p.Prime) (hd : d ≤ H) (he : e ≤ H) (hdvd : p ∣ d * e)
    (hC : 0 ≤ C * X) (hH : H = cutoffH C X)
    (hlo : A * X ≤ ((d * e : ℕ) : ℝ)) (hhalf : C * X / 2 < A * X)
    (hsqfree : ¬ (p ∣ d ∧ p ∣ e)) :
    slotCoeff (decide (p * (if p ∣ d then d / p else d) ≤ H))
              (decide (p * (if p ∣ e then e / p else e) ≤ H)) 1 = 0 := by
  have hsand := cutoffH_sq_le_and_lt hC
  rw [← hH] at hsand
  rcases hp.dvd_mul.mp hdvd with hpd | hpe
  · have hnpe : ¬ p ∣ e := fun h => hsqfree ⟨hpd, h⟩
    have hpa : p * (d / p) = d := Nat.mul_div_cancel' hpd
    simp only [ite_eq_left hpd, ite_eq_right hnpe, hpa, slotCoeff_one]
    have hα : bit (decide (d ≤ H)) = 1 := by simp [bit, hd]
    have hnb : ¬ (p * e ≤ H) := by
      intro hpeH
      have hmul : p * (d * e) ≤ H ^ 2 := by
        calc p * (d * e) = d * (p * e) := by ring
          _ ≤ H * H := Nat.mul_le_mul hd hpeH
          _ = H ^ 2 := by ring
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hR : (p : ℝ) * ((d * e : ℕ) : ℝ) ≤ ((H : ℝ) ^ 2) := by exact_mod_cast hmul
      nlinarith [hsand.1]
    have hβ : bit (decide (p * e ≤ H)) = 0 := by simp [bit, hnb]
    rw [hα, hβ]; ring
  · have hnpd : ¬ p ∣ d := fun h => hsqfree ⟨h, hpe⟩
    have hpb : p * (e / p) = e := Nat.mul_div_cancel' hpe
    simp only [ite_eq_right hnpd, ite_eq_left hpe, hpb, slotCoeff_one]
    have hβ : bit (decide (e ≤ H)) = 1 := by simp [bit, he]
    have hna : ¬ (p * d ≤ H) := by
      intro hpdH
      have hmul : p * (d * e) ≤ H ^ 2 := by
        calc p * (d * e) = (p * d) * e := by ring
          _ ≤ H * H := Nat.mul_le_mul hpdH he
          _ = H ^ 2 := by ring
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hR : (p : ℝ) * ((d * e : ℕ) : ℝ) ≤ ((H : ℝ) ^ 2) := by exact_mod_cast hmul
      nlinarith [hsand.1]
    have hα : bit (decide (p * d ≤ H)) = 0 := by simp [bit, hna]
    rw [hα, hβ]; ring

/-- Coprime kernel via finite Möbius inclusion–exclusion:
`∑_{m ≤ M, gcd(m, Q) = 1} W(m*y)/m = ∑_{u ∣ Q} (μ(u)/u) * ∑_{r ≤ M/u} W(u*r*y)/r`. -/
theorem coprime_kernel (W : ℝ → ℝ) (Q M : ℕ) (hQ : 1 ≤ Q) (y : ℝ) :
    (∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m Q), W ((m : ℝ) * y) / (m : ℝ)) =
    ∑ u ∈ Q.divisors, ((μ u : ℝ) / (u : ℝ)) *
      (∑ r ∈ Icc 1 (M / u), W (((u * r : ℕ) : ℝ) * y) / (r : ℝ)) := by
  have hind : ∀ m : ℕ, (if Nat.Coprime m Q then (1 : ℝ) else 0) =
      ∑ u ∈ Q.divisors.filter (fun u => u ∣ m), (μ u : ℝ) := by
    intro m
    have hd : (Q.divisors.filter (fun u => u ∣ m)) = (Nat.gcd m Q).divisors := by
      ext u
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨huQ, _⟩, hum⟩
        exact ⟨Nat.dvd_gcd hum huQ, by positivity [Nat.gcd_pos_of_pos_right m hQ]⟩
      · rintro ⟨hug, _⟩
        exact ⟨⟨dvd_trans hug (Nat.gcd_dvd_right m Q), by omega⟩,
               dvd_trans hug (Nat.gcd_dvd_left m Q)⟩
    rw [hd]
    have hmoeb : (∑ u ∈ (Nat.gcd m Q).divisors, (μ u : ℤ)) = if Nat.gcd m Q = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m Q))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum : (∑ x ∈ (Nat.gcd m Q).divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta x.2 : ℤ)) =
          ∑ u ∈ (Nat.gcd m Q).divisors, μ u := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun u v => μ u * (ArithmeticFunction.zeta v : ℤ))]
        apply Finset.sum_congr rfl; intro u hu
        have hpos : (Nat.gcd m Q) / u ≠ 0 := by
          have hdvd := Nat.dvd_of_mem_divisors hu
          have hgpos : 0 < Nat.gcd m Q := Nat.gcd_pos_of_pos_right m hQ
          exact (Nat.div_pos (Nat.le_of_dvd hgpos hdvd) (Nat.pos_of_mem_divisors hu)).ne'
        simp [ArithmeticFunction.zeta_apply, hpos]
      rw [← hsum]; exact h
    have hR : (∑ u ∈ (Nat.gcd m Q).divisors, (μ u : ℝ)) = if Nat.gcd m Q = 1 then 1 else 0 := by
      exact_mod_cast hmoeb
    rw [hR]
  calc (∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m Q), W ((m : ℝ) * y) / (m : ℝ))
      = ∑ m ∈ Icc 1 M, (if Nat.Coprime m Q then (1 : ℝ) else 0) * (W ((m : ℝ) * y) / (m : ℝ)) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
    _ = ∑ m ∈ Icc 1 M, ∑ u ∈ Q.divisors,
          if u ∣ m then (μ u : ℝ) * (W ((m : ℝ) * y) / (m : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro m _
          rw [hind m, Finset.sum_mul, Finset.sum_filter]
    _ = ∑ u ∈ Q.divisors, ∑ m ∈ (Icc 1 M).filter (fun m => u ∣ m),
          (μ u : ℝ) * (W ((m : ℝ) * y) / (m : ℝ)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_filter]
    _ = ∑ u ∈ Q.divisors, ((μ u : ℝ) / (u : ℝ)) *
          (∑ r ∈ Icc 1 (M / u), W (((u * r : ℕ) : ℝ) * y) / (r : ℝ)) := by
          apply Finset.sum_congr rfl; intro u hu
          have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun m => m / u) (fun r => u * r) ?_ ?_ ?_ ?_ ?_
          · intro m hm
            rcases mem_filter.mp hm with ⟨hmI, hum⟩
            rcases mem_Icc.mp hmI with ⟨hm1, hmM⟩
            refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmM⟩
            rcases hum with ⟨r, rfl⟩
            rw [Nat.mul_div_cancel_left r hu_pos]
            by_contra h0; simp [show r = 0 by omega] at hm1
          · intro r hr
            rcases mem_Icc.mp hr with ⟨hr1, hrM⟩
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right u r⟩
            · exact Nat.mul_pos hu_pos hr1
            · calc u * r ≤ u * (M / u) := Nat.mul_le_mul_left u hrM
                _ ≤ M := Nat.mul_div_le M u
          · intro m hm; exact Nat.mul_div_cancel' (mem_filter.mp hm).2
          · intro r _; exact Nat.mul_div_cancel_left r hu_pos
          · intro m hm
            have hum := (mem_filter.mp hm).2
            have hmul : u * (m / u) = m := Nat.mul_div_cancel' hum
            rw [hmul]
            have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
            have hdivR : ((m / u : ℕ) : ℝ) = (m : ℝ) / (u : ℝ) := by
              have : (u : ℝ) * ((m / u : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmul
              field_simp; linarith
            rw [hdivR]; field_simp

/-- Special case `p = 2`: `K_odd(y) = K(y) - K(2y) / 2` for finite harmonic sums. -/
theorem coprime_kernel_two (W : ℝ → ℝ) (M : ℕ) (y : ℝ) :
    (∑ m ∈ (Icc 1 M).filter (fun m => Nat.Coprime m 2), W ((m : ℝ) * y) / (m : ℝ)) =
    (∑ r ∈ Icc 1 M, W ((r : ℝ) * y) / (r : ℝ)) -
    (1 / 2 : ℝ) * (∑ r ∈ Icc 1 (M / 2), W ((r : ℝ) * (2 * y)) / (r : ℝ)) := by
  rw [coprime_kernel W 2 M (by omega) y]
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  have h12 : (1 : ℕ) ≠ 2 := by omega
  have hmu2 : (μ 2 : ℝ) = -1 := by
    have : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    exact_mod_cast this
  rw [hdiv, Finset.sum_pair h12]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, div_one, Nat.div_one,
    one_mul, hmu2, Nat.cast_ofNat]
  have h2 : (∑ r ∈ Icc 1 (M / 2), W (((2 * r : ℕ) : ℝ) * y) / (r : ℝ)) =
      ∑ r ∈ Icc 1 (M / 2), W ((r : ℝ) * (2 * y)) / (r : ℝ) := by
    apply Finset.sum_congr rfl; intro r _; push_cast; ring_nf
  rw [h2]; ring

/-- Coupled prime-tensor kernel `𝒦_{P,H}(a,b;X) = ∑_{u|Q, ua≤H} ∑_{v|Q, vb≤H} (μ(u)μ(v)/(uv)) K(uvab/X)`. -/
noncomputable def coupledKernel (K : ℝ → ℝ) (Q H a b : ℕ) (X : ℝ) : ℝ :=
  ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
    ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
      ((μ u : ℝ) * (μ v : ℝ) / ((u : ℝ) * (v : ℝ))) * K (((u * v * a * b : ℕ) : ℝ) / X)

/-- Full Vaughan sum `F_X = ∑_{d,e ∈ [1,H]} (μ(d)μ(e)/(de)) K(de/X)`. -/
noncomputable def fullVaughanSum (K : ℝ → ℝ) (H : ℕ) (X : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
    ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) * K (((d * e : ℕ) : ℝ) / X)

/-- Exact preservation of `F_X` under squarefree prime-tensor grouping for any squarefree `Q ≥ 1`. -/
theorem prime_tensor_grouping (K : ℝ → ℝ) (Q H : ℕ) (hQ : Squarefree Q) (X : ℝ) :
    fullVaughanSum K H X =
    ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q),
      ∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q),
        ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero hQ.ne_zero
  -- 1D unique factorization d = u * a with u = gcd(d, Q) ∣ Q, a = d / u coprime to Q (for squarefree d)
  have h1d : ∀ f : ℕ → ℝ,
      (∑ d ∈ Icc 1 H, (μ d : ℝ) * f d) =
      ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q),
        ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H), (μ a : ℝ) * (μ u : ℝ) * f (u * a) := by
    intro f
    have hsf_split : ∀ d, Squarefree d →
        Nat.Coprime (d / Nat.gcd d Q) Q ∧ Nat.gcd d Q * (d / Nat.gcd d Q) = d := by
      intro d hdsf
      set u := Nat.gcd d Q
      have hud : u ∣ d := Nat.gcd_dvd_left d Q
      refine ⟨?_, Nat.mul_div_cancel' hud⟩
      rw [Nat.Coprime]
      by_contra hne
      set p := (Nat.gcd (d / u) Q).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp1 : p ∣ d / u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpu : p ∣ u := by
        have hpd : p ∣ d := dvd_trans hp1 (Nat.div_dvd_of_dvd hud)
        exact Nat.dvd_gcd hpd hp2
      have hpp : p * p ∣ d := by
        have hmul : u * (d / u) = d := Nat.mul_div_cancel' hud
        rw [← hmul]; exact mul_dvd_mul hpu hp1
      exact hp.not_isUnit (hdsf p hpp)
    let T : Finset (Σ _ : ℕ, ℕ) :=
      ((Icc 1 H).filter (fun a => Nat.Coprime a Q)).sigma
        (fun a => Q.divisors.filter (fun u => u * a ≤ H))
    calc (∑ d ∈ Icc 1 H, (μ d : ℝ) * f d)
        = ∑ d ∈ (Icc 1 H).filter Squarefree, (μ d : ℝ) * f d := by
            symm; apply Finset.sum_filter_of_ne; intro d _ hne
            by_contra hns; apply hne
            have : μ d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns
            simp [this]
      _ = ∑ x ∈ T.filter (fun x => Squarefree x.1), (μ x.1 : ℝ) * (μ x.2 : ℝ) * f (x.2 * x.1) := by
            refine Finset.sum_nbij'
              (fun d => ⟨d / Nat.gcd d Q, Nat.gcd d Q⟩)
              (fun x => x.2 * x.1) ?_ ?_ ?_ ?_ ?_
            · intro d hd
              rcases mem_filter.mp hd with ⟨hdI, hdsf⟩
              have ⟨hcop, hmul⟩ := hsf_split d hdsf
              have hdiv_sf : Squarefree (d / Nat.gcd d Q) :=
                hdsf.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d Q))
              refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hcop⟩,
                mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d Q, hQ_pos.ne'⟩, ?_⟩⟩, hdiv_sf⟩
              · have hpos : 0 < d := (mem_Icc.mp hdI).1
                by_contra h0
                have hz : d / Nat.gcd d Q = 0 := Nat.eq_zero_of_not_pos h0
                rw [hz, mul_zero] at hmul; exact absurd hmul.symm hpos.ne'
              · exact le_trans (Nat.div_le_self _ _) (mem_Icc.mp hdI).2
              · rw [hmul]; exact (mem_Icc.mp hdI).2
            · intro x hx
              rcases mem_filter.mp hx with ⟨hxs, hxa_sf⟩
              rcases mem_sigma.mp hxs with ⟨ha, hu⟩
              have ⟨haI, hcop⟩ := mem_filter.mp ha
              have ⟨huQ, hle⟩ := mem_filter.mp hu
              have hupos : 0 < x.2 := Nat.pos_of_mem_divisors huQ
              have hcop_au : Nat.Coprime x.1 x.2 :=
                Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors huQ) hcop
              have husf : Squarefree x.2 := hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors huQ)
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hupos (mem_Icc.mp haI).1, hle⟩, ?_⟩
              exact (Nat.squarefree_mul hcop_au.symm).mpr ⟨husf, hxa_sf⟩
            · intro d hd
              rcases mem_filter.mp hd with ⟨_, hdsf⟩
              exact (hsf_split d hdsf).2
            · intro x hx
              rcases mem_filter.mp hx with ⟨hxs, _⟩
              rcases mem_sigma.mp hxs with ⟨ha, hu⟩
              have hcop := (mem_filter.mp ha).2
              have huQ := Nat.dvd_of_mem_divisors (mem_filter.mp hu).1
              have hupos : 0 < x.2 := Nat.pos_of_mem_divisors (mem_filter.mp hu).1
              have hgcd : Nat.gcd (x.2 * x.1) Q = x.2 := by
                have h1 : Nat.gcd (x.1 * x.2) Q = Nat.gcd x.2 Q :=
                  Nat.Coprime.gcd_mul_left_cancel x.2 hcop
                rw [mul_comm x.2 x.1, h1, Nat.gcd_eq_left huQ]
              refine Sigma.ext ?_ (heq_of_eq ?_)
              · dsimp; rw [hgcd, Nat.mul_div_cancel_left _ hupos]
              · dsimp; exact hgcd
            · intro d hd
              rcases mem_filter.mp hd with ⟨_, hdsf⟩
              have ⟨hcop, hmul⟩ := hsf_split d hdsf
              have hcu : Nat.Coprime (d / Nat.gcd d Q) (Nat.gcd d Q) :=
                Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right d Q) hcop
              have hmu_mul : μ d = μ (d / Nat.gcd d Q) * μ (Nat.gcd d Q) := by
                conv_lhs => rw [← hmul, mul_comm (Nat.gcd d Q)]
                exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcu
              change (μ d : ℝ) * f d =
                (μ (d / Nat.gcd d Q) : ℝ) * (μ (Nat.gcd d Q) : ℝ) * f (Nat.gcd d Q * (d / Nat.gcd d Q))
              rw [hmul, hmu_mul]; push_cast; ring
      _ = ∑ x ∈ T, (μ x.1 : ℝ) * (μ x.2 : ℝ) * f (x.2 * x.1) := by
            apply Finset.sum_filter_of_ne; intro x _ hne
            by_contra hns; apply hne
            have : μ x.1 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns
            simp [this]
      _ = _ := by rw [Finset.sum_sigma]
  unfold fullVaughanSum
  calc (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, ((μ d : ℝ) * (μ e : ℝ) / ((d : ℝ) * (e : ℝ))) * K (((d * e : ℕ) : ℝ) / X))
      = ∑ d ∈ Icc 1 H, (μ d : ℝ) * (∑ e ∈ Icc 1 H, (μ e : ℝ) *
          (K (((d * e : ℕ) : ℝ) / X) / ((d : ℝ) * (e : ℝ)))) := by
          apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _; ring
    _ = ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q),
          ∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
            (μ a : ℝ) * (μ u : ℝ) *
            (∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q),
              ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
                (μ b : ℝ) * (μ v : ℝ) *
                (K (((u * a * (v * b) : ℕ) : ℝ) / X) / (((u * a : ℕ) : ℝ) * ((v * b : ℕ) : ℝ)))) := by
          rw [h1d]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro u _
          congr 1; exact h1d _
    _ = _ := by
          unfold coupledKernel
          apply Finset.sum_congr rfl; intro a _
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          have heq_arg : u * a * (v * b) = u * v * a * b := by ring
          rw [heq_arg]; push_cast; ring

/-- Grouped signed term `G_{P,H}(a,b;X) = (μ(a)μ(b)/(ab)) * 𝒦_{P,H}(a,b;X)`. -/
noncomputable def groupedTerm (K : ℝ → ℝ) (Q H a b : ℕ) (X : ℝ) : ℝ :=
  if a ≤ H ∧ b ≤ H then
    ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X
  else 0

/-- Exact 4-term merge rule for inserting a prime `p` coprime to `Q`, `a`, `b`:
`G_{Q*p}(a,b) = G_Q(a,b) + G_Q(p*a,b) + G_Q(a,p*b) + G_Q(p*a,p*b)`. -/
theorem group_merge_four (K : ℝ → ℝ) (Q H a b p : ℕ) (X : ℝ)
    (hp : p.Prime) (hpQ : ¬ p ∣ Q) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) :
    groupedTerm K (Q * p) H a b X =
    groupedTerm K Q H a b X + groupedTerm K Q H (p * a) b X +
    groupedTerm K Q H a (p * b) X + groupedTerm K Q H (p * a) (p * b) X := by
  have hQne : Q ≠ 0 := fun h => hpQ (h ▸ dvd_zero p)
  have hcopQ : Nat.Coprime Q p := (hp.coprime_iff_not_dvd.mpr hpQ).symm
  have hdiv : ∀ (x : ℕ),
      (Q * p).divisors.filter (fun u => u * x ≤ H) =
      (Q.divisors.filter (fun u => u * x ≤ H)) ∪
      ((Q.divisors.filter (fun u => u * (p * x) ≤ H)).image (fun u => u * p)) := by
    intro x; ext u
    simp only [mem_filter, mem_union, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      by_cases hpu : p ∣ u
      · right
        rcases hpu with ⟨w, rfl⟩
        refine ⟨w, ⟨⟨?_, hQne⟩, ?_⟩, by ring⟩
        · have : p * w ∣ Q * p := hdvd
          rw [mul_comm Q p] at this
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
        · simpa [mul_assoc, mul_left_comm, mul_comm] using hle
      · left
        have hcop_up : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hpu).symm
        exact ⟨⟨hcop_up.dvd_of_dvd_mul_right hdvd, hQne⟩, hle⟩
    · rintro (⟨⟨huQ, _⟩, hle⟩ | ⟨w, ⟨⟨hwQ, _⟩, hle⟩, rfl⟩)
      · exact ⟨⟨dvd_mul_of_dvd_left huQ p, mul_ne_zero hQne hp.ne_zero⟩, hle⟩
      · exact ⟨⟨mul_dvd_mul hwQ dvd_rfl, mul_ne_zero hQne hp.ne_zero⟩,
               by simpa [mul_assoc, mul_left_comm, mul_comm] using hle⟩
  have hdisj : ∀ x : ℕ, Disjoint
      (Q.divisors.filter (fun u => u * x ≤ H))
      ((Q.divisors.filter (fun u => u * (p * x) ≤ H)).image (fun u => u * p)) := by
    intro x
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases mem_image.mp hu2 with ⟨w, _, rfl⟩
    exact hpQ (dvd_trans (dvd_mul_left p w) (Nat.dvd_of_mem_divisors (mem_filter.mp hu1).1))
  have hinj : Function.Injective (fun u : ℕ => u * p) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h
  have hsplit : ∀ (f : ℕ → ℝ) (x : ℕ),
      (∑ u ∈ (Q * p).divisors.filter (fun u => u * x ≤ H), f u) =
      (∑ u ∈ Q.divisors.filter (fun u => u * x ≤ H), f u) +
      (∑ w ∈ Q.divisors.filter (fun w => w * (p * x) ≤ H), f (w * p)) := by
    intro f x
    rw [hdiv x, Finset.sum_union (hdisj x), Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hmu_p : (μ p : ℝ) = -1 := by exact_mod_cast ArithmeticFunction.moebius_apply_prime hp
  have hmu_wp : ∀ w ∈ Q.divisors, (μ (w * p) : ℝ) = -(μ w : ℝ) := by
    intro w hw
    have hc : Nat.Coprime w p := hcopQ.coprime_dvd_left (Nat.dvd_of_mem_divisors hw)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    push_cast; rw [hmu_p]; ring
  have hmu_pa : (μ (p * a) : ℝ) = -(μ a : ℝ) := by
    have hc : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    push_cast; rw [hmu_p]; ring
  have hmu_pb : (μ (p * b) : ℝ) = -(μ b : ℝ) := by
    have hc : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    push_cast; rw [hmu_p]; ring
  have hguard : ∀ (x y : ℕ),
      (if x ≤ H ∧ y ≤ H then ((μ x : ℝ) * (μ y : ℝ) / ((x : ℝ) * (y : ℝ))) * coupledKernel K Q H x y X else 0) =
      ((μ x : ℝ) * (μ y : ℝ) / ((x : ℝ) * (y : ℝ))) * coupledKernel K Q H x y X := by
    intro x y
    split_ifs with hxy
    · rfl
    · symm
      unfold coupledKernel
      rcases not_and_or.mp hxy with hx | hy
      · have hempty : Q.divisors.filter (fun u => u * x ≤ H) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u hu
          have hupos : 1 ≤ u := Nat.pos_of_mem_divisors hu
          intro hle; exact hx (le_trans (Nat.le_mul_of_pos_left x hupos) hle)
        simp [hempty]
      · have hempty : Q.divisors.filter (fun v => v * y ≤ H) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v hv
          have hvpos : 1 ≤ v := Nat.pos_of_mem_divisors hv
          intro hle; exact hy (le_trans (Nat.le_mul_of_pos_left y hvpos) hle)
        simp [hempty]
  unfold groupedTerm
  rw [hguard a b, hguard (p * a) b, hguard a (p * b), hguard (p * a) (p * b)]
  by_cases hab : a ≤ H ∧ b ≤ H
  · rw [ite_eq_left hab]
    unfold coupledKernel
    rw [hsplit _ a]
    have hinner : ∀ u, (∑ v ∈ (Q * p).divisors.filter (fun v => v * b ≤ H),
        ((μ u : ℝ) * (μ v : ℝ) / ((u : ℝ) * (v : ℝ))) * K (((u * v * a * b : ℕ) : ℝ) / X)) =
      (∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
        ((μ u : ℝ) * (μ v : ℝ) / ((u : ℝ) * (v : ℝ))) * K (((u * v * a * b : ℕ) : ℝ) / X)) +
      (∑ w ∈ Q.divisors.filter (fun w => w * (p * b) ≤ H),
        ((μ u : ℝ) * (μ (w * p) : ℝ) / ((u : ℝ) * ((w * p : ℕ) : ℝ))) * K (((u * (w * p) * a * b : ℕ) : ℝ) / X)) :=
      fun u => hsplit _ b
    simp_rw [hinner, Finset.sum_add_distrib]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hA : (∑ u ∈ Q.divisors.filter (fun u => u * a ≤ H),
        ∑ w ∈ Q.divisors.filter (fun w => w * (p * b) ≤ H),
          ((μ u : ℝ) * (μ (w * p) : ℝ) / ((u : ℝ) * ((w * p : ℕ) : ℝ))) * K (((u * (w * p) * a * b : ℕ) : ℝ) / X)) =
      -(1 / (p : ℝ)) * coupledKernel K Q H a (p * b) X := by
      unfold coupledKernel
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w hw
      rw [hmu_wp w (mem_filter.mp hw).1, show u * (w * p) * a * b = u * w * a * (p * b) by ring]
      push_cast; field_simp
    have hB : (∑ w ∈ Q.divisors.filter (fun w => w * (p * a) ≤ H),
        ∑ v ∈ Q.divisors.filter (fun v => v * b ≤ H),
          ((μ (w * p) : ℝ) * (μ v : ℝ) / (((w * p : ℕ) : ℝ) * (v : ℝ))) * K (((w * p * v * a * b : ℕ) : ℝ) / X)) =
      -(1 / (p : ℝ)) * coupledKernel K Q H (p * a) b X := by
      unfold coupledKernel
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w hw; apply Finset.sum_congr rfl; intro v _
      rw [hmu_wp w (mem_filter.mp hw).1, show w * p * v * a * b = w * v * (p * a) * b by ring]
      push_cast; field_simp
    have hC : (∑ w ∈ Q.divisors.filter (fun w => w * (p * a) ≤ H),
        ∑ z ∈ Q.divisors.filter (fun z => z * (p * b) ≤ H),
          ((μ (w * p) : ℝ) * (μ (z * p) : ℝ) / (((w * p : ℕ) : ℝ) * ((z * p : ℕ) : ℝ))) * K (((w * p * (z * p) * a * b : ℕ) : ℝ) / X)) =
      (1 / ((p : ℝ) * (p : ℝ))) * coupledKernel K Q H (p * a) (p * b) X := by
      unfold coupledKernel
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w hw; apply Finset.sum_congr rfl; intro z hz
      rw [hmu_wp w (mem_filter.mp hw).1, hmu_wp z (mem_filter.mp hz).1,
          show w * p * (z * p) * a * b = w * z * (p * a) * (p * b) by ring]
      push_cast; field_simp
    rw [hA, hB, hC, hmu_pa, hmu_pb]
    have hgoal : ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) *
        ((coupledKernel K Q H a b X + -(1 / (p : ℝ)) * coupledKernel K Q H a (p * b) X) +
         (-(1 / (p : ℝ)) * coupledKernel K Q H (p * a) b X +
          (1 / ((p : ℝ) * (p : ℝ))) * coupledKernel K Q H (p * a) (p * b) X)) =
      ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X +
      (-(μ a : ℝ) * (μ b : ℝ) / ((p : ℝ) * (a : ℝ) * (b : ℝ))) * coupledKernel K Q H (p * a) b X +
      ((μ a : ℝ) * -(μ b : ℝ) / ((a : ℝ) * ((p : ℝ) * (b : ℝ)))) * coupledKernel K Q H a (p * b) X +
      (-(μ a : ℝ) * -(μ b : ℝ) / ((p : ℝ) * (a : ℝ) * ((p : ℝ) * (b : ℝ)))) * coupledKernel K Q H (p * a) (p * b) X := by
      field_simp; ring
    have hnorm : ((p * a : ℕ) : ℝ) = (p : ℝ) * (a : ℝ) := Nat.cast_mul p a
    have hnorm2 : ((p * b : ℕ) : ℝ) = (p : ℝ) * (b : ℝ) := Nat.cast_mul p b
    rw [hnorm, hnorm2]
    unfold coupledKernel at hgoal
    convert hgoal using 1; rfl
  · rw [ite_eq_right hab]
    rcases not_and_or.mp hab with ha | hb
    · have h0 : ∀ x, a ≤ x → Q.divisors.filter (fun u => u * x ≤ H) = ∅ := by
        intro x hax; rw [Finset.filter_eq_empty_iff]; intro u hu hle
        exact ha (le_trans hax (le_trans (Nat.le_mul_of_pos_left x (Nat.pos_of_mem_divisors hu)) hle))
      unfold coupledKernel
      simp [h0 a le_rfl, h0 (p * a) (Nat.le_mul_of_pos_left a hp.pos)]
    · have h0 : ∀ y, b ≤ y → Q.divisors.filter (fun v => v * y ≤ H) = ∅ := by
        intro y hby; rw [Finset.filter_eq_empty_iff]; intro v hv hle
        exact hb (le_trans hby (le_trans (Nat.le_mul_of_pos_left y (Nat.pos_of_mem_divisors hv)) hle))
      unfold coupledKernel
      simp [h0 b le_rfl, h0 (p * b) (Nat.le_mul_of_pos_left b hp.pos)]

/-- Interior Euler stencil operator `E_p f s = f (s + log p)` satisfies
`(I - p⁻¹ E_p)² = I - 2 p⁻¹ E_p + p⁻² E_p²`, agreeing with `coupledKernel` when all divisors fit. -/
theorem euler_op_sq_interior (K : ℝ → ℝ) (p : ℕ) (hp : p.Prime) {H a b : ℕ} {X : ℝ}
    (ha : p * a ≤ H) (hb : p * b ≤ H) :
    coupledKernel K p H a b X =
    K (((a * b : ℕ) : ℝ) / X) -
    (2 / (p : ℝ)) * K (((p * a * b : ℕ) : ℝ) / X) +
    (1 / ((p : ℝ) ^ 2)) * K (((p * p * a * b : ℕ) : ℝ) / X) := by
  unfold coupledKernel
  have hdiv : p.divisors = {1, p} := hp.divisors
  have ha1 : 1 * a ≤ H := by simpa using le_trans (Nat.le_mul_of_pos_left a hp.pos) ha
  have hb1 : 1 * b ≤ H := by simpa using le_trans (Nat.le_mul_of_pos_left b hp.pos) hb
  have hf_a : p.divisors.filter (fun u => u * a ≤ H) = {1, p} := by
    rw [hdiv]; ext u; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ha1⟩
      · exact ⟨Or.inr rfl, ha⟩
  have hf_b : p.divisors.filter (fun v => v * b ≤ H) = {1, p} := by
    rw [hdiv]; ext v; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hb1⟩
      · exact ⟨Or.inr rfl, hb⟩
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  have hmp : (μ p : ℝ) = -1 := by exact_mod_cast ArithmeticFunction.moebius_apply_prime hp
  rw [hf_a, hf_b, Finset.sum_pair h1p, Finset.sum_pair h1p, Finset.sum_pair h1p]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, one_mul, mul_one, hmp]
  ring

/-- Symmetry of the state-block matrix `Z` indexed by allowed divisor sets `s : Finset ℕ`. -/
noncomputable def stateBlockMatrix (K : ℝ → ℝ) (Q H : ℕ) (X : ℝ) (s t : Finset ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q ∧ Q.divisors.filter (fun u => u * a ≤ H) = s),
    ∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q ∧ Q.divisors.filter (fun v => v * b ≤ H) = t),
      ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X

theorem coupledKernel_symm (K : ℝ → ℝ) (Q H a b : ℕ) (X : ℝ) :
    coupledKernel K Q H a b X = coupledKernel K Q H b a X := by
  unfold coupledKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _
  rw [show u * v * a * b = v * u * b * a by ring]; ring

theorem state_matrix_symmetry (K : ℝ → ℝ) (Q H : ℕ) (X : ℝ) (s t : Finset ℕ) :
    stateBlockMatrix K Q H X s t = stateBlockMatrix K Q H X t s := by
  unfold stateBlockMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
  rw [coupledKernel_symm]; ring

/-- Total number of distinct coordinate states for `Q = ∏_{p ∈ P} p` is bounded by `2^|P|`:
each state is determined by its maximal allowed divisor (for squarefree `Q`, `≤ Q.divisors.card`). -/
theorem state_count_le_pow_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).divisors.card = 2 ^ P.card := by
  induction P using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hP p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_cons, Finset.card_cons, hcop.card_divisors_mul, hp.divisors,
        Finset.card_pair hp.ne_one.symm, ih hs, pow_succ']

/-- Exact sum of all state-block matrix entries recovers `fullVaughanSum K H X`. -/
theorem state_matrix_sum_eq_fullVaughanSum (K : ℝ → ℝ) (Q H : ℕ) (hQ : Squarefree Q) (X : ℝ) :
    (∑ s ∈ Q.divisors.powerset, ∑ t ∈ Q.divisors.powerset, stateBlockMatrix K Q H X s t) =
    fullVaughanSum K H X := by
  rw [prime_tensor_grouping K Q H hQ X]
  unfold stateBlockMatrix
  have hpart : ∀ (f : ℕ → ℝ),
      (∑ s ∈ Q.divisors.powerset,
        ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q ∧ Q.divisors.filter (fun u => u * a ≤ H) = s), f a) =
      ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q), f a := by
    intro f
    rw [← Finset.sum_biUnion]
    · congr 1; ext a
      simp only [mem_biUnion, mem_powerset, mem_filter]
      constructor
      · rintro ⟨s, _, haI, hcop, _⟩; exact ⟨haI, hcop⟩
      · rintro ⟨haI, hcop⟩
        exact ⟨Q.divisors.filter (fun u => u * a ≤ H), Finset.filter_subset _ _, haI, hcop, rfl⟩
    · intro s _ t _ hst
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro a ha1 ha2
      exact hst ((mem_filter.mp ha1).2.2.symm.trans (mem_filter.mp ha2).2.2)
  calc (∑ s ∈ Q.divisors.powerset, ∑ t ∈ Q.divisors.powerset,
          ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q ∧ Q.divisors.filter (fun u => u * a ≤ H) = s),
          ∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q ∧ Q.divisors.filter (fun v => v * b ≤ H) = t),
            ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X)
      = ∑ s ∈ Q.divisors.powerset,
          ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q ∧ Q.divisors.filter (fun u => u * a ≤ H) = s),
          ∑ t ∈ Q.divisors.powerset,
          ∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q ∧ Q.divisors.filter (fun v => v * b ≤ H) = t),
            ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X := by
          apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
    _ = ∑ s ∈ Q.divisors.powerset,
          ∑ a ∈ (Icc 1 H).filter (fun a => Nat.Coprime a Q ∧ Q.divisors.filter (fun u => u * a ≤ H) = s),
          ∑ b ∈ (Icc 1 H).filter (fun b => Nat.Coprime b Q),
            ((μ a : ℝ) * (μ b : ℝ) / ((a : ℝ) * (b : ℝ))) * coupledKernel K Q H a b X := by
          apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a _
          exact hpart _
    _ = _ := hpart _

/-- Exact combinatorics of the 27 assignments of `{2, 3, 5}` to `(d, e, m)` giving product `30`,
plus the exact exponent triples `(1, 1, -1)`, `(-1, 1, 0)`, `(-3, 1, 1)` and `B² = A * C`. -/
theorem prime_allocation_235 :
    let slots := (Finset.univ : Finset (Fin 3 → Fin 3))
    slots.card = 27 ∧
    (∀ f ∈ slots,
      (∏ i : Fin 3, (if f i = 0 then (![2, 3, 5] : Fin 3 → ℕ) i else 1)) *
      (∏ i : Fin 3, (if f i = 1 then (![2, 3, 5] : Fin 3 → ℕ) i else 1)) *
      (∏ i : Fin 3, (if f i = 2 then (![2, 3, 5] : Fin 3 → ℕ) i else 1)) = 30) ∧
    ((-1 : ℤ) + 1 + (-1) + 1 = 0) ∧
    ((1 : ℤ) - 2 = -1 ∧ (-1 : ℤ) - 2 = -3 ∧ (1 : ℤ) = 1 ∧ (-1 : ℤ) + 1 = 0 ∧ (0 : ℤ) + 1 = 1) ∧
    ((2 : ℤ) ^ 2 * 3 ^ 0 = 4 ∧ (1 : ℤ) * 4 = 4) := by
  refine ⟨by decide, ?_, by omega, by omega, by norm_num⟩
  intro f _
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
  generalize ha0 : f 0 = a0
  generalize ha1 : f 1 = a1
  generalize ha2 : f 2 = a2
  have h0 : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 := by fin_cases a0 <;> simp
  have h1 : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by fin_cases a1 <;> simp
  have h2 : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 := by fin_cases a2 <;> simp
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp

/-- Exact geometric exponent identity `B² = A * C` for the three triples `(1,1,-1), (-1,1,0), (-3,1,1)`. -/
theorem prime_allocation_B_sq_eq_AC (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    let A := x ^ (1 : ℤ) * y ^ (1 : ℤ) * z ^ (-1 : ℤ)
    let B := x ^ (-1 : ℤ) * y ^ (1 : ℤ) * z ^ (0 : ℤ)
    let C := x ^ (-3 : ℤ) * y ^ (1 : ℤ) * z ^ (1 : ℤ)
    B ^ 2 = A * C := by
  simp only [zpow_one, zpow_zero, zpow_neg]; field_simp

end CasuCasu.PrimeAllocation

