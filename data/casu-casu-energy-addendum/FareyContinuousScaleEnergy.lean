import Mathlib
import FareySpectralResidueEnergy

/-!
# FareyContinuousScaleEnergy — Continuous Scale Integral, Abel Summation & Multi-Zero Farey Lower Bound

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `FareySpectralResidueEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `sorry`, 0 extra axioms;
note: finite sets of simple critical zeros are passed explicitly as theorem parameters).

Proves:
- Real-parameter Farey scale energy:
  `fareyEnergyReal h = (1/12) ∑_{1 ≤ k ≤ ⌊2h⌋₊} (J₂(k) / k²) * C(2h / k)²`.
- Exact agreement at integers: `fareyEnergyReal n = ∫₀¹ D_{n, 2n}(u)² du` for `n ≥ 1`.
- Exact continuous dyadic scale-integral identity for all real `H ≥ 1`:
  `∫_H^{2H} fareyEnergyReal(h) / h² dh = (1/6) ∫₁^{4H} (C(x)² / x²) * (∑_{1 ≤ k ≤ ⌊4H⌋₊, 2H/x ≤ k ≤ 4H/x} J₂(k) / k³) dx`.
- Elementary Abel summation lower bound on `∑_{a ≤ k ≤ 2a} J₂(k) / k³` using
  `FareyScaleDecomposition.sum_jordanTotient2_div_sq_approx`:
  for every `ε > 0`, `∃ A₀ ≥ 1` such that `∀ a ≥ A₀`, `∑_{a ≤ k ≤ 2a} w(k)/k ≥ (1 - ε) ln 2 / ζ(3)`.
- Elementary divisor-count bound `(# q.divisors : ℝ) ≤ 2 * √q`.
- Real-to-integer bridge on `[m, m + 1)`: exact equality on `[m, m + 1/2)`, and on
  `[m + 1/2, m + 1)` at most `k ∣ (2m + 1)` gets incremented by one term `f((2m+1)/k)`, giving
  `fareyEnergyReal h ≤ (1 + η) E(m) + (1 + 1/η) * √(2m + 1) / 6` for every `η > 0`.
- **Main theorem (`farey_multi_zero_log_lower_bound`):**
  for any finite distinct family of simple critical zeros `ρ_j = 1/2 + i γ_j`,
  `limsup_{h → ∞} E(h) / (h ln h) ≥ (1 / (6 ζ(3))) * ∑_{j=1}^m ‖R_{ρ_j}‖²`.

**Honesty note:** Does not refute `E(h) = O_ε(h^{1+ε})`, does not resolve
`CollectiveEnergyBudget`, and does not resolve standalone Casu–Casu RH.
-/

open scoped BigOperators
open Finset Real MeasureTheory Filter Topology Complex

set_option autoImplicit false

namespace CasuCasu.FareyContinuousScaleEnergy

open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyCriticalEnergyDivergence
open CasuCasu.FareyLogarithmicEnergy
open CasuCasu.FareySpectralResidueEnergy

/-- Real-parameter Farey scale energy `E_ℝ(h) = (1/12) ∑_{k ≤ ⌊2h⌋₊} (J₂(k)/k²) C(2h/k)²`. -/
noncomputable def fareyEnergyReal (h : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊2 * h⌋₊,
    (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2

/-- Exact agreement `E_ℝ(n) = E(n)` at every positive integer `n`. -/
theorem fareyEnergyReal_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    fareyEnergyReal (n : ℝ) = ∫ u in (0 : ℝ)..1, shellFareyDiscrepancy n (2 * n) u ^ 2 := by
  unfold fareyEnergyReal
  rw [farey_energy_eq_scale_decomp hn]
  have hfl : ⌊2 * (n : ℝ)⌋₊ = 2 * n := by
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  rw [hfl]
  congr 1
  have hrew : (∑ j ∈ Finset.Icc 1 (2 * n), scaleC j ^ 2 *
      ∑ k ∈ Finset.Ioc (2 * n / (j + 1)) (2 * n / j), jordanTotient2 k / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 (2 * n), (jordanTotient2 k / (k : ℝ) ^ 2) * scaleC (2 * n / k) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]]
    have hL := Finset.sum_sigma (s := Finset.Icc 1 (2 * n))
      (t := fun j : ℕ => Finset.Ioc (2 * n / (j + 1)) (2 * n / j))
      (f := fun x : (j : ℕ) × ℕ => scaleC x.1 ^ 2 * (jordanTotient2 x.2 / (x.2 : ℝ) ^ 2))
    rw [← hL]
    refine Finset.sum_nbij' (fun x => x.2) (fun k => ⟨2 * n / k, k⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hj, hk⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      have hk_pos : 1 ≤ x.2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk1)
      have hk_le : x.2 ≤ 2 * n := by
        have := (Nat.le_div_iff_mul_le hj1).mp hk2; nlinarith
      exact Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hj1 : 1 ≤ 2 * n / k := Nat.div_pos hk2 hk1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.div_le_self _ _⟩,
        Finset.mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hj1).mpr (by have := Nat.div_mul_le_self (2 * n) k; linarith)⟩⟩
      have hlt : 2 * n < (2 * n / k + 1) * k := by
        have := Nat.div_add_mod (2 * n) k; have := Nat.mod_lt (2 * n) hk1; nlinarith
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n / k + 1)).mpr (by linarith)
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hj, hk⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      have hk_pos : 0 < x.2 := lt_of_le_of_lt (Nat.zero_le _) hk1
      have hlo : x.1 * x.2 ≤ 2 * n := by have := (Nat.le_div_iff_mul_le hj1).mp hk2; linarith
      have hhi : 2 * n < (x.1 + 1) * x.2 := by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1 + 1)).mp hk1; linarith
      have hq : 2 * n / x.2 = x.1 := by
        have h1 : x.1 ≤ 2 * n / x.2 := (Nat.le_div_iff_mul_le hk_pos).mpr hlo
        have h2 : 2 * n / x.2 < x.1 + 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hhi
        omega
      exact Sigma.ext hq (heq_of_eq rfl)
    · intro _ _; rfl
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hj, hk⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk2⟩
      have hk_pos : 0 < x.2 := lt_of_le_of_lt (Nat.zero_le _) hk1
      have hlo : x.1 * x.2 ≤ 2 * n := by have := (Nat.le_div_iff_mul_le hj1).mp hk2; linarith
      have hhi : 2 * n < (x.1 + 1) * x.2 := by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1 + 1)).mp hk1; linarith
      have hq : 2 * n / x.2 = x.1 := by
        have h1 : x.1 ≤ 2 * n / x.2 := (Nat.le_div_iff_mul_le hk_pos).mpr hlo
        have h2 : 2 * n / x.2 < x.1 + 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hhi
        omega
      rw [hq]; ring
  rw [hrew]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold scaleCReal
  rw [show 2 * (n : ℝ) / (k : ℝ) = ((2 * n : ℕ) : ℝ) / (k : ℝ) by push_cast; rfl, Nat.floor_div_natCast, Nat.floor_natCast]

lemma fareyEnergyReal_eq_on_Icc {H h : ℝ} (hh : h ≤ 2 * H) :
    fareyEnergyReal h =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
        if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0 := by
  unfold fareyEnergyReal; congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
  have hfl : ⌊2 * h⌋₊ ≤ ⌊4 * H⌋₊ := Nat.floor_mono (by linarith)
  omega

lemma measurable_fareyEnergyReal_trunc (N : ℕ) :
    Measurable (fun h : ℝ => (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
      if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) :=
  measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
    Measurable.ite (measurableSet_le measurable_const (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))
      (measurable_const.mul ((measurable_scaleCReal.comp ((measurable_const.mul measurable_id).div_const _)).pow_const 2))
      measurable_const)

/-- Elementary `scaleCReal` bound on `[1, ∞)` gives `0 ≤ scaleCReal x ^ 2 / x ^ 2 ≤ 1`. -/
lemma scaleCReal_sq_div_sq_le_one {x : ℝ} (hx : 1 ≤ x) :
    scaleCReal x ^ 2 / x ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hC := abs_scaleCReal_le hx
  calc scaleCReal x ^ 2 = |scaleCReal x| ^ 2 := (sq_abs _).symm
    _ ≤ x ^ 2 := by nlinarith [abs_nonneg (scaleCReal x)]

lemma integrableOn_scaleCReal_sq_div_sq {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => scaleCReal x ^ 2 / x ^ 2) (Set.Ioc a b) volume := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    ((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact scaleCReal_sq_div_sq_le_one (le_trans ha hx.1.le)

/-- **Exact continuous scale-integral identity** for every real `H ≥ 1`:
`∫_H^{2H} E_ℝ(h)/h² dh = (1/6) ∫₁^{4H} (C(x)²/x²) * ∑_{1 ≤ k ≤ ⌊4H⌋₊, 2H/x ≤ k ≤ 4H/x} J₂(k)/k³ dx`. -/
theorem continuous_scale_integral_identity {H : ℝ} (hH : 1 ≤ H) :
    (∫ h in H..(2 * H), fareyEnergyReal h / h ^ 2) =
      (1 / 6 : ℝ) * ∫ x in (1 : ℝ)..(4 * H),
        (scaleCReal x ^ 2 / x ^ 2) *
          ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
            if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then
              jordanTotient2 k / (k : ℝ) ^ 3
            else 0 := by
  have hH_pos : 0 < H := by linarith
  have hterm_int : ∀ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
      IntegrableOn (fun h : ℝ =>
        (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2)
        (Set.Ioc H (2 * H)) volume := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hm : AEStronglyMeasurable (fun h : ℝ =>
        (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2)
        (volume.restrict (Set.Ioc H (2 * H))) :=
      ((Measurable.ite (measurableSet_le measurable_const (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))
        (measurable_const.mul ((measurable_scaleCReal.comp ((measurable_const.mul measurable_id).div_const _)).pow_const 2))
        measurable_const).div (measurable_id.pow_const 2)).aestronglyMeasurable
    refine (integrableOn_const (C := (4 : ℝ) / (k : ℝ) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    split_ifs with hle
    · have h2h_nn : 0 ≤ 2 * h := by linarith [hh.1, hH_pos]
      have hx1 : 1 ≤ 2 * h / (k : ℝ) := (one_le_div hk_pos).mpr (by
        have := Nat.floor_le h2h_nn
        linarith [show (k : ℝ) ≤ (⌊2 * h⌋₊ : ℝ) by exact_mod_cast hle])
      have hC := scaleCReal_sq_div_sq_le_one hx1
      have hC' : scaleCReal (2 * h / (k : ℝ)) ^ 2 / h ^ 2 ≤ 4 / (k : ℝ) ^ 2 := by
        have h1 : scaleCReal (2 * h / (k : ℝ)) ^ 2 ≤ (2 * h / (k : ℝ)) ^ 2 :=
          (div_le_one (by positivity)).mp hC
        have hh_pos : 0 < h := lt_trans hH_pos hh.1
        calc scaleCReal (2 * h / (k : ℝ)) ^ 2 / h ^ 2
            ≤ (2 * h / (k : ℝ)) ^ 2 / h ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg h)
          _ = 4 / (k : ℝ) ^ 2 := by field_simp [hh_pos.ne', hk_pos.ne']; ring
      have hJ : jordanTotient2 k / (k : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (jordanTotient2_le_sq hk1)
      have hJ_nn : 0 ≤ jordanTotient2 k / (k : ℝ) ^ 2 :=
        div_nonneg (jordanTotient2_nonneg hk1) (sq_nonneg _)
      rw [Real.norm_of_nonneg (by positivity)]
      calc (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 / h ^ 2
          = (jordanTotient2 k / (k : ℝ) ^ 2) * (scaleCReal (2 * h / (k : ℝ)) ^ 2 / h ^ 2) := by ring
        _ ≤ 1 * (4 / (k : ℝ) ^ 2) := mul_le_mul hJ hC' (by positivity) zero_le_one
        _ = 4 / (k : ℝ) ^ 2 := one_mul _
    · rw [zero_div, norm_zero]; positivity
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  have hlhs : (∫ h in Set.Ioc H (2 * H), fareyEnergyReal h / h ^ 2) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
        ∫ h in Set.Ioc H (2 * H),
          (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2 := by
    have hcongr : (∫ h in Set.Ioc H (2 * H), fareyEnergyReal h / h ^ 2) =
        ∫ h in Set.Ioc H (2 * H), (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
          (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun h hh => ?_
      rw [fareyEnergyReal_eq_on_Icc hh.2, mul_div_assoc, Finset.sum_div]
    rw [hcongr, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hterm_int]
  have hterm_eq : ∀ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
      (∫ h in Set.Ioc H (2 * H),
        (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2) =
      2 * ∫ x in Set.Ioc (1 : ℝ) (4 * H),
        (scaleCReal x ^ 2 / x ^ 2) *
          (if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    let Φ : ℝ → ℝ := fun x =>
      if 1 ≤ x then (scaleCReal x ^ 2 / x ^ 2) * (jordanTotient2 k / (k : ℝ) ^ 3) else 0
    have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioc H (2 * H)) measurableSet_Ioc
      (f := fun h : ℝ => 2 * h / (k : ℝ))
      (f' := fun _ => 2 / (k : ℝ))
      (fun h _ => by simpa using (((hasDerivAt_id' h).const_mul 2).div_const (k : ℝ)).hasDerivWithinAt)
      (fun h₁ _ h₂ _ heq => by
        have := congrArg (fun z : ℝ => z * (k : ℝ) / 2) heq; dsimp only at this
        field_simp [hk_ne] at this; linarith) Φ
    have himg : (fun h : ℝ => 2 * h / (k : ℝ)) '' Set.Ioc H (2 * H) =
        Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
        exact ⟨div_lt_div_of_pos_right (by linarith) hk_pos, div_le_div_of_nonneg_right (by linarith) hk_pos.le⟩
      · rintro ⟨x1, x2⟩
        refine ⟨(k : ℝ) * x / 2, ⟨?_, ?_⟩, by field_simp [hk_ne]⟩
        · have := (div_lt_iff₀ hk_pos).mp x1; linarith
        · have := (le_div_iff₀ hk_pos).mp x2; linarith
    rw [himg] at hcv
    have hleft_eq :
        (∫ h in Set.Ioc H (2 * H),
          (if k ≤ ⌊2 * h⌋₊ then (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2 else 0) / h ^ 2) =
        2 * ∫ h in Set.Ioc H (2 * H), |2 / (k : ℝ)| • Φ (2 * h / (k : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun h hh => ?_
      have hh_pos : 0 < h := lt_trans hH_pos hh.1
      rw [abs_of_pos (by positivity : 0 < 2 / (k : ℝ)), smul_eq_mul]
      have hiff : k ≤ ⌊2 * h⌋₊ ↔ 1 ≤ 2 * h / (k : ℝ) := by
        rw [Nat.le_floor_iff (by linarith : 0 ≤ 2 * h), one_le_div hk_pos]
      dsimp only [Φ]
      by_cases hcond : 1 ≤ 2 * h / (k : ℝ)
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]; field_simp [hh_pos.ne', hk_ne]
      · rw [ite_eq_right (fun hm => hcond (hiff.mp hm)), ite_eq_right hcond]; simp
    rw [hleft_eq, ← hcv]
    congr 1
    -- Show ∫_{Ioc (2H/k) (4H/k)} Φ = ∫_{Ioc 1 (4H)} (C²/x²) * ite (2H/x ≤ k ∧ k ≤ 4H/x) (J₂/k³) 0
    have hS1 : (∫ x in Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)), Φ x) =
        ∫ x in Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)) ∩ Set.Ioc (1 : ℝ) (4 * H),
          (scaleCReal x ^ 2 / x ^ 2) * (jordanTotient2 k / (k : ℝ) ^ 3) := by
      have h1 : (∫ x in Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)), Φ x) =
          ∫ x in Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)),
            (Set.Ioc (1 : ℝ) (4 * H)).indicator
              (fun y => (scaleCReal y ^ 2 / y ^ 2) * (jordanTotient2 k / (k : ℝ) ^ 3)) x := by
        refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by simp [ae_iff]
        filter_upwards [hne1] with x hx1 hx
        have hx_le : x ≤ 4 * H := hx.2.trans (div_le_self (by linarith) (by exact_mod_cast hk1))
        dsimp only [Φ]
        by_cases hgt : 1 < x
        · rw [ite_eq_left hgt.le, Set.indicator_of_mem (show x ∈ Set.Ioc (1 : ℝ) (4 * H) from ⟨hgt, hx_le⟩)]
        · rw [ite_eq_right (fun h => hgt (lt_of_le_of_ne h (Ne.symm hx1))),
              Set.indicator_of_notMem (fun hm => hgt hm.1)]
      rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_comm]
    have hS2 : (∫ x in Set.Ioc (1 : ℝ) (4 * H),
        (scaleCReal x ^ 2 / x ^ 2) *
          (if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0)) =
        ∫ x in Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ)) ∩ Set.Ioc (1 : ℝ) (4 * H),
          (scaleCReal x ^ 2 / x ^ 2) * (jordanTotient2 k / (k : ℝ) ^ 3) := by
      have h1 : (∫ x in Set.Ioc (1 : ℝ) (4 * H),
          (scaleCReal x ^ 2 / x ^ 2) *
            (if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0)) =
          ∫ x in Set.Ioc (1 : ℝ) (4 * H),
            (Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ))).indicator
              (fun y => (scaleCReal y ^ 2 / y ^ 2) * (jordanTotient2 k / (k : ℝ) ^ 3)) x := by
        refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
        have hne_pt : ∀ᵐ x ∂volume, x ≠ 2 * H / (k : ℝ) := by simp [ae_iff]
        filter_upwards [hne_pt] with x hxpt hx
        have hx_pos : 0 < x := by linarith [hx.1]
        have hcond : (2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x) ↔
            2 * H / (k : ℝ) ≤ x ∧ x ≤ 4 * H / (k : ℝ) := by
          constructor
          · rintro ⟨a, b⟩
            exact ⟨(div_le_iff₀ hk_pos).mpr (by have := (div_le_iff₀ hx_pos).mp a; linarith),
                   (le_div_iff₀ hk_pos).mpr (by have := (le_div_iff₀ hx_pos).mp b; linarith)⟩
          · rintro ⟨a, b⟩
            exact ⟨(div_le_iff₀ hx_pos).mpr (by have := (div_le_iff₀ hk_pos).mp a; linarith),
                   (le_div_iff₀ hx_pos).mpr (by have := (le_div_iff₀ hk_pos).mp b; linarith)⟩
        by_cases hmem : x ∈ Set.Ioc (2 * H / (k : ℝ)) (4 * H / (k : ℝ))
        · rw [Set.indicator_of_mem hmem, ite_eq_left (hcond.mpr ⟨hmem.1.le, hmem.2⟩)]
        · rw [Set.indicator_of_notMem hmem, ite_eq_right (fun hc => hmem
            ⟨lt_of_le_of_ne (hcond.mp hc).1 (Ne.symm hxpt), (hcond.mp hc).2⟩), mul_zero]
      rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_comm]
    rw [hS1, hS2]
  -- Combine via integral_finset_sum
  have hrhs_int : ∀ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
      IntegrableOn (fun x : ℝ => (scaleCReal x ^ 2 / x ^ 2) *
        (if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0))
        (Set.Ioc (1 : ℝ) (4 * H)) volume := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hJ : 0 ≤ jordanTotient2 k / (k : ℝ) ^ 3 :=
      div_nonneg (jordanTotient2_nonneg hk1) (by positivity)
    refine ((integrableOn_scaleCReal_sq_div_sq (a := 1) (b := 4 * H) le_rfl).mul_const
      (jordanTotient2 k / (k : ℝ) ^ 3)).mono'
      (((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).mul
        (Measurable.ite
          ((measurableSet_le (measurable_const.div measurable_id) measurable_const).inter
            (measurableSet_le measurable_const (measurable_const.div measurable_id)))
          measurable_const measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    split_ifs <;> simp [Real.norm_of_nonneg (by positivity : 0 ≤ scaleCReal x ^ 2 / x ^ 2),
      Real.norm_of_nonneg hJ]
    exact mul_nonneg (by positivity) hJ
  rw [hlhs, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
      ← MeasureTheory.integral_finsetSum _ hrhs_int]
  rw [show (1 / 12 : ℝ) * (2 * ∫ x in Set.Ioc (1 : ℝ) (4 * H), ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
        (scaleCReal x ^ 2 / x ^ 2) *
          if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0) =
      (1 / 6 : ℝ) * ∫ x in Set.Ioc (1 : ℝ) (4 * H), (scaleCReal x ^ 2 / x ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
          if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0 by
    have : ∀ x : ℝ, (∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
        (scaleCReal x ^ 2 / x ^ 2) *
          if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0) =
      (scaleCReal x ^ 2 / x ^ 2) * ∑ k ∈ Finset.Icc 1 ⌊4 * H⌋₊,
          if 2 * H / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * H / x then jordanTotient2 k / (k : ℝ) ^ 3 else 0 :=
      fun _ => (Finset.mul_sum _ _ _).symm
    simp_rw [this]; ring]

/-- Elementary divisor count bound: `(# q.divisors : ℝ) ≤ 2 * √q` for all `q : ℕ`. -/
lemma card_divisors_le_two_sqrt (q : ℕ) : (q.divisors.card : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq; simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  let S : Finset ℕ := q.divisors.filter fun d : ℕ => (d : ℝ) ≤ Real.sqrt (q : ℝ)
  have hS_le : (S.card : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 ⌊Real.sqrt (q : ℝ)⌋₊ := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdv, hle⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, Nat.le_floor hle⟩
    have hc : S.card ≤ ⌊Real.sqrt (q : ℝ)⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hcov : q.divisors ⊆ S ∪ S.image (fun d => q / d) := fun d hd => by
    by_cases hle : (d : ℝ) ≤ Real.sqrt (q : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, hle⟩)
    · push Not at hle
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hq_div_le : ((q / d : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
        have hmul : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd_dvd
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        nlinarith [Real.sqrt_nonneg (q : ℝ)]
      have hmemS : q / d ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hq⟩, hq_div_le⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q / d, hmemS, Nat.div_div_self hd_dvd hq⟩)
  have hcard : q.divisors.card ≤ 2 * S.card := by
    calc q.divisors.card ≤ (S ∪ S.image (fun d => q / d)).card := Finset.card_le_card hcov
      _ ≤ S.card + (S.image (fun d => q / d)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by ring
  have hcast : (q.divisors.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Elementary Abel summation lower bound on `∑_{a ≤ k ≤ 2a} J₂(k)/k³`:
for every `ε ∈ (0, 1)`, there exists `A₀ ≥ 1` such that for all `a ≥ A₀`,
`(1 - ε) * ln 2 / ζ(3) ≤ ∑_{k ∈ Icc 1 ⌊2a⌋₊, a ≤ k ≤ 2a} J₂(k) / k³`. -/
private lemma re_zeta_three_ge_one : 1 ≤ (riemannZeta 3).re := by
  have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
    have h1 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective Nat.succ_injective
    simpa only [Function.comp_def, Nat.succ_eq_add_one, inv_pow] using h1
  have hsc : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) := by
    refine Summable.of_norm ?_
    have heq : (fun n : ℕ => ‖(1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)‖) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
      ext n
      rw [one_div, norm_inv, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
          norm_pow, Complex.norm_natCast, inv_pow]
    rwa [heq]
  have hz : riemannZeta 3 = ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
  have hre : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) (riemannZeta 3).re := by
    have h0 : HasSum (fun n : ℕ => Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)))
        (Complex.reCLM (riemannZeta 3)) := by
      rw [hz]; exact Complex.reCLM.hasSum hsc.hasSum
    have hfun : (fun n : ℕ => Complex.reCLM ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ))) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
      ext n
      change ((1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)).re = _
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div,
          show ((n + 1 : ℕ) : ℂ) ^ 3 = ((((n + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_inv, Complex.ofReal_re, inv_pow]
    rw [hfun] at h0
    exact h0
  have h0_le := le_hasSum hre 0 fun n _ => by positivity
  simpa using h0_le

private lemma re_zeta_three_pos : 0 < (riemannZeta 3).re :=
  lt_of_lt_of_le one_pos re_zeta_three_ge_one

theorem abel_sum_w_div_k_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a : ℝ, A₀ ≤ a →
      (1 - ε) * Real.log 2 / (riemannZeta 3).re ≤
        ∑ k ∈ Finset.Icc 1 ⌊2 * a⌋₊,
          if a ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * a then jordanTotient2 k / (k : ℝ) ^ 3 else 0 := by
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzeta_ge1 : 1 ≤ (riemannZeta 3).re := re_zeta_three_ge_one
  -- Pick A₀ ≥ 2 large enough that 7 / (A₀ - 1) ≤ ε * ln 2 / ζ(3)
  set η : ℝ := ε * Real.log 2 / (riemannZeta 3).re
  have hη_pos : 0 < η := by positivity
  refine ⟨max 3 (2 + 10 / η), by linarith [le_max_left 3 (2 + 10 / η)], fun a ha => ?_⟩
  have ha3 : 3 ≤ a := le_trans (le_max_left _ _) ha
  have ha_η : 10 / η ≤ a - 2 := by linarith [le_trans (le_max_right _ _) ha]
  set u : ℕ := ⌈a⌉₊ - 1
  set v : ℕ := ⌊2 * a⌋₊
  have hceil_ge3 : 3 ≤ ⌈a⌉₊ := by
    have := Nat.le_ceil a; exact_mod_cast (by linarith : (3 : ℝ) ≤ (⌈a⌉₊ : ℝ))
  have hu_ge2 : 2 ≤ u := by omega
  have hu_ge_a1 : a - 1 ≤ (u : ℝ) := by
    have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) = (u : ℝ) + 1 := by exact_mod_cast (by omega : ⌈a⌉₊ = u + 1)
    linarith
  have hu_lt_a : (u : ℝ) < a := by
    have h1 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (⌈a⌉₊ : ℝ) = (u : ℝ) + 1 := by exact_mod_cast (by omega : ⌈a⌉₊ = u + 1)
    linarith
  have hv_gt_2a1 : 2 * a - 1 < (v : ℝ) := by
    have := Nat.lt_floor_add_one (2 * a); linarith
  have hv_le_2a : (v : ℝ) ≤ 2 * a := Nat.floor_le (by linarith)
  have huv : u ≤ v := by
    have : (u : ℝ) ≤ (v : ℝ) := by linarith
    exact_mod_cast this
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 v, if a ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * a then jordanTotient2 k / (k : ℝ) ^ 3 else 0) =
      ∑ k ∈ Finset.Ioc u v, (jordanTotient2 k / (k : ℝ) ^ 2) / (k : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => by ring
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hkv⟩, hka, _⟩
      have hceil_le : ⌈a⌉₊ ≤ k := Nat.ceil_le.mpr hka
      exact ⟨by omega, hkv⟩
    · rintro ⟨huk, hkv⟩
      have hceil_le : ⌈a⌉₊ ≤ k := by omega
      exact ⟨⟨by omega, hkv⟩, le_trans (Nat.le_ceil a) (by exact_mod_cast hceil_le),
        le_trans (by exact_mod_cast hkv) hv_le_2a⟩
  rw [hsum_eq]
  -- Write w(k) = 1/ζ(3) + (E(k) - E(k-1)) where E(n) = ∑_{1≤j≤n} w(j) - n/ζ(3), |E(n)| ≤ 3!
  let E : ℕ → ℝ := fun n =>
    (∑ j ∈ Finset.Icc 1 n, jordanTotient2 j / (j : ℝ) ^ 2) - (n : ℝ) / (riemannZeta 3).re
  have hE_le : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 3 := fun n hn => sum_jordanTotient2_div_sq_approx hn
  have hsbp : ∀ w : ℕ, u ≤ w →
      (∑ k ∈ Finset.Ioc u w, (jordanTotient2 k / (k : ℝ) ^ 2) / (k : ℝ)) =
      (1 / (riemannZeta 3).re) * (∑ k ∈ Finset.Ioc u w, 1 / (k : ℝ)) +
        (E w / ((max w (u + 1) : ℕ) : ℝ) - E u / ((u + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Ioc u (w - 1), E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := fun w hw => by
    induction w, hw using Nat.le_induction with
    | base =>
      have he1 : Finset.Ioc u u = ∅ := by ext k; simp
      have he2 : Finset.Ioc u (u - 1) = ∅ := by ext k; simp
      rw [he1, he2]; simp
    | succ m hm ih =>
      have hsp1 : Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hstep : jordanTotient2 (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 =
          1 / (riemannZeta 3).re + (E (m + 1) - E m) := by
        dsimp only [E]
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]; push_cast; ring
      rw [hsp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, hstep]
      rw [Nat.max_eq_left (by omega : u + 1 ≤ m + 1)]
      by_cases hmu : m = u
      · subst hmu
        have he1 : Finset.Ioc u (u - 1) = ∅ := by ext k; simp
        have he2 : Finset.Ioc u (u + 1 - 1) = ∅ := by ext k; simp
        rw [he1, he2, Nat.max_eq_right (Nat.le_succ u)]; simp; ring
      · have hgt : u < m := by omega
        have hsp2 : Finset.Ioc u (m + 1 - 1) = insert m (Finset.Ioc u (m - 1)) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hm_nm : m ∉ Finset.Ioc u (m - 1) := by simp; omega
        rw [hsp2, Finset.sum_insert hm_nm, Nat.max_eq_left (by omega : u + 1 ≤ m)]; ring
  rw [hsbp v huv]
  -- Lower bound harmonic sum: ∑_{k ∈ Ioc u v} 1/k ≥ ln((v+1)/(u+1)) ≥ ln 2 - 1/(a)
  have hharm : Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) ≤ ∑ k ∈ Finset.Ioc u v, 1 / (k : ℝ) := by
    have hlog_step : ∀ k : ℕ, 1 ≤ k →
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := fun k hk => by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
      have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have htel : ∀ w : ℕ, u ≤ w →
        Real.log (((w + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) ≤ ∑ k ∈ Finset.Ioc u w, 1 / (k : ℝ) := fun w hw => by
      induction w, hw using Nat.le_induction with
      | base =>
        have he : Finset.Ioc u u = ∅ := by ext k; simp
        rw [he, Finset.sum_empty, div_self (by positivity), Real.log_one]
      | succ m hm ih =>
        have hsp : Finset.Ioc u (m + 1) = insert (m + 1) (Finset.Ioc u m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hadd : Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) =
            Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) +
            Real.log (((m + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        rw [hadd]; linarith [hlog_step (m + 1) (by omega)]
    exact htel v huv
  have hlog_lo : Real.log 2 - 1 / a ≤ Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
    have hrat : 2 * a / (a + 1) ≤ ((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ) := by
      have hv1 : 2 * a ≤ ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hu1 : ((u + 1 : ℕ) : ℝ) ≤ a + 1 := by push_cast; linarith
      exact div_le_div₀ (by linarith) hv1 (by positivity) hu1
    have h1 := Real.log_le_log (by positivity) hrat
    have h2 : Real.log (2 * a / (a + 1)) = Real.log 2 - Real.log ((a + 1) / a) := by
      rw [← Real.log_div (by norm_num) (by positivity)]
      congr 1; field_simp [show a ≠ 0 by linarith]
    have h3 : Real.log ((a + 1) / a) ≤ 1 / a := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < (a + 1) / a)
      have heq : (a + 1) / a - 1 = 1 / a := by field_simp [show a ≠ 0 by linarith]; ring
      linarith
    linarith
  -- Error bound: |err| ≤ 9 / u
  have herr_abs : |E v / ((max v (u + 1) : ℕ) : ℝ) - E u / ((u + 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Ioc u (v - 1), E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤ 9 / (u : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
    have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
    have hmv_pos : (0 : ℝ) < ((max v (u + 1) : ℕ) : ℝ) := by positivity
    have h1 : |E v / ((max v (u + 1) : ℕ) : ℝ)| ≤ 3 / (u : ℝ) := by
      rw [abs_div, abs_of_pos hmv_pos]
      exact (div_le_div_of_nonneg_right (hE_le v (by omega)) hmv_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hu_pos (by exact_mod_cast le_trans huv (le_max_left _ _)))
    have h2 : |E u / ((u + 1 : ℕ) : ℝ)| ≤ 3 / (u : ℝ) := by
      rw [abs_div, abs_of_pos hu1_pos]
      exact (div_le_div_of_nonneg_right (hE_le u (by omega)) hu1_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hu_pos (by exact_mod_cast Nat.le_succ u))
    have h3 : |∑ k ∈ Finset.Ioc u (v - 1), E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤ 3 / (u : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc u (v - 1), |E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc u (v - 1), 3 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k hk => by
              have hku : u ≤ k := (Finset.mem_Ioc.mp hk).1.le
              have hnn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
                have := div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < (k : ℝ))
                  (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
                linarith
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right (hE_le k (by omega)) hnn
        _ = 3 * ∑ k ∈ Finset.Ioc u (v - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 3 * (1 / (u : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            by_cases huw : u ≤ v - 1
            · have htel_inv : ∀ w : ℕ, u ≤ w →
                  (∑ k ∈ Finset.Ioc u w, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) =
                  1 / ((u + 1 : ℕ) : ℝ) - 1 / ((w + 1 : ℕ) : ℝ) := fun w hw => by
                induction w, hw using Nat.le_induction with
                | base => simp
                | succ r hr ihr =>
                  have hsp : Finset.Ioc u (r + 1) = insert (r + 1) (Finset.Ioc u r) := by
                    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                  rw [hsp, Finset.sum_insert (by simp), ihr]; ring
              rw [htel_inv (v - 1) huw]
              have h1u : 1 / ((u + 1 : ℕ) : ℝ) ≤ 1 / (u : ℝ) :=
                div_le_div_of_nonneg_left zero_le_one hu_pos (by push_cast; linarith)
              linarith [show (0 : ℝ) ≤ 1 / ((v - 1 + 1 : ℕ) : ℝ) by positivity]
            · have : Finset.Ioc u (v - 1) = ∅ := by ext k; simp; omega
              rw [this, Finset.sum_empty]; positivity
        _ = 3 / (u : ℝ) := by ring
    have htri := abs_add_le (E v / ((max v (u + 1) : ℕ) : ℝ) - E u / ((u + 1 : ℕ) : ℝ))
      (∑ k ∈ Finset.Ioc u (v - 1), E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
    have hsub := abs_sub (E v / ((max v (u + 1) : ℕ) : ℝ)) (E u / ((u + 1 : ℕ) : ℝ))
    linarith [show 3 / (u : ℝ) + 3 / (u : ℝ) + 3 / (u : ℝ) = 9 / (u : ℝ) by ring]
  have hcomb_err : 1 / (a * (riemannZeta 3).re) + 9 / (u : ℝ) ≤ η := by
    have h1a : 1 / (a * (riemannZeta 3).re) ≤ 1 / (u : ℝ) := by
      have : (u : ℝ) ≤ a * (riemannZeta 3).re := by nlinarith
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) this
    have hu_big : 10 / η ≤ (u : ℝ) := by linarith
    have h10 : 10 / (u : ℝ) ≤ η := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (u : ℝ))]
      have := (div_le_iff₀ hη_pos).mp hu_big; linarith
    linarith [show 1 / (u : ℝ) + 9 / (u : ℝ) = 10 / (u : ℝ) by ring]
  have hmain := mul_le_mul_of_nonneg_left (le_trans hlog_lo hharm) (by positivity : 0 ≤ 1 / (riemannZeta 3).re)
  have hlo_err := (abs_le.mp herr_abs).1
  have hsplit_lhs : (1 - ε) * Real.log 2 / (riemannZeta 3).re =
      (1 / (riemannZeta 3).re) * Real.log 2 - η := by dsimp only [η]; ring
  have hsplit_m : (1 / (riemannZeta 3).re) * (Real.log 2 - 1 / a) =
      (1 / (riemannZeta 3).re) * Real.log 2 - 1 / (a * (riemannZeta 3).re) := by ring
  linarith

/-- **Real-to-integer step bound on `[m, m + 1)`:**
for every integer `m ≥ 1`, real `h ∈ [m, m + 1)`, and `η > 0`,
`E_ℝ(h) ≤ (1 + η) * E(m) + (1 + 1/η) * √(2m + 1) / 6`. -/
theorem fareyEnergyReal_le_nat_step {m : ℕ} (hm : 1 ≤ m) {h η : ℝ}
    (hh0 : (m : ℝ) ≤ h) (hh1 : h < (m : ℝ) + 1) (hη : 0 < η) :
    fareyEnergyReal h ≤
      (1 + η) * (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) +
        (1 + 1 / η) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 6 := by
  have hfl_cases : ⌊2 * h⌋₊ = 2 * m ∨ ⌊2 * h⌋₊ = 2 * m + 1 := by
    have hlo : 2 * m ≤ ⌊2 * h⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hhi : ⌊2 * h⌋₊ < 2 * m + 2 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    omega
  rw [← fareyEnergyReal_nat_eq hm]
  rcases hfl_cases with h2m | h2m1
  · -- Exact equality `fareyEnergyReal h = fareyEnergyReal m`!
    have heq : fareyEnergyReal h = fareyEnergyReal (m : ℝ) := by
      unfold fareyEnergyReal
      have hflm : ⌊2 * (m : ℝ)⌋₊ = 2 * m := by
        rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      rw [h2m, hflm]; congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      congr 2; unfold scaleCReal; congr 1
      rw [show 2 * h / (k : ℝ) = (2 * h) / (k : ℝ) from rfl, Nat.floor_div_natCast, h2m,
          show 2 * (m : ℝ) / (k : ℝ) = ((2 * m : ℕ) : ℝ) / (k : ℝ) by push_cast; rfl,
          Nat.floor_div_natCast, Nat.floor_natCast]
    rw [heq]
    have hnn : 0 ≤ fareyEnergyReal (m : ℝ) := by
      unfold fareyEnergyReal
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk =>
        mul_nonneg (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (sq_nonneg _)) (sq_nonneg _))
    nlinarith [show 0 ≤ (1 + 1 / η) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 6 by positivity]
  · -- At most `k ∣ (2m + 1)` gains one term `fareyF ((2m + 1) / k)`.
    set q := 2 * m + 1
    have hq_pos : 1 ≤ q := by omega
    have hdiff : ∀ k ∈ Finset.Icc 1 q,
        scaleCReal (2 * h / (k : ℝ)) =
          (if k ≤ 2 * m then scaleCReal (2 * (m : ℝ) / (k : ℝ)) else 0) +
          (if k ∣ q then fareyF (q / k) else 0) := fun k hk => by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hfl_h : ⌊2 * h / (k : ℝ)⌋₊ = q / k := by
        rw [Nat.floor_div_natCast, h2m1]
      have hfl_m : ⌊2 * (m : ℝ) / (k : ℝ)⌋₊ = 2 * m / k := by
        rw [show 2 * (m : ℝ) / (k : ℝ) = ((2 * m : ℕ) : ℝ) / (k : ℝ) by push_cast; rfl,
            Nat.floor_div_natCast, Nat.floor_natCast]
      have hhalf_eq : q / k / 2 = 2 * m / k / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        have heq_m : 2 * m = (k * 2) * (2 * m / (k * 2)) + 2 * m % (k * 2) := (Nat.div_add_mod _ _).symm
        have hrem : 2 * m % (k * 2) < k * 2 := Nat.mod_lt _ (by omega)
        have h2dvd : 2 ∣ 2 * m % (k * 2) := by
          have : 2 ∣ 2 * m := dvd_mul_right 2 m
          have : 2 ∣ k * 2 := dvd_mul_left 2 k
          exact (Nat.dvd_mod_iff ‹2 ∣ k * 2›).mpr ‹2 ∣ 2 * m›
        have heven : 2 * m % (k * 2) ≤ k * 2 - 2 := by omega
        have hqeq : q = 2 * m + 1 := rfl
        have hcomm : (2 * m / (k * 2)) * (k * 2) = k * 2 * (2 * m / (k * 2)) := Nat.mul_comm _ _
        have h1 : (2 * m / (k * 2)) * (k * 2) ≤ q := by omega
        have h2 : q < (2 * m / (k * 2) + 1) * (k * 2) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hle := (Nat.le_div_iff_mul_le (by omega : 0 < k * 2)).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k * 2)).mpr h2
        omega
      unfold scaleCReal scaleC
      rw [hfl_h, hfl_m, hhalf_eq]
      by_cases hdvd : k ∣ q
      · have hq_eq : q / k = 2 * m / k + 1 := by
          have hm1 : k * (q / k) = 2 * m + 1 := Nat.mul_div_cancel' hdvd
          have hlo : k * (2 * m / k) ≤ 2 * m := Nat.mul_div_le _ _
          have hhi : 2 * m < k * (2 * m / k + 1) := by
            have := Nat.div_add_mod (2 * m) k; have := Nat.mod_lt (2 * m) hk1; nlinarith
          have hge1 : 2 * m / k < q / k := by nlinarith
          have hle1 : q / k ≤ 2 * m / k + 1 := by nlinarith
          omega
        have hsp : Finset.Ioc (2 * m / k / 2) (q / k) =
            insert (q / k) (Finset.Ioc (2 * m / k / 2) (2 * m / k)) := by
          ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]
          have h1 : 2 * m / k / 2 < q / k := by
            have : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd hq_pos hdvd) hk1
            omega
          omega
        have hnotmem : q / k ∉ Finset.Ioc (2 * m / k / 2) (2 * m / k) := by simp; omega
        rw [hsp, Finset.sum_insert hnotmem, ite_eq_left hdvd]
        by_cases hk2m : k ≤ 2 * m
        · rw [ite_eq_left hk2m]; ring
        · have hk_eq : k = q := by omega
          have hzero : 2 * m / k = 0 := Nat.div_eq_of_lt (by omega)
          rw [ite_eq_right hk2m, hzero]; simp
      · have hq_eq : q / k = 2 * m / k := by
          have hd := Nat.div_add_mod (2 * m) k
          have hmod_lt : 2 * m % k < k := Nat.mod_lt _ hk1
          have hne_last : 2 * m % k ≠ k - 1 := fun hlast => by
            apply hdvd; refine ⟨2 * m / k + 1, ?_⟩
            have hqeq : q = 2 * m + 1 := rfl
            rw [hqeq]; rw [Nat.mul_add, Nat.mul_one]; omega
          have h1 : (2 * m / k) * k ≤ q := by
            have hqeq : q = 2 * m + 1 := rfl
            have hc : (2 * m / k) * k = k * (2 * m / k) := Nat.mul_comm _ _
            omega
          have h2 : q < (2 * m / k + 1) * k := by
            have hqeq : q = 2 * m + 1 := rfl
            have hc : (2 * m / k + 1) * k = k * (2 * m / k) + k := by ring
            omega
          have hle := (Nat.le_div_iff_mul_le hk1).mpr h1
          have hlt := (Nat.div_lt_iff_lt_mul hk1).mpr h2
          omega
        rw [ite_eq_right hdvd, add_zero, hq_eq]
        by_cases hk2m : k ≤ 2 * m
        · rw [ite_eq_left hk2m]
        · have hzero : 2 * m / k = 0 := Nat.div_eq_of_lt (by omega)
          rw [ite_eq_right hk2m, hzero]; simp
    have hsq_le : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 := fun x y => by
      have h0 : 0 ≤ (η * x - y) ^ 2 := sq_nonneg _
      have heq : (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 - (x + y) ^ 2 = (η * x - y) ^ 2 / η := by
        field_simp [hη.ne']; ring
      linarith [div_nonneg h0 hη.le]
    unfold fareyEnergyReal
    have hflm : ⌊2 * (m : ℝ)⌋₊ = 2 * m := by
      rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    rw [h2m1, hflm]
    have hsum1 :
        (∑ k ∈ Finset.Icc 1 q, (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2) ≤
        (1 + η) * (∑ k ∈ Finset.Icc 1 (2 * m), (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * (m : ℝ) / (k : ℝ)) ^ 2) +
        (1 + 1 / η) * (∑ k ∈ Finset.Icc 1 q, if k ∣ q then (1 : ℝ) else 0) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 q, (jordanTotient2 k / (k : ℝ) ^ 2) *
              ((1 + η) * (if k ≤ 2 * m then scaleCReal (2 * (m : ℝ) / (k : ℝ)) else 0) ^ 2 +
                (1 + 1 / η) * (if k ∣ q then fareyF (q / k) else 0) ^ 2) :=
            Finset.sum_le_sum fun k hk => by
              rw [hdiff k hk]
              exact mul_le_mul_of_nonneg_left (hsq_le _ _)
                (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (sq_nonneg _))
        _ = (1 + η) * (∑ k ∈ Finset.Icc 1 q, (jordanTotient2 k / (k : ℝ) ^ 2) *
              (if k ≤ 2 * m then scaleCReal (2 * (m : ℝ) / (k : ℝ)) else 0) ^ 2) +
            (1 + 1 / η) * (∑ k ∈ Finset.Icc 1 q, (jordanTotient2 k / (k : ℝ) ^ 2) *
              (if k ∣ q then fareyF (q / k) else 0) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity))
            · refine le_of_eq (congrArg _ ?_)
              have hsp : Finset.Icc 1 q = insert q (Finset.Icc 1 (2 * m)) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp; omega)]
              simp only [show ¬ q ≤ 2 * m by omega, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
            · by_cases hdvd : k ∣ q
              · rw [ite_eq_left hdvd, ite_eq_left hdvd]
                have hk1' : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hJ := (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).mpr
                  (jordanTotient2_le_sq (Finset.mem_Icc.mp hk).1)
                have hF : fareyF (q / k) ^ 2 ≤ 1 := by
                  have := abs_fareyF_le_one (q / k)
                  calc fareyF (q / k) ^ 2 = |fareyF (q / k)| ^ 2 := (sq_abs _).symm
                    _ ≤ 1 := by nlinarith [abs_nonneg (fareyF (q / k))]
                exact (mul_le_mul hJ hF (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
              · rw [ite_eq_right hdvd, ite_eq_right hdvd]; simp
    have hdiv_cnt : (∑ k ∈ Finset.Icc 1 q, if k ∣ q then (1 : ℝ) else 0) ≤ 2 * Real.sqrt (q : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 q).filter (fun k => k ∣ q) = q.divisors := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hq_pos, Nat.le_of_dvd hq_pos hd⟩, hd⟩
      rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact card_divisors_le_two_sqrt q
    linarith [mul_le_mul_of_nonneg_left hdiv_cnt (by positivity : 0 ≤ (1 + 1 / η))]

/-- **Main continuous-scale multi-zero theorem:**
for any finite distinct family of simple critical zeros `ρ_j = 1/2 + i γ_j`,
`limsup_{h → ∞} E(h) / (h ln h) ≥ (1 / (6 ζ(3))) * ∑_{j=1}^m ‖R_{ρ_j}‖²`. -/
private lemma step_energy_integral_le {m H : ℕ} {c ε : ℝ}
    (hmH : H ≤ m) (hm2H : m < 2 * H) (hH2 : 2 ≤ H)
    (hc_nn : 0 < c) (hε0 : 0 < ε)
    (hEm_lt : (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) ≤
      c * ((m : ℝ) * Real.log (m : ℝ)))
    (hsi : IntervalIntegrable (fun h : ℝ => fareyEnergyReal h / h ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    (∫ h in (m : ℝ)..((m + 1 : ℕ) : ℝ), fareyEnergyReal h / h ^ 2) ≤
      (1 + ε) * c * Real.log (2 * (H : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) +
        (1 + 1 / ε) * 2 / (m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog2H_nn : 0 ≤ Real.log (2 * (H : ℝ)) :=
    Real.log_nonneg (by
      have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      linarith)
  rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      ← MeasureTheory.integral_Ico_eq_integral_Ioc]
  have hpt : ∀ h ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ),
      fareyEnergyReal h / h ^ 2 ≤
        (1 + ε) * c * Real.log (2 * (H : ℝ)) / h + (1 + 1 / ε) * 2 / (m : ℝ) := fun h hh => by
    have hlt : h < (m : ℝ) + 1 := by have := hh.2; push_cast at this; linarith
    have hst := fareyEnergyReal_le_nat_step hm1 hh.1 hlt hε0
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (2 * (H : ℝ)) :=
      Real.log_le_log hm_pos (by exact_mod_cast hm2H.le)
    have hsq_le : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hsq1 : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by push_cast; nlinarith only [hm1R]
      calc Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq1
        _ = 2 * (m : ℝ) := Real.sqrt_sq (by linarith)
    have hh_pos : 0 < h := lt_of_lt_of_le hm_pos hh.1
    have hstep1 : (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) ≤
        c * h * Real.log (2 * (H : ℝ)) := by
      calc (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2)
          ≤ c * ((m : ℝ) * Real.log (m : ℝ)) := hEm_lt
        _ ≤ c * (h * Real.log (2 * (H : ℝ))) := mul_le_mul_of_nonneg_left
            (mul_le_mul hh.1 hlog_le (Real.log_nonneg hm1R) hh_pos.le) hc_nn.le
        _ = c * h * Real.log (2 * (H : ℝ)) := by ring
    have h1 : (1 + ε) * (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) / h ^ 2 ≤
        (1 + ε) * c * Real.log (2 * (H : ℝ)) / h := by
      calc (1 + ε) * (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) / h ^ 2
          ≤ (1 + ε) * (c * h * Real.log (2 * (H : ℝ))) / h ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by linarith)) (sq_nonneg h)
        _ = (1 + ε) * c * Real.log (2 * (H : ℝ)) / h := by field_simp [hh_pos.ne']
    have hfac_pos : 0 < 1 + 1 / ε := by positivity
    have h2 : (1 + 1 / ε) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 6 / h ^ 2 ≤
        (1 + 1 / ε) * 2 / (m : ℝ) := by
      have ha : (1 + 1 / ε) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 6 ≤
          (1 + 1 / ε) * (2 * (m : ℝ)) / 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hfac_pos.le) (by norm_num)
      have hst1 : (1 + 1 / ε) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 6 / h ^ 2 ≤
          (1 + 1 / ε) * (2 * (m : ℝ)) / 6 / (m : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) ha (sq_pos_of_pos hm_pos) (by nlinarith only [hh.1, hm_pos])
      have hst2 : (1 + 1 / ε) * (2 * (m : ℝ)) / 6 / (m : ℝ) ^ 2 = (1 + 1 / ε) / (3 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      have hst3 : (1 + 1 / ε) / (3 * (m : ℝ)) ≤ (1 + 1 / ε) * 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith only [hfac_pos, hm_pos]
      exact (hst1.trans_eq hst2).trans hst3
    have hdiv := div_le_div_of_nonneg_right hst (sq_nonneg h)
    rw [add_div] at hdiv
    linarith
  have hl_int : IntegrableOn (fun h : ℝ => fareyEnergyReal h / h ^ 2)
      (Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume := by
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mp hsi).congr_set_ae
      MeasureTheory.Ico_ae_eq_Ioc
  have hr_cont : ContinuousOn (fun h : ℝ => (1 + ε) * c * Real.log (2 * (H : ℝ)) / h)
      (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    continuousOn_const.div continuousOn_id fun h hh => (lt_of_lt_of_le hm_pos hh.1).ne'
  have hr_int : IntegrableOn (fun h : ℝ =>
      (1 + ε) * c * Real.log (2 * (H : ℝ)) / h + (1 + 1 / ε) * 2 / (m : ℝ))
      (Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume :=
    (hr_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).add
      (integrableOn_const (hs := measure_Ico_lt_top.ne))
  have hcalc : (∫ h in Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ),
      (1 + ε) * c * Real.log (2 * (H : ℝ)) / h + (1 + 1 / ε) * 2 / (m : ℝ)) =
      (1 + ε) * c * Real.log (2 * (H : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) +
        (1 + 1 / ε) * 2 / (m : ℝ) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by push_cast; linarith),
        intervalIntegral.integral_add
          (hr_cont.mono (by rw [Set.uIcc_of_le (by push_cast; linarith)])).intervalIntegrable
          intervalIntegrable_const,
        intervalIntegral.integral_const]
    have hlog_int : (∫ h in (m : ℝ)..((m + 1 : ℕ) : ℝ), (1 + ε) * c * Real.log (2 * (H : ℝ)) / h) =
        (1 + ε) * c * Real.log (2 * (H : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hm_pos (by positivity),
          Real.log_div (by positivity) hm_pos.ne']
    rw [hlog_int, smul_eq_mul]; push_cast; ring
  rw [← hcalc]
  exact MeasureTheory.setIntegral_mono_on hl_int hr_int measurableSet_Ico hpt

private lemma final_log_gap_contradiction {c M ε A₀ Z logH logJ gap : ℝ}
    (hZ : 0 < Z) (hlogH : 0 < logH) (_hlog2 : 0 < Real.log 2) (hA₀ : 1 ≤ A₀) (hM : 0 < M)
    (hε1 : ε < 1) (hlogJ_lo : logH - Real.log (2 * A₀) ≤ logJ)
    (hI_low : ((1 - ε) * Real.log 2 / (6 * Z)) * (M * logJ) ≤
      (1 + ε) * c * Real.log 2 * (logH + Real.log 2) + (1 + 1 / ε) * 2)
    (hgap_def : gap = ((1 - ε) * M - (1 + ε) * (6 * Z * c)) * Real.log 2 / (6 * Z))
    (hgap_H : ((1 + 1 / ε) * 2 + (1 - ε) * M * Real.log (2 * A₀) / (6 * Z)) / logH +
      (1 + ε) * c * Real.log 2 * (Real.log 2 / logH) < gap) :
    False := by
  have h1ε_pos : 0 < 1 - ε := by linarith only [hε1]
  have hI_div : ((1 - ε) * Real.log 2 / (6 * Z)) * (M * (logH - Real.log (2 * A₀))) ≤
      (1 + ε) * c * Real.log 2 * (logH + Real.log 2) + (1 + 1 / ε) * 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogJ_lo hM.le) (by positivity)).trans hI_low
  have h1 := div_le_div_of_nonneg_right hI_div hlogH.le
  have hrewL : ((1 - ε) * Real.log 2 / (6 * Z)) * (M * (logH - Real.log (2 * A₀))) / logH =
      (1 - ε) * M * Real.log 2 / (6 * Z) -
      (1 - ε) * M * Real.log 2 * Real.log (2 * A₀) / (6 * Z) / logH := by
    field_simp [hlogH.ne', hZ.ne']
  have hrewR : ((1 + ε) * c * Real.log 2 * (logH + Real.log 2) + (1 + 1 / ε) * 2) / logH =
      (1 + ε) * c * Real.log 2 +
      (1 + ε) * c * Real.log 2 * (Real.log 2 / logH) +
      (1 + 1 / ε) * 2 / logH := by
    field_simp [hlogH.ne']
  have hgap_rew : gap = (1 - ε) * M * Real.log 2 / (6 * Z) - (1 + ε) * c * Real.log 2 := by
    rw [hgap_def]; field_simp [hZ.ne']
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
  have hA_fix : (1 - ε) * M * Real.log 2 * Real.log (2 * A₀) / (6 * Z) ≤
      (1 - ε) * M * Real.log (2 * A₀) / (6 * Z) := by
    have hAlog : 0 ≤ Real.log (2 * A₀) := Real.log_nonneg (by linarith only [hA₀])
    have h1ε : 0 ≤ 1 - ε := by linarith only [hε1]
    have hcoeff : 0 ≤ (1 - ε) * M * Real.log (2 * A₀) / (6 * Z) := by positivity
    have heq : (1 - ε) * M * Real.log 2 * Real.log (2 * A₀) / (6 * Z) =
        Real.log 2 * ((1 - ε) * M * Real.log (2 * A₀) / (6 * Z)) := by ring
    rw [heq]; nlinarith only [hlog2_le1, hcoeff]
  have hA_div := div_le_div_of_nonneg_right hA_fix hlogH.le
  have hadd_div : ((1 + 1 / ε) * 2 + (1 - ε) * M * Real.log (2 * A₀) / (6 * Z)) / logH =
      (1 + 1 / ε) * 2 / logH + (1 - ε) * M * Real.log (2 * A₀) / (6 * Z) / logH :=
    add_div _ _ _
  linarith only [h1, hrewL, hrewR, hgap_rew, hA_div, hadd_div, hgap_H]

theorem farey_multi_zero_log_lower_bound {m : ℕ}
    (γ : Fin m → ℝ) (hγ_inj : Function.Injective γ)
    (hζ : ∀ j : Fin m, riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0)
    (hζ' : ∀ j : Fin m, deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) ≠ 0)
    {c : ℝ} (hc_lt : c < (∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2) /
      (6 * (riemannZeta 3).re)) :
    ∀ h0 : ℕ, ∃ h : ℕ, h0 ≤ h ∧ 2 ≤ h ∧
      c ≤ (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) / ((h : ℝ) * Real.log (h : ℝ)) := by
  have hz_pos : 0 < (riemannZeta 3).re := re_zeta_three_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hc_nn : c ≤ 0
  · intro h0
    refine ⟨max h0 2, le_max_left _ _, le_max_right _ _, ?_⟩
    have hlog : 0 < Real.log ((max h0 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < max h0 2))
    exact hc_nn.trans (div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hlog.le))
  · push Not at hc_nn
    set S := ∑ j : Fin m, ‖resRho ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ))‖ ^ 2
    have h6c_lt : 6 * (riemannZeta 3).re * c < S := by linarith [(lt_div_iff₀ (by positivity : 0 < 6 * (riemannZeta 3).re)).mp hc_lt]
    -- Pick M strictly between 6 ζ(3) c and S, and ε, η ∈ (0, 1) with ((1 - ε)/(1 + η)) * M > 6 ζ(3) c
    set M := (6 * (riemannZeta 3).re * c + S) / 2
    have hM_gt : 6 * (riemannZeta 3).re * c < M := by dsimp only [M]; linarith
    have hM_lt : M < S := by dsimp only [M]; linarith
    have hM_pos : 0 < M := by linarith [show 0 < 6 * (riemannZeta 3).re * c by positivity]
    set θ := (M - 6 * (riemannZeta 3).re * c) / (4 * M)
    have hθ_pos : 0 < θ := by positivity
    set ε := min θ (1 / 2)
    have hε0 : 0 < ε := lt_min hθ_pos (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hratio : (1 + ε) * (6 * (riemannZeta 3).re * c) < (1 - ε) * M := by
      have hε_le : ε ≤ θ := min_le_left _ _
      have h1 : 2 * ε * M ≤ (M - 6 * (riemannZeta 3).re * c) / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le hM_pos.le
        dsimp only [θ] at this; field_simp [hM_pos.ne'] at this; linarith
      nlinarith
    obtain ⟨A₀, hA₀, habel⟩ := abel_sum_w_div_k_ge hε0 hε1
    intro h0
    by_contra hnone
    push Not at hnone
    -- Pick large threshold so error term (1 + 1/ε) * 2 / ln H is smaller than gap
    set gap := ((1 - ε) * M - (1 + ε) * (6 * (riemannZeta 3).re * c)) * Real.log 2 / (6 * (riemannZeta 3).re)
    have hgap_pos : 0 < gap := by positivity
    obtain ⟨H1, hH1⟩ := Filter.eventually_atTop.mp (by
      have ht : Tendsto (fun H : ℕ =>
          ((1 + 1 / ε) * 2 + (1 - ε) * M * Real.log (2 * A₀) / (6 * (riemannZeta 3).re)) /
            Real.log (H : ℝ) +
          (1 + ε) * c * Real.log 2 * (Real.log 2 / Real.log (H : ℝ))) atTop (𝓝 0) := by
        have ha : Tendsto (fun H : ℕ =>
            ((1 + 1 / ε) * 2 + (1 - ε) * M * Real.log (2 * A₀) / (6 * (riemannZeta 3).re)) /
              Real.log (H : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        have hb : Tendsto (fun H : ℕ =>
            (1 + ε) * c * Real.log 2 * (Real.log 2 / Real.log (H : ℝ))) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
        simpa using ha.add hb
      exact ht.eventually (gt_mem_nhds hgap_pos))
    set J0 : ℕ := max (Nat.ceil (2 * A₀ * (max (max h0 H1) 2 : ℝ))) 2
    obtain ⟨J, hJ_ge, _, hI_ge⟩ := multi_zero_cumScaleI_limsup_ge γ hγ_inj hζ hζ' hM_lt J0
    -- Choose integer H with J + 1 ≤ 2H / A₀ ≤ 2H, namely H := ⌈A₀ * (J + 1) / 2⌉₊ + 1
    set H : ℕ := ⌈A₀ * ((J + 1 : ℕ) : ℝ) / 2⌉₊ + 1
    have hH_ge_base : max (max h0 H1) 2 ≤ H := by
      have h1 : 2 * A₀ * (max (max h0 H1) 2 : ℝ) ≤ (J : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hJ_ge)
      have h2 : (max (max h0 H1) 2 : ℝ) ≤ A₀ * ((J + 1 : ℕ) : ℝ) / 2 := by
        have hA2 : 1 ≤ A₀ * A₀ := by nlinarith
        push_cast; nlinarith
      have h3 : max (max h0 H1) 2 ≤ ⌈A₀ * ((J + 1 : ℕ) : ℝ) / 2⌉₊ := by
        exact_mod_cast le_trans h2 (Nat.le_ceil _)
      omega
    have hH_ge_h0 : h0 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge_base
    have hH_ge_H1 : H1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge_base
    have hH2 : 2 ≤ H := le_trans (le_max_right _ _) hH_ge_base
    have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / A₀ := by
      have h1 : A₀ * ((J + 1 : ℕ) : ℝ) / 2 ≤ (H : ℝ) := by
        have hc := Nat.le_ceil (A₀ * ((J + 1 : ℕ) : ℝ) / 2)
        have hHcast : (H : ℝ) = (⌈A₀ * ((J + 1 : ℕ) : ℝ) / 2⌉₊ : ℝ) + 1 := by dsimp only [H]; push_cast; rfl
        linarith
      rw [le_div_iff₀ (by linarith : 0 < A₀)]; linarith
    -- Lower bound on ∫_H^{2H} fareyEnergyReal h / h² dh via continuous_scale_integral_identity + abel_sum_w_div_k_ge
    have hlow : ((1 - ε) * Real.log 2 / (6 * (riemannZeta 3).re)) * FareyDyadicSampling.cumScaleI J ≤
        ∫ h in (H : ℝ)..(2 * (H : ℝ)), fareyEnergyReal h / h ^ 2 := by
      rw [continuous_scale_integral_identity hHR, intervalIntegral.integral_of_le (by linarith)]
      set Xcut : ℝ := 2 * (H : ℝ) / A₀
      have hXcut_ge1 : 1 ≤ Xcut := le_trans (by exact_mod_cast (by omega : 1 ≤ J + 1)) hJ1_le
      have hXcut_le : Xcut ≤ 4 * (H : ℝ) := by
        dsimp only [Xcut]; rw [div_le_iff₀ (by linarith : 0 < A₀)]; nlinarith
      have hdrop :
          (∫ x in Set.Ioc (1 : ℝ) Xcut, (scaleCReal x ^ 2 / x ^ 2) *
              ((1 - ε) * Real.log 2 / (riemannZeta 3).re)) ≤
          ∫ x in Set.Ioc (1 : ℝ) (4 * (H : ℝ)), (scaleCReal x ^ 2 / x ^ 2) *
            ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
              if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                jordanTotient2 k / (k : ℝ) ^ 3 else 0 := by
        have hInt_all : IntegrableOn (fun x : ℝ => (scaleCReal x ^ 2 / x ^ 2) *
            ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
              if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                jordanTotient2 k / (k : ℝ) ^ 3 else 0) (Set.Ioc (1 : ℝ) (4 * (H : ℝ))) volume := by
          refine ((integrableOn_scaleCReal_sq_div_sq (a := 1) (b := 4 * (H : ℝ)) le_rfl).mul_const
            (∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊, (1 : ℝ))).mono' ?_ ?_
          · exact ((measurable_scaleCReal.pow_const 2).div (measurable_id.pow_const 2)).mul
              (Finset.measurable_sum _ fun k _ => Measurable.ite
                ((measurableSet_le (measurable_const.div measurable_id) measurable_const).inter
                  (measurableSet_le measurable_const (measurable_const.div measurable_id)))
                measurable_const measurable_const) |>.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
            have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
                if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                  jordanTotient2 k / (k : ℝ) ^ 3 else 0 :=
              Finset.sum_nonneg fun k hk => by
                split_ifs
                · exact div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity)
                · exact le_rfl
            have hsum_le : (∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
                if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                  jordanTotient2 k / (k : ℝ) ^ 3 else 0) ≤
                ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun k hk => by
                split_ifs
                · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                  have hJ : jordanTotient2 k / (k : ℝ) ^ 2 ≤ 1 :=
                    (div_le_one (by positivity)).mpr (jordanTotient2_le_sq hk1)
                  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                  calc jordanTotient2 k / (k : ℝ) ^ 3
                      = (jordanTotient2 k / (k : ℝ) ^ 2) / (k : ℝ) := by ring
                    _ ≤ 1 / 1 := div_le_div₀ zero_le_one hJ one_pos hk_ge1
                    _ = 1 := one_div_one
                · exact zero_le_one
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have h1 : (∫ x in Set.Ioc (1 : ℝ) Xcut, (scaleCReal x ^ 2 / x ^ 2) *
              ((1 - ε) * Real.log 2 / (riemannZeta 3).re)) ≤
            ∫ x in Set.Ioc (1 : ℝ) Xcut, (scaleCReal x ^ 2 / x ^ 2) *
              ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
                if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                  jordanTotient2 k / (k : ℝ) ^ 3 else 0 := by
          refine MeasureTheory.setIntegral_mono_on
            ((integrableOn_scaleCReal_sq_div_sq le_rfl).mul_const _)
            (hInt_all.mono_set (Set.Ioc_subset_Ioc_right hXcut_le))
            measurableSet_Ioc fun x hx => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have ha_ge : A₀ ≤ 2 * (H : ℝ) / x := by
            rw [le_div_iff₀ (by linarith [hx.1] : 0 < x)]
            have := (le_div_iff₀ (by linarith : 0 < A₀)).mp hx.2; linarith
          have hfl_sub : ⌊2 * (2 * (H : ℝ) / x)⌋₊ ≤ ⌊4 * (H : ℝ)⌋₊ :=
            Nat.floor_mono (by
              have : 2 * (2 * (H : ℝ) / x) = 4 * (H : ℝ) / x := by ring
              rw [this]; exact div_le_self (by linarith) hx.1.le)
          calc (1 - ε) * Real.log 2 / (riemannZeta 3).re
              ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * (2 * (H : ℝ) / x)⌋₊,
                  if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * (2 * (H : ℝ) / x) then
                    jordanTotient2 k / (k : ℝ) ^ 3 else 0 := habel _ ha_ge
            _ ≤ ∑ k ∈ Finset.Icc 1 ⌊4 * (H : ℝ)⌋₊,
                  if 2 * (H : ℝ) / x ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * (H : ℝ) / x then
                    jordanTotient2 k / (k : ℝ) ^ 3 else 0 := by
                rw [show 2 * (2 * (H : ℝ) / x) = 4 * (H : ℝ) / x by ring]
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_right (by rwa [show 2 * (2 * (H : ℝ) / x) = 4 * (H : ℝ) / x by ring] at hfl_sub))
                  fun k hk _ => by
                    split_ifs
                    · exact div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity)
                    · exact le_rfl
        have h2 := MeasureTheory.setIntegral_mono_set hInt_all
          (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k hk => by
              split_ifs
              · exact div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity)
              · exact le_rfl))
          (Set.Ioc_subset_Ioc_right hXcut_le).eventuallyLE
        exact h1.trans h2
      have hI_le_int : FareyDyadicSampling.cumScaleI J ≤ ∫ x in Set.Ioc (1 : ℝ) Xcut, scaleCReal x ^ 2 / x ^ 2 := by
        have hlogX : 0 ≤ Real.log Xcut := Real.log_nonneg hXcut_ge1
        have hcmp := cumScaleI_le_cumLogU hlogX
        rw [cumLogU_eq_scale_int hlogX, Real.exp_log (by linarith),
            intervalIntegral.integral_of_le hXcut_ge1] at hcmp
        have hfl_ge : J ≤ ⌊Xcut⌋₊ - 1 := by
          have : J + 1 ≤ ⌊Xcut⌋₊ := Nat.le_floor hJ1_le
          omega
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_ge)
          fun _ _ _ => by positivity).trans hcmp
      rw [MeasureTheory.integral_mul_const] at hdrop
      have hfac := mul_le_mul_of_nonneg_left hdrop (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have hfac2 := mul_le_mul_of_nonneg_left hI_le_int
        (by positivity : 0 ≤ (1 - ε) * Real.log 2 / (6 * (riemannZeta 3).re))
      linarith [show (1 / 6 : ℝ) * ((∫ x in Set.Ioc (1 : ℝ) Xcut, scaleCReal x ^ 2 / x ^ 2) *
          ((1 - ε) * Real.log 2 / (riemannZeta 3).re)) =
          ((1 - ε) * Real.log 2 / (6 * (riemannZeta 3).re)) *
          (∫ x in Set.Ioc (1 : ℝ) Xcut, scaleCReal x ^ 2 / x ^ 2) by ring]
    -- Upper bound on ∫_H^{2H} fareyEnergyReal h / h² dh via fareyEnergyReal_le_nat_step
    have hup : (∫ h in (H : ℝ)..(2 * (H : ℝ)), fareyEnergyReal h / h ^ 2) ≤
        (1 + ε) * c * Real.log 2 * Real.log (2 * (H : ℝ)) + (1 + 1 / ε) * 2 := by
      have hstep_int : ∀ m ∈ Finset.Ico H (2 * H),
          IntervalIntegrable (fun h : ℝ => fareyEnergyReal h / h ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        fun m hm => by
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
          have hm2 : m + 1 ≤ 2 * H := (Finset.mem_Ico.mp hm).2
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
          refine (integrableOn_const (C := 16 * (H : ℝ) ^ 3) (hs := measure_Ioc_lt_top.ne)).mono'
            (((measurable_fareyEnergyReal_trunc ⌊4 * (H : ℝ)⌋₊).div (measurable_id.pow_const 2)).aestronglyMeasurable.congr
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
                  have hh_le : h ≤ 2 * (H : ℝ) := by
                    have := hh.2; push_cast at this
                    have hm2R : (m : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast hm2
                    linarith
                  simp only [Pi.div_apply, id_eq]; rw [fareyEnergyReal_eq_on_Icc hh_le])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
          have hh_lt : h ≤ (m : ℝ) + 1 := by have := hh.2; push_cast at this; linarith
          have hh_le2H : h ≤ 2 * (H : ℝ) := by
            have hm2R : (m : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast hm2
            linarith
          have hh_pos : 0 < h := lt_of_lt_of_le (by exact_mod_cast hm1) hh.1.le
          have hE_nn : 0 ≤ fareyEnergyReal h := by
            unfold fareyEnergyReal
            exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk =>
              mul_nonneg (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (sq_nonneg _)) (sq_nonneg _))
          rw [Real.norm_of_nonneg (by positivity)]
          have hE_le : fareyEnergyReal h ≤ 16 * (H : ℝ) ^ 3 := by
            unfold fareyEnergyReal
            have hfl : (⌊2 * h⌋₊ : ℝ) ≤ 4 * (H : ℝ) := (Nat.floor_le (by linarith)).trans (by linarith)
            calc (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊2 * h⌋₊,
                    (jordanTotient2 k / (k : ℝ) ^ 2) * scaleCReal (2 * h / (k : ℝ)) ^ 2
                ≤ (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊2 * h⌋₊, (2 * h / (k : ℝ)) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
                  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
                  have hx1 : 1 ≤ 2 * h / (k : ℝ) := (one_le_div hk_pos).mpr (by
                    have := Nat.floor_le (by linarith : 0 ≤ 2 * h)
                    linarith [show (k : ℝ) ≤ (⌊2 * h⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hk).2])
                  have hC : scaleCReal (2 * h / (k : ℝ)) ^ 2 ≤ (2 * h / (k : ℝ)) ^ 2 :=
                    (div_le_one (by positivity)).mp (scaleCReal_sq_div_sq_le_one hx1)
                  have hJ : jordanTotient2 k / (k : ℝ) ^ 2 ≤ 1 :=
                    (div_le_one (by positivity)).mpr (jordanTotient2_le_sq hk1)
                  exact (mul_le_mul hJ hC (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
              _ ≤ (1 / 12 : ℝ) * ∑ _k ∈ Finset.Icc 1 ⌊2 * h⌋₊, (4 * (H : ℝ)) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
                  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                  have : 2 * h / (k : ℝ) ≤ 4 * (H : ℝ) := (div_le_self (by linarith) hk1).trans (by linarith)
                  nlinarith [div_nonneg (by linarith : 0 ≤ 2 * h) (by linarith : 0 ≤ (k : ℝ))]
              _ = (1 / 12 : ℝ) * ((⌊2 * h⌋₊ : ℝ) * (4 * (H : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
              _ ≤ (1 / 12 : ℝ) * ((4 * (H : ℝ)) * (4 * (H : ℝ)) ^ 2) := by
                  nlinarith [sq_nonneg (4 * (H : ℝ))]
              _ ≤ 16 * (H : ℝ) ^ 3 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (H : ℝ)) 3]
          have hh1R : (1 : ℝ) ≤ h := le_trans (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ)) hh.1.le
          calc fareyEnergyReal h / h ^ 2 ≤ fareyEnergyReal h / 1 :=
                div_le_div_of_nonneg_left hE_nn one_pos (by nlinarith)
            _ ≤ 16 * (H : ℝ) ^ 3 := by linarith
      have hsplit : (∫ h in (H : ℝ)..(2 * (H : ℝ)), fareyEnergyReal h / h ^ 2) =
          ∑ m ∈ Finset.Ico H (2 * H), ∫ h in (m : ℝ)..((m + 1 : ℕ) : ℝ), fareyEnergyReal h / h ^ 2 := by
        have hsum_adj := (intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ))
          (by omega : H ≤ 2 * H) fun m hm => hstep_int m (Finset.mem_Ico.mpr hm)).symm
        rwa [show ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) by push_cast; rfl] at hsum_adj
      rw [hsplit]
      have hpiece : ∀ m ∈ Finset.Ico H (2 * H),
          (∫ h in (m : ℝ)..((m + 1 : ℕ) : ℝ), fareyEnergyReal h / h ^ 2) ≤
          (1 + ε) * c * Real.log (2 * (H : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) +
            (1 + 1 / ε) * 2 / (m : ℝ) := fun m hm => by
        rcases Finset.mem_Ico.mp hm with ⟨hmH, hm2H⟩
        have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hEm_lt : (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy m (2 * m) u ^ 2) ≤
            c * ((m : ℝ) * Real.log (m : ℝ)) :=
          ((div_lt_iff₀ (mul_pos (by exact_mod_cast (by omega : 0 < m)) hlogm)).mp
            (hnone m (le_trans hH_ge_h0 hmH) (le_trans hH2 hmH))).le
        exact step_energy_integral_le hmH hm2H hH2 hc_nn hε0 hEm_lt (hstep_int m hm)
      have htel_log : (∑ m ∈ Finset.Ico H (2 * H), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) = Real.log 2 := by
        have ht : ∀ N : ℕ, H ≤ N →
            (∑ m ∈ Finset.Ico H N, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) =
            Real.log (N : ℝ) - Real.log (H : ℝ) := fun N hN => by
          induction N, hN using Nat.le_induction with
          | base => simp
          | succ k hk ihr =>
            rw [Finset.sum_Ico_succ_top hk, ihr]; ring
        rw [ht (2 * H) (by omega), Nat.cast_mul, Nat.cast_ofNat,
            Real.log_mul (by norm_num) (by positivity)]; ring
      have hsum_inv : (∑ m ∈ Finset.Ico H (2 * H), (1 : ℝ) / (m : ℝ)) ≤ 1 := by
        calc _ ≤ ∑ _m ∈ Finset.Ico H (2 * H), (1 : ℝ) / (H : ℝ) :=
              Finset.sum_le_sum fun m hm =>
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hm).1)
          _ = (H : ℝ) * (1 / (H : ℝ)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp [show 2 * H - H = H by omega]
          _ = 1 := by field_simp [show (H : ℝ) ≠ 0 by positivity]
      calc _ ≤ ∑ m ∈ Finset.Ico H (2 * H),
              ((1 + ε) * c * Real.log (2 * (H : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) +
                (1 + 1 / ε) * 2 / (m : ℝ)) := Finset.sum_le_sum hpiece
        _ = (1 + ε) * c * Real.log (2 * (H : ℝ)) * Real.log 2 +
            (1 + 1 / ε) * 2 * ∑ m ∈ Finset.Ico H (2 * H), (1 : ℝ) / (m : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_log, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (1 + ε) * c * Real.log 2 * Real.log (2 * (H : ℝ)) + (1 + 1 / ε) * 2 := by
            nlinarith only [hsum_inv, show 0 < (1 + 1 / ε) * 2 by positivity]
    -- Compare hlow and hup divided by ln H
    have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have hI_lo : M * Real.log (J : ℝ) ≤ FareyDyadicSampling.cumScaleI J :=
      (le_div_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < J)))).mp hI_ge
    have hJ2R : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 2 ≤ J)
    have hlogJ_lo : Real.log (H : ℝ) - Real.log (2 * A₀) ≤ Real.log (J : ℝ) := by
      have hH_le : (H : ℝ) ≤ 2 * A₀ * (J : ℝ) := by
        have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ A₀ * ((J + 1 : ℕ) : ℝ) / 2)
        have hHcast : (H : ℝ) = (⌈A₀ * ((J + 1 : ℕ) : ℝ) / 2⌉₊ : ℝ) + 1 := by dsimp only [H]; push_cast; rfl
        push_cast at hc hHcast; nlinarith only [hc, hJ2R, hHcast, hA₀]
      have hlog_le := Real.log_le_log (by positivity : 0 < (H : ℝ)) hH_le
      have h2A : (2 * A₀ : ℝ) ≠ 0 := by linarith only [hA₀]
      have hJne : (J : ℝ) ≠ 0 := by linarith only [hJ2R]
      rw [Real.log_mul h2A hJne] at hlog_le
      linarith only [hlog_le]
    have hlog2H : Real.log (2 * (H : ℝ)) = Real.log (H : ℝ) + Real.log 2 := by
      have hHne : (H : ℝ) ≠ 0 := by linarith only [hHR]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hHne]; ring
    have hgap_H := hH1 H hH_ge_H1
    have hcomb := hlow.trans hup
    rw [hlog2H] at hcomb
    have h1ε_pos : 0 < 1 - ε := by linarith only [hε1]
    have hI_low := (mul_le_mul_of_nonneg_left hI_lo (by positivity : 0 ≤ (1 - ε) * Real.log 2 / (6 * (riemannZeta 3).re))).trans hcomb
    exact final_log_gap_contradiction hz_pos hlogH_pos hlog2_pos hA₀ hM_pos hε1 hlogJ_lo hI_low rfl hgap_H

end CasuCasu.FareyContinuousScaleEnergy
