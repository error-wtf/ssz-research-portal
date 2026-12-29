import Mathlib
import SawtoothFareyGram
import FareyScaleDecomposition
import FareyA11Transfer
import BaselSpectralEnergy

/-!
# FareyA11WindowEnergy — Weighted Farey Window Discrepancy Energy & A11 Producer Bound

Human research authors: Lino Casu & Carmen Casu (LicenseRef-ACSL-1.4).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `SawtoothFareyGram` + `FareyScaleDecomposition`
+ `FareyA11Transfer` + `BaselSpectralEnergy`.
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `riemannZeta_two`,
0 `hasSum_zeta_two`, 0 `sorry`, 0 extra axioms).

Formalizes:
- `coprimeDiscrepancy q u` and the weighted A11-window Farey discrepancy `windowFareyDisc X u`
  summed over `q ∈ Finset.Icc 2 ⌊eC * X⌋₊`, with `L²([0,1])` energy `fareyWindowEnergy X`.
- Exact Jordan–`elemTf` energy identity `fareyWindowEnergy_eq_sum_elemTf_of_elemW_one_eq_zero`
  for all `0 < X` with `elemW (1 / X) = 0` (and hence `fareyWindowEnergy_eq_sum_elemTf_of_gt`
  for `5 / 6 < X` and `fareyWindowEnergy_eq_sum_elemTf` for `1 ≤ X`).
  **Note on `q = 1`:** For `u ∈ (0, 1)`, `coprimeDiscrepancy 1 u = -u` (not `0`), whereas at
  `X = 2 / 3` we have `⌊eC * X⌋₊ = 1` and `elemW (1 / X) = -1`, so `fareyWindowEnergy (2 / 3) = 0`
  while `(1 / 12) * J₂(1) * elemTf(2/3)² = 1 / 12` and `elemT(2/3)² = 1`. Thus the restriction
  `elemW (1 / X) = 0` (in particular `X > 5 / 6`, or `1 ≤ X`) is mathematically necessary.
- Anti-circular series identity `hasSum_moebius_sq_div_jordanTotient2`:
  `HasSum (fun k : ℕ => (μ (k + 1) : ℝ) ^ 2 / jordanTotient2 (k + 1)) (π ^ 2 / 6)`
  proved via finite Euler products and `BaselSpectralEnergy.basel_hasSum_inv_sq`
  (zero `riemannZeta_two`, zero `hasSum_zeta_two`).
- Unconditional producer upper bound `elemT_sq_le_two_pi_sq_fareyWindowEnergy`:
  `elemT X ^ 2 ≤ 2 * π ^ 2 * fareyWindowEnergy X` for all `1 ≤ X` (and whenever `0 < X` and
  `elemW (1 / X) = 0`).
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral
set_option autoImplicit false

namespace CasuCasu.FareyA11WindowEnergy

open CasuCasu.BaselSpectralEnergy
open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram
open CasuCasu.FareyScaleDecomposition
open CasuCasu.FareyA11Transfer
open RH.A11.Elem
open RH.A11.Dirichlet

/-- Reduced-fraction discrepancy at denominator `q`:
`D_q(u) = #{1 ≤ a ≤ q : gcd(a, q) = 1, a/q ≤ u} - φ(q) * u`. -/
noncomputable def coprimeDiscrepancy (q : ℕ) (u : ℝ) : ℝ :=
  (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      if (a : ℝ) / (q : ℝ) ≤ u then (1 : ℝ) else 0) - (Nat.totient q : ℝ) * u

/-- Weighted A11-window Farey discrepancy summed over denominators `2 ≤ q ≤ ⌊eC * X⌋₊`. -/
noncomputable def windowFareyDisc (X u : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 ⌊eC * X⌋₊, (elemW ((q : ℝ) / X) / (q : ℝ)) * coprimeDiscrepancy q u

/-- `L²([0, 1])` energy of `windowFareyDisc X`. -/
noncomputable def fareyWindowEnergy (X : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, windowFareyDisc X u ^ 2

/-- For every `q ≥ 2` and `u ∈ [0, 1)`, `coprimeDiscrepancy q u` equals the Möbius–sawtooth sum
`-∑_{d ∣ q} μ(q / d) * ψ(d * u)`. Reuses `SawtoothFareyGram.shellFareyDiscrepancy_eq_neg_sum_sawtooth`. -/
theorem coprimeDiscrepancy_eq_neg_sum_sawtooth {q : ℕ} (hq : 2 ≤ q)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    coprimeDiscrepancy q u =
      -∑ d ∈ q.divisors, (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u) := by
  have hshell : coprimeDiscrepancy q u = shellFareyDiscrepancy (q - 1) q u := by
    unfold coprimeDiscrepancy shellFareyDiscrepancy
    have hIoc : Finset.Ioc (q - 1) q = {q} := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hIoc, Finset.sum_singleton]
  rw [hshell, shellFareyDiscrepancy_eq_neg_sum_sawtooth (h := q - 1) (b := q) (by omega) (by omega) hu0 hu1]
  congr 1
  have hterm : ∀ d ∈ Finset.Icc 1 q,
      shellA (q - 1) q d = if d ∣ q then (μ (q / d) : ℝ) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    unfold shellA mertens
    by_cases hdvd : d ∣ q
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
      have hqd : q / d = m := by
        rw [hm, Nat.mul_div_cancel_left m hd1]
      have hq1d : (q - 1) / d = m - 1 := by
        have hlt : (m - 1) * d < q := by
          have : (m - 1) * d + d = m * d := by
            cases m with
            | zero => omega
            | succ r => simp [Nat.succ_mul]
          linarith [hm, mul_comm d m]
        have hge : q - 1 < m * d := by rw [mul_comm]; omega
        have h1 : m - 1 ≤ (q - 1) / d := by
          rw [Nat.le_div_iff_mul_le hd1]; omega
        have h2 : (q - 1) / d < m := by
          by_contra hnot; push Not at hnot
          have := (Nat.le_div_iff_mul_le hd1).mp hnot; omega
        omega
      rw [hqd, hq1d]
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    · rw [ite_eq_right hdvd]
      have hqeq : q / d = (q - 1) / d := by
        have hle : (q - 1) / d ≤ q / d := Nat.div_le_div_right (by omega)
        have hge : q / d ≤ (q - 1) / d := by
          rw [Nat.le_div_iff_mul_le hd1]
          have hmul_le : (q / d) * d ≤ q := Nat.div_mul_le_self q d
          have hmul_ne : (q / d) * d ≠ q := fun heq => hdvd ⟨q / d, by linarith⟩
          omega
        omega
      rw [hqeq, sub_self]
  calc ∑ d ∈ Finset.Icc 1 q, shellA (q - 1) q d * sawtoothPeriodic ((d : ℝ) * u)
      = ∑ d ∈ Finset.Icc 1 q, (if d ∣ q then (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u) else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hterm d hd]; split_ifs <;> ring
    _ = ∑ d ∈ (Finset.Icc 1 q).filter (· ∣ q), (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u) := by
          rw [← Finset.sum_filter]
    _ = ∑ d ∈ q.divisors, (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u) := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
          · rintro ⟨hdvd, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩, hdvd⟩

/-- Helper: exact Jordan square representation of the `L²([0, 1])` energy of any finite linear
combination of scaled sawtooth waves `∑_{d=1}^N A_d ψ(d u)`. -/
private theorem integral_sum_sawtooth_sq (N : ℕ) (A : ℕ → ℝ) :
    (∫ u in (0 : ℝ)..1, (∑ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u)) ^ 2) =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N, jordanTotient2 k *
        (∑ d ∈ (Finset.Icc 1 N).filter (k ∣ ·), A d / (d : ℝ)) ^ 2 := by
  have hexpand : ∀ u : ℝ, (∑ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u)) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)) := by
    intro u; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hexpand]
  have hInt_pair : ∀ d e : ℕ,
      IntervalIntegrable (fun u : ℝ =>
        (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)))
        volume 0 1 := by
    intro d e
    have hm : Measurable (fun u : ℝ =>
        (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))) :=
      measurable_const.mul ((sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)).mul
        (sawtoothPeriodic_measurable.comp (measurable_const.mul measurable_id)))
    refine (intervalIntegrable_const (c := |A d * A e|)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (abs_nonneg _)]
    have h1 := sawtoothPeriodic_abs_le ((d : ℝ) * u)
    have h2 := sawtoothPeriodic_abs_le ((e : ℝ) * u)
    have h12 : |sawtoothPeriodic ((d : ℝ) * u)| * |sawtoothPeriodic ((e : ℝ) * u)| ≤ 1 := by
      nlinarith [abs_nonneg (sawtoothPeriodic ((d : ℝ) * u)), abs_nonneg (sawtoothPeriodic ((e : ℝ) * u))]
    have hres : |A d * A e| * (|sawtoothPeriodic ((d : ℝ) * u)| * |sawtoothPeriodic ((e : ℝ) * u)|) ≤
        |A d * A e| := mul_le_of_le_one_right (abs_nonneg _) h12
    simpa only [abs_mul, mul_assoc] using hres
  rw [← sawtooth_gram_eq_jordan_squares N A]
  trans ∑ d ∈ Finset.Icc 1 N, ∫ u in (0 : ℝ)..1, ∑ e ∈ Finset.Icc 1 N,
      (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u))
  · exact intervalIntegral.integral_finsetSum
      (f := fun d u => ∑ e ∈ Finset.Icc 1 N,
        (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)))
      (fun d _ => by
        refine Finset.induction_on (Finset.Icc 1 N) (by simp) fun e s hes ih => ?_
        simp_rw [Finset.sum_insert hes]; exact (hInt_pair d e).add ih)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
  rw [intervalIntegral.integral_finsetSum
      (f := fun e u => (A d * A e) * (sawtoothPeriodic ((d : ℝ) * u) * sawtoothPeriodic ((e : ℝ) * u)))
      (fun e _ => hInt_pair d e), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_const_mul,
      sawtooth_gram_inner (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1]; ring

/-- Exact Jordan–`elemTf` energy identity for all `X > 0` with `elemW (1 / X) = 0`. -/
theorem fareyWindowEnergy_eq_sum_elemTf_of_elemW_one_eq_zero {X : ℝ} (hX : 0 < X)
    (hW1 : elemW (1 / X) = 0) :
    fareyWindowEnergy X =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
        (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
  set N : ℕ := ⌊eC * X⌋₊
  let A : ℕ → ℝ := fun d =>
    (1 / (d : ℝ)) * ∑ r ∈ Finset.Icc 1 (N / d), ((μ r : ℝ) / (r : ℝ)) * elemW (((d * r : ℕ) : ℝ) / X)
  have hdisc : ∀ u : ℝ, 0 ≤ u → u < 1 →
      windowFareyDisc X u = -∑ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u) := by
    intro u hu0 hu1
    unfold windowFareyDisc
    have hq_rew :
        (∑ q ∈ Finset.Icc 2 N, (elemW ((q : ℝ) / X) / (q : ℝ)) * coprimeDiscrepancy q u) =
        ∑ q ∈ Finset.Icc 1 N, (elemW ((q : ℝ) / X) / (q : ℝ)) *
          (-∑ d ∈ q.divisors, (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u)) := by
      have h1 : (∑ q ∈ Finset.Icc 2 N, (elemW ((q : ℝ) / X) / (q : ℝ)) * coprimeDiscrepancy q u) =
          ∑ q ∈ Finset.Icc 2 N, (elemW ((q : ℝ) / X) / (q : ℝ)) *
            (-∑ d ∈ q.divisors, (μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u)) :=
        Finset.sum_congr rfl fun q hq => by
          rw [coprimeDiscrepancy_eq_neg_sum_sawtooth (Finset.mem_Icc.mp hq).1 hu0 hu1]
      rw [h1]
      refine Finset.sum_subset (fun q hq => by
        simp only [Finset.mem_Icc] at hq ⊢; exact ⟨by omega, hq.2⟩) ?_
      intro q hq hnot
      have hq1 : q = 1 := by
        simp only [Finset.mem_Icc] at hq hnot; omega
      subst hq1
      rw [show ((1 : ℕ) : ℝ) / X = 1 / X by norm_num, hW1]; simp
    rw [hq_rew]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    have hL :
        (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors,
          (elemW ((q : ℝ) / X) / (q : ℝ)) * ((μ (q / d) : ℝ) * sawtoothPeriodic ((d : ℝ) * u))) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun q => q.divisors),
          (elemW ((p.1 : ℝ) / X) / (p.1 : ℝ)) * ((μ (p.1 / p.2) : ℝ) * sawtoothPeriodic ((p.2 : ℝ) * u)) :=
      Finset.sum_sigma' _ _ _
    have hR :
        (∑ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u)) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
          ((1 / (p.1 : ℝ)) * (((μ p.2 : ℝ) / (p.2 : ℝ)) * elemW (((p.1 * p.2 : ℕ) : ℝ) / X))) *
            sawtoothPeriodic ((p.1 : ℝ) * u) := by
      have : ∀ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u) =
          ∑ r ∈ Finset.Icc 1 (N / d),
            ((1 / (d : ℝ)) * (((μ r : ℝ) / (r : ℝ)) * elemW (((d * r : ℕ) : ℝ) / X))) *
              sawtoothPeriodic ((d : ℝ) * u) := fun d _ => by
        dsimp only [A]; rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl this]
      exact Finset.sum_sigma' _ _ _
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      have hd1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1
      have hr1 : 1 ≤ p.1 / p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_of_dvd hp.1.1 hp.2.1) hp.1.2⟩,
        Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, hmul]; exact hp.1.2)⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hle : p.1 * p.2 ≤ N := by
        have := (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2; linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1 hp.2.1, hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact Sigma.ext (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)) HEq.rfl
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1
      have hmulR : (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) = (p.1 : ℝ) := by exact_mod_cast hmul
      dsimp only
      rw [hmul, ← hmulR]
      have hd_ne : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)).ne'
      have hr_ne : ((p.1 / p.2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show p.1 / p.2 ≠ 0 from fun h0 => by rw [h0, mul_zero] at hmul; omega)
      field_simp [hd_ne, hr_ne]
  have hcongr : fareyWindowEnergy X =
      ∫ u in (0 : ℝ)..1, (∑ d ∈ Finset.Icc 1 N, A d * sawtoothPeriodic ((d : ℝ) * u)) ^ 2 := by
    unfold fareyWindowEnergy
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by simp [ae_iff]
    filter_upwards [hne1] with u hu1 hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [hdisc u hu.1.le (lt_of_le_of_ne hu.2 hu1), neg_sq]
  rw [hcongr, integral_sum_sawtooth_sq N A]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hXk : 0 < X / (k : ℝ) := div_pos hX (by positivity)
  have hcoeff :
      (∑ d ∈ (Finset.Icc 1 N).filter (k ∣ ·), A d / (d : ℝ)) =
      (1 / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ)) := by
    rw [elemTf_eq_finset_sum hXk]
    have hfl : ⌊eC * (X / (k : ℝ))⌋₊ = N / k := by
      dsimp only [N]
      rw [show eC * (X / (k : ℝ)) = (eC * X) / (k : ℝ) by ring, Nat.floor_div_natCast]
    rw [hfl]
    -- Reindex d = k * s
    have hre : (∑ d ∈ (Finset.Icc 1 N).filter (k ∣ ·), A d / (d : ℝ)) =
        ∑ s ∈ Finset.Icc 1 (N / k), A (k * s) / ((k * s : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun d => d / k) (fun s => k * s) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        rcases hd with ⟨⟨hd1, hd2⟩, ⟨s, rfl⟩⟩
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd1; omega
        rw [Nat.mul_div_cancel_left s hk1]
        exact ⟨hs1, (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hd2)⟩
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        exact ⟨⟨Nat.mul_pos hk1 hs.1, by
          have := (Nat.le_div_iff_mul_le hk1).mp hs.2; linarith⟩, dvd_mul_right k s⟩
      · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro s _; exact Nat.mul_div_cancel_left s hk1
      · intro d hd; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
    rw [hre]
    have hexp : (∑ s ∈ Finset.Icc 1 (N / k), A (k * s) / ((k * s : ℕ) : ℝ)) =
        ∑ s ∈ Finset.Icc 1 (N / k), ∑ r ∈ Finset.Icc 1 ((N / k) / s),
          (1 / (k : ℝ) ^ 2) * ((μ r : ℝ) / (r : ℝ)) * (1 / (s : ℝ) ^ 2) *
            elemW (((k * (s * r) : ℕ) : ℝ) / X) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      dsimp only [A]
      rw [Nat.div_div_eq_div_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : r ≠ 0)
      have harg : ((k * s * r : ℕ) : ℝ) = ((k * (s * r) : ℕ) : ℝ) := by
        congr 1; ring
      rw [harg]; push_cast; field_simp [hk_ne, hs_ne, hr_ne]
    rw [hexp]
    have hL :
        (∑ s ∈ Finset.Icc 1 (N / k), ∑ r ∈ Finset.Icc 1 ((N / k) / s),
          (1 / (k : ℝ) ^ 2) * ((μ r : ℝ) / (r : ℝ)) * (1 / (s : ℝ) ^ 2) *
            elemW (((k * (s * r) : ℕ) : ℝ) / X)) =
        ∑ p ∈ (Finset.Icc 1 (N / k)).sigma (fun s => Finset.Icc 1 ((N / k) / s)),
          (1 / (k : ℝ) ^ 2) * ((μ p.2 : ℝ) / (p.2 : ℝ)) * (1 / (p.1 : ℝ) ^ 2) *
            elemW (((k * (p.1 * p.2) : ℕ) : ℝ) / X) :=
      Finset.sum_sigma' _ _ _
    have hR :
        (1 / (k : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 (N / k), (fareyF n / (n : ℝ)) * elemW ((n : ℝ) / (X / (k : ℝ))) =
        ∑ p ∈ (Finset.Icc 1 (N / k)).sigma (fun n => n.divisors),
          (1 / (k : ℝ) ^ 2) * ((μ (p.1 / p.2) : ℝ) / (p.2 : ℝ)) * (1 / (p.1 : ℝ)) *
            elemW (((k * p.1 : ℕ) : ℝ) / X) := by
      rw [Finset.mul_sum]
      have hterm : ∀ n ∈ Finset.Icc 1 (N / k),
          (1 / (k : ℝ) ^ 2) * ((fareyF n / (n : ℝ)) * elemW ((n : ℝ) / (X / (k : ℝ)))) =
          ∑ s ∈ n.divisors,
            (1 / (k : ℝ) ^ 2) * ((μ (n / s) : ℝ) / (s : ℝ)) * (1 / (n : ℝ)) *
              elemW (((k * n : ℕ) : ℝ) / X) := by
        intro n _
        unfold fareyF
        have harg : (n : ℝ) / (X / (k : ℝ)) = ((k * n : ℕ) : ℝ) / X := by
          push_cast; field_simp [hX.ne', hk_ne]
        rw [harg, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_sigma' _ _ _
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hle : p.1 * p.2 ≤ N / k := by
        have := (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2; linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1 hp.2.1, hle⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      have hs1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1
      have hr1 : 1 ≤ p.1 / p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, le_trans (Nat.le_of_dvd hp.1.1 hp.2.1) hp.1.2⟩,
        Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hs1).mpr (by rw [mul_comm, hmul]; exact hp.1.2)⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact Sigma.ext (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)) HEq.rfl
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hs_ne : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
      have hr_ne : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.2 ≠ 0)
      dsimp only
      rw [Nat.mul_div_cancel_left p.2 hp.1.1]
      push_cast; field_simp [hk_ne, hs_ne, hr_ne]
  rw [hcoeff]; field_simp [hk_ne]

/-- Exact Jordan–`elemTf` energy identity for all `5 / 6 < X` (where `elemW (1 / X) = 0`). -/
theorem fareyWindowEnergy_eq_sum_elemTf_of_gt {X : ℝ} (hX : (5 / 6 : ℝ) < X) :
    fareyWindowEnergy X =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
        (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
  have hXpos : 0 < X := by linarith
  refine fareyWindowEnergy_eq_sum_elemTf_of_elemW_one_eq_zero hXpos ?_
  apply elemW_eq_zero_of_not_mem
  intro hmem
  have : (6 / 5 : ℝ) * X ≤ 1 := by
    have := (le_div_iff₀ hXpos).mp hmem.1; unfold eA at this; exact this
  linarith

/-- Exact Jordan–`elemTf` energy identity for all `1 ≤ X`. -/
theorem fareyWindowEnergy_eq_sum_elemTf {X : ℝ} (hX : 1 ≤ X) :
    fareyWindowEnergy X =
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊eC * X⌋₊,
        (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 :=
  fareyWindowEnergy_eq_sum_elemTf_of_gt (by linarith)

/-- Helper: `J₂(k) > 0` for all `k ≥ 1`. -/
private theorem jordanTotient2_pos {k : ℕ} (hk : 1 ≤ k) : 0 < jordanTotient2 k := by
  have hlo := jordanTotient2_lower_bound hk
  have hpos : 0 < 6 / π ^ 2 * (k : ℝ) ^ 2 := by positivity
  linarith

/-- Helper: for squarefree `k ≥ 1`, `μ(k)² / J₂(k) = ∏_{p ∈ k.primeFactors} (1 / (p² - 1))`. -/
private theorem moebius_sq_div_jordanTotient2_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    (μ k : ℝ) ^ 2 / jordanTotient2 k =
      if Squarefree k then ∏ p ∈ k.primeFactors, (1 / ((p : ℝ) ^ 2 - 1)) else 0 := by
  split_ifs with hsf
  · have hmu_sq : (μ k : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod_p : (∏ p ∈ k.primeFactors, p) = k := by
      have h1 := Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h1
      have heq : (∏ p ∈ k.primeFactors, p) = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
        have hpos : 1 ≤ k.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpr (by omega) hdvd
        have hle : k.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hpp : p * p ∣ k := by
            rw [← sq]
            exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd k p)
          exact hpr.not_isUnit (hsf p hpp)
        have h1e : k.factorization p = 1 := le_antisymm hle hpos
        rw [h1e, pow_one]
      exact heq.trans h1
    rw [hmu_sq, jordanTotient2_eq_prod hk]
    have hk_sq : (k : ℝ) ^ 2 = ∏ p ∈ k.primeFactors, (p : ℝ) ^ 2 := by
      rw [Finset.prod_pow, ← Nat.cast_prod, hprod_p]
    rw [hk_sq, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hmul : (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ) ^ 2) = (p : ℝ) ^ 2 - 1 := by field_simp [hp_ne]
    rw [hmul, one_div]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- **Anti-circular Euler-product series identity** (reusing `BaselSpectralEnergy.basel_hasSum_inv_sq`,
zero `riemannZeta_two`, zero `hasSum_zeta_two`):
`HasSum (fun k : ℕ => (μ (k + 1) : ℝ) ^ 2 / jordanTotient2 (k + 1)) (π ^ 2 / 6)`. -/
theorem hasSum_moebius_sq_div_jordanTotient2 :
    HasSum (fun k : ℕ => (μ (k + 1) : ℝ) ^ 2 / jordanTotient2 (k + 1)) (π ^ 2 / 6) := by
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else (μ n : ℝ) ^ 2 / jordanTotient2 n
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n => by
    dsimp only [g]
    split_ifs with h0
    · rfl
    · exact div_nonneg (sq_nonneg _) (jordanTotient2_nonneg (Nat.pos_of_ne_zero h0))
  have hprod_eq_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1))) = ∑ T ∈ S.powerset, g (∏ p ∈ T, p) := by
    intro S hS
    have h1 : (∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1))) =
        ∑ T ∈ S.powerset, ∏ p ∈ T, (1 / ((p : ℝ) ^ 2 - 1)) := by
      have := Finset.prod_add (f := fun p : ℕ => 1 / ((p : ℝ) ^ 2 - 1)) (g := fun _ : ℕ => (1 : ℝ)) S
      simp_rw [add_comm (1 : ℝ)]
      rw [this]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [h1]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT hp)
    have hprod_pos : 1 ≤ ∏ p ∈ T, p :=
      Finset.one_le_prod fun p hp => (hTpr p hp).pos
    have hsf : Squarefree (∏ p ∈ T, p) := by
      have haux : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → Squarefree (∏ p ∈ R, p) := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _; simp
        | @insert p U hpU ih =>
          intro hpr
          rw [Finset.prod_insert hpU]
          have hp : p.Prime := hpr p (Finset.mem_insert_self p U)
          have hU : ∀ q ∈ U, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ U, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp (hU q hq)).mpr (fun h => hpU (h ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hU⟩
      exact haux T hTpr
    have hpf : (∏ p ∈ T, p).primeFactors = T := by
      have haux : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → (∏ p ∈ R, p).primeFactors = R := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _; simp
        | @insert p U hpU ih =>
          intro hpr
          rw [Finset.prod_insert hpU]
          have hp : p.Prime := hpr p (Finset.mem_insert_self p U)
          have hU : ∀ q ∈ U, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hUp : (∏ q ∈ U, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hU q hq).ne_zero
          rw [Nat.primeFactors_mul hp.ne_zero hUp, hp.primeFactors, ih hU]
          ext q; simp
      exact haux T hTpr
    dsimp only [g]
    rw [ite_eq_right (by omega), moebius_sq_div_jordanTotient2_eq_prod hprod_pos, ite_eq_left hsf, hpf]
  have hprod_inj : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro S hS T₁ hT₁ T₂ hT₂ heq
    have hpf : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → (∏ p ∈ R, p).primeFactors = R := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; simp
      | @insert p U hpU ih =>
        intro hpr
        rw [Finset.prod_insert hpU]
        have hp : p.Prime := hpr p (Finset.mem_insert_self p U)
        have hU : ∀ q ∈ U, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        have hUp : (∏ q ∈ U, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hU q hq).ne_zero
        rw [Nat.primeFactors_mul hp.ne_zero hUp, hp.primeFactors, ih hU]
        ext q; simp
    have h1 := hpf T₁ fun p hp => hS p (Finset.mem_powerset.mp hT₁ hp)
    have h2 := hpf T₂ fun p hp => hS p (Finset.mem_powerset.mp hT₂ hp)
    dsimp only at heq
    rw [← h1, ← h2, heq]
  have hprod_le_pi : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1))) ≤ π ^ 2 / 6 := by
    intro S hS
    have hlo := finite_euler_prod_lower S hS
    have hpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
        have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
    have heq : (∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1))) = (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hp_ne, hp2_ne]; ring
    rw [heq]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 6 / π ^ 2) hlo
    rwa [show (6 / π ^ 2)⁻¹ = π ^ 2 / 6 by field_simp [Real.pi_ne_zero]] at hinv
  -- Step 1: Partial sums ≤ π² / 6
  have hpart_le : ∀ N : ℕ, (∑ k ∈ Finset.range N, g (k + 1)) ≤ π ^ 2 / 6 := by
    intro N
    set S := (Finset.range (N + 1)).filter Nat.Prime
    have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hrew : (∑ k ∈ Finset.range N, g (k + 1)) = ∑ n ∈ Finset.Icc 1 N, g n :=
      Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun n hn => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
        (fun _ _ => by omega)
        (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)
        (fun _ _ => rfl)
    rw [hrew]
    have hsq_eq : (∑ n ∈ Finset.Icc 1 N, g n) =
        ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, g n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hnsf : ¬ Squarefree n := fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      dsimp only [g]
      rw [ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega),
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
      simp
    rw [hsq_eq]
    have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ S.powerset.image (fun T => ∏ p ∈ T, p) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hsf⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
      refine Finset.mem_image.mpr ⟨n.primeFactors, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp); omega),
          Nat.prime_of_mem_primeFactors hp⟩
      · have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization] at h1
        have heq : (∏ p ∈ n.primeFactors, p) = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpos : 1 ≤ n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hpr (by omega) (Nat.dvd_of_mem_primeFactors hp)
          have hle : n.factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact hpr.not_isUnit (hsf p (by
              rw [← sq]; exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd n p)))
          rw [le_antisymm hle hpos, pow_one]
        exact heq.trans h1
    calc ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, g n
        ≤ ∑ n ∈ S.powerset.image (fun T => ∏ p ∈ T, p), g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _
      _ = ∑ T ∈ S.powerset, g (∏ p ∈ T, p) := Finset.sum_image (hprod_inj S hS)
      _ = ∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := (hprod_eq_sum S hS).symm
      _ ≤ π ^ 2 / 6 := hprod_le_pi S hS
  have hsumm : Summable (fun k : ℕ => g (k + 1)) :=
    summable_of_sum_range_le (fun k => hg_nn (k + 1)) hpart_le
  have htsum_le : (∑' k : ℕ, g (k + 1)) ≤ π ^ 2 / 6 :=
    hsumm.tsum_le_of_sum_range_le hpart_le
  -- Step 2: π² / 6 ≤ ∑' k, g (k + 1)
  have hpart_inv_le : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) ≤ ∑' k : ℕ, g (k + 1) := by
    intro N
    set S := (Finset.range (N + 1)).filter Nat.Prime
    have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    let E := S.pi (fun _ => Finset.range (N + 1))
    let mapN : (∀ p ∈ S, ℕ) → ℕ := fun e => ∏ p ∈ S.attach, p.1 ^ e p.1 p.2
    have hfac_eval : ∀ (e : ∀ p ∈ S, ℕ) (p : ℕ) (hp : p ∈ S), (mapN e).factorization p = e p hp := by
      intro e p hp
      dsimp only [mapN]
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hS q.1 q.2).ne_zero), Finsupp.finsetSum_apply]
      have hpick : ∀ q ∈ S.attach, (q.1 ^ e q.1 q.2).factorization p = if q = ⟨p, hp⟩ then e p hp else 0 := by
        intro q _
        rw [Nat.Prime.factorization_pow (hS q.1 q.2), Finsupp.single_apply]
        by_cases hqp : q = ⟨p, hp⟩
        · subst hqp; simp
        · have hne : q.1 ≠ p := fun h => hqp (Subtype.ext h)
          simp [hne, hqp]
      rw [Finset.sum_congr rfl hpick]; simp [Finset.mem_attach]
    have hinj : Set.InjOn mapN (E : Set _) := by
      intro e₁ _ e₂ _ heq; funext p hp
      rw [← hfac_eval e₁ p hp, ← hfac_eval e₂ p hp, heq]
    have hsub_n : Finset.Icc 1 N ⊆ E.image mapN := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      let e : ∀ p ∈ S, ℕ := fun p _ => n.factorization p
      have he_mem : e ∈ E := by
        rw [Finset.mem_pi]
        intro p _
        refine Finset.mem_range.mpr ?_
        dsimp only [e]
        have h1 : n.factorization p < n := by
          by_cases hpr : p.Prime
          · calc n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
              _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpr.two_le _
              _ ≤ n := Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)
          · simp [Nat.factorization_eq_zero_of_not_prime n hpr]; omega
        omega
      refine Finset.mem_image.mpr ⟨e, he_mem, ?_⟩
      have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h1
      dsimp only [mapN, e]
      rw [Finset.prod_attach S (fun p => p ^ n.factorization p)]
      have hpf_sub : n.primeFactors ⊆ S := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp); omega),
          Nat.prime_of_mem_primeFactors hp⟩
      rw [← Finset.prod_subset hpf_sub]
      · exact h1
      · intro p _ hnot
        have : n.factorization p = 0 := by
          by_contra hne
          exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [this, pow_zero]
    have hsum_eq : (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; simp
    rw [hsum_eq]
    have hgeom : (∑ e ∈ E, (1 : ℝ) / (mapN e : ℝ) ^ 2) =
        ∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j := by
      rw [Finset.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [mapN]
      have hterm : ∀ p ∈ S.attach, (1 / (p.1 : ℝ) ^ 2) ^ e p.1 p.2 =
          1 / ((p.1 ^ e p.1 p.2 : ℕ) : ℝ) ^ 2 := by
        intro p _; push_cast; rw [one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      push_cast; rfl
    have hgeom_le : (∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j) ≤
        ∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
      gcongr with p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hlt : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have hhs := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2) hlt
      calc ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j
          ≤ ∑' j : ℕ, (1 / (p : ℝ) ^ 2) ^ j := hhs.summable.sum_le_tsum _ fun _ _ => by positivity
        _ = (1 - 1 / (p : ℝ) ^ 2)⁻¹ := hhs.tsum_eq
        _ = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
            have hp_ne : (p : ℝ) ≠ 0 := by linarith
            have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
            field_simp [hp_ne, hp2_ne]; ring
    have hpow_le : (∑ T ∈ S.powerset, g (∏ p ∈ T, p)) ≤ ∑' k : ℕ, g (k + 1) := by
      have hSpos : ∀ T ∈ S.powerset, 1 ≤ ∏ p ∈ T, p := fun T hT =>
        Finset.one_le_prod fun p hp => (hS p (Finset.mem_powerset.mp hT hp)).pos
      rw [← Finset.sum_image (f := g) (hprod_inj S hS)]
      let img := (S.powerset.image (fun T => ∏ p ∈ T, p)).image (fun n => n - 1)
      have hrew : (∑ n ∈ S.powerset.image (fun T => ∏ p ∈ T, p), g n) =
          ∑ k ∈ img, g (k + 1) := by
        refine Finset.sum_nbij' (fun n => n - 1) (fun k => k + 1)
          (fun n hn => Finset.mem_image.mpr ⟨n, hn, rfl⟩)
          (fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
            rcases Finset.mem_image.mp hn with ⟨T, hT, rfl⟩
            have := hSpos T hT; rwa [show (∏ p ∈ T, p) - 1 + 1 = ∏ p ∈ T, p by omega])
          (fun n hn => by
            rcases Finset.mem_image.mp hn with ⟨T, hT, rfl⟩
            have := hSpos T hT; omega)
          (fun _ _ => by omega)
          (fun n hn => by
            rcases Finset.mem_image.mp hn with ⟨T, hT, rfl⟩
            have := hSpos T hT; congr 1; omega)
      rw [hrew]
      exact hsumm.sum_le_tsum img fun k _ => hg_nn (k + 1)
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ E.image mapN, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ => by positivity
      _ = ∑ e ∈ E, (1 : ℝ) / (mapN e : ℝ) ^ 2 := Finset.sum_image hinj
      _ = ∏ p ∈ S, ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ) ^ 2) ^ j := hgeom
      _ ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := hgeom_le
      _ = ∑ T ∈ S.powerset, g (∏ p ∈ T, p) := hprod_eq_sum S hS
      _ ≤ ∑' k : ℕ, g (k + 1) := hpow_le
  have hpi_le : π ^ 2 / 6 ≤ ∑' k : ℕ, g (k + 1) := by
    have htend := basel_hasSum_inv_sq.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpart_inv_le)
  have htsum_eq : (∑' k : ℕ, g (k + 1)) = π ^ 2 / 6 := le_antisymm htsum_le hpi_le
  rw [← htsum_eq]
  exact hsumm.hasSum.congr_fun fun k => by dsimp only [g]; simp

/-- Unconditional Cauchy–Schwarz upper bound:
`elemT X ^ 2 ≤ 2 * π ^ 2 * fareyWindowEnergy X` for all `0 < X` with `elemW (1 / X) = 0`. -/
theorem elemT_sq_le_two_pi_sq_fareyWindowEnergy_of_elemW_one_eq_zero {X : ℝ} (hX : 0 < X)
    (hW1 : elemW (1 / X) = 0) :
    elemT X ^ 2 ≤ 2 * π ^ 2 * fareyWindowEnergy X := by
  set N : ℕ := ⌊eC * X⌋₊
  rw [elemT_eq_sum_elemTf hX, fareyWindowEnergy_eq_sum_elemTf_of_elemW_one_eq_zero hX hW1]
  have hrew : (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 N,
        ((μ k : ℝ) / Real.sqrt (jordanTotient2 k)) *
          ((Real.sqrt (jordanTotient2 k) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hj_pos : 0 < jordanTotient2 k := jordanTotient2_pos (Finset.mem_Icc.mp hk).1
    have hsq_ne : Real.sqrt (jordanTotient2 k) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
    field_simp [hsq_ne]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun k => (μ k : ℝ) / Real.sqrt (jordanTotient2 k))
    (fun k => (Real.sqrt (jordanTotient2 k) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ)))
  have hA : (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / Real.sqrt (jordanTotient2 k)) ^ 2) ≤ π ^ 2 / 6 := by
    have heq : (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / Real.sqrt (jordanTotient2 k)) ^ 2) =
        ∑ k ∈ (Finset.Icc 1 N).image (fun m => m - 1), (μ (k + 1) : ℝ) ^ 2 / jordanTotient2 (k + 1) := by
      refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1)
        (fun m hm => Finset.mem_image.mpr ⟨m, hm, rfl⟩)
        (fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have := (Finset.mem_Icc.mp hm).1; rwa [show m - 1 + 1 = m by omega])
        (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega)
        (fun _ _ => by omega)
        (fun m hm => by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [div_pow, Real.sq_sqrt (jordanTotient2_nonneg hm1), show m - 1 + 1 = m by omega])
    rw [heq]
    have hhs := hasSum_moebius_sq_div_jordanTotient2
    exact (hhs.summable.sum_le_tsum _ fun k _ =>
      div_nonneg (sq_nonneg _) (jordanTotient2_nonneg (Nat.succ_pos k))).trans_eq hhs.tsum_eq
  have hB : (∑ k ∈ Finset.Icc 1 N,
        ((Real.sqrt (jordanTotient2 k) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ))) ^ 2) =
      ∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hj_nn : 0 ≤ jordanTotient2 k := jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1
    rw [mul_pow, div_pow, Real.sq_sqrt hj_nn]; ring
  rw [hB] at hcs
  have hB_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun k hk =>
      mul_nonneg (div_nonneg (jordanTotient2_nonneg (Finset.mem_Icc.mp hk).1) (by positivity)) (sq_nonneg _)
  calc (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / Real.sqrt (jordanTotient2 k)) *
          ((Real.sqrt (jordanTotient2 k) / (k : ℝ) ^ 2) * elemTf (X / (k : ℝ)))) ^ 2
      ≤ (∑ k ∈ Finset.Icc 1 N, ((μ k : ℝ) / Real.sqrt (jordanTotient2 k)) ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2) := hcs
    _ ≤ (π ^ 2 / 6) *
          (∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hA hB_nn
    _ = 2 * π ^ 2 * ((1 / 12 : ℝ) *
          ∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k / (k : ℝ) ^ 4) * elemTf (X / (k : ℝ)) ^ 2) := by ring

/-- Unconditional producer upper bound for all `1 ≤ X`:
`elemT X ^ 2 ≤ 2 * π ^ 2 * fareyWindowEnergy X`. -/
theorem elemT_sq_le_two_pi_sq_fareyWindowEnergy {X : ℝ} (hX : 1 ≤ X) :
    elemT X ^ 2 ≤ 2 * π ^ 2 * fareyWindowEnergy X := by
  have hXpos : 0 < X := by linarith
  refine elemT_sq_le_two_pi_sq_fareyWindowEnergy_of_elemW_one_eq_zero hXpos ?_
  apply elemW_eq_zero_of_not_mem
  intro hmem
  have : (6 / 5 : ℝ) * X ≤ 1 := by
    have := (le_div_iff₀ hXpos).mp hmem.1; unfold eA at this; exact this
  linarith

end CasuCasu.FareyA11WindowEnergy
