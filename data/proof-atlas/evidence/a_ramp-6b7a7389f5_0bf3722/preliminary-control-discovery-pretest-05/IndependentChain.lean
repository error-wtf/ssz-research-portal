import Mathlib

open MeasureTheory Filter Set
open scoped BigOperators

noncomputable section
namespace ChebyshevRampIndependentChain

def psiAlt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

def aRampAlt (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor X),
    ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X)

theorem independent_aRampAlt_at_three :
    aRampAlt 3 = Real.log 2 / 6 := by
  unfold aRampAlt
  have hfl : Nat.floor (3 : ℝ) = 3 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset]
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  simp [ArithmeticFunction.vonMangoldt_apply_one, h2]
  ring

theorem independent_aRampAlt_nonneg {X : ℝ} (hX : 0 < X) :
    0 ≤ aRampAlt X := by
  unfold aRampAlt
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ Nat.floor X := (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hnN
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos hn_leX))

theorem independent_ramp_integral_no_target {X : ℝ} (hX : 1 ≤ X) :
    aRampAlt X = ∫ t in (1 : ℝ)..X, psiAlt t / t ^ 2 := by
  let N := Nat.floor X
  have hint_ind : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume 1 X := by
    intro n _
    have hcont : IntervalIntegrable (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) volume 1 X := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    exact ⟨hcont.1.indicator measurableSet_Ici, hcont.2.indicator measurableSet_Ici⟩
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X) =
        ∫ t in (1 : ℝ)..X,
          Set.indicator (Set.Ici (n : ℝ))
            (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hnN
    have h1n : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume 1 (n : ℝ) := by
      have hc : IntervalIntegrable (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) volume 1 (n : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      exact ⟨hc.1.indicator measurableSet_Ici, hc.2.indicator measurableSet_Ici⟩
    have hnX : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume (n : ℝ) X := by
      refine ContinuousOn.intervalIntegrable_of_Icc hn_leX ?_
      have hc : ContinuousOn (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) (Set.Icc (n : ℝ) X) := by
        intro s hs
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (lt_of_lt_of_le hn_pos hs.1).ne')).continuousWithinAt
      exact hc.congr fun s hs => Set.indicator_of_mem hs.1 _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1n hnX]
    have hz : ∫ t in (1 : ℝ)..(n : ℝ),
        Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t = 0 := by
      have h_eq : Set.EqOn
          (Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2))
          (fun _ => (0 : ℝ)) (Set.Ioo 1 (n : ℝ)) :=
        fun t ht => Set.indicator_of_notMem (not_le.mpr ht.2) _
      rw [intervalIntegral.integral_of_le hn_ge1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_eq]
      simp
    have hmain : ∫ t in (n : ℝ)..X,
        Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t =
        ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X) := by
      have hcongr : ∫ t in (n : ℝ)..X,
          Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t =
          ∫ t in (n : ℝ)..X, ArithmeticFunction.vonMangoldt n / t ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hn_leX] at hs
        exact Set.indicator_of_mem hs.1 _
      rw [hcongr]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) X, HasDerivAt (fun s : ℝ => -(1 / s)) ((t ^ 2)⁻¹) t := by
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have h := (hasDerivAt_inv ht_pos.ne').neg
        convert h using 1
        · ext s; simp [one_div]
        · field_simp [ht_pos.ne']
      have hint_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (n : ℝ) X := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        have ht_pos : 0 < t := by rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [hz, zero_add, hmain]
  unfold aRampAlt
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_ind]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hX] at ht
  have hfilter : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t) = Finset.Icc 1 (Nat.floor t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hnt⟩; exact ⟨h1, (Nat.le_floor_iff (by linarith [ht.1])).mpr hnt⟩
    · rintro ⟨h1, hnt⟩
      have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith [ht.1])).mp hnt
      exact ⟨⟨h1, (Nat.le_floor_iff (by linarith)).mpr (hnt'.trans ht.2)⟩, hnt'⟩
  calc ∑ n ∈ Finset.Icc 1 N,
          Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t
      = ∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n / t ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hnt : (n : ℝ) ≤ t <;> simp [hnt]
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t),
          ArithmeticFunction.vonMangoldt n / t ^ 2 := by rw [Finset.sum_filter]
    _ = ∑ n ∈ Finset.Icc 1 (Nat.floor t), ArithmeticFunction.vonMangoldt n / t ^ 2 := by rw [hfilter]
    _ = psiAlt t / t ^ 2 := by unfold psiAlt; rw [Finset.sum_div]

end ChebyshevRampIndependentChain
