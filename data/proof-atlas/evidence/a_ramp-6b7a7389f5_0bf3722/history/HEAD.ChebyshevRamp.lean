import Mathlib

/-!
# Exakte Chebyshev-Rampenidentität und Ableitung des Primzahlrestes

Dieses Modul formalisiert die analytische Brücke vom Primzahlsieb (`Λ`, `ψ`) zum
geglätteten Chebyshev-Rest `A(X)` und `R(X)`:
1. `psi_nat x := ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n)`
2. `A_ramp X := ∑_{1 ≤ n ≤ ⌊X⌋} Λ(n) * (1/n - 1/X)`
3. `A_ramp_eq_integral_psi`: Für alle `1 ≤ X` gilt exakt
   $$A(X) = \int_1^X \frac{\psi(t)}{t^2}\,dt.$$
4. `hasDerivAt_A_ramp_of_not_nat` & `hasDerivAt_R_cheb_of_not_nat`:
   Außerhalb der Sprungstellen (`X ∉ ℕ`, `1 < X`) gilt
   $$A'(X) = \frac{\psi(X)}{X^2}, \qquad R'(X) = \frac{\psi(X) - X}{X^2}.$$
-/

noncomputable section
namespace RH.ChebyshevRamp

open MeasureTheory Filter Set
open scoped BigOperators

/-- Klassische Chebyshev-Funktion `ψ(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n)`. -/
def psi_nat (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

/-- Geglättete Chebyshev-Rampe `A(X) = ∑_{1 ≤ n ≤ ⌊X⌋} Λ(n) (1/n - 1/X)`. -/
def A_ramp (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor X),
    ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X)

/-- Zentrierter Primzahlrest `R(X) = A(X) - log X - c₀` (mit `c₀ = -(1 + γ_E)`). -/
def R_cheb (c₀ X : ℝ) : ℝ :=
  A_ramp X - Real.log X - c₀

private lemma integral_inv_sq_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2)⁻¹ = 1 / a - 1 / b := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -(1 / s)) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hne : t ≠ 0 := ht_pos.ne'
    have h := (hasDerivAt_inv hne).neg
    convert h using 1
    · ext s; simp [one_div]
    · field_simp [hne]
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    have ht_pos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma intervalIntegrable_indicator_inv_sq (n : ℕ) (_hn : 1 ≤ n) {X : ℝ} (_hX : 1 ≤ X) :
    IntervalIntegrable
      (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t)
      volume 1 X := by
  have hcont : IntervalIntegrable (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    have ht_pos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  exact ⟨hcont.1.indicator measurableSet_Ici, hcont.2.indicator measurableSet_Ici⟩

/-- Exakte Chebyshev-Rampenidentität: Für alle `1 ≤ X` gilt
`A(X) = ∫ t in 1..X, ψ(t) / t^2`. -/
theorem A_ramp_eq_integral_psi {X : ℝ} (hX : 1 ≤ X) :
    A_ramp X = ∫ t in (1 : ℝ)..X, psi_nat t / t ^ 2 := by
  let N := Nat.floor X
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
    have hint1n : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume 1 (n : ℝ) :=
      intervalIntegrable_indicator_inv_sq n hn1 hn_ge1
    have hintnX : IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici (n : ℝ))
          (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t) volume (n : ℝ) X := by
      refine ContinuousOn.intervalIntegrable_of_Icc hn_leX ?_
      have hcont : ContinuousOn (fun s : ℝ => ArithmeticFunction.vonMangoldt n / s ^ 2) (Set.Icc (n : ℝ) X) := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hn_pos hs.1
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne')).continuousWithinAt
      exact hcont.congr (fun s hs => Set.indicator_of_mem hs.1 _)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1n hintnX]
    have hzero : ∫ t in (1 : ℝ)..(n : ℝ),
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
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_eq (n : ℝ) X hn_pos hn_leX]
      ring
    rw [hzero, zero_add, hmain]
  unfold A_ramp
  change ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / X) = _
  rw [Finset.sum_congr rfl hterm]
  rw [← intervalIntegral.integral_finsetSum (fun n hn =>
    intervalIntegrable_indicator_inv_sq n (Finset.mem_Icc.mp hn).1 hX)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hX] at ht
  have hfilter : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t) = Finset.Icc 1 (Nat.floor t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hnt⟩
      exact ⟨h1, (Nat.le_floor_iff (by linarith [ht.1])).mpr hnt⟩
    · rintro ⟨h1, hnt⟩
      have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith [ht.1])).mp hnt
      exact ⟨⟨h1, (Nat.le_floor_iff (by linarith)).mpr (hnt'.trans ht.2)⟩, hnt'⟩
  calc ∑ n ∈ Finset.Icc 1 N,
          Set.indicator (Set.Ici (n : ℝ)) (fun s => ArithmeticFunction.vonMangoldt n / s ^ 2) t
      = ∑ n ∈ Finset.Icc 1 N,
          if (n : ℝ) ≤ t then ArithmeticFunction.vonMangoldt n / t ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hnt : (n : ℝ) ≤ t
        · simp [hnt]
        · simp [hnt]
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ t),
          ArithmeticFunction.vonMangoldt n / t ^ 2 := by
        rw [Finset.sum_filter]
    _ = ∑ n ∈ Finset.Icc 1 (Nat.floor t),
          ArithmeticFunction.vonMangoldt n / t ^ 2 := by
        rw [hfilter]
    _ = psi_nat t / t ^ 2 := by
        unfold psi_nat
        rw [Finset.sum_div]

/-- Außerhalb der Sprungstellen (`X > 1` und `X ∉ ℕ`) gilt `A'(X) = ψ(X) / X^2`. -/
theorem hasDerivAt_A_ramp_of_not_nat {X : ℝ} (hX : 1 < X) (hnot : ∀ n : ℕ, X ≠ n) :
    HasDerivAt A_ramp (psi_nat X / X ^ 2) X := by
  let N := Nat.floor X
  have hX_pos : 0 < X := by linarith
  have hN_lt : (N : ℝ) < X := lt_of_le_of_ne (Nat.floor_le hX_pos.le) (hnot N).symm
  have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  let δ := min (X - N) ((N : ℝ) + 1 - X)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hconst_floor : ∀ y ∈ Metric.ball X δ, Nat.floor y = N := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have h1 : (N : ℝ) ≤ y := by
      have : X - y < δ := by linarith [hy.1]
      have : δ ≤ X - N := min_le_left _ _
      linarith
    have h2 : y < (N : ℝ) + 1 := by
      have : y - X < δ := by linarith [hy.2]
      have : δ ≤ (N : ℝ) + 1 - X := min_le_right _ _
      linarith
    exact (Nat.floor_eq_iff (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])).mpr ⟨h1, h2⟩
  have hlocal : A_ramp =ᶠ[nhds X]
      (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / y)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds X hδ) fun y hy => ?_
    unfold A_ramp
    rw [hconst_floor y hy]
  have hderiv_sum : HasDerivAt
      (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / y))
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / X ^ 2) X := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        HasDerivAt (fun y : ℝ => ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / y))
          (ArithmeticFunction.vonMangoldt n / X ^ 2) X := by
      intro n _
      have hinv : HasDerivAt (fun y : ℝ => 1 / (n : ℝ) - 1 / y) (1 / X ^ 2) X := by
        have h := (hasDerivAt_inv hX_pos.ne').neg.const_add (1 / (n : ℝ))
        convert h using 1
        · ext y; simp [one_div, sub_eq_add_neg]
        · field_simp [hX_pos.ne']
      convert hinv.const_mul (ArithmeticFunction.vonMangoldt n) using 1
      ring
    convert HasDerivAt.sum hterm using 1
    ext y
    simp
  have hsum_eq : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / X ^ 2) = psi_nat X / X ^ 2 := by
    unfold psi_nat
    rw [Finset.sum_div]
  rw [hsum_eq] at hderiv_sum
  exact hderiv_sum.congr_of_eventuallyEq hlocal

/-- Außerhalb der Sprungstellen (`X > 1` und `X ∉ ℕ`) gilt `R'(X) = (ψ(X) - X) / X^2`. -/
theorem hasDerivAt_R_cheb_of_not_nat (c₀ : ℝ) {X : ℝ} (hX : 1 < X) (hnot : ∀ n : ℕ, X ≠ n) :
    HasDerivAt (R_cheb c₀) ((psi_nat X - X) / X ^ 2) X := by
  have hX_pos : 0 < X := by linarith
  have hA := hasDerivAt_A_ramp_of_not_nat hX hnot
  have hlog : HasDerivAt Real.log (X⁻¹) X := Real.hasDerivAt_log hX_pos.ne'
  have hsub := (hA.sub hlog).sub (hasDerivAt_const X c₀)
  convert hsub using 1
  · ext y; rfl
  · rw [sub_zero]; field_simp [hX_pos.ne']

end RH.ChebyshevRamp

#print axioms RH.ChebyshevRamp.A_ramp_eq_integral_psi
#print axioms RH.ChebyshevRamp.hasDerivAt_A_ramp_of_not_nat
#print axioms RH.ChebyshevRamp.hasDerivAt_R_cheb_of_not_nat
