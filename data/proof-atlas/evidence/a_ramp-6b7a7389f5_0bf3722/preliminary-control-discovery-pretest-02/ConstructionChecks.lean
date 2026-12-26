import ChebyshevRamp

open scoped BigOperators

namespace ChebyshevRampARampControls

theorem target_eq_zero_of_le_one {X : ℝ} (hX : X ≤ 1) :
    RH.ChebyshevRamp.A_ramp X = 0 := by
  unfold RH.ChebyshevRamp.A_ramp
  by_cases hlt : X < 1
  · have hfl : Nat.floor X = 0 := Nat.floor_eq_zero.mpr hlt
    rw [hfl]
    simp
  · have heq : X = 1 := le_antisymm hX (not_lt.mp hlt)
    subst heq
    have hfl : Nat.floor (1 : ℝ) = 1 := by norm_num
    rw [hfl]
    simp [ArithmeticFunction.vonMangoldt_apply_one]

theorem target_at_two_eq_zero :
    RH.ChebyshevRamp.A_ramp 2 = 0 := by
  unfold RH.ChebyshevRamp.A_ramp
  have hfl : Nat.floor (2 : ℝ) = 2 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hset]
  simp [ArithmeticFunction.vonMangoldt_apply_one]
  ring

theorem target_at_three :
    RH.ChebyshevRamp.A_ramp 3 = Real.log 2 / 6 := by
  unfold RH.ChebyshevRamp.A_ramp
  have hfl : Nat.floor (3 : ℝ) = 3 := by norm_num
  rw [hfl]
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset]
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  simp [ArithmeticFunction.vonMangoldt_apply_one, h2]
  ring

theorem target_nonneg {X : ℝ} (hX : 0 < X) :
    0 ≤ RH.ChebyshevRamp.A_ramp X := by
  unfold RH.ChebyshevRamp.A_ramp
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ Nat.floor X := (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn_leX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hnN
  have hlam : 0 ≤ ArithmeticFunction.vonMangoldt n :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hinv : 1 / X ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hn_leX
  exact mul_nonneg hlam (sub_nonneg.mpr hinv)

end ChebyshevRampARampControls
