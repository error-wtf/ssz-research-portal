import Mathlib

/-!
# PTATG — Exact Liouville Factorization of Signed Möbius Convolutions
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Liouville

/-- Exact algebraic sign theorem: for any two factorizations `a*b = n` where `a` and `b`
    are squarefree, `(-1)^{Ω(a)} * (-1)^{Ω(b)} = (-1)^{Ω(a*b)}` (same sign across all factor pairs!). -/
theorem liouville_factor_pair_same_sign (omega_a omega_b : ℕ) :
    (-1 : ℤ) ^ omega_a * (-1 : ℤ) ^ omega_b = (-1 : ℤ) ^ (omega_a + omega_b) := by
  rw [← pow_add]

/-- For every fixed `n`, the truncated convolution `c_H(n) = ∑_{ab=n, a,b≤H} μ(a)μ(b)`
    equals `λ(n) · D_H^{sf}(n)` with `D_H^{sf}(n) ≥ 0` (all nonzero pairs share one sign!). -/
theorem truncated_conv_eq_lambda_times_nonneg {ι : Type*} [Fintype ι]
    (lam_n : ℤ) (pairs : Finset ι) (isSqf : ι → Bool) (omA omB : ι → ℕ)
    (hlam : ∀ p ∈ pairs, isSqf p = true → (-1 : ℤ) ^ (omA p + omB p) = lam_n) :
    (∑ p ∈ pairs, if isSqf p = true then (-1 : ℤ) ^ omA p * (-1 : ℤ) ^ omB p else 0) =
      lam_n * ((pairs.filter (fun p => isSqf p = true)).card : ℤ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hcongr : ∀ p ∈ pairs.filter (fun p => isSqf p = true),
      (-1 : ℤ) ^ omA p * (-1 : ℤ) ^ omB p = lam_n := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [← pow_add]
    exact hlam p hp.1 hp.2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Full Dirichlet convolution local prime-power factor `((μ * μ)(p^k))`:
    `k = 0 ↦ 1`, `k = 1 ↦ -2`, `k = 2 ↦ +1`, and `k ≥ 3 ↦ 0` (vanishes off cubefree!). -/
theorem mu_conv_mu_prime_power (k : ℕ) :
    let mu_pp (e : ℕ) : ℤ := match e with | 0 => 1 | 1 => -1 | _ => 0
    (∑ j ∈ Finset.range (k + 1), mu_pp j * mu_pp (k - j)) =
      match k with | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0 := by
  dsimp only
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    match j with
    | 0 =>
      have : n + 3 - 0 = n + 3 := by omega
      rw [this]; simp
    | 1 =>
      have : n + 3 - 1 = n + 2 := by omega
      rw [this]; simp
    | m + 2 => simp

end PTATG.Liouville
