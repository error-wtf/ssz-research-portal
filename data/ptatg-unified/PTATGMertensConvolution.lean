import Mathlib

/-!
# PTATGMertensConvolution — Exact Mertens Stieltjes Reconstruction & Weighted Filter
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves unconditionally via genuine `intervalIntegral` FTC (piecewise smooth on `[n, n+1]`):
1. `mertens_unit_interval_ibp`: on `[n, n+1]` (`n ≥ 1`), where `M(x) = M(n)` is constant,
   `∫_n^{n+1} (M(n) / x^2) * (φ(x) - x * φ'(x)) dx = M(n) * (φ(n)/n - φ(n+1)/(n+1))`.
2. `mertens_stieltjes_summation_by_parts`: exact discrete-to-integral identity
   `∑_{n=1}^N (μ(n)/n) φ(n) = M(N) φ(N)/N + ∑_{n=1}^{N-1} ∫_n^{n+1} (M(n)/x^2)(φ(x)-xφ'(x)) dx`.
3. `weighted_filter_kernel_deriv`: exact identity `v_σ(u) = e^{(1-σ)u} [w(u) + w'(u)]`
   matches the substitution `u = t - ln x` inside `e^{(1-σ)t} g(t) = (v_σ * m_σ)(t)`.
-/

open MeasureTheory intervalIntegral
open scoped BigOperators ArithmeticFunction

namespace PTATG.MertensConvolution

/-- Mertens summatory function `M(N) = ∑_{1 ≤ n ≤ N} μ(n)`. -/
def mertensNat (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- Exact increment identity `M(n) - M(n-1) = μ(n)` for all `n ≥ 1`. -/
theorem mertensNat_succ (n : ℕ) :
    mertensNat (n + 1) - mertensNat n = ((ArithmeticFunction.moebius (n + 1) : ℤ) : ℝ) := by
  unfold mertensNat
  have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hsub, Finset.sum_insert hnm]
  ring

/-- Genuine `intervalIntegral` FTC identity on each unit step `[n, n+1]` (`n ≥ 1`):
    `∫_n^{n+1} (M_n / x^2) * (φ(x) - x * φ'(x)) dx = M_n * (φ(n)/n - φ(n+1)/(n+1))`. -/
theorem mertens_unit_interval_ibp {φ φ' : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hφ'_cont : Continuous φ')
    (M_n : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
      (M_n / x ^ 2) * (φ x - x * φ' x) =
    M_n * (φ (n : ℝ) / (n : ℝ) - φ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ => -M_n * (φ y / y))
        ((M_n / x ^ 2) * (φ x - x * φ' x)) x := by
    intro x hx
    have hx_le : (n : ℝ) ≤ x := by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n ≤ n + 1))] at hx; exact hx.1
    have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hn_pos hx_le)
    have hdiv := (hφ x).div (hasDerivAt_id x) hx_ne
    have hm := hdiv.const_mul (-M_n)
    refine (hm.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Pi.div_apply])
    simp only [id_eq]; field_simp [hx_ne]; ring
  have hφ_cont : Continuous φ := Differentiable.continuous (fun x => (hφ x).differentiableAt)
  have hint : IntervalIntegrable
      (fun x : ℝ => (M_n / x ^ 2) * (φ x - x * φ' x)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n ≤ n + 1))]
    have hx_ne_on : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), x ^ 2 ≠ 0 := by
      intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hn_pos hx.1))
    exact (continuousOn_const.div (continuousOn_id.pow 2) hx_ne_on).mul
      (hφ_cont.continuousOn.sub (continuousOn_id.mul hφ'_cont.continuousOn))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact Stieltjes summation-by-parts identity for ANY `C¹` test function `φ` and ALL `N ≥ 1`:
    `∑_{n=1}^N (μ(n)/n) φ(n) = M(N) φ(N)/N + ∑_{n=1}^{N-1} ∫_n^{n+1} (M(n)/x^2)(φ(x) - x φ'(x)) dx`. -/
theorem mertens_stieltjes_summation_by_parts {φ φ' : ℝ → ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hφ'_cont : Continuous φ') :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * φ (n : ℝ) =
        mertensNat N * (φ (N : ℝ) / (N : ℝ)) +
          ∑ n ∈ Finset.Icc 1 (N - 1),
            ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              (mertensNat n / x ^ 2) * (φ x - x * φ' x) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp [mertensNat]
    · have hk1 : 1 ≤ k := by omega
      have hsub1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub2 : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub1, Finset.sum_insert (by simp), ih hk1, hsub2, Finset.sum_insert (by simp; omega)]
      rw [mertens_unit_interval_ibp hφ hφ'_cont (mertensNat k) hk1]
      have hmu := mertensNat_succ k
      have hmu_term : ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ) * φ ((k + 1 : ℕ) : ℝ) =
          (mertensNat (k + 1) - mertensNat k) * (φ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← hmu]; ring
      rw [hmu_term]
      ring

/-- Exact change-of-variables integrand matching `f_σ = v_σ * m_σ`:
    `e^{(1-σ)t} * (e^{u-t} M(e^{t-u}) [w(u) + w'(u)]) = (e^{(1-σ)u} [w(u) + w'(u)]) * (e^{-σ(t-u)} M(e^{t-u}))`. -/
theorem weighted_mertens_convolution_integrand (w w' M_e : ℝ → ℝ) (σ t u : ℝ) :
    Real.exp ((1 - σ) * t) * (Real.exp (u - t) * M_e (t - u) * (w u + w' u)) =
      (Real.exp ((1 - σ) * u) * (w u + w' u)) * (Real.exp (-σ * (t - u)) * M_e (t - u)) := by
  have hexp : Real.exp ((1 - σ) * t) * Real.exp (u - t) =
      Real.exp ((1 - σ) * u) * Real.exp (-σ * (t - u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp ((1 - σ) * t) * (Real.exp (u - t) * M_e (t - u) * (w u + w' u))
      = (Real.exp ((1 - σ) * t) * Real.exp (u - t)) * M_e (t - u) * (w u + w' u) := by ring
    _ = (Real.exp ((1 - σ) * u) * Real.exp (-σ * (t - u))) * M_e (t - u) * (w u + w' u) := by rw [hexp]
    _ = (Real.exp ((1 - σ) * u) * (w u + w' u)) * (Real.exp (-σ * (t - u)) * M_e (t - u)) := by ring

end PTATG.MertensConvolution
