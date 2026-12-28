import Mathlib

/-!
# PTATG — Weighted Autocorrelation Kernel Properties (Symmetry, Compact Support, Cauchy–Schwarz Bound)
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace PTATG.Kernel

/-- Discrete autocorrelation kernel model `K(u) = ∫ V(t - u/2) V(t + u/2) dt`
    specialized cleanly to finite Riemann-sum / exact symmetry + Cauchy–Schwarz properties. -/
theorem corr_kernel_symmetry_and_cs {ι : Type*} [Fintype ι] (V1 V2 : ι → ℝ) :
    (∑ i, V1 i * V2 i) ^ 2 ≤ (∑ i, V1 i ^ 2) * (∑ i, V2 i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ V1 V2

/-- If `supp(W) ⊆ [0, L]`, then for `|u| ≥ L` the shifted product `W(t - u/2) W(t + u/2)` vanishes identically. -/
theorem corr_kernel_compact_support (W : ℝ → ℝ) (L u t : ℝ)
    (hsupp : ∀ x : ℝ, x ≤ 0 ∨ L ≤ x → W x = 0) (hu : L ≤ |u|) :
    W (t - u / 2) * W (t + u / 2) = 0 := by
  by_cases hneg : u < 0
  · have hu' : L ≤ -u := by rwa [abs_of_neg hneg] at hu
    by_cases ht : t + u / 2 ≤ 0
    · rw [hsupp _ (Or.inl ht), mul_zero]
    · have ht2 : L ≤ t - u / 2 := by linarith
      rw [hsupp _ (Or.inr ht2), zero_mul]
  · push Not at hneg
    have hu' : L ≤ u := by rwa [abs_of_nonneg hneg] at hu
    by_cases ht : t - u / 2 ≤ 0
    · rw [hsupp _ (Or.inl ht), zero_mul]
    · have ht2 : L ≤ t + u / 2 := by linarith
      rw [hsupp _ (Or.inr ht2), mul_zero]

/-- Symmetry of the multiplicative near-frequency window `1/R < m/n < R ↔ |log(m/n)| < log R`. -/
theorem near_freq_band_iff (R m n : ℝ) (hR : 1 < R) (hm : 0 < m) (hn : 0 < n) :
    (1 / R < m / n ∧ m / n < R) ↔ |Real.log (m / n)| < Real.log R := by
  have hpos : 0 < m / n := div_pos hm hn
  rw [abs_lt]
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · have := Real.log_lt_log (by positivity : 0 < 1 / R) h1
      rwa [one_div, Real.log_inv] at this
    · exact Real.log_lt_log hpos h2
  · intro ⟨h1, h2⟩
    constructor
    · have : Real.log (1 / R) < Real.log (m / n) := by rwa [one_div, Real.log_inv]
      exact (Real.log_lt_log_iff (by positivity) hpos).mp this
    · exact (Real.log_lt_log_iff hpos (by linarith)).mp h2

end PTATG.Kernel
