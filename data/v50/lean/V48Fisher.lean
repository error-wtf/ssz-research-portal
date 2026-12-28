import Mathlib
/-!
# SSZ V48 — Equicorrelated Fisher / Mahalanobis Effective Sample Size & Power Scaling
Human research originators: Carmen Casu & Lino Casu.
-/
namespace SSZ.V48

/-- Effective sample size for `N` equicorrelated measurements with correlation `ρ`. -/
noncomputable def N_eff (N ρ : ℝ) : ℝ := N / (1 + (N - 1) * ρ)

/-- Exact V48 prompt benchmark: `N = 20, ρ = 1/5 ⇒ N_eff = 25/6` and `D² = (25/6)·4 = 50/3`. -/
theorem prompt_benchmark_20_0p2 :
    N_eff 20 (1 / 5) = 25 / 6 ∧ N_eff 20 (1 / 5) * (2 : ℝ) ^ 2 = 50 / 3 := by
  unfold N_eff; norm_num

/-- Positive common correlation strictly reduces effective sample size for `N > 1`. -/
theorem clustering_reduces_neff {N ρ : ℝ} (hN : 1 < N) (hρ : 0 < ρ) :
    N_eff N ρ < N := by
  unfold N_eff
  have hden : 1 < 1 + (N - 1) * ρ := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Mahalanobis discriminability `D² = N_eff(N, ρ) · δ²` is monotone decreasing in `ρ`. -/
theorem D2_anti_mono_rho {N δ ρ1 ρ2 : ℝ}
    (hN : 1 ≤ N) (hρ1 : 0 ≤ ρ1) (hle : ρ1 ≤ ρ2) :
    N_eff N ρ2 * δ ^ 2 ≤ N_eff N ρ1 * δ ^ 2 := by
  unfold N_eff
  have hd1 : 0 < 1 + (N - 1) * ρ1 := by nlinarith
  have hd2 : 0 < 1 + (N - 1) * ρ2 := by nlinarith
  have hfrac : N / (1 + (N - 1) * ρ2) ≤ N / (1 + (N - 1) * ρ1) :=
    div_le_div_of_nonneg_left (by linarith) hd1 (by nlinarith)
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg δ)

end SSZ.V48
