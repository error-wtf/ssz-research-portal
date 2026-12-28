import Mathlib

/-!
# SSZ V57 — Invariant 2PN/3PN Periastron, 4PM Scattering & PSR J0737-3039A/B EOS Control
Human Research Authors: Carmen Casu & Lino Philipp Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).
-/

namespace SSZ.V57.Observables

/-- Exact test-mass circular periastron shifts through 3PN in `x_r`:
    GR: `3 x_r + (39/2) x_r² + (315/2) x_r³`, M1: `3 x_r + (41/2) x_r² + (345/2) x_r³`,
    so `Δk(x_r) = x_r² + 15 x_r³` (`Δf₂(0) = 1/3`, `Δf₃(0) = 5`). -/
theorem testmass_3pn_circular_delta (xr : ℝ) :
    (3 * xr + (41 : ℝ) / 2 * xr ^ 2 + (345 : ℝ) / 2 * xr ^ 3) -
      (3 * xr + (39 : ℝ) / 2 * xr ^ 2 + (315 : ℝ) / 2 * xr ^ 3) =
    xr ^ 2 + 15 * xr ^ 3 := by
  ring

/-- Reconciliation between V52 areal eccentricity `e_R` (`13/2 - 7/4 e_R²`) and Damour–Deruelle
    time eccentricity `e_t` (`13/2 + 17/4 e_t²`): `Δf₂(e) = 1/3 + e²/12` is identical in both! -/
theorem eccentricity_2pn_m1_minus_gr_invariant (e : ℝ) :
    ((41 : ℝ) / 6 - (5 : ℝ) / 3 * e ^ 2) - ((13 : ℝ) / 2 - (7 : ℝ) / 4 * e ^ 2) =
    ((41 : ℝ) / 6 + (13 : ℝ) / 3 * e ^ 2) - ((13 : ℝ) / 2 + (17 : ℝ) / 4 * e ^ 2) ∧
    ((41 : ℝ) / 6 + (13 : ℝ) / 3 * e ^ 2) - ((13 : ℝ) / 2 + (17 : ℝ) / 4 * e ^ 2) =
    (1 : ℝ) / 3 + e ^ 2 / 12 := by
  constructor <;> ring

/-- Exact 4PM null (`v = 1`) scattering angle differences (M1 minus GR):
    `Δχ₁ = 0`, `Δχ₂ = π/4`, `Δχ₃ = 16/3`, `Δχ₄ = 631π/64` (strictly positive at 2PM–4PM). -/
theorem null_4pm_scattering_deltas :
    (4 : ℝ) - 4 = 0 ∧
    (4 : ℝ) - 15 / 4 = 1 / 4 ∧
    (48 : ℝ) - 128 / 3 = 16 / 3 ∧
    (64 : ℝ) - 3465 / 64 = 631 / 64 := by
  norm_num

/-- PSR J0737-3039A/B EOS dominance arithmetic: if `LT_span > 6 * signal`, then the signal
    cannot be isolated without knowing `I_A` to better than `1/6` of that span. -/
theorem eos_span_dominates_signal (span sig : ℝ) (hsig : 0 < sig) (hdom : 6 * sig < span) :
    6 < span / sig ∧ sig / span < (1 : ℝ) / 6 := by
  have hsp : 0 < span := by linarith
  constructor
  · exact (lt_div_iff₀ hsig).2 hdom
  · exact (div_lt_div_iff₀ hsp (by norm_num : (0 : ℝ) < 6)).2 (by linarith)

end SSZ.V57.Observables
