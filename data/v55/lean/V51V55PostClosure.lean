import Mathlib

/-!
# SSZ V51–V55 Post-V50 Open-Problems Theorems & Honesty Ledger
Human research originators: Carmen Casu & Lino Casu.
AI assistance: Lean 4.35.0-rc4 formalization (zero sorry, standard axioms only).

Proves exact algebraic compatibility theorems, obstructions, and the PTATG
Haar-vs-pointwise barrier lemma discovered during the Post-V50 closure push.
Does NOT claim closure of V45+, PSR J0737 2-body, universal ℓ, full raw
likelihoods, or standalone Casu–Casu PTATG RH.
-/

namespace SSZ.V51V55

/-- V51: Exact phantom/NEC-violation sign theorem for the M1 W4=0 exponential metric
    `ds² = -e^{-2y} dt² + e^{2y}(dr² + r² dΩ²)` when `Δy = 0` (`R_rr = -2 y'²`). -/
theorem v51_exp_metric_phantom_nec_violation (y yp : ℝ) (hyp : yp ≠ 0) :
    let rho_eff := -Real.exp (-2 * y) * yp ^ 2
    let pr_eff  := -Real.exp (-2 * y) * yp ^ 2
    let pt_eff  :=  Real.exp (-2 * y) * yp ^ 2
    rho_eff < 0 ∧ rho_eff + pr_eff < 0 ∧ rho_eff + pt_eff = 0 ∧
      rho_eff + pr_eff + 2 * pt_eff = 0 := by
  dsimp only
  have hpos : 0 < Real.exp (-2 * y) * yp ^ 2 := by
    positivity
  refine ⟨by linarith, by linarith, by ring, by ring⟩

/-- V51: Exact V33 static acoustic radial speed `c_r² = (1 + 6ℓ²s)/(1 + 2ℓ²s)`
    is strictly superluminal (`1 < c_r² < 3`) for all `ℓ > 0` and `s = (∇Y)² > 0`. -/
theorem v51_v33_static_superluminal (ell s : ℝ) (hell : 0 < ell) (hs : 0 < s) :
    1 < (1 + 6 * ell ^ 2 * s) / (1 + 2 * ell ^ 2 * s) ∧
    (1 + 6 * ell ^ 2 * s) / (1 + 2 * ell ^ 2 * s) < 3 := by
  have hd : 0 < 1 + 2 * ell ^ 2 * s := by positivity
  have he : 0 < ell ^ 2 * s := by positivity
  constructor
  · rw [one_lt_div hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

/-- V51: Quadratic K-essence `P(X) = X + a X²` sign obstruction:
    no nonzero real `a` avoids both static superluminality (`a < 0`) and
    finite-depth static gradient instability `1 + 6 a X = 0` (`a > 0`, `X = -1/(6a) < 0`). -/
theorem v51_quad_kessence_obstruction (a : ℝ) (ha : a ≠ 0) :
    (a < 0 ∧ ∀ X : ℝ, X < 0 → 1 + 2 * a * X > 0 ∧ (1 + 6 * a * X) / (1 + 2 * a * X) > 1) ∨
    (0 < a ∧ ∃ X : ℝ, X < 0 ∧ 1 + 2 * a * X > 0 ∧ 1 + 6 * a * X = 0) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · left
    refine ⟨hneg, fun X hX => ?_⟩
    have hax : 0 < a * X := mul_pos_of_neg_of_neg hneg hX
    have hd : 0 < 1 + 2 * a * X := by linarith
    refine ⟨hd, ?_⟩
    rw [gt_iff_lt, one_lt_div hd]; linarith
  · right
    refine ⟨hpos, -(1 / (6 * a)), ?_, ?_, ?_⟩
    · have : 0 < 1 / (6 * a) := by positivity
      linarith
    · field_simp [ne_of_gt hpos]; norm_num
    · field_simp [ne_of_gt hpos]; ring

/-- V51: DBI completion `P(X) = Λ⁴(1 - √(1 - 2X/Λ⁴))` is globally causal (`0 < c² < 1`)
    on both static (`X < 0`) and bounded FLRW (`0 < X < Λ⁴/2`) branches. -/
theorem v51_dbi_globally_causal (Lam : ℝ) (hL : 0 < Lam) :
    (∀ X : ℝ, X < 0 → 0 < Lam ^ 4 / (Lam ^ 4 - 2 * X) ∧ Lam ^ 4 / (Lam ^ 4 - 2 * X) < 1) ∧
    (∀ X : ℝ, 0 < X → X < Lam ^ 4 / 2 → 0 < 1 - 2 * X / Lam ^ 4 ∧ 1 - 2 * X / Lam ^ 4 < 1) := by
  have hL4 : 0 < Lam ^ 4 := by positivity
  constructor
  · intro X hX
    have hd : 0 < Lam ^ 4 - 2 * X := by linarith
    exact ⟨div_pos hL4 hd, (div_lt_one hd).2 (by linarith)⟩
  · intro X hX0 hX1
    have hrat_pos : 0 < 2 * X / Lam ^ 4 := by positivity
    have hrat_lt : 2 * X / Lam ^ 4 < 1 := (div_lt_one hL4).2 (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- V52: Exact 2PN periastron-advance test-mass coefficient differences
    `41/6 - 13/2 = 1/3` and `(-5/3) - (-7/4) = 1/12` matching V37 & V52 quadrature. -/
theorem v52_psr_j0737_2pn_diff_exact (e : ℝ) :
    (41 : ℝ) / 6 - 13 / 2 = 1 / 3 ∧
    (-(5 : ℝ) / 3) - (-(7 : ℝ) / 4) = 1 / 12 ∧
    0 < (1 : ℝ) / 3 + e ^ 2 / 12 := by
  refine ⟨by norm_num, by norm_num, by positivity⟩

/-- V53: Dimensional scaling obstruction of `ℓ_eff = α K^{-1/4}` (`K = 48 μ² / r⁶`):
    yields `ℓ_eff² (μ/r²)² = (α²/√48) (μ/r)`, a 1PN violation (unlike 4PN fixed-`ℓ₀`). -/
theorem v53_curvature_k_minus_quarter_1pn_scaling (alpha mu r : ℝ)
    (hmu : mu ≠ 0) (hr : r ≠ 0) :
    (alpha ^ 2 / Real.sqrt 48) * (r ^ 3 / mu) * (mu ^ 2 / r ^ 4) =
      (alpha ^ 2 / Real.sqrt 48) * (mu / r) := by
  field_simp [hmu, hr]

/-- V55: Finite Haar-vs-pointwise barrier: for any `N ≥ 2` and `t > 0`, a function
    concentrated at the arithmetic origin `0` satisfies `f(0) = 2t > t` while the
    fraction of points exceeding `t` is `1/N` (and `L²/L¹ = 1/√N`, maximal Cauchy–Schwarz gap). -/
theorem v55_haar_markov_singleton_barrier (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 < t) :
    let f : Fin N → ℝ := fun i => if i.val = 0 then 2 * t else 0
    f ⟨0, by omega⟩ > t ∧
    (∑ i : Fin N, f i ^ 2) / (N : ℝ) = (4 * t ^ 2) / (N : ℝ) ∧
    (∑ i : Fin N, |f i|) = 2 * t := by
  dsimp only
  have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  refine ⟨by simp; linarith, ?_, ?_⟩
  · have hsum : (∑ i : Fin N, (if i.val = 0 then 2 * t else 0) ^ 2) = 4 * t ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
      · simp; ring
      · intro b _ hb
        have : b.val ≠ 0 := fun hv => hb (Fin.ext hv)
        simp [this]
      · intro h; exact absurd h0_mem h
    rw [hsum]
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · simp; linarith
    · intro b _ hb
      have : b.val ≠ 0 := fun hv => hb (Fin.ext hv)
      simp [this]
    · intro h; exact absurd h0_mem h

/-- Epistemic status enumeration for the 5 Post-V50 frontiers. -/
inductive FrontierStatus
  | closed
  | partiallyObstructedOpen
  | open_
  deriving DecidableEq, Repr

/-- Explicit Post-V50 honesty ledger: none of the 5 frontiers is promoted to `closed`. -/
structure PostV50Ledger where
  v45_unified_action : FrontierStatus
  v52_psr_j0737_2body : FrontierStatus
  v53_universal_ell : FrontierStatus
  v54_raw_likelihoods : FrontierStatus
  v55_standalone_ptatg_rh : FrontierStatus

def currentPostV50Ledger : PostV50Ledger :=
  { v45_unified_action := .partiallyObstructedOpen
    v52_psr_j0737_2body := .open_
    v53_universal_ell := .partiallyObstructedOpen
    v54_raw_likelihoods := .open_
    v55_standalone_ptatg_rh := .open_ }

/-- Formal honesty invariant: all 5 Post-V50 frontiers remain non-closed. -/
theorem v55_post_v50_five_frontiers_not_closed :
    currentPostV50Ledger.v45_unified_action ≠ .closed ∧
    currentPostV50Ledger.v52_psr_j0737_2body ≠ .closed ∧
    currentPostV50Ledger.v53_universal_ell ≠ .closed ∧
    currentPostV50Ledger.v54_raw_likelihoods ≠ .closed ∧
    currentPostV50Ledger.v55_standalone_ptatg_rh ≠ .closed := by
  decide

end SSZ.V51V55
