import Mathlib

/-!
# BaselSpectralEnergy — Anti-Circular Spectral-Energy Proof of π = √(6 ζ(2))
Human research authors: Carmen Casu & Lino Philipp Casu (for Sven's equation).
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

**Strict anti-circularity:**
Unlike `ThetaZetaMellin.lean` (whose `s = 2` specialization invokes Mathlib's `riemannZeta_two`),
this module proves `π = √(6 · (ζ 2).re)` purely from:
1. Generic Hilbert-basis Parseval (`hilbertBasis_parseval`, matching `FactorialEnergy.lean`),
2. Total spectral energy `∫₀¹ (x - 1/2)² dx = 1/12` (elementary FTC),
3. Orthonormal Fourier projections on `[0, 1]` (zero constant & cosine modes, sine mode
   `c_n = -√2 / (2πn)`, energy `|c_n|² = 1 / (2π²n²)`),
4. `hasSum_sq_fourierCoeffOn` (Mathlib's Hilbert-basis Parseval on `fourierBasis`), and
5. The Dirichlet-series definition `zeta_eq_tsum_one_div_nat_cpow` at `s = 2` (`Re(2) > 1`).

**Transitive audit explicitly forbids:** `riemannZeta_two`, `hasSum_zeta_two`, `hasSum_zeta_nat`,
`hasSum_one_div_nat_pow_mul_two`, `bernoulli`, `ThetaZetaMellin`, `HybridB4`, `grh-compact`,
`RiemannHypothesis`, `sorryAx`, `native_decide`.
-/

open scoped BigOperators
open Real MeasureTheory intervalIntegral
set_option autoImplicit false

namespace CasuCasu.BaselSpectralEnergy

/-- Generic real Hilbert-basis Parseval identity (exact match to `FactorialEnergy.hilbertBasis_parseval`). -/
theorem hilbertBasis_parseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : HilbertBasis ℕ ℝ E) (x : E) :
    HasSum (fun k => (@inner ℝ E _ (B k) x) ^ 2) (@inner ℝ E _ x x) := by
  convert B.hasSum_inner_mul_inner x x using 1
  ext k
  rw [real_inner_comm x (B k), pow_two]

/-- Centered sawtooth profile `f(x) = x - 1/2` on `[0, 1]`. -/
noncomputable def sawtoothC (x : ℝ) : ℂ := ((x - 1 / 2 : ℝ) : ℂ)

/-- Total spectral energy: `∫₀¹ (x - 1/2)² dx = 1 / 12`. -/
theorem basel_total_energy :
    (∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2) = 1 / 12 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have h2 := (h1.pow 3).div_const 3
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

theorem basel_total_energy_norm_sq :
    (∫ x in (0 : ℝ)..1, ‖sawtoothC x‖ ^ 2) = 1 / 12 := by
  have heq : (fun x : ℝ => ‖sawtoothC x‖ ^ 2) = fun x : ℝ => (x - 1 / 2) ^ 2 := by
    funext x; unfold sawtoothC
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq, basel_total_energy]

/-- Cosine projection vanishes for every `n ≥ 1`: `√2 ∫₀¹ (x - 1/2) cos(2π n x) dx = 0`. -/
theorem basel_cosine_coeff {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * ∫ x in (0 : ℝ)..1, (x - 1 / 2) * Real.cos (2 * π * (n : ℝ) * x) = 0 := by
  set ω : ℝ := 2 * π * (n : ℝ)
  have hω_ne : ω ≠ 0 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) this
  let F : ℝ → ℝ := fun x => (x - 1 / 2) * Real.sin (ω * x) / ω + Real.cos (ω * x) / ω ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((x - 1 / 2) * Real.cos (ω * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have hs : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x := hlin.sin
    have hc : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x := hlin.cos
    convert ((h1.mul hs).div_const ω).add (hc.div_const (ω ^ 2)) using 1
    field_simp [hω_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hsin1 : Real.sin (ω * 1) = 0 := by
    dsimp only [ω]; rw [mul_one, show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  have hcos1 : Real.cos (ω * 1) = 1 := by
    dsimp only [ω]; rw [mul_one, show 2 * π * (n : ℝ) = (n : ℝ) * (2 * π) by ring]
    exact Real.cos_nat_mul_two_pi n
  rw [hsin1, hcos1, show ω * 0 = 0 by ring, Real.sin_zero, Real.cos_zero]
  simp

/-- Sine projection equals `-√2 / (2π n)` for every `n ≥ 1`:
`√2 ∫₀¹ (x - 1/2) sin(2π n x) dx = -√2 / (2π n)`. -/
theorem basel_sine_coeff {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * ∫ x in (0 : ℝ)..1, (x - 1 / 2) * Real.sin (2 * π * (n : ℝ) * x) =
    -Real.sqrt 2 / (2 * π * (n : ℝ)) := by
  set ω : ℝ := 2 * π * (n : ℝ)
  have hω_ne : ω ≠ 0 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) this
  let F : ℝ → ℝ := fun x => -(x - 1 / 2) * Real.cos (ω * x) / ω + Real.sin (ω * x) / ω ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((x - 1 / 2) * Real.sin (ω * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t - 1 / 2)) (-1) x := ((hasDerivAt_id x).sub_const (1 / 2)).neg
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have hs : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * x) * ω) x := hlin.sin
    have hc : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x := hlin.cos
    convert ((h1.mul hc).div_const ω).add (hs.div_const (ω ^ 2)) using 1
    field_simp [hω_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hsin1 : Real.sin (ω * 1) = 0 := by
    dsimp only [ω]; rw [mul_one, show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  have hcos1 : Real.cos (ω * 1) = 1 := by
    dsimp only [ω]; rw [mul_one, show 2 * π * (n : ℝ) = (n : ℝ) * (2 * π) by ring]
    exact Real.cos_nat_mul_two_pi n
  rw [hsin1, hcos1, show ω * 0 = 0 by ring, Real.sin_zero, Real.cos_zero]
  dsimp only [ω]; field_simp [hω_ne]; ring

/-- Energy of the `n`-th orthonormal sine mode: `|c_n|² = 1 / (2 π² n²)`. -/
theorem basel_sine_mode_energy {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, (x - 1 / 2) * Real.sin (2 * π * (n : ℝ) * x)) ^ 2 =
    1 / (2 * π ^ 2 * (n : ℝ) ^ 2) := by
  rw [basel_sine_coeff hn, div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hpi, hn']

/-- Constant complex Fourier mode vanishes: `fourierCoeffOn 0..1 sawtoothC 0 = 0`. -/
theorem basel_fourierCoeffOn_zero :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, sawtoothC]
  have h1 : (∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ)) =
      (((∫ x in (0 : ℝ)..1, (x - 1 / 2)) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
  rw [h1]
  have h0 : (∫ x in (0 : ℝ)..1, (x - 1 / 2)) = 0 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := by
      intro x _
      have hd1 := (((hasDerivAt_id x).sub_const (1 / 2)).pow 2).div_const 2
      refine hd1.congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [h0, Complex.ofReal_zero]

/-- Nonzero complex Fourier mode: `fourierCoeffOn 0..1 sawtoothC n = -1 / (2π i n)` for `n ≠ 0`. -/
theorem basel_fourierCoeffOn_ne_zero {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC n =
    1 / (-2 * ↑π * Complex.I * (n : ℂ)) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, sawtoothC]
  set α : ℂ := -2 * ↑π * Complex.I * (n : ℂ)
  have hα_ne : α ≠ 0 := by
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hn_ne
  trans ∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp (α * (x : ℂ))
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [smul_eq_mul, fourier_coe_apply, mul_comm]
    congr 2; dsimp only [α]; push_cast; ring
  let F : ℝ → ℂ := fun x => ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp (α * (x : ℂ)) / α - Complex.exp (α * (x : ℂ)) / α ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((x - 1 / 2 : ℝ) : ℂ) * Complex.exp (α * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const (1 / 2)).ofReal_comp
      simpa using this
    have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
    have he := hlin.cexp
    convert ((h1.mul he).div_const α).sub (he.div_const (α ^ 2)) using 1
    field_simp [hα_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
    dsimp only [α]
    rw [mul_one, show -2 * ↑π * Complex.I * (n : ℂ) = ((-n : ℤ) : ℂ) * (2 * ↑π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  rw [Complex.ofReal_one, Complex.ofReal_zero, hexp1, mul_zero, Complex.exp_zero]
  have : ((1 - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have h0 : ((0 - 1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  rw [this, h0]; field_simp [hα_ne]; ring

theorem basel_fourierCoeffOn_norm_sq {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC n‖ ^ 2 =
    1 / (4 * π ^ 2 * (n : ℝ) ^ 2) := by
  rw [basel_fourierCoeffOn_ne_zero hn, norm_div, norm_one]
  have hden : ‖(-2 * ↑π * Complex.I * (n : ℂ))‖ = 2 * π * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hden, one_div_pow, mul_pow, mul_pow, sq_abs]; ring

/-- Parseval applied to `sawtoothC`: `HasSum (fun n : ℕ => 1 / (2 π² (n+1)²)) (1 / 12)`. -/
theorem basel_hasSum_sine_energy :
    HasSum (fun n : ℕ => 1 / (2 * π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) (1 / 12) := by
  have hL2 : MemLp sawtoothC 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by unfold sawtoothC; fun_prop)) (1 / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold sawtoothC; rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hP := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hL2
  rw [basel_total_energy_norm_sq] at hP
  simp only [sub_zero, inv_one, one_smul] at hP
  -- Pair +k and -k over ℤ \ {0}
  have hS : Summable (fun i : ℤ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC i‖ ^ 2) := hP.summable
  have h1 : HasSum (fun n : ℕ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC ((n + 1 : ℕ) : ℤ)‖ ^ 2)
      (∑' n : ℕ, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC ((n + 1 : ℕ) : ℤ)‖ ^ 2) :=
    (hS.comp_injective fun a b h => by omega).hasSum
  have h2 : HasSum (fun n : ℕ => ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (-((n + 1 : ℕ) : ℤ))‖ ^ 2)
      (∑' n : ℕ, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (-((n + 1 : ℕ) : ℤ))‖ ^ 2) :=
    (hS.comp_injective fun a b h => by omega).hasSum
  have hpos_sum : HasSum (fun n : ℕ =>
      ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC ((n + 1 : ℕ) : ℤ)‖ ^ 2 +
      ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (-((n + 1 : ℕ) : ℤ))‖ ^ 2) (1 / 12) := by
    have htot := h1.add h2
    have heq_pos : (∑' n : ℕ+, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (n : ℤ)‖ ^ 2) =
        ∑' n : ℕ, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      rfl
    have heq_neg : (∑' n : ℕ+, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (-(n : ℤ))‖ ^ 2) =
        ∑' n : ℕ, ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) sawtoothC (-((n + 1 : ℕ) : ℤ))‖ ^ 2 := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      rfl
    have ht := hP.tsum_eq
    rw [tsum_int_eq_zero_add_tsum_pnat hS, basel_fourierCoeffOn_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_add, heq_pos, heq_neg] at ht
    rwa [ht] at htot
  refine hpos_sum.congr_fun fun n => ?_
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hne_neg : (-((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  rw [basel_fourierCoeffOn_norm_sq hne, basel_fourierCoeffOn_norm_sq hne_neg]
  push_cast; field_simp [Real.pi_ne_zero]; ring

/-- Basel identity derived purely from spectral energy (ZERO `hasSum_zeta_two`, ZERO `riemannZeta_two`):
`HasSum (fun n : ℕ => 1 / (n : ℝ)²) (π² / 6)`. -/
theorem basel_hasSum_inv_sq :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h1 := basel_hasSum_sine_energy.mul_left (2 * π ^ 2)
  rw [show 2 * π ^ 2 * (1 / 12) = π ^ 2 / 6 by ring] at h1
  have h2 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    refine h1.congr_fun fun n => ?_
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hpi, hn']
  rw [← hasSum_nat_add_iff' 1]
  simpa using h2

/-- `ζ(2) = π² / 6` proved purely from the Dirichlet-series definition + spectral energy. -/
theorem basel_zeta_two : riemannZeta (2 : ℂ) = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
  have hC : HasSum (fun n : ℕ => ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ)) ((π ^ 2 / 6 : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr basel_hasSum_inv_sq
  have hcongr : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (2 : ℂ)) = fun n : ℕ => ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    funext n
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  rw [hcongr]
  exact hC.tsum_eq

/-- **Sven's equation (anti-circular spectral-energy proof):** `π = √(6 · (ζ 2).re)`. -/
theorem basel_pi_eq_sqrt_six_zeta_two :
    π = Real.sqrt (6 * (riemannZeta (2 : ℂ)).re) := by
  rw [basel_zeta_two, Complex.ofReal_re]
  rw [show 6 * (π ^ 2 / 6) = π ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]

/-- Exact normalized energy share of the `n`-th sine mode (`n ≥ 1`): `6 / (π² n²)`, summing to `1`. -/
theorem basel_hasSum_energy_shares :
    HasSum (fun n : ℕ => 6 / (π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) 1 := by
  have h1 := basel_hasSum_sine_energy.mul_left (12 : ℝ)
  rw [show (12 : ℝ) * (1 / 12) = 1 by norm_num] at h1
  refine h1.congr_fun fun n => ?_
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hpi, hn']; ring

end CasuCasu.BaselSpectralEnergy
