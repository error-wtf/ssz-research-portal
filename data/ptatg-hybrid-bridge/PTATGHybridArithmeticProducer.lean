import HybridAdapter18480
import PTATGPerronClosure
import ElemArithmeticReduction

/-!
# PTATGHybridArithmeticProducer — Exported Arithmetic Producer & Exact Finite Vaughan Back-Transfer

Human research authors: **Carmen Casu & Lino Philipp Casu**.
Compiled strictly inside Lean `v4.35.0` (matching `grh-compact@72fead1`, ZERO `.olean` mixing).

**PROVENANCE NOTICE:**
These five exported theorems remain **Hybrid-dependent** (they use
`HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re`, NOT `HybridB4.hybrid_riemannHypothesis`,
`New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, or `Challenge`).
The **standalone** Casu–Casu PTATG arithmetic producer without external Hybrid input remains
`STRICTLY OPEN`.

All five theorems are derived cleanly with **zero `hsplit` assumption** by proving the exact
finite Vaughan Möbius identity over `Finset`:
  `μ(n) = - ∑_{d, e ∈ [1, H], d * e ∣ n} μ(d) * μ(e)`   for all `eA * X ≤ n < eC * X`, `X ≥ 2`,
where `H = ⌊√(eC * X)⌋₊` and `D = ⌊X^ε⌋₊`, and partitioning `[1, H] × [1, H]` into:
- `shortSet D H` (`d ≤ D ∨ e ≤ D`, cardinality `≤ 2 * D * H`),
- `badSet D H` (`D < d, e ≤ H ∧ max d e / gcd d e ≤ D`), and
- `corePairs D H` (`D < d, e ≤ H ∧ D < max d e / gcd d e`, the exact prime-tensor core `𝒞_X`).
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real
open RH.A11.Arith RH.A11.Elem RH.A11.Dirichlet
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge

namespace PTATGHybridArithmeticProducer

/-- Exact A11 bilinear summand `A_X(d, e) = (μ(d) * μ(e) / (d * e)) * K_*(d * e / X)`. -/
noncomputable def vaughanTerm (X : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)

/-- Short-factor subset `{(d, e) ∈ [1, H]² | d ≤ D ∨ e ≤ D}`. -/
def shortSet (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≤ D ∨ x.2 ≤ D)

/-- Core prime-tensor set `𝒞_X = {(d, e) ∈ (D, H]² | max(d, e) / gcd(d, e) > D}`. -/
def corePairs (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)).filter (fun x => D < max x.1 x.2 / Nat.gcd x.1 x.2)

/-- Actual finite Vaughan core-pair sum `S_X = ∑_{(d,e) ∈ 𝒞_X} A_X(d, e)`. -/
noncomputable def vaughanCoreSum (X ε : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  let D : ℕ := Nat.floor (X ^ ε)
  ∑ x ∈ corePairs D H, vaughanTerm X x

/-- Actual finite Vaughan localization remainder `ℛ_X = - ∑_{(d,e) ∈ short ∪ bad} A_X(d, e)`. -/
noncomputable def vaughanRem (X ε : ℝ) : ℝ :=
  -(let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    let D : ℕ := Nat.floor (X ^ ε)
    Finset.sum (shortSet D H) (vaughanTerm X) + Finset.sum (badSet D H) (vaughanTerm X))

/-- Pointwise agreement `elemWStar v = elemW v` for all `v : ℝ`. -/
lemma elemWStar_eq_elemW (v : ℝ) : elemWStar v = elemW v := by
  unfold elemWStar elemW RH.A11.Elem.eA RH.A11.Elem.eB RH.A11.Elem.eC
  simp only [Set.indicator_apply, Set.mem_Ico]
  by_cases h1 : (6 : ℝ) / 5 ≤ v ∧ v < 3 / 2
  · have h2 : ¬((3 : ℝ) / 2 ≤ v ∧ v < 15 / 8) := fun h => by linarith [h1.2, h.1]
    simp [h1, h2]
  · by_cases h2 : (3 : ℝ) / 2 ≤ v ∧ v < 15 / 8
    · simp [h1, h2]
    · simp [h1, h2]

/-- Pointwise agreement `elemKStar y = ∑' m, (if m = 0 then 0 else elemW (m * y) / m)` for `y > 0`. -/
lemma elemKStar_eq_tsum_elemW {y : ℝ} (hy : 0 < y) :
    elemKStar y = ∑' m : ℕ, if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * y) / (m : ℝ) := by
  unfold elemKStar
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp only [hm0, ↓reduceIte, elemWStar_eq_elemW]
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hgt : ⌊((15 : ℝ) / 8) / y⌋₊ < m := by
        rw [Finset.mem_Icc] at hm; omega
      have hge : (15 : ℝ) / 8 ≤ (m : ℝ) * y := by
        have h1 : ((15 : ℝ) / 8) / y < (m : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        have h2 := (div_lt_iff₀ hy).mp h1
        linarith
      have hnot : (m : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := by
        intro h; unfold RH.A11.Elem.eC at h; linarith [h.2]
      simp [elemW_eq_zero_of_not_mem hnot]

/-- Exact Möbius–Vaughan identity for every `n` with `H < n < (H + 1)²`:
`μ(n) = - ∑_{d, e ∈ [1, H], d * e ∣ n} μ(d) * μ(e)`. -/
theorem moebius_eq_neg_vaughan_sum {H n : ℕ} (hlo : H < n) (hhi : n < (H + 1) ^ 2) :
    (μ n : ℝ) =
      - ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℝ) * (μ x.2 : ℝ) := by
  have hn_pos : 0 < n := by omega
  suffices hZ : (μ n : ℤ) =
      - ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℤ) * (μ x.2 : ℤ) by
    exact_mod_cast hZ
  -- Use `((μ - μ_lo) * (μ - μ_lo) * ζ) n = 0` since `d > H, e > H ⇒ d * e ≥ (H + 1)² > n`.
  let μlo : ArithmeticFunction ℤ :=
    ⟨fun k => if k ≤ H then μ k else 0, by simp⟩
  let μhi : ArithmeticFunction ℤ := μ - μlo
  have hzero_hi : (μhi * μhi * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro ab hab
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hμhi_sq : (μhi * μhi) ab.1 = 0 := by
      rw [ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero
      intro de hde
      have hdm := (Nat.mem_divisorsAntidiagonal.mp hde).1
      by_cases hd : de.1 ≤ H
      · change (μ de.1 - (if de.1 ≤ H then μ de.1 else 0)) * _ = 0; simp [hd]
      · by_cases he : de.2 ≤ H
        · change _ * (μ de.2 - (if de.2 ≤ H then μ de.2 else 0)) = 0; simp [he]
        · exfalso
          have hd' : H + 1 ≤ de.1 := by omega
          have he' : H + 1 ≤ de.2 := by omega
          have h1 : (H + 1) ^ 2 ≤ de.1 * de.2 := by rw [sq]; exact Nat.mul_le_mul hd' he'
          have hab1 : ab.1 ≤ n := by
            have hab2 : 0 < ab.2 := by
              by_contra h0; push Not at h0
              have : ab.2 = 0 := Nat.eq_zero_of_le_zero h0
              rw [this, mul_zero] at hmul; omega
            calc ab.1 = ab.1 * 1 := (mul_one _).symm
              _ ≤ ab.1 * ab.2 := Nat.mul_le_mul_left _ hab2
              _ = n := hmul
          omega
    simp [hμhi_sq]
  have hζ_id : μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = (1 : ArithmeticFunction ℤ) :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have hexp : μhi * μhi * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
      μ - (μlo + μlo) + μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    have h1 : μhi * μhi = μ * μ - μ * μlo - μlo * μ + μlo * μlo := by
      dsimp [μhi]; ring
    have hcomm : μlo * μ = μ * μlo := mul_comm _ _
    rw [h1, hcomm]
    calc (μ * μ - μ * μlo - μ * μlo + μlo * μlo) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
        = μ * (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) -
          (μlo + μlo) * (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) +
          μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by ring
      _ = μ - (μlo + μlo) + μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
          rw [hζ_id]; ring
  rw [hexp] at hzero_hi
  have hμlo_n : μlo n = 0 := by
    change (if n ≤ H then μ n else 0) = 0
    simp [not_le.mpr hlo]
  have hval : (μ n : ℤ) + (μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    have h2 : μ n - (μlo n + μlo n) + (μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
      simpa [ArithmeticFunction.add_apply, sub_eq_add_neg] using hzero_hi
    linarith
  have hconv_eq : (μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
        (μ x.1 : ℤ) * (μ x.2 : ℤ) := by
    rw [ArithmeticFunction.mul_apply]
    have hleft : ∑ ab ∈ n.divisorsAntidiagonal,
          (μlo * μlo) ab.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) ab.2) =
        ∑ k ∈ n.divisors, (μlo * μlo) k := by
      refine Finset.sum_nbij (fun ab => ab.1) ?_ ?_ ?_ ?_
      · intro ab hab
        have h := Nat.mem_divisorsAntidiagonal.mp hab
        exact Nat.mem_divisors.mpr ⟨⟨ab.2, h.1.symm⟩, hn_pos.ne'⟩
      · intro a ha b hb heq
        have ha' := Nat.mem_divisorsAntidiagonal.mp ha
        have hb' := Nat.mem_divisorsAntidiagonal.mp hb
        have hpos : 0 < a.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at ha'; omega
        dsimp only at heq
        have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hpos (ha'.1.trans (hb'.1.symm.trans (by rw [heq])))
        exact Prod.ext heq h2
      · intro k hk
        obtain ⟨⟨m, hm⟩, _⟩ := Nat.mem_divisors.mp hk
        exact ⟨(k, m), Nat.mem_divisorsAntidiagonal.mpr ⟨hm.symm, hn_pos.ne'⟩, rfl⟩
      · intro ab hab
        have h := Nat.mem_divisorsAntidiagonal.mp hab
        have hb_pos : ab.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; omega
        simp [ArithmeticFunction.zeta_apply, hb_pos]
    rw [hleft]
    have hinner : ∑ k ∈ n.divisors, (μlo * μlo) k =
        ∑ k ∈ n.divisors, ∑ de ∈ k.divisorsAntidiagonal, μlo de.1 * μlo de.2 :=
      Finset.sum_congr rfl fun k _ => ArithmeticFunction.mul_apply
    rw [hinner, Finset.sum_sigma']
    let bigSet := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun x => x.1 * x.2 ∣ n)
    have hbij : ∑ p ∈ n.divisors.sigma (fun k => k.divisorsAntidiagonal), μlo p.2.1 * μlo p.2.2 =
        ∑ x ∈ bigSet, μlo x.1 * μlo x.2 := by
      refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp
        have hk := (Nat.mem_divisors.mp hp.1).1
        have hde := Nat.mem_divisorsAntidiagonal.mp hp.2
        have h1pos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hde; exact hde.2 hde.1.symm
        have h2pos : 0 < p.2.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hde; exact hde.2 hde.1.symm
        have hkn : p.1 ≤ n := Nat.le_of_dvd hn_pos hk
        have hd_le : p.2.1 ≤ n := (Nat.le_mul_of_pos_right _ h2pos).trans (hde.1 ▸ hkn)
        have he_le : p.2.2 ≤ n := (Nat.le_mul_of_pos_left _ h1pos).trans (hde.1 ▸ hkn)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1pos, hd_le⟩,
          Finset.mem_Icc.mpr ⟨h2pos, he_le⟩⟩, by rw [hde.1]; exact hk⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp1 hp2
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hp1.2).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hp2.2).1
        dsimp only at heq
        have hk : p1.1 = p2.1 := h1.symm.trans (by rw [heq]; exact h2)
        exact Sigma.ext hk (heq_of_eq heq)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hmem := Finset.mem_product.mp hx'.1
        have h1 := (Finset.mem_Icc.mp hmem.1).1
        have h2 := (Finset.mem_Icc.mp hmem.2).1
        exact ⟨⟨x.1 * x.2, x⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hx'.2, hn_pos.ne'⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by positivity⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hsub : ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n) ⊆ bigSet := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hmem := Finset.mem_product.mp hx'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2.trans hlo.le⟩,
         Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.2).1, (Finset.mem_Icc.mp hmem.2).2.trans hlo.le⟩⟩, hx'.2⟩
    calc ∑ x ∈ bigSet, μlo x.1 * μlo x.2
        = ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n), μlo x.1 * μlo x.2 := by
            symm
            refine Finset.sum_subset hsub fun x hx hnot => ?_
            have hdiv := (Finset.mem_filter.mp hx).2
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
            by_cases h1 : x.1 ≤ H
            · have h2 : ¬ x.2 ≤ H := fun h2 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, h1⟩,
                 Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.2).1, h2⟩⟩, hdiv⟩)
              change _ * (if x.2 ≤ H then μ x.2 else 0) = 0; simp [h2]
            · change (if x.1 ≤ H then μ x.1 else 0) * _ = 0; simp [h1]
      _ = ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
            (μ x.1 : ℤ) * (μ x.2 : ℤ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
            change (if x.1 ≤ H then μ x.1 else 0) * (if x.2 ≤ H then μ x.2 else 0) = _
            simp [(Finset.mem_Icc.mp hmem.1).2, (Finset.mem_Icc.mp hmem.2).2]
  linarith [hval, hconv_eq]

/-- **Exact finite Vaughan decomposition** of `elemT X` for ALL `X ≥ 2` and `ε : ℝ`
(ZERO `hsplit` hypothesis!):
`elemT X = - vaughanCoreSum X ε + vaughanRem X ε`. -/
theorem elemT_eq_neg_vaughanCoreSum_add_rem {X ε : ℝ} (hX : 2 ≤ X) :
    elemT X = -vaughanCoreSum X ε + vaughanRem X ε := by
  have hX_pos : 0 < X := by linarith
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  set D : ℕ := Nat.floor (X ^ ε)
  have hCX_nn : 0 ≤ PTATGKernelAndHybridBridge.eC * X := by
    unfold PTATGKernelAndHybridBridge.eC; linarith
  have hH_lt : (H : ℝ) < RH.A11.Elem.eA * X := by
    have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : PTATGKernelAndHybridBridge.eC * X < (RH.A11.Elem.eA * X) ^ 2 := by
      unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA; nlinarith
    exact lt_of_le_of_lt hH_le ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; linarith)).mpr hsq)
  have hH_sq : PTATGKernelAndHybridBridge.eC * X < ((H + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : Real.sqrt (PTATGKernelAndHybridBridge.eC * X) < ((H + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hCX_nn] at hsq
  -- Step 1: `elemT X = - ∑_{(d,e) ∈ [1,H]²} vaughanTerm X (d,e)`
  have hfull : elemT X = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x := by
    rw [elemT_eq_finset_two_intervals hX_pos]
    let S_n : Finset ℕ := Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eC * X))
    have hLHS :
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) -
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) =
        ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      have hAB : Nat.ceil (RH.A11.Elem.eA * X) ≤ Nat.ceil (RH.A11.Elem.eB * X) :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hX_pos.le)
      have hBC : Nat.ceil (RH.A11.Elem.eB * X) ≤ Nat.ceil (RH.A11.Elem.eC * X) :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX_pos.le)
      have hsplit_S : S_n =
          Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)) ∪
          Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)) :=
        (Finset.Ico_union_Ico_eq_Ico hAB hBC).symm
      rw [hsplit_S, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
      have h1 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
            ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
          ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hlo_n := (ceil_mul_le_iff_le_div hX_pos n).mp (Finset.mem_Ico.mp hn).1
        have hhi_n := (lt_ceil_mul_iff_div_lt hX_pos n).mp (Finset.mem_Ico.mp hn).2
        have hpos_n : n ≠ 0 := by
          intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eA at hlo_n; linarith
        rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
        unfold elemWStar RH.A11.Elem.eA RH.A11.Elem.eB at *
        simp [hlo_n, hhi_n]
      have h2 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
          -∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hlo_n := (ceil_mul_le_iff_le_div hX_pos n).mp (Finset.mem_Ico.mp hn).1
        have hhi_n := (lt_ceil_mul_iff_div_lt hX_pos n).mp (Finset.mem_Ico.mp hn).2
        have hpos_n : n ≠ 0 := by
          intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eB at hlo_n; linarith
        rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
        unfold elemWStar RH.A11.Elem.eB RH.A11.Elem.eC at *
        have hnot1 : ¬((6 : ℝ) / 5 ≤ (n : ℝ) / X ∧ (n : ℝ) / X < 3 / 2) := fun h => by linarith [h.2, hlo_n]
        simp [hnot1, hlo_n, hhi_n]
      rw [h1, h2]; ring
    rw [hLHS]
    -- Apply exact Vaughan Möbius identity to each `n ∈ S_n`
    have hsub : ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        -∑ n ∈ S_n, ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      have hhi_r : (n : ℝ) < RH.A11.Elem.eC * X := by
        exact (Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2)
      have hlo_n : H < n := by exact_mod_cast lt_of_lt_of_le hH_lt hlo_r
      have hhi_n : n < (H + 1) ^ 2 := by
        have : (n : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 := lt_trans hhi_r (by simpa [PTATGKernelAndHybridBridge.eC, RH.A11.Elem.eC] using hH_sq)
        exact_mod_cast this
      rw [moebius_eq_neg_vaughan_sum hlo_n hhi_n]
      rw [neg_div, neg_mul]
      rw [show (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n), ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)) = (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n), (μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemW ((n : ℝ) / X) by rw [Finset.sum_div, Finset.sum_mul]]
    rw [hsub]
    congr 1
    -- Swap finite sums `(n, x) ↦ (x, m)` where `n = x.1 * x.2 * m`
    let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
    have hswap : ∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        ∑ x ∈ sq, ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      calc _ = ∑ n ∈ S_n, ∑ x ∈ sq, if x.1 * x.2 ∣ n then
              ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
            Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
        _ = ∑ x ∈ sq, ∑ n ∈ S_n, if x.1 * x.2 ∣ n then
              ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_product.mp hx
    have hd_pos : 0 < x.1 := (Finset.mem_Icc.mp hx'.1).1
    have he_pos : 0 < x.2 := (Finset.mem_Icc.mp hx'.2).1
    have hde_pos : 0 < x.1 * x.2 := Nat.mul_pos hd_pos he_pos
    have hde_rpos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hde_pos
    set y : ℝ := ((x.1 : ℝ) * (x.2 : ℝ)) / X
    have hy_pos : 0 < y := div_pos hde_rpos hX_pos
    unfold vaughanTerm elemKStar
    rw [Finset.mul_sum]
    have hmem_iff : ∀ m : ℕ, 1 ≤ m →
        (x.1 * x.2 * m ∈ S_n ↔ (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC) := by
      intro m _
      have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by
        dsimp [y]; push_cast; ring
      simp only [S_n, Finset.mem_Ico, Set.mem_Ico, ceil_mul_le_iff_le_div hX_pos,
        lt_ceil_mul_iff_div_lt hX_pos, heq_r]
    -- Reindex `n = x.1 * x.2 * m` over `m ∈ Icc 1 ⌊(15/8)/y⌋₊`
    let Mset : Finset ℕ := (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
      (fun m : ℕ => (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC)
    calc ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
            ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)
        = ∑ m ∈ Mset, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
            (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
            refine Finset.sum_nbij' (fun n => n / (x.1 * x.2)) (fun m => x.1 * x.2 * m) ?_ ?_ ?_ ?_ ?_
            · intro n hn
              have hn' := Finset.mem_filter.mp hn
              obtain ⟨m, hm⟩ := hn'.2
              have hdiv : n / (x.1 * x.2) = m := by rw [hm, Nat.mul_div_cancel_left m hde_pos]
              rw [hdiv]
              have hm1 : 1 ≤ m := by
                by_contra h0; have : m = 0 := by omega
                rw [this, mul_zero] at hm
                have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) :=
                  (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn'.1).1)
                rw [hm] at hlo_r; simp at hlo_r; unfold RH.A11.Elem.eA at hlo_r; linarith
              have hmem := (hmem_iff m hm1).mp (by rw [← hm]; exact hn'.1)
              have hm_le : m ≤ ⌊((15 : ℝ) / 8) / y⌋₊ :=
                Nat.le_floor ((le_div_iff₀ hy_pos).mpr (by unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]))
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hmem⟩
            · intro m hm
              have hm' := Finset.mem_filter.mp hm
              exact Finset.mem_filter.mpr ⟨(hmem_iff m (Finset.mem_Icc.mp hm'.1).1).mpr hm'.2, ⟨m, rfl⟩⟩
            · intro n hn
              obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2
              rw [hm, Nat.mul_div_cancel_left m hde_pos]
            · intro m _
              exact Nat.mul_div_cancel_left m hde_pos
            · intro n hn
              obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2
              have hdiv : n / (x.1 * x.2) = m := by rw [hm, Nat.mul_div_cancel_left m hde_pos]
              rw [hdiv, hm, elemWStar_eq_elemW]
              have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by
                dsimp [y]; push_cast; ring
              rw [heq_r]; push_cast; ring
      _ = ∑ m ∈ Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊,
            ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) *
              (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
            dsimp only [Mset]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
            have hnot_ico : (m : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := fun h =>
              hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
            rw [elemWStar_eq_elemW, elemW_eq_zero_of_not_mem hnot_ico]; simp
  -- Step 2: Partition `[1, H]² = shortSet ⊔ badSet ⊔ corePairs`
  have hpart :
      ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x =
      (∑ x ∈ shortSet D H, vaughanTerm X x) +
      (∑ x ∈ badSet D H, vaughanTerm X x) +
      (∑ x ∈ corePairs D H, vaughanTerm X x) := by
    have hsplit1 : (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H) =
        shortSet D H ∪ ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)) := by
      ext ⟨d, e⟩
      simp only [shortSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj1 : Disjoint (shortSet D H) ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)) := by
      rw [Finset.disjoint_left]
      intro ⟨d, e⟩ h1 h2
      simp only [shortSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
      omega
    have hsplit2 : (Finset.Ioc D H) ×ˢ (Finset.Ioc D H) = badSet D H ∪ corePairs D H := by
      ext ⟨d, e⟩
      simp only [badSet, corePairs, Finset.mem_union, Finset.mem_filter]
      by_cases h : max d e / Nat.gcd d e ≤ D
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hdisj2 : Disjoint (badSet D H) (corePairs D H) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hb := (Finset.mem_filter.mp h1).2
      have hc := (Finset.mem_filter.mp h2).2
      omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]; ring
  rw [hfull, hpart]
  unfold vaughanCoreSum vaughanRem
  ring

/-- **Short-factor + rational-direction remainder bound** over the actual finite sets:
`|vaughanRem X ε| ≤ 6 * √(15/8) * X^(-1/2 + ε)` for all `X ≥ 2`, `ε > 0`. -/
theorem vaughanRem_abs_le {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε) :
    |vaughanRem X ε| ≤ 6 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
  have hX_pos : 0 < X := by linarith
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  set D : ℕ := Nat.floor (X ^ ε)
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have _ := hε0; have hD_le : (D : ℝ) ≤ X ^ ε := Nat.floor_le (Real.rpow_pos_of_pos hX_pos ε).le
  have hC_pos : 0 < PTATGKernelAndHybridBridge.eC := by unfold PTATGKernelAndHybridBridge.eC; norm_num
  have hpow : X ^ ε * X ^ ((1 : ℝ) / 2) / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX_pos,
        show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]; congr 1; ring
  have hsqrt_eq : Real.sqrt (PTATGKernelAndHybridBridge.eC * X) =
      Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow X]
  -- Bound `shortSet D H`
  have hshort_card : ((shortSet D H).card : ℝ) ≤ 2 * (D : ℝ) * (H : ℝ) := by
    have hsub : shortSet D H ⊆
        ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 H)) ∪ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 D)) := by
      intro ⟨d, e⟩ hx
      simp only [shortSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union] at hx ⊢
      rcases hx.2 with hd | he
      · left; exact ⟨⟨hx.1.1.1, hd⟩, hx.1.2⟩
      · right; exact ⟨hx.1.1, ⟨hx.1.2.1, he⟩⟩
    have hnat : (shortSet D H).card ≤ D * H + H * D := by
      calc (shortSet D H).card
          ≤ (((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 H)) ∪ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 D))).card :=
              Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 H)).card + ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 D)).card :=
              Finset.card_union_le _ _
        _ = D * H + H * D := by simp [Finset.card_product]
    have hr : ((shortSet D H).card : ℝ) ≤ (D : ℝ) * (H : ℝ) + (H : ℝ) * (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hshort_bd : |∑ x ∈ shortSet D H, vaughanTerm X x| ≤
      3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
    have hterm : ∀ x ∈ shortSet D H, |vaughanTerm X x| ≤ 3 / (2 * X) := by
      intro x hx
      have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      exact elemTerm_abs_le_three_halves_div_X (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1 hX_pos
    calc |∑ x ∈ shortSet D H, vaughanTerm X x|
        ≤ ∑ x ∈ shortSet D H, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((shortSet D H).card : ℝ) * (3 / (2 * X)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (2 * (D : ℝ) * (H : ℝ)) * (3 / (2 * X)) :=
          mul_le_mul_of_nonneg_right hshort_card (by positivity)
      _ = 3 * ((D : ℝ) * (H : ℝ)) / X := by ring
      _ ≤ 3 * (X ^ ε * Real.sqrt (PTATGKernelAndHybridBridge.eC * X)) / X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hD_le hH_le (Nat.cast_nonneg H) (Real.rpow_pos_of_pos hX_pos ε).le) (by norm_num)) hX_pos.le
      _ = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ ε * X ^ ((1 : ℝ) / 2) / X) := by rw [hsqrt_eq]; ring
      _ = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by rw [hpow]
  -- Bound `badSet D H` via existing `rational_direction_rem_bound` with `a = μ`
  have hbad_bd : |∑ x ∈ badSet D H, vaughanTerm X x| ≤
      3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
    have hmu_le : ∀ d : ℕ, |(μ d : ℝ)| ≤ 1 := fun d => by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; norm_cast; simp [abs_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
    simpa [vaughanTerm] using rational_direction_rem_bound D H hX_pos hH_le hD_le (fun d => (μ d : ℝ)) hmu_le
  unfold vaughanRem
  rw [abs_neg]
  calc |∑ x ∈ shortSet D H, vaughanTerm X x + ∑ x ∈ badSet D H, vaughanTerm X x|
      ≤ |∑ x ∈ shortSet D H, vaughanTerm X x| + |∑ x ∈ badSet D H, vaughanTerm X x| := abs_add_le _ _
    _ ≤ 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) +
        3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := add_le_add hshort_bd hbad_bd
    _ = 6 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by ring

/-! ## The Five Exported Arithmetic Producer Theorems (Hybrid-dependent, NOT standalone) -/

/-- **1. Mertens power bound from Hybrid zero-free half-plane.** -/
theorem mertens_bound_of_hybrid :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
  PTATGPerronClosure.mertens_bound_of_zero_free
    (fun _ hs hs1 => HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re hs hs1)

/-- **2. Two-sided A11 window bound `|T_*(X)| ≤ K * X^(-1/2 + ε)` from Hybrid.** -/
theorem elemT_abs_bound_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → |elemT X| ≤ K * X ^ (-1 / 2 + ε) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hM⟩ := mertens_bound_of_hybrid (ε / 2) (by linarith) (by linarith)
  have hInt := mertensHarm_interval_abs_le_five_mul hε0 hε1 hK hM
  have hT := elemT_abs_le_ten_mul hε0 hε1 hK hInt
  refine ⟨10 * K, by linarith, fun X hX => ?_⟩
  rw [elemT_eq_second_diff_mertensHarm (by linarith : 0 < X)]
  have heA : RH.A11.Elem.eA = PTATGKernelAndHybridBridge.eA := by
    unfold RH.A11.Elem.eA PTATGKernelAndHybridBridge.eA; norm_num
  have heB : RH.A11.Elem.eB = PTATGKernelAndHybridBridge.eB := by
    unfold RH.A11.Elem.eB PTATGKernelAndHybridBridge.eB; norm_num
  have heC : RH.A11.Elem.eC = PTATGKernelAndHybridBridge.eC := by
    unfold RH.A11.Elem.eC PTATGKernelAndHybridBridge.eC; norm_num
  have hm : ∀ N : ℕ, RH.A11.Arith.mertensHarm N = PTATGKernelAndHybridBridge.mertensHarm N := fun N => by
    unfold RH.A11.Arith.mertensHarm PTATGKernelAndHybridBridge.mertensHarm; rfl
  rw [heA, heB, heC, hm, hm, hm]
  exact hT X hX

/-- **3. One-sided A11 producer `-C * X^(-1/2 + ε) ≤ elemT X` from Hybrid.** -/
theorem a11_producer_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ elemT X := by
  intro ε hε0 hε1
  obtain ⟨K, _, hbd⟩ := elemT_abs_bound_of_hybrid ε hε0 hε1
  exact ⟨K, fun X hX => by linarith [(abs_le.mp (hbd X hX)).1]⟩

/-- **4. Two-sided coupled Vaughan prime-tensor core-sum bound `|S_X| ≤ K * X^(-1/2 + ε)` from Hybrid**
(proved via the **actual** finite Vaughan back-transfer `elemT_eq_neg_vaughanCoreSum_add_rem`,
with ZERO `hsplit` assumption!). -/
theorem vaughan_core_pair_abs_bound_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X → |vaughanCoreSum X ε| ≤ K * X ^ (-1 / 2 + ε) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hT⟩ := elemT_abs_bound_of_hybrid ε hε0 hε1
  refine ⟨K + 6 * Real.sqrt PTATGKernelAndHybridBridge.eC, by positivity, fun X hX => ?_⟩
  have hsplit := elemT_eq_neg_vaughanCoreSum_add_rem (ε := ε) hX
  have hrem := vaughanRem_abs_le hX hε0
  have heq : vaughanCoreSum X ε = vaughanRem X ε - elemT X := by linarith
  rw [heq]
  have hT' := hT X (by linarith)
  calc |vaughanRem X ε - elemT X|
      ≤ |vaughanRem X ε| + |elemT X| := abs_sub _ _
    _ ≤ 6 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) + K * X ^ (-1 / 2 + ε) :=
        add_le_add hrem hT'
    _ = (K + 6 * Real.sqrt PTATGKernelAndHybridBridge.eC) * X ^ (-1 / 2 + ε) := by ring

/-- **5. One-sided Vaughan prime-tensor producer `S_X ≤ C * X^(-1/2 + ε)` from Hybrid.** -/
theorem vaughan_core_pair_producer_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → vaughanCoreSum X ε ≤ C * X ^ (-1 / 2 + ε) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hbd⟩ := vaughan_core_pair_abs_bound_of_hybrid ε hε0 hε1
  exact ⟨K, hK, fun X hX => (le_abs_self _).trans (hbd X hX)⟩

end PTATGHybridArithmeticProducer

#print axioms PTATGHybridArithmeticProducer.mertens_bound_of_hybrid
#print axioms PTATGHybridArithmeticProducer.elemT_abs_bound_of_hybrid
#print axioms PTATGHybridArithmeticProducer.a11_producer_of_hybrid
#print axioms PTATGHybridArithmeticProducer.vaughan_core_pair_abs_bound_of_hybrid
#print axioms PTATGHybridArithmeticProducer.vaughan_core_pair_producer_of_hybrid

open Lean in
run_cmd do
  let e ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let roots : List Name := [
    `PTATGHybridArithmeticProducer.mertens_bound_of_hybrid,
    `PTATGHybridArithmeticProducer.elemT_abs_bound_of_hybrid,
    `PTATGHybridArithmeticProducer.a11_producer_of_hybrid,
    `PTATGHybridArithmeticProducer.vaughan_core_pair_abs_bound_of_hybrid,
    `PTATGHybridArithmeticProducer.vaughan_core_pair_producer_of_hybrid
  ]
  let forbiddenRoots : List Name := [
    `New.grh, `New.zeros_on_line, `New.zeta_zeros_on_line, `riemannHypothesis,
    `Challenge, `HybridB4.hybrid_riemannHypothesis,
    `PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis
  ]
  let mut bad : Nat := 0
  let mut visited : NameSet := {}
  let mut stack : List Name := roots
  let mut forbiddenHits : List Name := []
  for r in roots do
    let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms r)
    let extra := axs.toList.filter fun a => !allowed.contains a
    if !extra.isEmpty then bad := bad + extra.length
  while !stack.isEmpty do
    let cur := stack.head!
    stack := stack.tail!
    if visited.contains cur then continue
    visited := visited.insert cur
    if forbiddenRoots.contains cur then
      forbiddenHits := cur :: forbiddenHits
      bad := bad + 1
    if let some ci := e.find? cur then
      let used := ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]
      for u in used do
        if !visited.contains u then
          stack := u :: stack
  logInfo m!"PRODUCER_AUDIT visited={visited.size} forbiddenHits={forbiddenHits} BAD={bad}"
