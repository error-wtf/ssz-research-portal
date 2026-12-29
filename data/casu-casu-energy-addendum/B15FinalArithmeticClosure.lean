import Mathlib
import B15VaughanExact
import B15PrimitiveSectorBounds
import B15PrimitiveTensor

/-!
# B15FinalArithmeticClosure — Disjoint Partition & Conditional B15.22 RH Transfer

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `B15VaughanExact` +
`B15PrimitiveSectorBounds` + `B15PrimitiveTensor`.
Status label: `CONDITIONAL_TRANSFER` (ZERO `HybridB4`, ZERO `grh-compact`, ZERO `sorry`,
ZERO extra axioms).

**Scientific honesty notice:** This module proves the exact disjoint partition of `[1, H]²`
into the unconditionally controlled remainder `ℛ_ε(X)`, the medium/large core `𝒞_{≤ G}(X)`,
and the full `gcd > G` sector `ℬ_{> G}(X) = X^(-1/2) 𝒫_G(X) + ℰ_G(X)`, proves unconditionally
that `|ℛ_ε(X) + ℰ_{X^(1/3)}(X)| ≤ C_ε X^(-1/2+ε)` for every `ε > 0`, and records the
conditional transfer `riemannHypothesis_of_b15_joint_bound` calling
`RH.A11.Closure.riemannHypothesis_of_elem_producer` from the **one-sided** B15.22 bound
`X^(1/2) * 𝒞_{≤ X^(1/3)}(X) + 𝒫_{X^(1/3)}(X) ≤ C_ε X^ε`.
**B15.22 and standalone Casu–Casu RH remain `STRICTLY OPEN`.**
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B15FinalArithmeticClosure

open CasuCasu.EnergyToA11
open CasuCasu.B15VaughanExact
open CasuCasu.B15PrimitiveSectorBounds
open CasuCasu.B15CommonFactorTransfer
open CasuCasu.B15PrimitiveTensor
open PTATGKernelAndHybridBridge
open RH.A11.Arith RH.A11.Dirichlet RH.A11.Elem RH.A11.Closure

/-- Predicate selecting the unconditionally controlled low-product, short-factor, and
small-primitive-product pairs inside `[1, H]²`. -/
noncomputable def isB15RemPair (X ε : ℝ) (x : ℕ × ℕ) : Prop :=
  (x.1 : ℝ) * (x.2 : ℝ) ≤ Real.sqrt X ∨
    min x.1 x.2 ≤ Nat.floor (X ^ ε) ∨
    ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ X ^ (2 * ε)

noncomputable instance instDecidableIsB15RemPair (X ε : ℝ) (x : ℕ × ℕ) :
    Decidable (isB15RemPair X ε x) :=
  Classical.propDecidable _

/-- Unconditionally controlled remainder region `ℛ_ε(X) ⊆ {gcd ≤ G}`. -/
noncomputable def b15RemSet (X ε G : ℝ) : Finset (ℕ × ℕ) :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G ∧ isB15RemPair X ε x)

/-- Remaining coprime-core region `𝒞_{≤ G}(X) ⊆ {gcd ≤ G}`. -/
noncomputable def b15CoreSet (X ε G : ℝ) : Finset (ℕ × ℕ) :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G ∧ ¬ isB15RemPair X ε x)

/-- Remainder sum `∑_{(d, e) ∈ ℛ_ε(X)} vaughanTerm X (d, e)`. -/
noncomputable def b15RemSum (X ε G : ℝ) : ℝ :=
  ∑ x ∈ b15RemSet X ε G, vaughanTerm X x

/-- Open core sum `𝒞_{≤ G}(X) = ∑_{(d, e) ∈ 𝒞_{≤ G}(X)} vaughanTerm X (d, e)`. -/
noncomputable def b15CoreSum (X ε G : ℝ) : ℝ :=
  ∑ x ∈ b15CoreSet X ε G, vaughanTerm X x

/-- Exact disjoint three-way partition of `-elemT X` for `X ≥ 2`. -/
theorem neg_elemT_eq_b15_partition {X ε G : ℝ} (hX : 2 ≤ X) :
    -elemT X = b15RemSum X ε G + b15CoreSum X ε G + largeGcdSum X G := by
  have hv := elemT_eq_neg_vaughan_full hX
  dsimp only at hv
  rw [hv, neg_neg]
  unfold b15RemSum b15CoreSum b15RemSet b15CoreSet largeGcdSum
  dsimp only
  set sq : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X)))) ×ˢ
    (Finset.Icc 1 (Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))))
  have h1 :
      ∑ x ∈ sq.filter (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G), vaughanTerm X x +
      ∑ x ∈ sq.filter (fun x => G < (Nat.gcd x.1 x.2 : ℝ)), vaughanTerm X x =
      ∑ x ∈ sq, vaughanTerm X x := by
    have hnot : (fun x : ℕ × ℕ => ¬ (Nat.gcd x.1 x.2 : ℝ) ≤ G) =
        (fun x : ℕ × ℕ => G < (Nat.gcd x.1 x.2 : ℝ)) := by
      ext x; simp [not_le]
    simpa [hnot] using
      Finset.sum_filter_add_sum_filter_not sq (fun x : ℕ × ℕ => (Nat.gcd x.1 x.2 : ℝ) ≤ G)
        (fun x => vaughanTerm X x)
  have h2 :
      ∑ x ∈ (sq.filter (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G)).filter (isB15RemPair X ε),
        vaughanTerm X x +
      ∑ x ∈ (sq.filter (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G)).filter (fun x => ¬ isB15RemPair X ε x),
        vaughanTerm X x =
      ∑ x ∈ sq.filter (fun x => (Nat.gcd x.1 x.2 : ℝ) ≤ G), vaughanTerm X x :=
    Finset.sum_filter_add_sum_filter_not _ (isB15RemPair X ε) (fun x => vaughanTerm X x)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  linarith

/-- Exact B15 decomposition of `-elemT X` into remainder, core, rescaled primitive tensor sum,
and density-transfer error for `X ≥ 2` and `G > 0`. -/
theorem neg_elemT_eq_b15_decomp {X ε G : ℝ} (hX : 2 ≤ X) (hG : 0 < G) :
    -elemT X =
      b15RemSum X ε G + b15CoreSum X ε G +
        X ^ (-(1 : ℝ) / 2) * primTensorSum X G + largeGcdErr X G := by
  have hpart := neg_elemT_eq_b15_partition (ε := ε) (G := G) hX
  have hlg := largeGcdSum_eq_primTensor_add_err (by linarith : 0 < X) hG
  linarith

/-- Unconditional bound on `|b15RemSum X ε G|` uniformly in `G`. -/
theorem b15RemSum_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (X G : ℝ), 2 ≤ X →
      |b15RemSum X ε G| ≤ C_ε * X ^ (-1 / 2 + ε) := by
  set C_ε : ℝ := (3 / 2) * (1 + 1 / (2 * ε)) + 12 * Real.sqrt PTATGKernelAndHybridBridge.eC
  have hC_pos : 0 < C_ε := by
    dsimp only [C_ε]
    have h1 : 0 < 1 / (2 * ε) := by positivity
    have h2 : 0 ≤ Real.sqrt PTATGKernelAndHybridBridge.eC := Real.sqrt_nonneg _
    linarith
  refine ⟨C_ε, hC_pos, fun X G hX => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  set sq : Finset (ℕ × ℕ) := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
  set S_small : Finset (ℕ × ℕ) := sq.filter (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Real.sqrt X)
  set S_short : Finset (ℕ × ℕ) := sq.filter (fun x => min x.1 x.2 ≤ Nat.floor (X ^ ε))
  set S_prim : Finset (ℕ × ℕ) :=
    sq.filter (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ X ^ (2 * ε))
  have hsub : b15RemSet X ε G ⊆ S_small ∪ (S_short ∪ S_prim) := by
    intro x hx
    unfold b15RemSet at hx
    rcases Finset.mem_filter.mp hx with ⟨hsq, _, hrem⟩
    rcases hrem with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsq, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsq, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsq, h3⟩))
  have hterm : ∀ x ∈ sq, |vaughanTerm X x| ≤ 3 / (2 * X) := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨hd, he⟩
    exact vaughan_single_term_abs_le hX_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
  have hcard_small : (S_small.card : ℝ) ≤ Real.sqrt X * (1 + (1 / 2) * Real.log X) := by
    have hY : 1 ≤ Real.sqrt X := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX1
    have h := small_prod_card_le H hY
    rw [Real.log_sqrt hX_pos.le] at h
    convert h using 2; ring
  have hcard_short : (S_short.card : ℝ) ≤ 2 * (H : ℝ) * X ^ ε := by
    set D : ℕ := Nat.floor (X ^ ε)
    have hsub2 : S_short ⊆ (Finset.Icc 1 D ×ˢ Finset.Icc 1 H) ∪ (Finset.Icc 1 H ×ˢ Finset.Icc 1 D) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hmin⟩
      rcases Finset.mem_product.mp hmem with ⟨hd, he⟩
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
      rcases min_le_iff.mp hmin with h1 | h2
      · exact Or.inl ⟨⟨(Finset.mem_Icc.mp hd).1, h1⟩, Finset.mem_Icc.mp he⟩
      · exact Or.inr ⟨Finset.mem_Icc.mp hd, ⟨(Finset.mem_Icc.mp he).1, h2⟩⟩
    have hc := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
    have hcn : (S_short.card : ℝ) ≤ 2 * (D : ℝ) * (H : ℝ) := by
      exact_mod_cast (show S_short.card ≤ 2 * D * H by linarith)
    have hD_le : (D : ℝ) ≤ X ^ ε := Nat.floor_le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  have hcard_prim : (S_prim.card : ℝ) ≤ 6 * (H : ℝ) * X ^ ε := by
    have hY : 1 ≤ X ^ (2 * ε) := Real.one_le_rpow hX1 (by linarith)
    have h := small_prim_prod_card_le H hY
    have hsqrt_Y : Real.sqrt (X ^ (2 * ε)) = X ^ ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 1; ring
    rwa [hsqrt_Y] at h
  have hcard_rem : ((b15RemSet X ε G).card : ℝ) ≤
      Real.sqrt X * (1 + (1 / 2) * Real.log X) + 8 * (H : ℝ) * X ^ ε := by
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le S_small (S_short ∪ S_prim)
    have hc3 := Finset.card_union_le S_short S_prim
    have hcr : ((b15RemSet X ε G).card : ℝ) ≤
        (S_small.card : ℝ) + (S_short.card : ℝ) + (S_prim.card : ℝ) := by
      exact_mod_cast (show (b15RemSet X ε G).card ≤ S_small.card + S_short.card + S_prim.card by omega)
    linarith
  have hlog_bd : Real.log X ≤ (1 / ε) * X ^ ε := by
    have h1 : Real.log (X ^ ε) ≤ X ^ ε - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ε)
    rw [Real.log_rpow hX_pos] at h1
    have h2 : ε * Real.log X ≤ X ^ ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / ε)
    have heq : (1 / ε) * (ε * Real.log X) = Real.log X := by field_simp [hε.ne']
    linarith
  have h1_le_pow : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
  have hH_le : (H : ℝ) ≤ Real.sqrt PTATGKernelAndHybridBridge.eC * Real.sqrt X := by
    have h1 : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    rwa [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num)] at h1
  have hpow : Real.sqrt X * X ^ ε / X = X ^ (-1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow X, ← Real.rpow_add hX_pos,
        show X ^ (1 / 2 + ε) / X = X ^ (1 / 2 + ε) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
    congr 1; ring
  calc |b15RemSum X ε G|
      ≤ ∑ x ∈ b15RemSet X ε G, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ b15RemSet X ε G, (3 / (2 * X)) :=
        Finset.sum_le_sum fun x hx => hterm x (Finset.mem_filter.mp hx).1
    _ = ((b15RemSet X ε G).card : ℝ) * (3 / (2 * X)) := by simp
    _ ≤ (Real.sqrt X * (1 + (1 / 2) * Real.log X) + 8 * (H : ℝ) * X ^ ε) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right hcard_rem (by positivity)
    _ ≤ (Real.sqrt X * ((1 + 1 / (2 * ε)) * X ^ ε) +
          8 * (Real.sqrt PTATGKernelAndHybridBridge.eC * Real.sqrt X) * X ^ ε) * (3 / (2 * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have ha : 1 + (1 / 2) * Real.log X ≤ (1 + 1 / (2 * ε)) * X ^ ε := by
          have : (1 / 2) * Real.log X ≤ (1 / (2 * ε)) * X ^ ε := by
            have h := mul_le_mul_of_nonneg_left hlog_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
            calc (1 / 2) * Real.log X ≤ (1 / 2) * ((1 / ε) * X ^ ε) := h
              _ = (1 / (2 * ε)) * X ^ ε := by ring
          linarith
        have h1 := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg X)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le (by norm_num : (0 : ℝ) ≤ 8))
          (Real.rpow_nonneg hX_pos.le ε)
        linarith
    _ = C_ε * (Real.sqrt X * X ^ ε / X) := by dsimp only [C_ε]; ring
    _ = C_ε * X ^ (-1 / 2 + ε) := by rw [hpow]

/-- Unconditional combined error bound at the critical common-factor scale `G = X^(1/3)`. -/
theorem b15_total_err_third_scale_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 2 ≤ X →
      |b15RemSum X ε (X ^ (1 / 3 : ℝ)) + largeGcdErr X (X ^ (1 / 3 : ℝ))| ≤
        C_ε * X ^ (-1 / 2 + ε) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := b15RemSum_abs_le hε
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := B15CriticalThirdScale.largeGcdErr_third_scale_eps ε hε
  refine ⟨C₁ + C₂, by linarith, fun X hX => ?_⟩
  exact (abs_add_le _ _).trans (by linarith [hC₁ X (X ^ (1 / 3 : ℝ)) hX, hC₂ X hX])

/-- **CONDITIONAL_TRANSFER (NOT an unconditional RH proof!):**
If the **one-sided** B15.22 joint upper bound
`X^(1/2) * 𝒞_{≤ X^(1/3)}(X) + 𝒫_{X^(1/3)}(X) ≤ C * X^ε` holds for every `ε > 0`,
then `RiemannHypothesis` follows via `RH.A11.Closure.riemannHypothesis_of_elem_producer`.
The hypothesis `hB15` remains **`STRICTLY OPEN`**. -/
theorem riemannHypothesis_of_b15_joint_bound
    (hB15 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      X ^ (1 / 2 : ℝ) * b15CoreSum X ε (X ^ (1 / 3 : ℝ)) +
        primTensorSum X (X ^ (1 / 3 : ℝ)) ≤ C * X ^ ε) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_elem_producer fun ε hε _hεhalf => ?_
  obtain ⟨C, _hC_nn, hbd⟩ := hB15 ε hε
  obtain ⟨C_err, _hCerr_pos, herr⟩ := b15_total_err_third_scale_abs_le hε
  refine ⟨max (C + C_err) 4, fun X hX1 => ?_⟩
  by_cases hX2 : 2 ≤ X
  · have hX_pos : 0 < X := by linarith
    have hG_pos : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    have hdec := neg_elemT_eq_b15_decomp (ε := ε) hX2 hG_pos
    have hcore_bd : b15CoreSum X ε (X ^ (1 / 3 : ℝ)) +
        X ^ (-(1 : ℝ) / 2) * primTensorSum X (X ^ (1 / 3 : ℝ)) ≤ C * X ^ (-1 / 2 + ε) := by
      have hm := mul_le_mul_of_nonneg_left (hbd X hX2) (Real.rpow_nonneg hX_pos.le (-(1 : ℝ) / 2))
      have hcancel : X ^ (-(1 : ℝ) / 2) * X ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hrhs : X ^ (-(1 : ℝ) / 2) * (C * X ^ ε) = C * X ^ (-1 / 2 + ε) := by
        have : X ^ (-(1 : ℝ) / 2) * X ^ ε = X ^ (-1 / 2 + ε) := by
          rw [← Real.rpow_add hX_pos]
        rw [← this]; ring
      have hlhs : X ^ (-(1 : ℝ) / 2) *
          (X ^ (1 / 2 : ℝ) * b15CoreSum X ε (X ^ (1 / 3 : ℝ)) +
            primTensorSum X (X ^ (1 / 3 : ℝ))) =
          b15CoreSum X ε (X ^ (1 / 3 : ℝ)) +
            X ^ (-(1 : ℝ) / 2) * primTensorSum X (X ^ (1 / 3 : ℝ)) := by
        calc _ = (X ^ (-(1 : ℝ) / 2) * X ^ (1 / 2 : ℝ)) * b15CoreSum X ε (X ^ (1 / 3 : ℝ)) +
              X ^ (-(1 : ℝ) / 2) * primTensorSum X (X ^ (1 / 3 : ℝ)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      linarith
    have hneg_le : -elemT X ≤ (C + C_err) * X ^ (-1 / 2 + ε) := by
      have he := (abs_le.mp (herr X hX2)).2
      linarith
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (C + C_err) 4)
      (Real.rpow_nonneg hX_pos.le (-1 / 2 + ε))
    linarith
  · push Not at hX2
    have hX_pos : 0 < X := by linarith
    have htriv : |elemT X| ≤ 2 := by
      rw [elemT_eq_finset_two_intervals hX_pos]
      have h1 : |∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
        calc _ ≤ ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
                  |if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
                (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := by
                have := (Finset.mem_Ico.mp hn).1
                have hgt : (1 : ℝ) < RH.A11.Elem.eA * X := by unfold RH.A11.Elem.eA; linarith
                have : 1 < Nat.ceil (RH.A11.Elem.eA * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                omega
              rw [ite_eq_right (by omega), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
              have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              exact div_le_div₀ zero_le_one hmu (by norm_num) (by exact_mod_cast hn2)
          _ ≤ 1 := by
              have hcard : (Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X))
                  (Nat.ceil (RH.A11.Elem.eB * X))).card ≤ 2 := by
                have hlo : 2 ≤ Nat.ceil (RH.A11.Elem.eA * X) := by
                  have hgt : (1 : ℝ) < RH.A11.Elem.eA * X := by unfold RH.A11.Elem.eA; linarith
                  have : 1 < Nat.ceil (RH.A11.Elem.eA * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                  omega
                have hhi : Nat.ceil (RH.A11.Elem.eB * X) ≤ 3 :=
                  Nat.ceil_le.mpr (by unfold RH.A11.Elem.eB; linarith)
                rw [Nat.card_Ico]; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              have : ((Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X))
                  (Nat.ceil (RH.A11.Elem.eB * X))).card : ℝ) ≤ 2 := by exact_mod_cast hcard
              linarith
      have h2 : |∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
        calc _ ≤ ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
                  |if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
                (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := by
                have := (Finset.mem_Ico.mp hn).1
                have hgt : (1 : ℝ) < RH.A11.Elem.eB * X := by unfold RH.A11.Elem.eB; linarith
                have : 1 < Nat.ceil (RH.A11.Elem.eB * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                omega
              rw [ite_eq_right (by omega), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
              have hmu : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              exact div_le_div₀ zero_le_one hmu (by norm_num) (by exact_mod_cast hn2)
          _ ≤ 1 := by
              have hcard : (Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X))
                  (Nat.ceil (RH.A11.Elem.eC * X))).card ≤ 2 := by
                have hlo : 2 ≤ Nat.ceil (RH.A11.Elem.eB * X) := by
                  have hgt : (1 : ℝ) < RH.A11.Elem.eB * X := by unfold RH.A11.Elem.eB; linarith
                  have : 1 < Nat.ceil (RH.A11.Elem.eB * X) := Nat.lt_ceil.mpr (by simpa using hgt)
                  omega
                have hhi : Nat.ceil (RH.A11.Elem.eC * X) ≤ 4 :=
                  Nat.ceil_le.mpr (by unfold RH.A11.Elem.eC; linarith)
                rw [Nat.card_Ico]; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              have : ((Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X))
                  (Nat.ceil (RH.A11.Elem.eC * X))).card : ℝ) ≤ 2 := by exact_mod_cast hcard
              linarith
      linarith [abs_sub
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ))
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ))]
    have hpow_ge : (1 / 2 : ℝ) ≤ X ^ (-1 / 2 + ε) := by
      have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ X ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hX2.le (by norm_num)
      have h2 : X ^ (-(1 : ℝ) / 2) ≤ X ^ (-1 / 2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
            ← Real.sqrt_eq_rpow 2]
        have : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) this
      linarith
    have h4 : 4 * (1 / 2 : ℝ) ≤ max (C + C_err) 4 * X ^ (-1 / 2 + ε) := by
      have := le_max_right (C + C_err) 4
      nlinarith
    linarith [(abs_le.mp htriv).1]

end CasuCasu.B15FinalArithmeticClosure
