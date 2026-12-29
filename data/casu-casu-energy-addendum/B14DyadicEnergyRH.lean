import Mathlib
import B14CollectiveMellinEnergy
import B14WeightedEnergyRH

/-!
# B14DyadicEnergyRH — Collective & Dyadic Energy Equivalences of `RiemannHypothesis`

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib `56a00585` + `B14CollectiveMellinEnergy` +
`B14WeightedEnergyRH`.
Status label: `EQUIVALENCE` / `CONDITIONAL_TRANSFER` (ZERO `HybridB4`, ZERO `grh-compact`,
ZERO `sorry`, ZERO extra axioms).

**Scientific honesty notice:** Every RH statement in this module is an exact mathematical
**equivalence** or **conditional implication**, NOT an unconditional proof of `RiemannHypothesis`.
The dyadic arithmetic energy bound `∀ δ > 0, ∃ C ≥ 0, ∀ j, D_j ≤ C * 2^(δ * j)` and
standalone Casu–Casu RH remain **`STRICTLY OPEN`**.

Proves:
1. `weightedEnergyTfLocal_eq_weightedEnergyTf`: definitional agreement between the two modules.
2. `riemannHypothesis_iff_weightedCollectiveEnergy_lt_top`: exact `(B14.13)`:
   `RiemannHypothesis ↔ ∀ ε > 0, weightedCollectiveEnergy ε < ⊤`.
3. `dyadic_energy_bound_imp_weightedEnergyTf_lt_top`: dyadic bound `D_j ≤ C_δ * 2^(δ * j)`
   implies `weightedEnergyTf ε < ⊤` for all `ε > 0`.
4. `weightedEnergyTf_lt_top_imp_dyadic_energy_bound`: converse.
5. `riemannHypothesis_iff_dyadicEnergy_bound`:
   `RiemannHypothesis ↔ ∀ δ > 0, ∃ C ≥ 0, ∀ j : ℕ, dyadicEnergy j ≤ C * 2 ^ (δ * (j : ℝ))`.
6. `riemannHypothesis_of_dyadicEnergy_bound`: conditional closure from the dyadic bound.
-/

open scoped BigOperators Topology
open Real MeasureTheory

set_option autoImplicit false

namespace CasuCasu.B14DyadicEnergyRH

open CasuCasu.B14CollectiveMellinEnergy
open CasuCasu.B14WeightedEnergyRH
open CasuCasu.FareyA11Transfer
open CasuCasu.FareyA11MellinObstruction

/-- Dyadic `L²` energy of `elemTf` on `[2^j, 2^(j+1)]`. -/
noncomputable def dyadicEnergy (j : ℕ) : ℝ :=
  ∫ X in (2 : ℝ) ^ j..(2 : ℝ) ^ (j + 1), elemTf X ^ 2

theorem weightedEnergyTfLocal_eq_weightedEnergyTf (ε : ℝ) :
    weightedEnergyTfLocal ε = weightedEnergyTf ε := rfl

/-- Exact `(B14.13)` equivalence between `RiemannHypothesis` and finiteness of all
positively regularized collective Farey-A11 Mellin energies. -/
theorem riemannHypothesis_iff_weightedCollectiveEnergy_lt_top :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → weightedCollectiveEnergy ε < ⊤ := by
  rw [riemannHypothesis_iff_weightedEnergyTf_lt_top]
  constructor
  · intro h ε hε
    rw [weightedCollectiveEnergy_eq hε]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h ε hε)
  · intro h ε hε
    have hlt := h ε hε
    rw [weightedCollectiveEnergy_eq hε] at hlt
    have hpos : ENNReal.ofReal (energyAmplifier ε) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (energyAmplifier_pos hε)).ne'
    by_contra htop
    push Not at htop
    have heq : weightedEnergyTf ε = ⊤ := top_unique htop
    rw [heq, ENNReal.mul_top hpos] at hlt
    exact lt_irrefl ⊤ hlt

private lemma dyadicEnergy_nonneg (j : ℕ) : 0 ≤ dyadicEnergy j := by
  unfold dyadicEnergy
  exact intervalIntegral.integral_nonneg (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j))
    fun _ _ => sq_nonneg _

private lemma lintegral_Ioc_dyadic_eq (j : ℕ) :
    (∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), ENNReal.ofReal (elemTf X ^ 2)) =
      ENNReal.ofReal (dyadicEnergy j) := by
  have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j)
  have hint : IntegrableOn (fun X => elemTf X ^ 2) (Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))).mp
      (elemTf_sq_intervalIntegrable (by positivity))).mono_set
        (Set.Ioc_subset_Ioc_left (by positivity))
  rw [dyadicEnergy, intervalIntegral.integral_of_le hle,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

/-- Dyadic subpolynomial growth `D_j ≤ C_δ * 2^(δ * j)` implies finiteness of every
positively regularized energy `weightedEnergyTf ε`. -/
theorem dyadic_energy_bound_imp_weightedEnergyTf_lt_top
    (hdy : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, dyadicEnergy j ≤ C * (2 : ℝ) ^ (δ * (j : ℝ))) :
    ∀ ε : ℝ, 0 < ε → weightedEnergyTf ε < ⊤ := by
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := hdy ε hε
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h1 : x ≤ 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hlow_lt : (∫⁻ X in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)) < ⊤ := by
    let M : ℝ := (1 / RH.A11.Elem.eC) ^ (-2 * ε) * (1 + Real.log (25 / 16)) ^ 2
    have hM_nn : 0 ≤ M := by
      have : 0 < RH.A11.Elem.eC := by unfold RH.A11.Elem.eC; norm_num
      dsimp only [M]; positivity
    have hle : (∫⁻ X in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)) ≤
        ∫⁻ _X in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal M := by
      refine MeasureTheory.setLIntegral_mono_ae (measurable_const.aemeasurable) ?_
      filter_upwards with X hX
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hleC : X ≤ 1 / RH.A11.Elem.eC
      · rw [elemTf_eq_zero_of_le hleC]; simp [hM_nn]
      · push Not at hleC
        have hposC : 0 < 1 / RH.A11.Elem.eC := by unfold RH.A11.Elem.eC; norm_num
        have hpow_le : X ^ (-2 * ε) ≤ (1 / RH.A11.Elem.eC) ^ (-2 * ε) :=
          Real.rpow_le_rpow_of_nonpos hposC hleC.le (by linarith)
        have hf_le : elemTf X ^ 2 ≤ (1 + Real.log (25 / 16)) ^ 2 := by
          have := abs_elemTf_le hX.1
          rw [← sq_abs (elemTf X)]
          nlinarith [abs_nonneg (elemTf X)]
        exact mul_le_mul hpow_le hf_le (sq_nonneg _) (by positivity)
    refine lt_of_le_of_lt hle ?_
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hcov : Set.Ioi (1 : ℝ) ⊆ ⋃ j : ℕ, Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) := by
    intro X hX
    have hX1 : 1 < X := hX
    have hX_pos : 0 < X := lt_trans zero_lt_one hX1
    have hlog_pos : 0 < Real.log X / Real.log 2 :=
      div_pos (Real.log_pos hX1) (Real.log_pos (by norm_num))
    let j : ℕ := ⌈Real.log X / Real.log 2⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈Real.log X / Real.log 2⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.ceil_eq_zero.mp h0; linarith
    refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · have hj_lt : (j : ℝ) < Real.log X / Real.log 2 := by
        have : j < ⌈Real.log X / Real.log 2⌉₊ := by omega
        exact Nat.lt_ceil.mp this
      have hmul : (j : ℝ) * Real.log 2 < Real.log X :=
        (lt_div_iff₀ (Real.log_pos (by norm_num))).mp hj_lt
      calc (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
        _ < Real.exp (Real.log X) := Real.exp_lt_exp.mpr hmul
        _ = X := Real.exp_log hX_pos
    · have hj1 : (⌈Real.log X / Real.log 2⌉₊ : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        congr 1; omega
      have hle : Real.log X / Real.log 2 ≤ ((j + 1 : ℕ) : ℝ) := hj1 ▸ Nat.le_ceil _
      have hmul : Real.log X ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 :=
        (div_le_iff₀ (Real.log_pos (by norm_num))).mp hle
      calc X = Real.exp (Real.log X) := (Real.exp_log hX_pos).symm
        _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
        _ = (2 : ℝ) ^ (j + 1) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hhigh_le :
      (∫⁻ X in Set.Ioi (1 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)) ≤
        ∑' j : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ j) := by
    calc _ ≤ ∫⁻ X in ⋃ j : ℕ, Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
              ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2) :=
          MeasureTheory.lintegral_mono_set hcov
      _ ≤ ∑' j : ℕ, ∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
              ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2) :=
          MeasureTheory.lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          have hpow_j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          calc (∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
                    ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2))
              ≤ ∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
                    ENNReal.ofReal ((2 : ℝ) ^ (-2 * ε * (j : ℝ))) * ENNReal.ofReal (elemTf X ^ 2) := by
                refine MeasureTheory.setLIntegral_mono_ae ?_ ?_
                · exact (measurable_const.mul ((elemTf_measurable.pow_const 2).ennreal_ofReal)).aemeasurable
                · filter_upwards with X hX
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
                  have h1 : X ^ (-2 * ε) ≤ ((2 : ℝ) ^ j) ^ (-2 * ε) :=
                    Real.rpow_le_rpow_of_nonpos hpow_j_pos hX.1.le (by linarith)
                  have h2 : ((2 : ℝ) ^ j) ^ (-2 * ε) = (2 : ℝ) ^ (-2 * ε * (j : ℝ)) := by
                    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
                  rwa [h2] at h1
            _ = ENNReal.ofReal ((2 : ℝ) ^ (-2 * ε * (j : ℝ))) *
                  ∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)), ENNReal.ofReal (elemTf X ^ 2) :=
                MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal ((2 : ℝ) ^ (-2 * ε * (j : ℝ)) * dyadicEnergy j) := by
                rw [lintegral_Ioc_dyadic_eq, ← ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (-ε)) ^ j) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have := mul_le_mul_of_nonneg_left (hbd j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * ε * (j : ℝ)))
                refine this.trans_eq ?_
                rw [show (2 : ℝ) ^ (-2 * ε * (j : ℝ)) * (C * (2 : ℝ) ^ (ε * (j : ℝ))) =
                      C * ((2 : ℝ) ^ (-2 * ε * (j : ℝ)) * (2 : ℝ) ^ (ε * (j : ℝ))) by ring,
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    show -2 * ε * (j : ℝ) + ε * (j : ℝ) = (-ε) * (j : ℝ) by ring,
                    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hgeom_summ : Summable (fun j : ℕ => C * ((2 : ℝ) ^ (-ε)) ^ j) := by
    have hlt1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact (summable_geometric_of_lt_one (by positivity) hlt1).mul_left C
  have hhigh_lt : (∫⁻ X in Set.Ioi (1 : ℝ), ENNReal.ofReal (X ^ (-2 * ε) * elemTf X ^ 2)) < ⊤ := by
    refine lt_of_le_of_lt hhigh_le ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom_summ]
    exact ENNReal.ofReal_lt_top
  unfold weightedEnergyTf
  rw [hsplit]
  exact lt_of_le_of_lt (MeasureTheory.lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hlow_lt, hhigh_lt⟩)

/-- Converse: finiteness of all positively regularized energies implies dyadic growth
`D_j ≤ C_δ * 2^(δ * j)` for every `δ > 0`. -/
theorem weightedEnergyTf_lt_top_imp_dyadic_energy_bound
    (hw : ∀ ε : ℝ, 0 < ε → weightedEnergyTf ε < ⊤) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, dyadicEnergy j ≤ C * (2 : ℝ) ^ (δ * (j : ℝ)) := by
  intro δ hδ
  have hlt := hw (δ / 2) (by linarith)
  refine ⟨(2 : ℝ) ^ δ * (weightedEnergyTf (δ / 2)).toReal, by positivity, fun j => ?_⟩
  have hbound_enn :
      ENNReal.ofReal ((2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ))) * ENNReal.ofReal (dyadicEnergy j) ≤
        weightedEnergyTf (δ / 2) := by
    rw [← lintegral_Ioc_dyadic_eq j, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : (∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          ENNReal.ofReal ((2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ))) * ENNReal.ofReal (elemTf X ^ 2)) ≤
        ∫⁻ X in Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          ENNReal.ofReal (X ^ (-2 * (δ / 2)) * elemTf X ^ 2) := by
      refine MeasureTheory.setLIntegral_mono_ae ?_ ?_
      · exact (((measurable_id.pow_const (-2 * (δ / 2))).mul
          (elemTf_measurable.pow_const 2)).ennreal_ofReal).aemeasurable
      · filter_upwards with X hX
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have hX_pos : 0 < X := lt_trans (by positivity) hX.1
        have hcmp : ((2 : ℝ) ^ (j + 1)) ^ (-δ) ≤ X ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos hX_pos hX.2 (by linarith)
        rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
            show ((j + 1 : ℕ) : ℝ) * (-δ) = -δ * ((j + 1 : ℕ) : ℝ) by ring] at hcmp
        rwa [show -2 * (δ / 2) = -δ by ring]
    exact h1.trans (MeasureTheory.lintegral_mono_set fun X hX => lt_trans (by positivity) hX.1)
  have hreal : (2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ)) * dyadicEnergy j ≤
      (weightedEnergyTf (δ / 2)).toReal := by
    have := ENNReal.toReal_mono hlt.ne hbound_enn
    rwa [← ENNReal.ofReal_mul (by positivity),
         ENNReal.toReal_ofReal (mul_nonneg (by positivity) (dyadicEnergy_nonneg j))] at this
  have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)))
  have hcancel : (2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  have hpow : (2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (j : ℝ)) := by
    push_cast
    rw [show δ * ((j : ℝ) + 1) = δ + δ * (j : ℝ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc dyadicEnergy j
      = ((2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ))) * dyadicEnergy j := by
        rw [hcancel, one_mul]
    _ = (2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (-δ * ((j + 1 : ℕ) : ℝ)) * dyadicEnergy j) := by ring
    _ ≤ (2 : ℝ) ^ (δ * ((j + 1 : ℕ) : ℝ)) * (weightedEnergyTf (δ / 2)).toReal := hmul
    _ = (2 : ℝ) ^ δ * (weightedEnergyTf (δ / 2)).toReal * (2 : ℝ) ^ (δ * (j : ℝ)) := by
        rw [hpow]; ring

/-- Exact dyadic-energy characterization of `RiemannHypothesis` (EQUIVALENCE ONLY;
the dyadic bound itself remains `STRICTLY OPEN`). -/
theorem riemannHypothesis_iff_dyadicEnergy_bound :
    RiemannHypothesis ↔ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, dyadicEnergy j ≤ C * (2 : ℝ) ^ (δ * (j : ℝ)) := by
  rw [riemannHypothesis_iff_weightedEnergyTf_lt_top]
  exact ⟨weightedEnergyTf_lt_top_imp_dyadic_energy_bound, dyadic_energy_bound_imp_weightedEnergyTf_lt_top⟩

/-- Conditional closure of `RiemannHypothesis` from the open dyadic energy bound. -/
theorem riemannHypothesis_of_dyadicEnergy_bound
    (hdy : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, dyadicEnergy j ≤ C * (2 : ℝ) ^ (δ * (j : ℝ))) :
    RiemannHypothesis :=
  riemannHypothesis_iff_dyadicEnergy_bound.mpr hdy

end CasuCasu.B14DyadicEnergyRH
