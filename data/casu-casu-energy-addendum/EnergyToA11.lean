import Mathlib
import CasuCasuEnergyCore
import DyadicEnergy
import CollectiveEnergy
import PTATGKernelAndHybridBridge
import ElemArithmeticReduction

/-!
# EnergyToA11 — Conditional Transfer from Collective Arithmetic Energy to A11-DIRECT & RH
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + standalone audited modules ONLY).
Status label: `CONDITIONAL_TRANSFER` (ZERO `HybridB4`, ZERO `grh-compact`, ZERO `PTATGHybrid*`,
ZERO `sorry`, ZERO extra axioms).

**OPEN PROPOSITION (NOT an axiom, NOT a theorem asserting it, NOT a typeclass instance):**
`CollectiveEnergyBudget : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C ≥ 0, ∀ h ≥ 1, Q_h(c_h) ≤ C * h^(-1 + ε)`
where `c_h` is the **actual** block average of `μ` on `(h, 2h]` with block size `L = ⌈√h⌉₊`.

Implements §6 of `FORMALIZATION.md`:
- `shellEnergy_add_le` (parallelogram law `Q_h(a + b) ≤ 2 Q_h(a) + 2 Q_h(b)`)
- `blockAvgMobius`, `CollectiveEnergyBudget` (explicit `Prop`)
- `shell_energy_of_collective_budget` (`Q_h(μ) ≤ (2C + 16) * h^(-1 + ε)`)
- `shell_mertens_diff_le` (`|M(2h) - M(h)| ≤ 2 √(2C + 16) * h^(1/2 + ε/2)`)
- `mertens_bound_of_collective_energy_budget` (dyadic `n ↦ ⌊n/2⌋` with odd endpoint)
- `collective_budget_of_mertens_bound` & `collective_budget_iff_mertens_bound` (equivalence ONLY!)
- `global_energy_of_collective_energy_budget` (`J_{H, H*2^K} ≤ 5(2C + 16)/(1 - 2^(-1+ε)) * H^(-1+ε)`)
- Concrete independent finite Vaughan identity (`moebius_eq_neg_vaughan_sum`,
  `elemT_eq_neg_vaughanCoreSum_add_rem`, `vaughanRem_abs_le` — zero free `hsplit`/`hrem`!)
- `a11_producer_of_collective_energy_budget`
- `vaughan_core_pair_bound_of_collective_energy_budget`
- `riemannHypothesis_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) : RiemannHypothesis`

**Honesty statement:** `CollectiveEnergyBudget` (and therefore standalone RH) remains **STRICTLY OPEN**.
Nothing in this module proves `CollectiveEnergyBudget` or asserts a parameter-free RH theorem.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real
open RH.A11.Arith RH.A11.Elem RH.A11.Dirichlet RH.A11.Closure
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge
set_option autoImplicit false

namespace CasuCasu.EnergyToA11

open CasuCasu.EnergyCore CasuCasu.DyadicEnergy CasuCasu.CollectiveEnergy

/-! ## 6.1 Parallelogram law, actual block average `c_h`, and explicit `CollectiveEnergyBudget` -/

/-- Exact parallelogram inequality for `shellEnergy`: `Q_h(a + b) ≤ 2 Q_h(a) + 2 Q_h(b)`. -/
theorem shellEnergy_add_le (h : ℕ) (a b : ℕ → ℝ) :
    shellEnergy h (fun n => a n + b n) ≤ 2 * shellEnergy h a + 2 * shellEnergy h b := by
  have hdiff_nn : 0 ≤ shellEnergy h (fun n => a n - b n) := shellEnergy_nonneg h _
  have hpar : shellEnergy h (fun n => a n + b n) + shellEnergy h (fun n => a n - b n) =
      2 * shellEnergy h a + 2 * shellEnergy h b := by
    unfold shellEnergy gramEnergy
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  linarith

/-- Actual block-averaged Möbius sequence `c_h` on `(h, 2h]` with block size `L = ⌈√h⌉₊`. -/
noncomputable def blockAvgMobius (h : ℕ) : ℕ → ℝ :=
  blockAvg h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h)

/-- **OPEN PROPOSITION (`Prop` only — NOT an axiom, NOT a theorem, NOT an instance):**
Uniform power-saving collective arithmetic energy bound on `c_h`:
`∀ ε ∈ (0, 1), ∃ C ≥ 0, ∀ h ≥ 1, Q_h(c_h) ≤ C * h^(-1 + ε)`. -/
def CollectiveEnergyBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, 1 ≤ h →
      shellEnergy h (blockAvgMobius h) ≤ C * (h : ℝ) ^ (-1 + ε)

/-- From `CollectiveEnergyBudget` and unconditional `Q_h(r_h) ≤ 8 / h`:
`Q_h(μ) ≤ (2 * C + 16) * h^(-1 + ε)`. -/
theorem shell_energy_of_collective_budget (hbudget : CollectiveEnergyBudget)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, 1 ≤ h →
      shellEnergy h (mobiusTail h) ≤ (2 * C + 16) * (h : ℝ) ^ (-1 + ε) := by
  obtain ⟨C, hC, hbd⟩ := hbudget ε hε0 hε1
  refine ⟨C, hC, fun h hh => ?_⟩
  have hdecomp : mobiusTail h = fun n => blockAvgMobius h n + blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h) n := by
    funext n; unfold blockAvgMobius blockResid; ring
  have hpar : shellEnergy h (mobiusTail h) ≤
      2 * shellEnergy h (blockAvgMobius h) +
      2 * shellEnergy h (blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h)) := by
    conv_lhs => rw [hdecomp]
    exact shellEnergy_add_le h _ _
  have hr := high_freq_mobius_energy_le_eight_div_h hh
  have hc := hbd h hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hinv_le : 1 / (h : ℝ) ≤ (h : ℝ) ^ (-1 + ε) := by
    have : 1 / (h : ℝ) = (h : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [this]; exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
  have h8 : 8 / (h : ℝ) ≤ 8 * (h : ℝ) ^ (-1 + ε) := by
    calc 8 / (h : ℝ) = 8 * (1 / (h : ℝ)) := by ring
      _ ≤ 8 * (h : ℝ) ^ (-1 + ε) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
  linarith

/-- Terminal bound: `|M(2h) - M(h)| ≤ 2 * √(2C + 16) * h^(1/2 + ε/2)`. -/
theorem shell_mertens_diff_le {h : ℕ} (hh : 1 ≤ h) {C ε : ℝ} (hC : 0 ≤ C)
    (hQ : shellEnergy h (mobiusTail h) ≤ (2 * C + 16) * (h : ℝ) ^ (-1 + ε)) :
    |mertensSum (2 * h) - mertensSum h| ≤ 2 * Real.sqrt (2 * C + 16) * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
  have hdiff : mertensSum (2 * h) - mertensSum h = prefixSum (mobiusTail h) h := by
    unfold mertensSum prefixSum mobiusTail
    have hu : Finset.Icc 1 h ∪ Finset.Ioc h (2 * h) = Finset.Icc 1 (2 * h) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 h) (Finset.Ioc h (2 * h)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hsum : ∑ k ∈ Finset.Icc 1 (2 * h), (μ k : ℝ) - ∑ k ∈ Finset.Icc 1 h, (μ k : ℝ) =
        ∑ k ∈ Finset.Ioc h (2 * h), (μ k : ℝ) := by
      have := Finset.sum_union hd (f := fun k => (μ k : ℝ)); rw [hu] at this; linarith
    rw [hsum]
    refine Finset.sum_nbij' (fun k => k - h - 1) (fun i => h + i + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega)
    · intro i hi; exact Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
    · intro k hk; have := (Finset.mem_Ioc.mp hk).1; omega
    · intro i _; omega
    · intro k hk; have := (Finset.mem_Ioc.mp hk).1; rw [show h + (k - h - 1) + 1 = k by omega]
  rw [hdiff]
  have h1 := abs_shell_sum_le hh (mobiusTail h)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hsqrt_le : Real.sqrt (shellEnergy h (mobiusTail h)) ≤
      Real.sqrt (2 * C + 16) * (h : ℝ) ^ ((-1 + ε) / 2) := by
    calc Real.sqrt (shellEnergy h (mobiusTail h))
        ≤ Real.sqrt ((2 * C + 16) * (h : ℝ) ^ (-1 + ε)) := Real.sqrt_le_sqrt hQ
      _ = Real.sqrt (2 * C + 16) * Real.sqrt ((h : ℝ) ^ (-1 + ε)) := Real.sqrt_mul (by linarith) _
      _ = Real.sqrt (2 * C + 16) * (h : ℝ) ^ ((-1 + ε) / 2) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh_pos.le]; congr 1; ring
  have hpow : (h : ℝ) * (h : ℝ) ^ ((-1 + ε) / 2) = (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    calc (h : ℝ) * (h : ℝ) ^ ((-1 + ε) / 2)
        = (h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ ((-1 + ε) / 2) := by rw [Real.rpow_one]
      _ = (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by rw [← Real.rpow_add hh_pos]; congr 1; ring
  calc |prefixSum (mobiusTail h) h|
      ≤ 2 * (h : ℝ) * Real.sqrt (shellEnergy h (mobiusTail h)) := h1
    _ ≤ 2 * (h : ℝ) * (Real.sqrt (2 * C + 16) * (h : ℝ) ^ ((-1 + ε) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 2 * Real.sqrt (2 * C + 16) * ((h : ℝ) * (h : ℝ) ^ ((-1 + ε) / 2)) := by ring
    _ = 2 * Real.sqrt (2 * C + 16) * (h : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by rw [hpow]

/-! ## 6.2 Dyadic decomposition `n ↦ ⌊n/2⌋` giving Mertens power bound & exact equivalence -/

/-- Dyadic decomposition `n ↦ ⌊n / 2⌋` (absorbing the at-most-one odd endpoint) yields the
Mertens power bound `|M(n)| ≤ K * n^(1/2 + δ)` directly from `CollectiveEnergyBudget`. -/
theorem mertens_bound_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  intro δ hδ0 hδ1
  obtain ⟨C, hC, hQ⟩ := shell_energy_of_collective_budget hbudget (by linarith : 0 < 2 * δ) (by linarith : 2 * δ < 1)
  set α : ℝ := (1 : ℝ) / 2 + δ
  set A : ℝ := 2 * Real.sqrt (2 * C + 16) + 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have h2α : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα_pos
  have hgap : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have : ((2 : ℝ) ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2α
    linarith
  set K : ℝ := max 1 (A / (1 - (2 : ℝ) ^ (-α)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_step : K * (2 : ℝ) ^ (-α) + A ≤ K := by
    have hKA : A / (1 - (2 : ℝ) ^ (-α)) ≤ K := le_max_right _ _
    have hmul : A ≤ K * (1 - (2 : ℝ) ^ (-α)) := (div_le_iff₀ hgap).mp hKA
    linarith
  refine ⟨K, by linarith, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [mertensSum, Real.zero_rpow hα_pos.ne']
    | 1 =>
      simp only [mertensSum, Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, abs_one, Nat.cast_one, Real.one_rpow, mul_one]
      exact hK1
    | m + 2 =>
      set n := m + 2
      set h := n / 2
      have hh1 : 1 ≤ h := by omega
      have hhn : h < n := by omega
      have ih_h : |mertensSum h| ≤ K * (h : ℝ) ^ α := ih h hhn
      have hshell := shell_mertens_diff_le hh1 hC (hQ h hh1)
      have hhalf_eq : (2 * δ) / 2 = δ := by ring
      rw [hhalf_eq] at hshell
      have hodd_diff : |mertensSum n - mertensSum (2 * h)| ≤ 1 := by
        by_cases hev : n = 2 * h
        · rw [hev, sub_self, abs_zero]; norm_num
        · have hodd : n = 2 * h + 1 := by omega
          rw [hodd]
          have : mertensSum (2 * h + 1) - mertensSum (2 * h) = (μ (2 * h + 1) : ℝ) := by
            unfold mertensSum
            have hsub : Finset.Icc 1 (2 * h + 1) = insert (2 * h + 1) (Finset.Icc 1 (2 * h)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp [Finset.mem_Icc])]; ring
          rw [this]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := 2 * h + 1)
      have h1_le_hα : (1 : ℝ) ≤ (h : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hh1) hα_pos.le
      have htri : |mertensSum n| ≤ |mertensSum h| + |mertensSum (2 * h) - mertensSum h| +
          |mertensSum n - mertensSum (2 * h)| := by
        have hdecomp : mertensSum n = mertensSum h + (mertensSum (2 * h) - mertensSum h) +
            (mertensSum n - mertensSum (2 * h)) := by ring
        have h1 := abs_add_le (mertensSum h + (mertensSum (2 * h) - mertensSum h)) (mertensSum n - mertensSum (2 * h))
        have h2 := abs_add_le (mertensSum h) (mertensSum (2 * h) - mertensSum h)
        have h3 : |mertensSum n| = |mertensSum h + (mertensSum (2 * h) - mertensSum h) + (mertensSum n - mertensSum (2 * h))| := congrArg abs hdecomp
        linarith
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      have h2h_le : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * h ≤ n)
      have hpow_le : (h : ℝ) ^ α ≤ (2 : ℝ) ^ (-α) * (n : ℝ) ^ α := by
        have hmul : ((2 : ℝ) ^ α) * (h : ℝ) ^ α = (2 * (h : ℝ)) ^ α :=
          (Real.mul_rpow (by norm_num) hh_pos.le).symm
        have hle : (2 * (h : ℝ)) ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h2h_le hα_pos.le
        have hinv : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
        calc (h : ℝ) ^ α = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * (h : ℝ) ^ α) := by rw [← mul_assoc, hinv, one_mul]
          _ = (2 : ℝ) ^ (-α) * (2 * (h : ℝ)) ^ α := by rw [hmul]
          _ ≤ (2 : ℝ) ^ (-α) * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hle (by positivity)
      have hh_le_n : (h : ℝ) ^ α ≤ (n : ℝ) ^ α :=
        Real.rpow_le_rpow hh_pos.le (by exact_mod_cast hhn.le) hα_pos.le
      calc |mertensSum n|
          ≤ K * (h : ℝ) ^ α + 2 * Real.sqrt (2 * C + 16) * (h : ℝ) ^ α + 1 := by linarith
        _ ≤ K * (h : ℝ) ^ α + A * (h : ℝ) ^ α := by dsimp [A]; linarith
        _ = (K + A) * (h : ℝ) ^ α := by ring
        _ ≤ (K * (2 : ℝ) ^ (-α) + A) * (n : ℝ) ^ α := by
              -- Even sharper: apply hpow_le only to K term and hh_le_n to A term!
              have := mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ K)
              have hA_nn : 0 ≤ A := by dsimp [A]; positivity
              have := mul_le_mul_of_nonneg_left hh_le_n hA_nn
              nlinarith
        _ ≤ K * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hK_step (by positivity)

/-- **Converse direction (equivalence, NOT proof of either side):**
The Mertens power bound implies `CollectiveEnergyBudget` via `Q_h(c_h) ≤ 2 Q_h(μ) + 2 Q_h(r_h)`. -/
theorem collective_budget_of_mertens_bound
    (hM : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    CollectiveEnergyBudget := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hbd⟩ := hM (ε / 2) (by linarith) (by linarith)
  refine ⟨8 * K ^ 2 * (2 : ℝ) ^ (1 + ε) + 16, by positivity, fun h hh => ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hQmu : shellEnergy h (mobiusTail h) ≤ 4 * K ^ 2 * (2 : ℝ) ^ (1 + ε) * (h : ℝ) ^ (-1 + ε) := by
    rw [shellEnergy_eq_local, localEnergy]
    have hpref : ∀ k ≤ h, (prefixSum (mobiusTail h) k) ^ 2 ≤
        4 * K ^ 2 * (2 : ℝ) ^ (1 + ε) * (h : ℝ) ^ (1 + ε) := by
      intro k hk
      have hdiff : prefixSum (mobiusTail h) k = mertensSum (h + k) - mertensSum h := by
        unfold prefixSum mobiusTail mertensSum
        have hu : Finset.Icc 1 h ∪ Finset.Ioc h (h + k) = Finset.Icc 1 (h + k) := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hd : Disjoint (Finset.Icc 1 h) (Finset.Ioc h (h + k)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        have hsum : ∑ j ∈ Finset.Icc 1 (h + k), (μ j : ℝ) - ∑ j ∈ Finset.Icc 1 h, (μ j : ℝ) =
            ∑ j ∈ Finset.Ioc h (h + k), (μ j : ℝ) := by
          have := Finset.sum_union hd (f := fun j => (μ j : ℝ)); rw [hu] at this; linarith
        rw [hsum]
        refine Finset.sum_nbij' (fun i => h + i + 1) (fun j => j - h - 1) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩
        · intro j hj; exact mem_range.mpr (by have := Finset.mem_Ioc.mp hj; omega)
        · intro i _; omega
        · intro j hj; have := (Finset.mem_Ioc.mp hj).1; omega
        · intro i _; rfl
      rw [hdiff]
      have habs : |mertensSum (h + k) - mertensSum h| ≤ 2 * K * (2 * (h : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2) := by
        have htri := abs_sub (mertensSum (h + k)) (mertensSum h)
        have hk1 : ((h + k : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast (by omega : h + k ≤ 2 * h)
        have hk2 : (h : ℝ) ≤ 2 * (h : ℝ) := by linarith
        have h1 := (hbd (h + k)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hk1 (by linarith)) hK)
        have h2 := (hbd h).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hk2 (by linarith)) hK)
        linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      calc (mertensSum (h + k) - mertensSum h) ^ 2
          ≤ (2 * K * (2 * (h : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2)) ^ 2 := hsq
        _ = 4 * K ^ 2 * ((2 * (h : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2)) ^ 2 := by ring
        _ = 4 * K ^ 2 * (2 * (h : ℝ)) ^ (1 + ε) := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = 4 * K ^ 2 * (2 : ℝ) ^ (1 + ε) * (h : ℝ) ^ (1 + ε) := by
              rw [Real.mul_rpow (by norm_num) hh_pos.le]; ring
    set M := 4 * K ^ 2 * (2 : ℝ) ^ (1 + ε) * (h : ℝ) ^ (1 + ε)
    have htel : (∑ k ∈ range h, (inverseSquareWeight h k - inverseSquareWeight h (k + 1))) +
        inverseSquareWeight h h = inverseSquareWeight h 0 := by
      have hgen : ∀ n : ℕ, (∑ k ∈ range n, (inverseSquareWeight h k - inverseSquareWeight h (k + 1))) +
          inverseSquareWeight h n = inverseSquareWeight h 0 := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ]; linarith
      exact hgen h
    have hq0 : inverseSquareWeight h 0 ≤ 1 / (h : ℝ) ^ 2 := by
      unfold inverseSquareWeight
      exact one_div_le_one_div_of_le (sq_pos_of_pos hh_pos) (by push_cast; nlinarith)
    calc (∑ k ∈ range h, (prefixSum (mobiusTail h) (k + 1)) ^ 2 *
            (inverseSquareWeight h k - inverseSquareWeight h (k + 1))) +
          (prefixSum (mobiusTail h) h) ^ 2 * inverseSquareWeight h h
        ≤ (∑ k ∈ range h, M * (inverseSquareWeight h k - inverseSquareWeight h (k + 1))) +
            M * inverseSquareWeight h h :=
            add_le_add (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
              (hpref (k + 1) (by have := mem_range.mp hk; omega))
              (sub_nonneg.mpr (inverseSquareWeight_decreasing h k)))
              (mul_le_mul_of_nonneg_right (hpref h le_rfl) (inverseSquareWeight_nonneg h h))
      _ = M * inverseSquareWeight h 0 := by rw [← Finset.mul_sum, ← mul_add, htel]
      _ ≤ M * (1 / (h : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hq0 (by positivity)
      _ = 4 * K ^ 2 * (2 : ℝ) ^ (1 + ε) * (h : ℝ) ^ (-1 + ε) := by
            dsimp only [M]
            rw [mul_assoc, mul_one_div, show (h : ℝ) ^ (1 + ε) / (h : ℝ) ^ 2 = (h : ℝ) ^ (-1 + ε) by
              rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_sub hh_pos]; congr 1; ring]
  have hc_eq : blockAvgMobius h = fun n =>
      mobiusTail h n - blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h) n := by
    funext n; unfold blockAvgMobius blockResid; ring
  have hneg_r : shellEnergy h (fun n => -blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h) n) =
      shellEnergy h (blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h)) := by
    unfold shellEnergy gramEnergy; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hpar : shellEnergy h (blockAvgMobius h) ≤
      2 * shellEnergy h (mobiusTail h) +
      2 * shellEnergy h (blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h)) := by
    have h1 := shellEnergy_add_le h (mobiusTail h) (fun n => -blockResid h ⌈Real.sqrt (h : ℝ)⌉₊ (mobiusTail h) n)
    rw [hneg_r] at h1
    simpa [hc_eq, sub_eq_add_neg] using h1
  have hr := high_freq_mobius_energy_le_eight_div_h hh
  have h8 : 8 / (h : ℝ) ≤ 8 * (h : ℝ) ^ (-1 + ε) := by
    calc 8 / (h : ℝ) = 8 * (h : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; ring
      _ ≤ 8 * (h : ℝ) ^ (-1 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by linarith)) (by norm_num)
  linarith

/-- Equivalence theorem (NOT a proof of either side!). -/
theorem collective_budget_iff_mertens_bound :
    CollectiveEnergyBudget ↔
    (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
  ⟨mertens_bound_of_collective_energy_budget, collective_budget_of_mertens_bound⟩

/-- Optional conditional global tail-energy bound:
`J_{H, H * 2^K} ≤ (5 * (2C + 16) / (1 - 2^(-1 + ε))) * H^(-1 + ε)`. -/
theorem global_energy_of_collective_energy_budget (hbudget : CollectiveEnergyBudget)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H K : ℕ, 1 ≤ H →
      finiteMertensEnergy H ((2 ^ K - 1) * H) ≤
      (5 * (2 * C + 16) / (1 - (2 : ℝ) ^ (-1 + ε))) * (H : ℝ) ^ (-1 + ε) := by
  obtain ⟨C, hC, hQ⟩ := shell_energy_of_collective_budget hbudget hε0 hε1
  refine ⟨C, hC, fun H K hH => ?_⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  set r : ℝ := (2 : ℝ) ^ (-1 + ε)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : ∑ j ∈ range K, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hnum : (1 - r ^ K) / (1 - r) = (r ^ K - 1) / (r - 1) := by
      rw [show r ^ K - 1 = -(1 - r ^ K) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
    rw [← hnum]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [pow_nonneg hr_pos.le K]
  calc finiteMertensEnergy H ((2 ^ K - 1) * H)
      ≤ 5 * ∑ j ∈ range K, shellEnergy (2 ^ j * H) (mobiusTail (2 ^ j * H)) :=
          dyadic_mertens_energy_le_five_mul hH
    _ ≤ 5 * ∑ j ∈ range K, (2 * C + 16) * ((2 ^ j * H : ℕ) : ℝ) ^ (-1 + ε) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => hQ (2 ^ j * H) (Nat.mul_pos (by positivity) hH)) (by norm_num)
    _ = 5 * (2 * C + 16) * (H : ℝ) ^ (-1 + ε) * ∑ j ∈ range K, r ^ j := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          push_cast
          rw [Real.mul_rpow (by positivity) hH_pos.le,
              show ((2 : ℝ) ^ j) ^ (-1 + ε) = r ^ j by
                dsimp [r]; rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-1 + ε)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
          ring
    _ ≤ 5 * (2 * C + 16) * (H : ℝ) ^ (-1 + ε) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (5 * (2 * C + 16) / (1 - r)) * (H : ℝ) ^ (-1 + ε) := by ring

/-! ## 6.3 Independent finite Vaughan identity & conditional A11 / RH closures (NO Hybrid imports!) -/

noncomputable def vaughanTerm (X : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * elemKStar (((x.1 : ℝ) * (x.2 : ℝ)) / X)

def shortSet (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 ≤ D ∨ x.2 ≤ D)

def corePairs (D H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)).filter (fun x => D < max x.1 x.2 / Nat.gcd x.1 x.2)

noncomputable def vaughanCoreSum (X ε : ℝ) : ℝ :=
  let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  let D : ℕ := Nat.floor (X ^ ε)
  ∑ x ∈ corePairs D H, vaughanTerm X x

noncomputable def vaughanRem (X ε : ℝ) : ℝ :=
  -(let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    let D : ℕ := Nat.floor (X ^ ε)
    Finset.sum (shortSet D H) (vaughanTerm X) + Finset.sum (badSet D H) (vaughanTerm X))

lemma elemWStar_eq_elemW (v : ℝ) : elemWStar v = elemW v := by
  unfold elemWStar elemW RH.A11.Elem.eA RH.A11.Elem.eB RH.A11.Elem.eC
  simp only [Set.indicator_apply, Set.mem_Ico]
  by_cases h1 : (6 : ℝ) / 5 ≤ v ∧ v < 3 / 2
  · have h2 : ¬((3 : ℝ) / 2 ≤ v ∧ v < 15 / 8) := fun h => by linarith [h1.2, h.1]
    simp [h1, h2]
  · by_cases h2 : (3 : ℝ) / 2 ≤ v ∧ v < 15 / 8 <;> simp [h1, h2]

theorem moebius_eq_neg_vaughan_sum {H n : ℕ} (hlo : H < n) (hhi : n < (H + 1) ^ 2) :
    (μ n : ℝ) =
      - ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℝ) * (μ x.2 : ℝ) := by
  have hn_pos : 0 < n := by omega
  suffices hZ : (μ n : ℤ) =
      - ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          (μ x.1 : ℤ) * (μ x.2 : ℤ) by exact_mod_cast hZ
  let μlo : ArithmeticFunction ℤ := ⟨fun k => if k ≤ H then μ k else 0, by simp⟩
  let μhi : ArithmeticFunction ℤ := μ - μlo
  have hzero_hi : (μhi * μhi * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [ArithmeticFunction.mul_apply]; apply Finset.sum_eq_zero; intro ab hab
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hμhi_sq : (μhi * μhi) ab.1 = 0 := by
      rw [ArithmeticFunction.mul_apply]; apply Finset.sum_eq_zero; intro de hde
      have hdm := (Nat.mem_divisorsAntidiagonal.mp hde).1
      by_cases hd : de.1 ≤ H
      · change (μ de.1 - (if de.1 ≤ H then μ de.1 else 0)) * _ = 0; simp [hd]
      · by_cases he : de.2 ≤ H
        · change _ * (μ de.2 - (if de.2 ≤ H then μ de.2 else 0)) = 0; simp [he]
        · exfalso
          have h1 : (H + 1) ^ 2 ≤ de.1 * de.2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have hab2 : 0 < ab.2 := by
            by_contra h0; push Not at h0
            have : ab.2 = 0 := Nat.eq_zero_of_le_zero h0
            rw [this, mul_zero] at hmul; omega
          have hab1 : ab.1 ≤ n := by
            calc ab.1 = ab.1 * 1 := (mul_one _).symm
              _ ≤ ab.1 * ab.2 := Nat.mul_le_mul_left _ hab2
              _ = n := hmul
          omega
    simp [hμhi_sq]
  have hζ_id : μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = (1 : ArithmeticFunction ℤ) :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have hexp : μhi * μhi * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
      μ - (μlo + μlo) + μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    have h1 : μhi * μhi = μ * μ - μ * μlo - μlo * μ + μlo * μlo := by dsimp [μhi]; ring
    rw [h1, mul_comm μlo μ]
    calc (μ * μ - μ * μlo - μ * μlo + μlo * μlo) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
        = μ * (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) -
          (μlo + μlo) * (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) +
          μlo * μlo * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by ring
      _ = _ := by rw [hζ_id]; ring
  rw [hexp] at hzero_hi
  have hμlo_n : μlo n = 0 := by change (if n ≤ H then μ n else 0) = 0; simp [not_le.mpr hlo]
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
      · intro ab hab; have h := Nat.mem_divisorsAntidiagonal.mp hab
        exact Nat.mem_divisors.mpr ⟨⟨ab.2, h.1.symm⟩, hn_pos.ne'⟩
      · intro a ha b hb heq
        have ha' := Nat.mem_divisorsAntidiagonal.mp ha
        have hb' := Nat.mem_divisorsAntidiagonal.mp hb
        have hpos : 0 < a.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at ha'; omega
        dsimp only at heq
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (ha'.1.trans (hb'.1.symm.trans (by rw [heq]))))
      · intro k hk; obtain ⟨⟨m, hm⟩, _⟩ := Nat.mem_divisors.mp hk
        exact ⟨(k, m), Nat.mem_divisorsAntidiagonal.mpr ⟨hm.symm, hn_pos.ne'⟩, rfl⟩
      · intro ab hab; have h := Nat.mem_divisorsAntidiagonal.mp hab
        have hb_pos : ab.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; omega
        simp [ArithmeticFunction.zeta_apply, hb_pos]
    rw [hleft]
    rw [Finset.sum_congr rfl fun k _ => ArithmeticFunction.mul_apply, Finset.sum_sigma']
    let bigSet := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun x => x.1 * x.2 ∣ n)
    have hbij : ∑ p ∈ n.divisors.sigma (fun k => k.divisorsAntidiagonal), μlo p.2.1 * μlo p.2.2 =
        ∑ x ∈ bigSet, μlo x.1 * μlo x.2 := by
      refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_sigma] at hp
        have hk := (Nat.mem_divisors.mp hp.1).1
        have hde := Nat.mem_divisorsAntidiagonal.mp hp.2
        have h1pos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hde; exact hde.2 hde.1.symm
        have h2pos : 0 < p.2.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hde; exact hde.2 hde.1.symm
        have hkn : p.1 ≤ n := Nat.le_of_dvd hn_pos hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1pos, (Nat.le_mul_of_pos_right _ h2pos).trans (hde.1 ▸ hkn)⟩,
           Finset.mem_Icc.mpr ⟨h2pos, (Nat.le_mul_of_pos_left _ h1pos).trans (hde.1 ▸ hkn)⟩⟩,
           by rw [hde.1]; exact hk⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp1 hp2
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hp1.2).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hp2.2).1
        dsimp only at heq
        exact Sigma.ext (h1.symm.trans (by rw [heq]; exact h2)) (heq_of_eq heq)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx; have hmem := Finset.mem_product.mp hx'.1
        have h1 := (Finset.mem_Icc.mp hmem.1).1; have h2 := (Finset.mem_Icc.mp hmem.2).1
        exact ⟨⟨x.1 * x.2, x⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hx'.2, hn_pos.ne'⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by positivity⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hsub : ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n) ⊆ bigSet := by
      intro x hx; have hx' := Finset.mem_filter.mp hx; have hmem := Finset.mem_product.mp hx'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2.trans hlo.le⟩,
         Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.2).1, (Finset.mem_Icc.mp hmem.2).2.trans hlo.le⟩⟩, hx'.2⟩
    calc ∑ x ∈ bigSet, μlo x.1 * μlo x.2
        = ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n), μlo x.1 * μlo x.2 := by
            symm; refine Finset.sum_subset hsub fun x hx hnot => ?_
            have hdiv := (Finset.mem_filter.mp hx).2
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
            by_cases h1 : x.1 ≤ H
            · have h2 : ¬ x.2 ≤ H := fun h2 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, h1⟩,
                 Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.2).1, h2⟩⟩, hdiv⟩)
              change _ * (if x.2 ≤ H then μ x.2 else 0) = 0; simp [h2]
            · change (if x.1 ≤ H then μ x.1 else 0) * _ = 0; simp [h1]
      _ = ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n), (μ x.1 : ℤ) * (μ x.2 : ℤ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
            change (if x.1 ≤ H then μ x.1 else 0) * (if x.2 ≤ H then μ x.2 else 0) = _
            simp [(Finset.mem_Icc.mp hmem.1).2, (Finset.mem_Icc.mp hmem.2).2]
  linarith [hval, hconv_eq]

theorem elemT_eq_neg_vaughanCoreSum_add_rem {X ε : ℝ} (hX : 2 ≤ X) :
    elemT X = -vaughanCoreSum X ε + vaughanRem X ε := by
  have hX_pos : 0 < X := by linarith
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  set D : ℕ := Nat.floor (X ^ ε)
  have hCX_nn : 0 ≤ PTATGKernelAndHybridBridge.eC * X := by unfold PTATGKernelAndHybridBridge.eC; linarith
  have hH_lt : (H : ℝ) < RH.A11.Elem.eA * X := by
    have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : PTATGKernelAndHybridBridge.eC * X < (RH.A11.Elem.eA * X) ^ 2 := by
      unfold PTATGKernelAndHybridBridge.eC RH.A11.Elem.eA; nlinarith
    exact lt_of_le_of_lt hH_le ((Real.sqrt_lt' (by unfold RH.A11.Elem.eA; linarith)).mpr hsq)
  have hH_sq : PTATGKernelAndHybridBridge.eC * X < ((H + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : Real.sqrt (PTATGKernelAndHybridBridge.eC * X) < ((H + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hCX_nn] at hsq
  have hfull : elemT X = -∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x := by
    rw [elemT_eq_finset_two_intervals hX_pos]
    let S_n : Finset ℕ := Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eC * X))
    have hLHS :
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) -
        (∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
          if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ)) =
        ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      have hAB := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hX_pos.le)
      have hBC := Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX_pos.le)
      have hsplit_S : S_n = Finset.Ico (Nat.ceil (RH.A11.Elem.eA * X)) (Nat.ceil (RH.A11.Elem.eB * X)) ∪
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
        have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eA at hlo_n; linarith
        rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
        unfold elemWStar RH.A11.Elem.eA RH.A11.Elem.eB at *; simp [hlo_n, hhi_n]
      have h2 : ∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
          -∑ n ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB * X)) (Nat.ceil (RH.A11.Elem.eC * X)),
            if n = 0 then (0 : ℝ) else ((μ n : ℤ) : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n hn => ?_
        have hlo_n := (ceil_mul_le_iff_le_div hX_pos n).mp (Finset.mem_Ico.mp hn).1
        have hhi_n := (lt_ceil_mul_iff_div_lt hX_pos n).mp (Finset.mem_Ico.mp hn).2
        have hpos_n : n ≠ 0 := by intro h0; subst h0; simp at hlo_n; unfold RH.A11.Elem.eB at hlo_n; linarith
        rw [ite_eq_right hpos_n, ← elemWStar_eq_elemW]
        unfold elemWStar RH.A11.Elem.eB RH.A11.Elem.eC at *
        have hnot1 : ¬((6 : ℝ) / 5 ≤ (n : ℝ) / X ∧ (n : ℝ) / X < 3 / 2) := fun h => by linarith [h.2, hlo_n]
        simp [hnot1, hlo_n, hhi_n]
      rw [h1, h2]; ring
    rw [hLHS]
    have hsub : ∑ n ∈ S_n, ((μ n : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        -∑ n ∈ S_n, ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n hn => ?_
      have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      have hhi_r : (n : ℝ) < RH.A11.Elem.eC * X := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
      have hlo_n : H < n := by exact_mod_cast lt_of_lt_of_le hH_lt hlo_r
      have hhi_n : n < (H + 1) ^ 2 := by
        have : (n : ℝ) < ((H + 1 : ℕ) : ℝ) ^ 2 :=
          lt_trans hhi_r (by simpa [PTATGKernelAndHybridBridge.eC, RH.A11.Elem.eC] using hH_sq)
        exact_mod_cast this
      rw [moebius_eq_neg_vaughan_sum hlo_n hhi_n, neg_div, neg_mul]
      rw [show (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
            ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)) =
          (∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 ∣ n),
            (μ x.1 : ℝ) * (μ x.2 : ℝ)) / (n : ℝ) * elemW ((n : ℝ) / X) by rw [Finset.sum_div, Finset.sum_mul]]
    rw [hsub]; congr 1
    let sq := (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)
    have hswap : ∑ n ∈ S_n, ∑ x ∈ sq.filter (fun x => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) =
        ∑ x ∈ sq, ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n),
          ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) := by
      calc _ = ∑ n ∈ S_n, ∑ x ∈ sq, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
            Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
        _ = ∑ x ∈ sq, ∑ n ∈ S_n, if x.1 * x.2 ∣ n then ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X) else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    rw [hswap]; refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_product.mp hx
    have hde_pos : 0 < x.1 * x.2 := Nat.mul_pos (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1
    have hde_rpos : (0 : ℝ) < (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hde_pos
    set y : ℝ := ((x.1 : ℝ) * (x.2 : ℝ)) / X
    have hy_pos : 0 < y := div_pos hde_rpos hX_pos
    unfold vaughanTerm elemKStar; rw [Finset.mul_sum]
    have hmem_iff : ∀ m : ℕ, 1 ≤ m →
        (x.1 * x.2 * m ∈ S_n ↔ (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC) := by
      intro m _
      have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by dsimp [y]; push_cast; ring
      simp only [S_n, Finset.mem_Ico, Set.mem_Ico, ceil_mul_le_iff_le_div hX_pos, lt_ceil_mul_iff_div_lt hX_pos, heq_r]
    let Mset : Finset ℕ := (Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊).filter
      (fun m : ℕ => (m : ℝ) * y ∈ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC)
    calc ∑ n ∈ S_n.filter (fun n => x.1 * x.2 ∣ n), ((μ x.1 : ℝ) * (μ x.2 : ℝ) / (n : ℝ)) * elemW ((n : ℝ) / X)
        = ∑ m ∈ Mset, ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
            refine Finset.sum_nbij' (fun n => n / (x.1 * x.2)) (fun m => x.1 * x.2 * m) ?_ ?_ ?_ ?_ ?_
            · intro n hn; have hn' := Finset.mem_filter.mp hn; obtain ⟨m, hm⟩ := hn'.2
              rw [hm, Nat.mul_div_cancel_left m hde_pos]
              have hm1 : 1 ≤ m := by
                by_contra h0; have : m = 0 := by omega
                rw [this, mul_zero] at hm
                have hlo_r : RH.A11.Elem.eA * X ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Ico.mp hn'.1).1)
                rw [hm] at hlo_r; simp at hlo_r; unfold RH.A11.Elem.eA at hlo_r; linarith
              have hmem := (hmem_iff m hm1).mp (by rw [← hm]; exact hn'.1)
              have hm_le : m ≤ ⌊((15 : ℝ) / 8) / y⌋₊ :=
                Nat.le_floor ((le_div_iff₀ hy_pos).mpr (by unfold RH.A11.Elem.eC at hmem; linarith [hmem.2]))
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hmem⟩
            · intro m hm; have hm' := Finset.mem_filter.mp hm
              exact Finset.mem_filter.mpr ⟨(hmem_iff m (Finset.mem_Icc.mp hm'.1).1).mpr hm'.2, ⟨m, rfl⟩⟩
            · intro n hn; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2; rw [hm, Nat.mul_div_cancel_left m hde_pos]
            · intro m _; exact Nat.mul_div_cancel_left m hde_pos
            · intro n hn; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hn).2
              rw [hm, Nat.mul_div_cancel_left m hde_pos, elemWStar_eq_elemW]
              have heq_r : ((x.1 * x.2 * m : ℕ) : ℝ) / X = (m : ℝ) * y := by dsimp [y]; push_cast; ring
              rw [heq_r]; push_cast; ring
      _ = ∑ m ∈ Finset.Icc 1 ⌊((15 : ℝ) / 8) / y⌋₊,
            ((μ x.1 : ℝ) * (μ x.2 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) * (elemWStar ((m : ℝ) * y) / (m : ℝ)) := by
            dsimp only [Mset]; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
            have hnot_ico : (m : ℝ) * y ∉ Set.Ico RH.A11.Elem.eA RH.A11.Elem.eC := fun h => hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
            rw [elemWStar_eq_elemW, elemW_eq_zero_of_not_mem hnot_ico]; simp
  have hpart :
      ∑ x ∈ (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H), vaughanTerm X x =
      (∑ x ∈ shortSet D H, vaughanTerm X x) + (∑ x ∈ badSet D H, vaughanTerm X x) +
      (∑ x ∈ corePairs D H, vaughanTerm X x) := by
    have hsplit1 : (Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H) = shortSet D H ∪ ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)) := by
      ext ⟨d, e⟩; simp only [shortSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj1 : Disjoint (shortSet D H) ((Finset.Ioc D H) ×ˢ (Finset.Ioc D H)) := by
      rw [Finset.disjoint_left]; intro ⟨d, e⟩ h1 h2
      simp only [shortSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2; omega
    have hsplit2 : (Finset.Ioc D H) ×ˢ (Finset.Ioc D H) = badSet D H ∪ corePairs D H := by
      ext ⟨d, e⟩; simp only [badSet, corePairs, Finset.mem_union, Finset.mem_filter]
      by_cases h : max d e / Nat.gcd d e ≤ D <;> simp [h, not_lt.mpr, lt_of_not_ge]
    have hdisj2 : Disjoint (badSet D H) (corePairs D H) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hb := (Finset.mem_filter.mp h1).2; have hc := (Finset.mem_filter.mp h2).2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]; ring
  rw [hfull, hpart]; unfold vaughanCoreSum vaughanRem; ring

theorem vaughanRem_abs_le {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε) :
    |vaughanRem X ε| ≤ 6 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
  have hX_pos : 0 < X := by linarith
  set H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
  set D : ℕ := Nat.floor (X ^ ε)
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) := Nat.floor_le (Real.sqrt_nonneg _)
  have _ := hε0; have hD_le : (D : ℝ) ≤ X ^ ε := Nat.floor_le (Real.rpow_pos_of_pos hX_pos ε).le
  have hC_pos : 0 < PTATGKernelAndHybridBridge.eC := by unfold PTATGKernelAndHybridBridge.eC; norm_num
  have hpow : X ^ ε * X ^ ((1 : ℝ) / 2) / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX_pos, show X ^ (ε + 1 / 2) / X = X ^ (ε + 1 / 2) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]; congr 1; ring
  have hsqrt_eq : Real.sqrt (PTATGKernelAndHybridBridge.eC * X) =
      Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hC_pos.le, Real.sqrt_eq_rpow X]
  have hshort_card : ((shortSet D H).card : ℝ) ≤ 2 * (D : ℝ) * (H : ℝ) := by
    have hsub : shortSet D H ⊆
        ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 H)) ∪ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 D)) := by
      intro ⟨d, e⟩ hx
      simp only [shortSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union] at hx ⊢
      rcases hx.2 with hd | he
      · left; exact ⟨⟨hx.1.1.1, hd⟩, hx.1.2⟩
      · right; exact ⟨hx.1.1, ⟨hx.1.2.1, he⟩⟩
    have hnat : (shortSet D H).card ≤ D * H + H * D := by
      calc (shortSet D H).card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ = D * H + H * D := by simp [Finset.card_product]
    have hr : ((shortSet D H).card : ℝ) ≤ (D : ℝ) * (H : ℝ) + (H : ℝ) * (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hshort_bd : |∑ x ∈ shortSet D H, vaughanTerm X x| ≤
      3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
    have hterm : ∀ x ∈ shortSet D H, |vaughanTerm X x| ≤ 3 / (2 * X) := by
      intro x hx; have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      exact elemTerm_abs_le_three_halves_div_X (Finset.mem_Icc.mp hx'.1).1 (Finset.mem_Icc.mp hx'.2).1 hX_pos
    calc |∑ x ∈ shortSet D H, vaughanTerm X x|
        ≤ ∑ x ∈ shortSet D H, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((shortSet D H).card : ℝ) * (3 / (2 * X)) := by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (2 * (D : ℝ) * (H : ℝ)) * (3 / (2 * X)) := mul_le_mul_of_nonneg_right hshort_card (by positivity)
      _ = 3 * ((D : ℝ) * (H : ℝ)) / X := by ring
      _ ≤ 3 * (X ^ ε * Real.sqrt (PTATGKernelAndHybridBridge.eC * X)) / X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hD_le hH_le (Nat.cast_nonneg H) (Real.rpow_pos_of_pos hX_pos ε).le) (by norm_num)) hX_pos.le
      _ = 3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by rw [hsqrt_eq]; ring_nf; rw [← hpow]; ring
  have hbad_bd : |∑ x ∈ badSet D H, vaughanTerm X x| ≤
      3 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
    have hmu_le : ∀ d : ℕ, |(μ d : ℝ)| ≤ 1 := fun d => by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    simpa [vaughanTerm] using rational_direction_rem_bound D H hX_pos hH_le hD_le (fun d => (μ d : ℝ)) hmu_le
  unfold vaughanRem; rw [abs_neg]
  exact (abs_add_le _ _).trans (by linarith [add_le_add hshort_bd hbad_bd])

/-- **Conditional A11 producer** from `CollectiveEnergyBudget` (NO Hybrid imports!). -/
theorem a11_producer_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → |elemT X| ≤ K * X ^ (-1 / 2 + ε) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hM⟩ := mertens_bound_of_collective_energy_budget hbudget (ε / 2) (by linarith) (by linarith)
  have hInt := mertensHarm_interval_abs_le_five_mul hε0 hε1 hK hM
  have hT := elemT_abs_le_ten_mul hε0 hε1 hK hInt
  refine ⟨10 * K, by linarith, fun X hX => ?_⟩
  rw [elemT_eq_second_diff_mertensHarm (by linarith : 0 < X)]
  have heA : RH.A11.Elem.eA = PTATGKernelAndHybridBridge.eA := by unfold RH.A11.Elem.eA PTATGKernelAndHybridBridge.eA; norm_num
  have heB : RH.A11.Elem.eB = PTATGKernelAndHybridBridge.eB := by unfold RH.A11.Elem.eB PTATGKernelAndHybridBridge.eB; norm_num
  have heC : RH.A11.Elem.eC = PTATGKernelAndHybridBridge.eC := by unfold RH.A11.Elem.eC PTATGKernelAndHybridBridge.eC; norm_num
  have hm : ∀ N : ℕ, RH.A11.Arith.mertensHarm N = PTATGKernelAndHybridBridge.mertensHarm N := fun _ => rfl
  rw [heA, heB, heC, hm, hm, hm]
  exact hT X hX

/-- **Conditional Vaughan core-pair producer** from `CollectiveEnergyBudget`
(actual finite `vaughanCoreSum`, zero free `hsplit`/`hrem`, zero Hybrid imports!). -/
theorem vaughan_core_pair_bound_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X → |vaughanCoreSum X ε| ≤ K * X ^ (-1 / 2 + ε) := by
  intro ε hε0 hε1
  obtain ⟨K, hK, hT⟩ := a11_producer_of_collective_energy_budget hbudget ε hε0 hε1
  refine ⟨K + 6 * Real.sqrt PTATGKernelAndHybridBridge.eC, by positivity, fun X hX => ?_⟩
  have hsplit := elemT_eq_neg_vaughanCoreSum_add_rem (ε := ε) hX
  have hrem := vaughanRem_abs_le hX hε0
  have heq : vaughanCoreSum X ε = vaughanRem X ε - elemT X := by linarith
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [hT X (by linarith), hrem])

/-- **Conditional closure to Mathlib's `RiemannHypothesis`:**
`hbudget : CollectiveEnergyBudget` is an EXPLICIT open hypothesis.
This is **NOT** an unconditional or parameter-free proof of RH! -/
theorem riemannHypothesis_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_elem_producer fun ε hε0 hε1 => ?_
  obtain ⟨K, _, hT⟩ := a11_producer_of_collective_energy_budget hbudget ε hε0 hε1
  exact ⟨K, fun X hX => by linarith [(abs_le.mp (hT X hX)).1]⟩

end CasuCasu.EnergyToA11
