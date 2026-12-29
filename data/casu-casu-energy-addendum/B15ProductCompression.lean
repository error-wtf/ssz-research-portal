import Mathlib
import A11CoprimeReduction

/-!
# B15ProductCompression — Cubefree Compression of the Finite Vaughan Sum

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `sorry`, zero extra axioms).

Proves:
1. `vaughanCoeff H m`: `∑_{d, e ∈ [1, H], d * e = m} μ d * μ e`.
2. `truncDivCount M n`: `#{a ∣ n : a ≤ M ∧ n / a ≤ M}`.
3. `vaughanCoeff_eq_zero_of_not_cubefree`: vanishes whenever `m = 0` or `∃ p prime, p ^ 3 ∣ m`.
4. `vaughanCoeff_sqf_mul_sq`: for squarefree coprime nonzero `g, n`,
   `vaughanCoeff H (g ^ 2 * n) = μ n * truncDivCount (H / g) n`.
5. `neg_elemT_eq_compressed_sum`: exact B15.5 compression of `-elemT X` into outer squarefree
   scale `g ∈ [1, H]` and inner primitive variable `n ∈ [1, (H / g)²]` coprime to `g`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B15ProductCompression

open CasuCasu.EnergyToA11 CasuCasu.A11CoprimeReduction
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge RH.A11.Dirichlet

/-- Finite Vaughan product coefficient `c_H(m) = ∑_{1 ≤ d, e ≤ H, d * e = m} μ(d) μ(e)`. -/
def vaughanCoeff (H m : ℕ) : ℤ :=
  ∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 = m), μ x.1 * μ x.2

/-- Truncated divisor count `N_M(n) = #{a ∣ n : a ≤ M ∧ n / a ≤ M}`. -/
def truncDivCount (M n : ℕ) : ℕ :=
  (n.divisors.filter (fun a => a ≤ M ∧ n / a ≤ M)).card

/-- `vaughanCoeff H 0 = 0` since every index pair satisfies `d * e ≥ 1`. -/
theorem vaughanCoeff_zero (H : ℕ) : vaughanCoeff H 0 = 0 := by
  unfold vaughanCoeff
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨hprod, hmul⟩
  rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
  have hpos : 0 < x.1 * x.2 := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
  omega

/-- `vaughanCoeff H m = 0` whenever `m` is divisible by the cube of a prime. -/
theorem vaughanCoeff_eq_zero_of_not_cubefree {H m : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ m) : vaughanCoeff H m = 0 := by
  obtain ⟨p, hp, hp3⟩ := h
  unfold vaughanCoeff
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases Finset.mem_filter.mp hx with ⟨hprod, hmul⟩
  rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
  have hx1_ne : x.1 ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
  have hx2_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
  have hm_ne : m ≠ 0 := by rw [← hmul]; exact mul_ne_zero hx1_ne hx2_ne
  have hfac : 3 ≤ (x.1 * x.2).factorization p := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero) hm_ne).mpr hp3 p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
      ← hmul] at hle
    exact hle
  rw [Nat.factorization_mul hx1_ne hx2_ne, Finsupp.add_apply] at hfac
  have hor : 2 ≤ x.1.factorization p ∨ 2 ≤ x.2.factorization p := by omega
  rcases hor with h1 | h2
  · have hnsq : ¬ Squarefree x.1 := by
      intro hsq
      have hle := (Nat.squarefree_iff_factorization_le_one hx1_ne).mp hsq p
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
  · have hnsq : ¬ Squarefree x.2 := by
      intro hsq
      have hle := (Nat.squarefree_iff_factorization_le_one hx2_ne).mp hsq p
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, mul_zero]

/-- Exact evaluation of `vaughanCoeff H (g² * n)` for nonzero coprime squarefree `g, n`. -/
theorem vaughanCoeff_sqf_mul_sq {H g n : ℕ}
    (hg : Squarefree g) (hn : Squarefree n) (hcop : Nat.Coprime g n)
    (hg0 : g ≠ 0) (hn0 : n ≠ 0) :
    vaughanCoeff H (g ^ 2 * n) = μ n * (truncDivCount (H / g) n : ℤ) := by
  unfold vaughanCoeff truncDivCount
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set S_all := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => x.1 * x.2 = g ^ 2 * n)
  set S_sqf := S_all.filter (fun x => Squarefree x.1 ∧ Squarefree x.2)
  have hdrop : ∑ x ∈ S_all, μ x.1 * μ x.2 = ∑ x ∈ S_sqf, μ x.1 * μ x.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun x => Squarefree x.1 ∧ Squarefree x.2)]
    have hzero : ∑ x ∈ S_all.filter (fun x => ¬ (Squarefree x.1 ∧ Squarefree x.2)),
        μ x.1 * μ x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hns := (Finset.mem_filter.mp hx).2
      by_cases h1 : Squarefree x.1
      · have h2 : ¬ Squarefree x.2 := fun h2 => hns ⟨h1, h2⟩
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h2, mul_zero]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1, zero_mul]
    rw [hzero, add_zero]
  rw [hdrop]
  set T_div := n.divisors.filter (fun a => a ≤ H / g ∧ n / a ≤ H / g)
  have hbij : ∑ x ∈ S_sqf, μ x.1 * μ x.2 = ∑ _a ∈ T_div, μ n := by
    refine Finset.sum_nbij' (fun x => x.1 / g) (fun a => (g * a, g * (n / a))) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_all, hsq1, hsq2⟩
      rcases Finset.mem_filter.mp hx_all with ⟨hprod, hmul⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd_ne : x.1 ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have he_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
      have hg_dvd : g ∣ x.1 ∧ g ∣ x.2 := by
        have hfac_eq : ∀ p : ℕ, 2 * g.factorization p + n.factorization p =
            x.1.factorization p + x.2.factorization p := fun p => by
          have := congrArg (fun k : ℕ => k.factorization p) hmul
          rw [Nat.factorization_mul hd_ne he_ne,
            Nat.factorization_mul (pow_ne_zero 2 hg0) hn0,
            Nat.factorization_pow] at this
          simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this.symm
        have h1_le : ∀ p : ℕ, x.1.factorization p ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hd_ne).mp hsq1
        have h2_le : ∀ p : ℕ, x.2.factorization p ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one he_ne).mp hsq2
        have hg_le : ∀ p : ℕ, g.factorization p ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hg0).mp hg
        constructor
        · rw [← Nat.factorization_le_iff_dvd hg0 hd_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
        · rw [← Nat.factorization_le_iff_dvd hg0 he_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
      have hmul_ab : (x.1 / g) * (x.2 / g) = n := by
        have h1 : g * (x.1 / g) = x.1 := Nat.mul_div_cancel' hg_dvd.1
        have h2 : g * (x.2 / g) = x.2 := Nat.mul_div_cancel' hg_dvd.2
        have h3 : g ^ 2 * ((x.1 / g) * (x.2 / g)) = g ^ 2 * n := by
          calc g ^ 2 * ((x.1 / g) * (x.2 / g))
              = (g * (x.1 / g)) * (g * (x.2 / g)) := by ring
            _ = x.1 * x.2 := by rw [h1, h2]
            _ = g ^ 2 * n := hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) h3
      have ha_dvd : x.1 / g ∣ n := ⟨x.2 / g, hmul_ab.symm⟩
      have ha_pos : 0 < x.1 / g := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 hg_dvd.1) hg_pos
      have hb_eq : n / (x.1 / g) = x.2 / g := by
        rw [← hmul_ab, Nat.mul_div_cancel_left _ ha_pos]
      have ha_le : x.1 / g ≤ H / g := Nat.div_le_div_right (Finset.mem_Icc.mp hd).2
      have hb_le : n / (x.1 / g) ≤ H / g := by
        rw [hb_eq]; exact Nat.div_le_div_right (Finset.mem_Icc.mp he).2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd, hn0⟩, ha_le, hb_le⟩
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_div, ha_le, hb_le⟩
      have ha_dvd : a ∣ n := Nat.dvd_of_mem_divisors ha_div
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha_div
      have hmul_ab : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
      have hb_pos : 0 < n / a := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hmul_ab; exact hn0 hmul_ab.symm
      have hga_le : g * a ≤ H := (Nat.le_div_iff_mul_le hg_pos).mp ha_le |>.trans_eq' (mul_comm a g)
      have hgb_le : g * (n / a) ≤ H :=
        (Nat.le_div_iff_mul_le hg_pos).mp hb_le |>.trans_eq' (mul_comm (n / a) g)
      have hcop_ga : Nat.Coprime g a := hcop.coprime_dvd_right ha_dvd
      have hcop_gb : Nat.Coprime g (n / a) := hcop.coprime_dvd_right ⟨a, by rw [mul_comm]; exact hmul_ab.symm⟩
      have hsq_a : Squarefree a := hn.squarefree_of_dvd ha_dvd
      have hsq_b : Squarefree (n / a) := hn.squarefree_of_dvd ⟨a, by rw [mul_comm]; exact hmul_ab.symm⟩
      have hsq_ga : Squarefree (g * a) := Nat.squarefree_mul_iff.mpr ⟨hcop_ga, hg, hsq_a⟩
      have hsq_gb : Squarefree (g * (n / a)) := Nat.squarefree_mul_iff.mpr ⟨hcop_gb, hg, hsq_b⟩
      have hmul_eq : (g * a) * (g * (n / a)) = g ^ 2 * n := by
        calc (g * a) * (g * (n / a)) = g ^ 2 * (a * (n / a)) := by ring
          _ = g ^ 2 * n := by rw [hmul_ab]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos ha_pos, hga_le⟩,
             Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hb_pos, hgb_le⟩⟩,
           hmul_eq⟩,
         hsq_ga, hsq_gb⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_all, hsq1, hsq2⟩
      rcases Finset.mem_filter.mp hx_all with ⟨hprod, hmul⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd_ne : x.1 ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have he_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
      have hg_dvd : g ∣ x.1 ∧ g ∣ x.2 := by
        have hfac_eq : ∀ p : ℕ, 2 * g.factorization p + n.factorization p =
            x.1.factorization p + x.2.factorization p := fun p => by
          have := congrArg (fun k : ℕ => k.factorization p) hmul
          rw [Nat.factorization_mul hd_ne he_ne,
            Nat.factorization_mul (pow_ne_zero 2 hg0) hn0,
            Nat.factorization_pow] at this
          simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this.symm
        have h1_le := (Nat.squarefree_iff_factorization_le_one hd_ne).mp hsq1
        have h2_le := (Nat.squarefree_iff_factorization_le_one he_ne).mp hsq2
        have hg_le := (Nat.squarefree_iff_factorization_le_one hg0).mp hg
        constructor
        · rw [← Nat.factorization_le_iff_dvd hg0 hd_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
        · rw [← Nat.factorization_le_iff_dvd hg0 he_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
      have h1 : g * (x.1 / g) = x.1 := Nat.mul_div_cancel' hg_dvd.1
      have h2 : g * (x.2 / g) = x.2 := Nat.mul_div_cancel' hg_dvd.2
      have hmul_ab : (x.1 / g) * (x.2 / g) = n := by
        have h3 : g ^ 2 * ((x.1 / g) * (x.2 / g)) = g ^ 2 * n := by
          calc g ^ 2 * ((x.1 / g) * (x.2 / g))
              = (g * (x.1 / g)) * (g * (x.2 / g)) := by ring
            _ = x.1 * x.2 := by rw [h1, h2]
            _ = g ^ 2 * n := hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) h3
      have ha_pos : 0 < x.1 / g := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 hg_dvd.1) hg_pos
      have hb_eq : n / (x.1 / g) = x.2 / g := by
        rw [← hmul_ab, Nat.mul_div_cancel_left _ ha_pos]
      exact Prod.ext h1 (by rw [hb_eq, h2])
    · intro a _; dsimp only; exact Nat.mul_div_cancel_left a hg_pos
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_all, hsq1, hsq2⟩
      rcases Finset.mem_filter.mp hx_all with ⟨hprod, hmul⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd_ne : x.1 ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have he_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
      have hg_dvd : g ∣ x.1 ∧ g ∣ x.2 := by
        have hfac_eq : ∀ p : ℕ, 2 * g.factorization p + n.factorization p =
            x.1.factorization p + x.2.factorization p := fun p => by
          have := congrArg (fun k : ℕ => k.factorization p) hmul
          rw [Nat.factorization_mul hd_ne he_ne,
            Nat.factorization_mul (pow_ne_zero 2 hg0) hn0,
            Nat.factorization_pow] at this
          simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this.symm
        have h1_le := (Nat.squarefree_iff_factorization_le_one hd_ne).mp hsq1
        have h2_le := (Nat.squarefree_iff_factorization_le_one he_ne).mp hsq2
        have hg_le := (Nat.squarefree_iff_factorization_le_one hg0).mp hg
        constructor
        · rw [← Nat.factorization_le_iff_dvd hg0 hd_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
        · rw [← Nat.factorization_le_iff_dvd hg0 he_ne]
          intro p; have := hfac_eq p; have := h1_le p; have := h2_le p; have := hg_le p; omega
      set a := x.1 / g
      set b := x.2 / g
      have h1 : x.1 = g * a := (Nat.mul_div_cancel' hg_dvd.1).symm
      have h2 : x.2 = g * b := (Nat.mul_div_cancel' hg_dvd.2).symm
      have hmul_ab : a * b = n := by
        have h3 : g ^ 2 * (a * b) = g ^ 2 * n := by
          calc g ^ 2 * (a * b) = (g * a) * (g * b) := by ring
            _ = x.1 * x.2 := by rw [← h1, ← h2]
            _ = g ^ 2 * n := hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) h3
      have hcop_ga : Nat.Coprime g a := hcop.coprime_dvd_right ⟨b, hmul_ab.symm⟩
      have hcop_gb : Nat.Coprime g b := hcop.coprime_dvd_right ⟨a, by rw [mul_comm]; exact hmul_ab.symm⟩
      have hcop_ab : Nat.Coprime a b := (Nat.squarefree_mul_iff.mp (hmul_ab.symm ▸ hn)).1
      have hmu_g_sq : μ g * μ g = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hg, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [h1, h2,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ga,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gb]
      calc (μ g * μ a) * (μ g * μ b) = (μ g * μ g) * (μ a * μ b) := by ring
        _ = 1 * μ (a * b) := by
          rw [hmu_g_sq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab]
        _ = μ n := by rw [one_mul, hmul_ab]
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact B15.5 compressed representation of `-elemT X` by squarefree common scale `g`
and primitive product `n = a * b` with `gcd(n, g) = 1`. -/
theorem neg_elemT_eq_compressed_sum {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X));
    -elemT X =
      ∑ g ∈ Finset.Icc 1 H, ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
        ∑ n ∈ (Finset.Icc 1 ((H / g) ^ 2)).filter (fun n => Nat.Coprime n g),
          ((μ n : ℝ) / (n : ℝ)) * (truncDivCount (H / g) n : ℝ) *
            elemKStar (((g ^ 2 * n : ℕ) : ℝ) / X) := by
  intro H
  rw [neg_elemT_eq_coprime_sum hX]
  set S_cop := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun p => Nat.Coprime p.1 p.2)
  let F : ℕ × ℕ → ℕ → ℝ := fun p g =>
    ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
      (((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
        elemKStar ((g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) / X))
  have hswap :
      ∑ p ∈ S_cop, ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
        (∑ g ∈ (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2)),
          ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
            elemKStar ((g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) / X)) =
      ∑ g ∈ Finset.Icc 1 H, ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
        ∑ p ∈ ((Finset.Icc 1 (H / g)) ×ˢ (Finset.Icc 1 (H / g))).filter
          (fun p => Nat.Coprime p.1 p.2 ∧ Nat.Coprime (p.1 * p.2) g),
          ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
            elemKStar (((g ^ 2 * (p.1 * p.2) : ℕ) : ℝ) / X) := by
    have h1 :
        ∑ p ∈ S_cop, ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          (∑ g ∈ (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2)),
            ((μ g : ℝ) ^ 2 / (g : ℝ) ^ 2) *
              elemKStar ((g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) / X)) =
        ∑ p ∈ S_cop, ∑ g ∈ Finset.Icc 1 H,
          if g ≤ H / max p.1 p.2 ∧ Nat.Coprime g (p.1 * p.2) then F p g else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hsub : (Finset.Icc 1 (H / max p.1 p.2)).filter (fun g => Nat.Coprime g (p.1 * p.2)) =
          (Finset.Icc 1 H).filter (fun g => g ≤ H / max p.1 p.2 ∧ Nat.Coprime g (p.1 * p.2)) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hg1, hgm⟩, hcg⟩
          exact ⟨⟨hg1, hgm.trans (Nat.div_le_self H _)⟩, hgm, hcg⟩
        · rintro ⟨⟨hg1, _⟩, hgm, hcg⟩
          exact ⟨⟨hg1, hgm⟩, hcg⟩
      rw [hsub]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hg_pos : 0 < g := hg1
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hset_eq :
        S_cop.filter (fun p => g ≤ H / max p.1 p.2 ∧ Nat.Coprime g (p.1 * p.2)) =
        ((Finset.Icc 1 (H / g)) ×ˢ (Finset.Icc 1 (H / g))).filter
          (fun p => Nat.Coprime p.1 p.2 ∧ Nat.Coprime (p.1 * p.2) g) := by
      ext p
      simp only [S_cop, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hcab⟩, hgm, hcg⟩
        have hmax_pos : 0 < max p.1 p.2 := lt_of_lt_of_le ha1 (le_max_left _ _)
        have hmul_le : g * max p.1 p.2 ≤ H := (Nat.le_div_iff_mul_le hmax_pos).mp hgm
        have ha_le : p.1 ≤ H / g := (Nat.le_div_iff_mul_le hg_pos).mpr <| by
          have := le_trans (Nat.mul_le_mul_left g (le_max_left p.1 p.2)) hmul_le
          rwa [mul_comm] at this
        have hb_le : p.2 ≤ H / g := (Nat.le_div_iff_mul_le hg_pos).mpr <| by
          have := le_trans (Nat.mul_le_mul_left g (le_max_right p.1 p.2)) hmul_le
          rwa [mul_comm] at this
        exact ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, hcab, hcg.symm⟩
      · rintro ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, hcab, hcg⟩
        have haH : p.1 ≤ H := ha_le.trans (Nat.div_le_self H g)
        have hbH : p.2 ≤ H := hb_le.trans (Nat.div_le_self H g)
        have hmax_pos : 0 < max p.1 p.2 := lt_of_lt_of_le ha1 (le_max_left _ _)
        have hga_le : g * p.1 ≤ H := by
          have := (Nat.le_div_iff_mul_le hg_pos).mp ha_le; rwa [mul_comm] at this
        have hgb_le : g * p.2 ≤ H := by
          have := (Nat.le_div_iff_mul_le hg_pos).mp hb_le; rwa [mul_comm] at this
        have hgm : g ≤ H / max p.1 p.2 := (Nat.le_div_iff_mul_le hmax_pos).mpr <| by
          rw [max_def]; split_ifs
          · exact hgb_le
          · exact hga_le
        exact ⟨⟨⟨⟨ha1, haH⟩, ⟨hb1, hbH⟩⟩, hcab⟩, hgm, hcg.symm⟩
    rw [hset_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [F]
    have hcast : ((g ^ 2 * (p.1 * p.2) : ℕ) : ℝ) = (g : ℝ) ^ 2 * (p.1 : ℝ) * (p.2 : ℝ) := by
      push_cast; ring
    rw [hcast]; ring
  rw [hswap]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  set M := H / g
  set P_g := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
    (fun p => Nat.Coprime p.1 p.2 ∧ Nat.Coprime (p.1 * p.2) g)
  set N_g := (Finset.Icc 1 (M ^ 2)).filter (fun n => Nat.Coprime n g)
  rw [← Finset.sum_fiberwise_of_maps_to (s := P_g) (t := N_g) (g := fun p => p.1 * p.2) (fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hprod, _, hcg⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    have ha1 := (Finset.mem_Icc.mp ha).1
    have haM := (Finset.mem_Icc.mp ha).2
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hbM := (Finset.mem_Icc.mp hb).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, by rw [sq]; exact Nat.mul_le_mul haM hbM⟩, hcg⟩)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hng : Nat.Coprime n g := (Finset.mem_filter.mp hn).2
  have hn0 : n ≠ 0 := by omega
  have hrew :
      ∑ p ∈ P_g.filter (fun p => p.1 * p.2 = n),
        ((μ p.1 : ℝ) * (μ p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) *
          elemKStar (((g ^ 2 * (p.1 * p.2) : ℕ) : ℝ) / X) =
      ∑ p ∈ P_g.filter (fun p => p.1 * p.2 = n),
        ((μ n : ℝ) / (n : ℝ)) * elemKStar (((g ^ 2 * n : ℕ) : ℝ) / X) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_mem, hmul⟩
    have hcab : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp hp_mem).2.1
    have hmu : (μ p.1 : ℝ) * (μ p.2 : ℝ) = (μ n : ℝ) := by
      have hZ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcab
      rw [hmul] at hZ
      exact_mod_cast hZ.symm
    have hcast : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    rw [hmu, hcast, hmul]
  rw [hrew]
  by_cases hsf : Squarefree n
  · have hcard : (P_g.filter (fun p => p.1 * p.2 = n)).card = truncDivCount M n := by
      unfold truncDivCount
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_mem, hmul⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp_mem).1 with ⟨ha, hb⟩
        have ha_pos : 0 < p.1 := (Finset.mem_Icc.mp ha).1
        have hdiv : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ ha_pos]
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hn0⟩,
           (Finset.mem_Icc.mp ha).2, hdiv.symm ▸ (Finset.mem_Icc.mp hb).2⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.1 * p1.2 = n := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1 * p2.2 = n := (Finset.mem_filter.mp hp2).2
        have hp1_pos : 0 < p1.1 :=
          (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1).1
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, heq]))
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_div, haM, hbM⟩
        have ha_dvd : a ∣ n := Nat.dvd_of_mem_divisors ha_div
        have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha_div
        have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
        have hb_pos : 0 < n / a := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
        have hcab : Nat.Coprime a (n / a) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsf)).1
        refine ⟨(a, n / a), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, haM⟩, Finset.mem_Icc.mpr ⟨hb_pos, hbM⟩⟩,
             hcab, hmul.symm ▸ hng⟩,
           hmul⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  · have hmu0 : (μ n : ℝ) = 0 := by
      have : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
      rw [this]; simp
    simp [hmu0]

end CasuCasu.B15ProductCompression
