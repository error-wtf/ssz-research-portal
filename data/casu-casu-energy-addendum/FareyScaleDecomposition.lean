import Mathlib
import SawtoothFareyGram

/-!
# FareyScaleDecomposition — Exact Scale-Shell Decomposition & Unavoidable Stage-1 Ground Energy

Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib `56a00585` + `SawtoothFareyGram`).
Status label: `UNCONDITIONAL_STRUCTURE` (0 Hybrid imports, 0 `RiemannHypothesis`, 0 `sorry`, 0 extra axioms).

Formalizes the exact integer-scale decomposition of the Farey sawtooth energy
`E(h) = ∫₀¹ D_{2h}(u)² du`:
- Multiplicative kernel `f(n) = ∑_{r ∣ n} μ(n/r) / r`.
- Prime-power evaluation `f(p^α) = -(p - 1) / p^α` for `α ≥ 1`, exact Euler product
  `f(n) = (1/n) ∏_{p ∣ n} (1 - p)`, and uniform bound `|f(n)| ≤ 1`.
- Transformed states `B_k = ∑_{r ≤ 2h/k} A_{kr} / r = ∑_{h/k < n ≤ 2h/k} f(n) = C_{⌊2h/k⌋}`,
  using the exact integer-division identity `⌊h/k⌋ = ⌊⌊2h/k⌋ / 2⌋`.
- Exact scale decomposition:
  `E(h) = (1/12) ∑_{j=1}^{2h} C_j² ∑_{2h/(j+1) < k ≤ 2h/j} J₂(k) / k²`.
- Explicit divisor sum `J₂(k) / k² = ∑_{d ∣ k} μ(d) / d²` and unconditional bound
  `|∑_{k=1}^N J₂(k) / k² - N / ζ(3)| ≤ 3`.
- Unavoidable Stage-1 ground energy (`C₁ = 1`): `|E₁(h) - h / (12 ζ(3))| ≤ 1`.
- Unconditional partial-sum liminf lower bound for every fixed `J ≥ 1`:
  `∀ ε > 0, ∃ H, ∀ h ≥ H, (1 / (6 ζ(3))) * ∑_{j=1}^J C_j² / (j(j+1)) - ε ≤ E(h) / h`.

**Honesty note:** This decomposes `E(h)` unconditionally without RH or Hybrid inputs;
it does not resolve `CollectiveEnergyBudget` or the standalone Casu–Casu producer.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real MeasureTheory intervalIntegral

set_option autoImplicit false

namespace CasuCasu.FareyScaleDecomposition

open CasuCasu.FareyRamanujan
open CasuCasu.SawtoothFareyGram

/-- Helper: `|μ k| ≤ 1` for all `k : ℕ`. -/
private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast; simp [abs_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- Multiplicative arithmetic function `f(n) = ∑_{r ∣ n} μ(n/r) / r`. -/
noncomputable def fareyF (n : ℕ) : ℝ :=
  ∑ r ∈ n.divisors, (μ (n / r) : ℝ) / (r : ℝ)

@[simp]
theorem fareyF_zero : fareyF 0 = 0 := by simp [fareyF]

@[simp]
theorem fareyF_one : fareyF 1 = 1 := by simp [fareyF]

/-- Alternative indexing `f(n) = ∑_{d ∣ n} μ(d) * d / n` for `n ≥ 1`. -/
theorem fareyF_eq_sum_moebius_mul {n : ℕ} (hn : 1 ≤ n) :
    fareyF n = (1 / (n : ℝ)) * ∑ d ∈ n.divisors, (μ d : ℝ) * (d : ℝ) := by
  unfold fareyF
  rw [← Nat.sum_div_divisors n (fun r => (μ (n / r) : ℝ) / (r : ℝ))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  have hq_div : n / (n / d) = d := Nat.div_div_self hd_dvd (by omega)
  rw [hq_div]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hq_ne : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hm_r : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
  rw [← hm_r]
  field_simp [hd_ne, hq_ne]

/-- Prime-power evaluation `f(p^α) = -(p - 1) / p^α` for prime `p` and `α ≥ 1`. -/
theorem fareyF_prime_pow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    fareyF (p ^ α) = -((p : ℝ) - 1) / (p : ℝ) ^ α := by
  rw [fareyF_eq_sum_moebius_mul (Nat.one_le_pow α p hp.pos)]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hsum : (∑ k ∈ Finset.range (α + 1), (μ (p ^ k) : ℝ) * ((p ^ k : ℕ) : ℝ)) = 1 - (p : ℝ) := by
    have hsub : {0, 1} ⊆ Finset.range (α + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Finset.mem_range.mpr (by rcases hk with rfl | rfl <;> omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      have hμp : μ p = -1 := ArithmeticFunction.moebius_apply_prime hp
      simp [hμp]; ring
    · intro k _ hk
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
      have hnsq : ¬ Squarefree (p ^ k) := by
        intro hsf
        have hdvd : p * p ∣ p ^ k := by
          rw [← sq]; exact Nat.pow_dvd_pow p hk2
        exact hp.not_isUnit (hsf p hdvd)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  rw [hsum, Nat.cast_pow]; ring

/-- Multiplicativity of `fareyF`. -/
theorem fareyF_multiplicative {m n : ℕ} (hcop : Nat.Coprime m n) :
    fareyF (m * n) = fareyF m * fareyF n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [fareyF_eq_sum_moebius_mul (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
      fareyF_eq_sum_moebius_mul (Nat.pos_of_ne_zero hm),
      fareyF_eq_sum_moebius_mul (Nat.pos_of_ne_zero hn)]
  let g : ArithmeticFunction ℝ := ⟨fun k => (μ k : ℝ) * (k : ℝ), by simp⟩
  have hg_mult : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {a b} hab => ?_⟩
    dsimp only [g, ArithmeticFunction.coe_mk]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]
    push_cast; ring
  have hsum_eq : (∑ d ∈ (m * n).divisors, (μ d : ℝ) * (d : ℝ)) =
      (∑ a ∈ m.divisors, (μ a : ℝ) * (a : ℝ)) * (∑ b ∈ n.divisors, (μ b : ℝ) * (b : ℝ)) := by
    rw [Finset.sum_mul_sum]
    have hmul_div : (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨(Nat.gcd d m, Nat.gcd d n), ⟨⟨Nat.gcd_dvd_right d m, hm⟩, ⟨Nat.gcd_dvd_right d n, hn⟩⟩, ?_⟩
        exact (hcop.gcd_mul d).symm.trans (Nat.gcd_eq_left hd)
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, Nat.mul_ne_zero hm hn⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(m.divisors ×ˢ n.divisors) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have ha1 : a₁ ∣ m := h₁.1.1; have hb1 : b₁ ∣ n := h₁.2.1
      have ha2 : a₂ ∣ m := h₂.1.1; have hb2 : b₂ ∣ n := h₂.2.1
      have hc1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left ha1).coprime_dvd_right hb2
      have hc2 : Nat.Coprime a₂ b₁ := (hcop.coprime_dvd_left ha2).coprime_dvd_right hb1
      have h12 : a₁ ∣ a₂ := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁)
      have h21 : a₂ ∣ a₁ := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂)
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm h12 h21
      have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos ha1 (Nat.pos_of_ne_zero hm))
        (by rw [← ha_eq] at heq; exact heq)
      exact Prod.ext ha_eq hb_eq
    rw [hmul_div, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hab : Nat.Coprime a b :=
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
    exact hg_mult.map_mul_of_coprime hab
  rw [hsum_eq, Nat.cast_mul]; ring

/-- Exact Euler product `f(n) = (1/n) ∏_{p ∣ n} (1 - p)` for `n ≥ 1`. -/
theorem fareyF_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    fareyF n = (1 / (n : ℝ)) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)) := by
  have hprod_aux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ e : ℕ → ℕ, (∀ p ∈ S, 1 ≤ e p) →
      fareyF (∏ p ∈ S, p ^ e p) =
        (1 / ((∏ p ∈ S, p ^ e p : ℕ) : ℝ)) * ∏ p ∈ S, (1 - (p : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert q T hqT ih =>
        intro hpr e he
        have hq_prime : q.Prime := hpr q (Finset.mem_insert_self q T)
        have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (q ^ e q) (∏ p ∈ T, p ^ e p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes hq_prime (hT_prime p hp)).mpr (fun h => hqT (h ▸ hp))).pow _ _
        rw [Finset.prod_insert hqT, fareyF_multiplicative hcop,
            fareyF_prime_pow hq_prime (he q (Finset.mem_insert_self q T)),
            ih hT_prime e (fun p hp => he p (Finset.mem_insert_of_mem hp)),
            Finset.prod_insert hqT, Nat.cast_mul, Nat.cast_pow]
        ring
  have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at h1
  have hres := hprod_aux n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (fun p => n.factorization p)
    (fun p hp => by
      have := (Nat.mem_primeFactors.mp hp)
      exact Nat.Prime.factorization_pos_of_dvd this.1 this.2.2 this.2.1)
  rwa [h1] at hres

/-- Uniform bound `|f(n)| ≤ 1` for all `n : ℕ`. -/
theorem abs_fareyF_le_one (n : ℕ) : |fareyF n| ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  rw [fareyF_eq_prod hn1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)),
      Finset.abs_prod]
  have hprod_le : (∏ p ∈ n.primeFactors, |1 - (p : ℝ)|) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (∏ p ∈ S, |1 - (p : ℝ)|) ≤ ∏ p ∈ S, (p : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p T hpT ih =>
          intro hpr
          rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p (Finset.mem_insert_self p T)).two_le
          have h1 : |1 - (p : ℝ)| ≤ (p : ℝ) := by rw [abs_of_neg (by linarith)]; linarith
          have h2 := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
          exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by linarith)
    exact haux n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  have hrad_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h1
    have hdiv : (∏ p ∈ n.primeFactors, p) ∣ (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have hm := Nat.mem_primeFactors.mp hp
        exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hm.1 hm.2.2 hm.2.1).ne'
    rwa [h1] at hdiv
  have hrad_le : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn1 hrad_dvd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  calc (1 / (n : ℝ)) * ∏ p ∈ n.primeFactors, |1 - (p : ℝ)|
      ≤ (1 / (n : ℝ)) * ∏ p ∈ n.primeFactors, (p : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ ≤ (1 / (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hrad_le (by positivity)
    _ = 1 := by field_simp [hn_pos.ne']

/-- Exact integer-division identity `⌊h/k⌋ = ⌊⌊2h/k⌋ / 2⌋`. -/
theorem floor_half_eq_floor_div_two (h k : ℕ) :
    h / k = (2 * h / k) / 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  rw [Nat.div_div_eq_div_mul, mul_comm k 2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]

/-- Transformed state `B_k(h) = ∑_{r=1}^{⌊2h/k⌋} A_{kr} / r`. -/
noncomputable def scaleB (h k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (2 * h / k), shellA h (2 * h) (k * r) / (r : ℝ)

/-- Scale state `C_j = ∑_{⌊j/2⌋ < n ≤ j} f(n)`. -/
noncomputable def scaleC (j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (j / 2) j, fareyF n

@[simp]
theorem scaleC_one : scaleC 1 = 1 := by
  unfold scaleC
  have : Finset.Ioc (1 / 2) 1 = {1} := by decide
  rw [this, Finset.sum_singleton, fareyF_one]

/-- Exact finite identity `B_k(h) = ∑_{h/k < n ≤ 2h/k} f(n)`. -/
theorem scaleB_eq_sum_fareyF (h k : ℕ) :
    scaleB h k = ∑ n ∈ Finset.Ioc (h / k) (2 * h / k), fareyF n := by
  unfold scaleB shellA mertens fareyF
  have hdiff : ∀ r ∈ Finset.Icc 1 (2 * h / k),
      (∑ m ∈ Finset.Icc 1 (2 * h / (k * r)), (μ m : ℝ)) -
      (∑ m ∈ Finset.Icc 1 (h / (k * r)), (μ m : ℝ)) =
      ∑ m ∈ Finset.Ioc (h / (k * r)) (2 * h / (k * r)), (μ m : ℝ) := by
    intro r _
    have hle : h / (k * r) ≤ 2 * h / (k * r) := Nat.div_le_div_right (by omega)
    have hsplit : Finset.Icc 1 (2 * h / (k * r)) =
        Finset.Icc 1 (h / (k * r)) ∪ Finset.Ioc (h / (k * r)) (2 * h / (k * r)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · intro ⟨hm1, hm2⟩
        by_cases hcmp : m ≤ h / (k * r)
        · left; exact ⟨hm1, hcmp⟩
        · right; exact ⟨Nat.lt_of_not_ge hcmp, hm2⟩
      · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
        · exact ⟨hm1, hm2.trans hle⟩
        · exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm1), hm2⟩
    have hdisj : Disjoint (Finset.Icc 1 (h / (k * r))) (Finset.Ioc (h / (k * r)) (2 * h / (k * r))) :=
      Finset.disjoint_left.mpr fun m h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]; ring
  rw [Finset.sum_congr rfl fun r hr => by rw [hdiff r hr, Finset.sum_div]]
  let LHS_S := (Finset.Icc 1 (2 * h / k)).sigma fun r => Finset.Ioc (h / (k * r)) (2 * h / (k * r))
  let RHS_S := (Finset.Ioc (h / k) (2 * h / k)).sigma fun n => n.divisors
  have hL : (∑ r ∈ Finset.Icc 1 (2 * h / k), ∑ m ∈ Finset.Ioc (h / (k * r)) (2 * h / (k * r)),
      (μ m : ℝ) / (r : ℝ)) = ∑ p ∈ LHS_S, (μ p.2 : ℝ) / (p.1 : ℝ) := by
    rw [Finset.sum_sigma']
  have hR : (∑ n ∈ Finset.Ioc (h / k) (2 * h / k), ∑ r ∈ n.divisors, (μ (n / r) : ℝ) / (r : ℝ)) =
      ∑ q ∈ RHS_S, (μ (q.1 / q.2) : ℝ) / (q.2 : ℝ) := by
    rw [Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, m⟩ hp
    simp only [LHS_S, RHS_S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hr1, hr2⟩, hm1, hm2⟩
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm1)
    have hhi : r * m ≤ 2 * h / k := by
      have : m ≤ (2 * h / k) / r := by rwa [← Nat.div_div_eq_div_mul] at hm2
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hr1).mp this
    have hlo : h / k < r * m := by
      have : (h / k) / r < m := by rwa [← Nat.div_div_eq_div_mul] at hm1
      by_contra hle; push Not at hle
      have : m ≤ (h / k) / r := (Nat.le_div_iff_mul_le hr1).mpr (by rw [mul_comm]; exact hle)
      omega
    exact ⟨⟨hlo, hhi⟩, dvd_mul_right r m, (Nat.mul_pos hr1 hm_pos).ne'⟩
  · rintro ⟨n, r⟩ hq
    simp only [LHS_S, RHS_S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hn1, hn2⟩, hr_dvd, hn0⟩
    have hr1 : 1 ≤ r := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hr_dvd, hn0⟩)
    have hr2 : r ≤ 2 * h / k := (Nat.le_of_dvd (by omega) hr_dvd).trans hn2
    have hrm : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
    refine ⟨⟨hr1, hr2⟩, ?_, ?_⟩
    · rw [← Nat.div_div_eq_div_mul]
      by_contra hle; push Not at hle
      have : r * (n / r) ≤ h / k := by
        calc r * (n / r) = (n / r) * r := mul_comm _ _
          _ ≤ h / k := (Nat.le_div_iff_mul_le hr1).mp hle
      omega
    · rw [← Nat.div_div_eq_div_mul]
      exact (Nat.le_div_iff_mul_le hr1).mpr (by rw [mul_comm, hrm]; exact hn2)
  · rintro ⟨r, m⟩ hp
    simp only [LHS_S, Finset.mem_sigma, Finset.mem_Icc] at hp
    have hr_pos : 0 < r := hp.1.1
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hr_pos))
  · rintro ⟨n, r⟩ hq
    simp only [RHS_S, Finset.mem_sigma, Nat.mem_divisors] at hq
    have hrm : r * (n / r) = n := Nat.mul_div_cancel' hq.2.1
    exact Sigma.ext hrm HEq.rfl
  · rintro ⟨r, m⟩ hp
    simp only [LHS_S, Finset.mem_sigma, Finset.mem_Icc] at hp
    have hr_pos : 0 < r := hp.1.1
    simp [Nat.mul_div_cancel_left m hr_pos]

/-- Exact state equality `B_k(h) = C_{⌊2h/k⌋}`. -/
theorem scaleB_eq_scaleC (h k : ℕ) : scaleB h k = scaleC (2 * h / k) := by
  rw [scaleB_eq_sum_fareyF, scaleC, floor_half_eq_floor_div_two]

/-- Exact scale-shell decomposition of the Farey sawtooth energy `E(h)`. -/
theorem farey_energy_eq_scale_decomp {h : ℕ} (hh : 1 ≤ h) :
    (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) =
      (1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 (2 * h),
        scaleC j ^ 2 * ∑ k ∈ Finset.Ioc (2 * h / (j + 1)) (2 * h / j),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 := by
  rw [farey_energy_eq_jordan_squares hh (by omega : h ≤ 2 * h)]
  congr 1
  have hB : ∀ k ∈ Finset.Icc 1 (2 * h),
      (jordanTotient2 k : ℝ) *
        (∑ d ∈ (Finset.Icc 1 (2 * h)).filter (fun d => k ∣ d), shellA h (2 * h) d / (d : ℝ)) ^ 2 =
      scaleC (2 * h / k) ^ 2 * ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hsum : (∑ d ∈ (Finset.Icc 1 (2 * h)).filter (fun d => k ∣ d),
        shellA h (2 * h) d / (d : ℝ)) = scaleB h k / (k : ℝ) := by
      unfold scaleB
      rw [Finset.sum_div]
      refine Finset.sum_nbij' (fun d => d / k) (fun r => k * r) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        rcases hd with ⟨⟨hd1, hd2⟩, ⟨r, rfl⟩⟩
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd1; omega
        rw [Nat.mul_div_cancel_left r hk1]
        exact ⟨hr1, (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hd2)⟩
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨Nat.mul_pos hk1 hr.1, by
          calc k * r = r * k := mul_comm _ _
            _ ≤ 2 * h := (Nat.le_div_iff_mul_le hk1).mp hr.2⟩, dvd_mul_right k r⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        exact Nat.mul_div_cancel' hd.2
      · intro r _
        exact Nat.mul_div_cancel_left r hk1
      · intro d hd
        simp only [Finset.mem_filter] at hd
        have hkr : k * (d / k) = d := Nat.mul_div_cancel' hd.2
        have hcast : (d : ℝ) = (k : ℝ) * ((d / k : ℕ) : ℝ) := by exact_mod_cast hkr.symm
        rw [hkr, hcast]; ring
    rw [hsum, scaleB_eq_scaleC]; field_simp [hk_ne]
  rw [Finset.sum_congr rfl hB]
  -- Partition k ∈ Icc 1 (2h) by j = ⌊2h / k⌋ ∈ Icc 1 (2h)
  have hpart : ∀ j ∈ Finset.Icc 1 (2 * h),
      (Finset.Icc 1 (2 * h)).filter (fun k => 2 * h / k = j) =
      Finset.Ioc (2 * h / (j + 1)) (2 * h / j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ 2 * h := (Finset.mem_Icc.mp hj).2
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hdiv⟩
      constructor
      · by_contra hle; push Not at hle
        have hge : j + 1 ≤ 2 * h / k := by
          rw [Nat.le_div_iff_mul_le hk1, mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < j + 1)).mp hle |>.trans_eq (by ring)
        omega
      · exact (Nat.le_div_iff_mul_le hj1).mpr (by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hk1).mp (hdiv ▸ le_rfl))
    · rintro ⟨hklo, hkhi⟩
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hklo)
      refine ⟨⟨hk1, hkhi.trans (Nat.div_le_self _ _)⟩, ?_⟩
      have hge : j ≤ 2 * h / k :=
        (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp hkhi)
      have hlt : 2 * h / k < j + 1 := by
        by_contra hnot; push Not at hnot
        have : k ≤ 2 * h / (j + 1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < j + 1)).mpr (by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp hnot)
        omega
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 (2 * h)) (t := Finset.Icc 1 (2 * h))
    (g := fun k => 2 * h / k)
    (fun k hk => by
      simp only [Finset.mem_Icc] at hk ⊢
      exact ⟨Nat.div_pos hk.2 hk.1, Nat.div_le_self _ _⟩)
    (fun k => scaleC (2 * h / k) ^ 2 * ((jordanTotient2 k : ℝ) / (k : ℝ) ^ 2))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hpart j hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdiv : 2 * h / k = j := by
    have hk' := Finset.mem_filter.mp ((hpart j hj).symm ▸ hk)
    exact hk'.2
  rw [hdiv]

/-- Exact divisor identity `J₂(k) / k² = ∑_{d ∣ k} μ(d) / d²` for `k ≥ 1`. -/
theorem jordanTotient2_div_sq_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    jordanTotient2 k / (k : ℝ) ^ 2 = ∑ d ∈ k.divisors, (μ d : ℝ) / (d : ℝ) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold jordanTotient2
  rw [Finset.sum_div, ← Nat.sum_div_divisors k (fun c => (μ (k / c) : ℝ) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hq_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
  have hq_div : k / (k / d) = d := Nat.div_div_self hd_dvd (by omega)
  rw [hq_div]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hq_ne : ((k / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hmR : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmul
  rw [← hmR]; field_simp [hd_ne, hq_ne]

/-- Elementary sum `∑_{d=1}^∞ 1 / d³ = Re ζ(3)`. -/
private lemma hasSum_inv_cube_eq_zeta3 :
    HasSum (fun d : ℕ => ((d + 1 : ℕ) : ℝ)⁻¹ ^ 3) (riemannZeta 3).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
  have hsumC : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) := by
    refine Summable.of_norm ?_
    have hreal : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, inv_pow, one_div]
      norm_cast
    refine hreal.congr fun n => ?_
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    norm_cast; simp [inv_pow]
  have hre := Complex.reCLM.hasSum hsumC.hasSum
  have hval : Complex.reCLM (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = (riemannZeta 3).re := by
    have hz' : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (3 : ℂ)) = riemannZeta 3 := by
      rw [hz]; exact tsum_congr fun n => by push_cast; rfl
    rw [hz']; rfl
  rw [hval] at hre
  refine hre.congr_fun fun n => ?_
  rw [Complex.reCLM_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 3 = ((((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) by
        push_cast; simp [inv_pow]]
  exact Complex.ofReal_re _

/-- Unconditional sum `∑_{d=1}^∞ μ(d)/d³ = 1/ζ(3)`. -/
theorem hasSum_moebius_div_cube :
    HasSum (fun d : ℕ => (μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 3) ((riemannZeta 3).re)⁻¹ := by
  have hz_pos : 0 < (riemannZeta 3).re := by
    have := hasSum_inv_cube_eq_zeta3
    calc (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by norm_num
      _ ≤ ∑' d : ℕ, ((d + 1 : ℕ) : ℝ)⁻¹ ^ 3 :=
          this.summable.le_tsum 0 (fun n _ => by positivity)
      _ = (riemannZeta 3).re := this.tsum_eq
  have hz_im : (riemannZeta 3).im = 0 := riemannZeta_im_eq_zero_of_one_lt (by norm_num)
  have hLmu : LSeriesSummable (fun n => (μ n : ℂ)) 3 := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) (by norm_num)
    simpa [Complex.norm_intCast, ← Complex.norm_real] using abs_moebius_le_one n
  have hLz : LSeriesSummable (fun n => (1 : ℂ)) 3 := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) (by norm_num)
  have hmul := LSeries_convolution' hLmu hLz
  have hconv : ∀ n : ℕ, LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ)) n =
      if n = 1 then 1 else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution]
    rw [LSeries.convolution_def]; dsimp only
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (μ a : ℂ) * (1 : ℂ))]
    simp only [mul_one]
    have hμz := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hμz
    have hsum : (∑ k ∈ n.divisors, μ k * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / k)) =
        ∑ k ∈ n.divisors, μ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv : n / k ≠ 0 := by
        have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        intro h0; rw [h0, mul_zero] at this; exact hn this.symm
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hdiv, Nat.cast_one, mul_one]
    rw [hsum] at hμz
    have hc : (∑ k ∈ n.divisors, (μ k : ℂ)) = ((if n = 1 then (1 : ℤ) else 0) : ℂ) := by
      exact_mod_cast hμz
    rw [hc]; split_ifs <;> simp
  have hL1 : LSeries (LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ))) 3 = 1 := by
    rw [show LSeries.convolution (fun k => (μ k : ℂ)) (fun _ => (1 : ℂ)) =
        fun n => if n = 1 then (1 : ℂ) else 0 from funext hconv]
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro n hn
      by_cases h0 : n = 0
      · subst h0; simp [LSeries.term]
      · simp [LSeries.term, h0, hn]
  have hLz_eq : LSeries (fun _ => (1 : ℂ)) 3 = riemannZeta 3 := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases h0 : n = 0
    · subst h0; simp [LSeries.term]
    · simp [LSeries.term, h0]
  rw [hL1, hLz_eq] at hmul
  have hLmu_eq : LSeries (fun n => (μ n : ℂ)) 3 = (riemannZeta 3)⁻¹ := by
    have hne : riemannZeta 3 ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
    field_simp [hne]; exact hmul.symm
  have hshift := (hasSum_nat_add_iff' 1).mpr hLmu.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at hshift
  rw [show (∑' n, LSeries.term (fun n => (μ n : ℂ)) 3 n) = LSeries (fun n => (μ n : ℂ)) 3 from rfl,
      hLmu_eq] at hshift
  have hre := Complex.reCLM.hasSum hshift
  have hinv_re : Complex.reCLM (riemannZeta 3)⁻¹ = ((riemannZeta 3).re)⁻¹ := by
    change ((riemannZeta 3)⁻¹).re = ((riemannZeta 3).re)⁻¹
    have hz_eq : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := Complex.ext rfl hz_im
    conv_lhs => rw [hz_eq]
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hinv_re] at hre
  refine hre.congr_fun fun d => ?_
  rw [Complex.reCLM_apply, LSeries.term_of_ne_zero (Nat.succ_ne_zero d),
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show (μ (d + 1) : ℂ) / ((d + 1 : ℕ) : ℂ) ^ 3 =
        (((μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_re _

/-- Unconditional asymptotic with explicit error: `|∑_{k=1}^N J₂(k)/k² - N / ζ(3)| ≤ 3`. -/
theorem sum_jordanTotient2_div_sq_approx {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) -
      (N : ℝ) / (riemannZeta 3).re| ≤ 3 := by
  have hswap : (∑ k ∈ Finset.Icc 1 N, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk => jordanTotient2_div_sq_eq_sum (Finset.mem_Icc.mp hk).1]
    let S₁ := (Finset.Icc 1 N).sigma fun k => k.divisors
    let S₂ := (Finset.Icc 1 N).sigma fun d => Finset.Icc 1 (N / d)
    have h1 : (∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (μ d : ℝ) / (d : ℝ) ^ 2) =
        ∑ p ∈ S₁, (μ p.2 : ℝ) / (p.2 : ℝ) ^ 2 := by rw [Finset.sum_sigma']
    have h2 : (∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) =
        ∑ q ∈ S₂, (μ q.1 : ℝ) / (q.1 : ℝ) ^ 2 := by
      have hs := (Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun d => Finset.Icc 1 (N / d))
        (f := fun d _ => (μ d : ℝ) / (d : ℝ) ^ 2)).symm
      rw [show (∑ q ∈ S₂, (μ q.1 : ℝ) / (q.1 : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 N, ∑ _q ∈ Finset.Icc 1 (N / d), (μ d : ℝ) / (d : ℝ) ^ 2 from hs]
      refine Finset.sum_congr rfl fun d _ => by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    rw [h1, h2]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hk2⟩, hd_dvd, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hk1
      have hq1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 hd_dvd) hd1
      exact ⟨⟨hd1, (Nat.le_of_dvd hk1 hd_dvd).trans hk2⟩, hq1, Nat.div_le_div_right hk2⟩
    · rintro ⟨d, q⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨hd1, _⟩, hq1, hq2⟩
      have hle : d * q ≤ N := by
        calc d * q = q * d := mul_comm _ _
          _ ≤ N := (Nat.le_div_iff_mul_le hd1).mp hq2
      exact ⟨⟨Nat.mul_pos hd1 hq1, hle⟩, dvd_mul_right d q, by positivity⟩
    · rintro ⟨k, d⟩ hp
      simp only [S₁, Finset.mem_sigma, Nat.mem_divisors] at hp
      exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) HEq.rfl
    · rintro ⟨d, q⟩ hq
      simp only [S₂, Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q hq.1.1))
    · rintro ⟨k, d⟩ _; rfl
  rw [hswap]
  set part := ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 3
  have hfrac : |(∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) -
      (N : ℝ) * part| ≤ 2 := by
    have hrewrite : (∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) -
        (N : ℝ) * part =
        ∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) := by
      dsimp only [part]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrewrite]
    calc |∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 N, |((μ d : ℝ) / (d : ℝ) ^ 2) * (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)]
          have hrem : |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
            have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_pos]
              exact_mod_cast Nat.div_mul_le_self N d
            have h2 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hd_pos]
              have := Nat.lt_div_mul_add (a := N) (by omega : 0 < d)
              have hR : (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast this
              linarith
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc |(μ d : ℝ)| / (d : ℝ) ^ 2 * |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)|
              ≤ (1 / (d : ℝ) ^ 2) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one d) (by positivity))
                  hrem (abs_nonneg _) (by positivity)
            _ = 1 / (d : ℝ) ^ 2 := mul_one _
      _ ≤ 2 := by
          have ht : ∀ M : ℕ, 1 ≤ M → (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
            intro M hM
            induction M with
            | zero => omega
            | succ m ih =>
                by_cases hm : m = 0
                · subst hm; norm_num
                · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
                  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsplit, Finset.sum_insert (by simp)]
                  have hih := ih hm1
                  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
                  have hmp_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
                  have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
                    have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
                        1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
                      push_cast; field_simp [hm_pos.ne', hmp_pos.ne']; ring
                    rw [hdiff]
                    refine one_div_le_one_div_of_le (by positivity) ?_
                    push_cast; nlinarith
                  linarith
          have := ht N hN
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  have htail : |(N : ℝ) * (part - ((riemannZeta 3).re)⁻¹)| ≤ 1 := by
    have hhs := hasSum_moebius_div_cube
    have hsub : part = ∑ d ∈ Finset.range N, (μ (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 3 := by
      dsimp only [part]
      refine Finset.sum_nbij' (fun d => d - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro d hd; have := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega)
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
      · intro k _; omega
      · intro d hd; have := (Finset.mem_Icc.mp hd).1; rw [show d - 1 + 1 = d by omega]
    have hrest : HasSum (fun k : ℕ => (μ (k + N + 1) : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3)
        (((riemannZeta 3).re)⁻¹ - part) := by
      rw [hsub]
      have := (hasSum_nat_add_iff' N).mpr hhs
      exact this.congr_fun fun k => by ring_nf
    have hpos_tail : HasSum (fun k : ℕ => (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3)
        ((riemannZeta 3).re - ∑ d ∈ Finset.range N, ((d + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
      have := (hasSum_nat_add_iff' N).mpr hasSum_inv_cube_eq_zeta3
      exact this.congr_fun fun k => by simp [inv_pow, Nat.add_assoc, Nat.add_comm]
    have hle_tail : ∀ K : ℕ, (∑ k ∈ Finset.range K, (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3) ≤
        1 / ((N : ℝ) ^ 2) := by
      intro K
      have ht : ∀ M : ℕ, (∑ k ∈ Finset.range M, (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3) ≤
          1 / ((N : ℝ) * (N : ℝ)) - 1 / (((M + N : ℕ) : ℝ) * ((M + N : ℕ) : ℝ)) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ]
            have h1 : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + N)
            have h2 : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + N + 1)
            have hstep : (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3 ≤
                1 / (((m + N : ℕ) : ℝ) ^ 2) - 1 / (((m + N + 1 : ℕ) : ℝ) ^ 2) := by
              have hdiff : 1 / (((m + N : ℕ) : ℝ) ^ 2) - 1 / (((m + N + 1 : ℕ) : ℝ) ^ 2) =
                  (2 * ((m + N : ℕ) : ℝ) + 1) / (((m + N : ℕ) : ℝ) ^ 2 * ((m + N + 1 : ℕ) : ℝ) ^ 2) := by
                push_cast; field_simp [h1.ne', h2.ne']; ring
              rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            have heq1 : ((m + N : ℕ) : ℝ) * ((m + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) ^ 2 := by ring
            have heq2 : ((m + 1 + N : ℕ) : ℝ) * ((m + 1 + N : ℕ) : ℝ) = ((m + N + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; ring
            rw [heq1] at ih; rw [heq2]; linarith
      have := ht K
      have hnn : (0 : ℝ) ≤ 1 / (((K + N : ℕ) : ℝ) * ((K + N : ℕ) : ℝ)) := by positivity
      rw [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring] at this
      linarith
    have htail_abs : |((riemannZeta 3).re)⁻¹ - part| ≤ 1 / (N : ℝ) ^ 2 := by
      calc |((riemannZeta 3).re)⁻¹ - part|
          = |∑' k : ℕ, (μ (k + N + 1) : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3| := by rw [hrest.tsum_eq]
        _ ≤ ∑' k : ℕ, |(μ (k + N + 1) : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3| :=
            norm_tsum_le_tsum_norm hrest.summable.norm
        _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ^ 3 := by
            refine hrest.summable.abs.tsum_le_tsum (fun k => ?_) hpos_tail.summable
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) ^ 3)]
            exact div_le_div_of_nonneg_right (abs_moebius_le_one _) (by positivity)
        _ ≤ 1 / (N : ℝ) ^ 2 := hpos_tail.summable.tsum_le_of_sum_range_le hle_tail
    rw [abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ)), abs_sub_comm]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) * |((riemannZeta 3).re)⁻¹ - part|
        ≤ (N : ℝ) * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left htail_abs hN_pos.le
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hN
  rw [div_eq_mul_inv]
  have htri : (∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) -
      (N : ℝ) * ((riemannZeta 3).re)⁻¹ =
      ((∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) - (N : ℝ) * part) +
      (N : ℝ) * (part - ((riemannZeta 3).re)⁻¹) := by ring
  rw [htri]
  calc _ ≤ |(∑ d ∈ Finset.Icc 1 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * ((N / d : ℕ) : ℝ)) - (N : ℝ) * part| +
            |(N : ℝ) * (part - ((riemannZeta 3).re)⁻¹)| := abs_add_le _ _
    _ ≤ 2 + 1 := add_le_add hfrac htail
    _ = 3 := by norm_num

/-- Stage-1 ground energy `E₁(h) = (1/12) ∑_{h < k ≤ 2h} J₂(k) / k²`. -/
noncomputable def stage1Energy (h : ℕ) : ℝ :=
  (1 / 12 : ℝ) * ∑ k ∈ Finset.Ioc h (2 * h), (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2

/-- Unavoidable Stage-1 ground energy estimate `|E₁(h) - h / (12 ζ(3))| ≤ 1`. -/
theorem farey_stage1_energy_approx {h : ℕ} (hh : 1 ≤ h) :
    |stage1Energy h - (h : ℝ) / (12 * (riemannZeta 3).re)| ≤ 1 := by
  unfold stage1Energy
  have hsplit : (∑ k ∈ Finset.Ioc h (2 * h), (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) =
      (∑ k ∈ Finset.Icc 1 (2 * h), (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) -
      (∑ k ∈ Finset.Icc 1 h, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) := by
    have hunion : Finset.Icc 1 (2 * h) = Finset.Icc 1 h ∪ Finset.Ioc h (2 * h) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Ioc h (2 * h)) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hsplit]
  have h1 := sum_jordanTotient2_div_sq_approx (N := 2 * h) (by omega)
  have h2 := sum_jordanTotient2_div_sq_approx (N := h) hh
  set S2 := ∑ k ∈ Finset.Icc 1 (2 * h), jordanTotient2 k / (k : ℝ) ^ 2
  set S1 := ∑ k ∈ Finset.Icc 1 h, jordanTotient2 k / (k : ℝ) ^ 2
  have heq : (1 / 12 : ℝ) * (S2 - S1) - (h : ℝ) / (12 * (riemannZeta 3).re) =
      (1 / 12 : ℝ) * ((S2 - ((2 * h : ℕ) : ℝ) / (riemannZeta 3).re) -
        (S1 - (h : ℝ) / (riemannZeta 3).re)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
  have hsub := abs_sub (S2 - ((2 * h : ℕ) : ℝ) / (riemannZeta 3).re)
    (S1 - (h : ℝ) / (riemannZeta 3).re)
  linarith

/-- Unconditional partial-sum liminf lower bound for every fixed cutoff `J`. -/
theorem farey_energy_div_h_liminf_partial (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h : ℕ, H ≤ h →
      (1 / (6 * (riemannZeta 3).re)) *
        (∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) - ε ≤
      (∫ u in (0 : ℝ)..1, shellFareyDiscrepancy h (2 * h) u ^ 2) / (h : ℝ) := by
  have hz_pos : 0 < (riemannZeta 3).re := by
    have := hasSum_inv_cube_eq_zeta3
    calc (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by norm_num
      _ ≤ ∑' d : ℕ, ((d + 1 : ℕ) : ℝ)⁻¹ ^ 3 :=
          this.summable.le_tsum 0 (fun n _ => by positivity)
      _ = (riemannZeta 3).re := this.tsum_eq
  set K : ℝ := ∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt (K / ε)
  refine ⟨max (J + 1) (max 1 H₀), le_trans (le_max_left 1 H₀) (le_max_right (J + 1) (max 1 H₀)), ?_⟩
  intro h hh
  have hh1 : 1 ≤ h := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hh)
  have hhJ : J + 1 ≤ h := le_trans (le_max_left _ _) hh
  have hhH0 : H₀ ≤ h := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  rw [farey_energy_eq_scale_decomp hh1]
  have hsub : Finset.Icc 1 J ⊆ Finset.Icc 1 (2 * h) := fun j hj => by
    simp only [Finset.mem_Icc] at hj ⊢; omega
  have hdrop : (∑ j ∈ Finset.Icc 1 J,
        scaleC j ^ 2 * ∑ k ∈ Finset.Ioc (2 * h / (j + 1)) (2 * h / j),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc 1 (2 * h),
        scaleC j ^ 2 * ∑ k ∈ Finset.Ioc (2 * h / (j + 1)) (2 * h / j),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k hk => ?_)
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1)
    exact div_nonneg (jordanTotient2_nonneg hk1) (by positivity)
  have hshell : ∀ j ∈ Finset.Icc 1 J,
      (2 * (h : ℝ)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ) * (riemannZeta 3).re) - 8 ≤
      ∑ k ∈ Finset.Ioc (2 * h / (j + 1)) (2 * h / j),
        (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ J := (Finset.mem_Icc.mp hj).2
    set N1 := 2 * h / (j + 1)
    set N2 := 2 * h / j
    have hN1_pos : 1 ≤ N1 := Nat.div_pos (by omega) (by omega)
    have hN2_pos : 1 ≤ N2 := Nat.div_pos (by omega) hj1
    have hsplit : (∑ k ∈ Finset.Ioc N1 N2, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) =
        (∑ k ∈ Finset.Icc 1 N2, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) -
        (∑ k ∈ Finset.Icc 1 N1, (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2) := by
      have hunion : Finset.Icc 1 N2 = Finset.Icc 1 N1 ∪ Finset.Ioc N1 N2 := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have hleN : N1 ≤ N2 := Nat.div_le_div_left (by omega) hj1
        omega
      have hdisj : Disjoint (Finset.Icc 1 N1) (Finset.Ioc N1 N2) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]; ring
    rw [hsplit]
    have ha1 := (abs_le.mp (sum_jordanTotient2_div_sq_approx hN1_pos)).2
    have ha2 := (abs_le.mp (sum_jordanTotient2_div_sq_approx hN2_pos)).1
    have hN2_lo : (2 * (h : ℝ)) / (j : ℝ) - 1 ≤ (N2 : ℝ) := by
      have hposj : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have := Nat.lt_div_mul_add (a := 2 * h) (by omega : 0 < j)
      have hR : 2 * (h : ℝ) < (N2 : ℝ) * (j : ℝ) + (j : ℝ) := by exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hposj]; linarith
    have hN1_hi : (N1 : ℝ) ≤ (2 * (h : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
      have hposj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      rw [le_div_iff₀ hposj1]
      exact_mod_cast Nat.div_mul_le_self (2 * h) (j + 1)
    have hzeta_ge : 1 ≤ (riemannZeta 3).re := by
      have h0 : ((0 + 1 : ℕ) : ℝ)⁻¹ ^ 3 = 1 := by norm_num
      rw [← h0, ← hasSum_inv_cube_eq_zeta3.tsum_eq]
      exact hasSum_inv_cube_eq_zeta3.summable.le_tsum 0 (fun n _ => by positivity)
    have hdiff_exact : (2 * (h : ℝ)) / (j : ℝ) / (riemannZeta 3).re -
        (2 * (h : ℝ)) / ((j + 1 : ℕ) : ℝ) / (riemannZeta 3).re =
        (2 * (h : ℝ)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ) * (riemannZeta 3).re) := by
      have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      push_cast; field_simp [hj_ne, hj1_ne, hz_pos.ne']; ring
    have hdiv_ge : (2 * (h : ℝ)) / (j : ℝ) / (riemannZeta 3).re - 1 / (riemannZeta 3).re ≤
        (N2 : ℝ) / (riemannZeta 3).re := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hN2_lo hz_pos.le
    have hdiv_le : (N1 : ℝ) / (riemannZeta 3).re ≤
        (2 * (h : ℝ)) / ((j + 1 : ℕ) : ℝ) / (riemannZeta 3).re :=
      div_le_div_of_nonneg_right hN1_hi hz_pos.le
    have hinv_le : 1 / (riemannZeta 3).re ≤ 1 := by rw [div_le_one hz_pos]; exact hzeta_ge
    linarith
  have hsum_lo : (∑ j ∈ Finset.Icc 1 J,
        scaleC j ^ 2 * ((2 * (h : ℝ)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ) * (riemannZeta 3).re) - 8)) ≤
      ∑ j ∈ Finset.Icc 1 J,
        scaleC j ^ 2 * ∑ k ∈ Finset.Ioc (2 * h / (j + 1)) (2 * h / j),
          (jordanTotient2 k : ℝ) / (k : ℝ) ^ 2 :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hshell j hj) (sq_nonneg _)
  have hmain_eq : (1 / 12 : ℝ) * (∑ j ∈ Finset.Icc 1 J,
        scaleC j ^ 2 * ((2 * (h : ℝ)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ) * (riemannZeta 3).re) - 8)) / (h : ℝ) =
      (1 / (6 * (riemannZeta 3).re)) *
        (∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) -
      (2 / 3 : ℝ) * K / (h : ℝ) := by
    have hsplit_s : (∑ j ∈ Finset.Icc 1 J,
          scaleC j ^ 2 * ((2 * (h : ℝ)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ) * (riemannZeta 3).re) - 8)) =
        (2 * (h : ℝ) / (riemannZeta 3).re) *
          (∑ j ∈ Finset.Icc 1 J, scaleC j ^ 2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) - 8 * K := by
      dsimp only [K]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_s]; field_simp [hh_pos.ne', hz_pos.ne']; ring
  have herr : (2 / 3 : ℝ) * K / (h : ℝ) ≤ ε := by
    have hKh : K / (h : ℝ) ≤ ε := by
      have hgt : K / ε < (h : ℝ) := lt_of_lt_of_le hH₀ (by exact_mod_cast hhH0)
      rw [div_lt_iff₀ hε] at hgt
      rw [div_le_iff₀ hh_pos]; linarith
    have : (2 / 3 : ℝ) * K / (h : ℝ) ≤ K / (h : ℝ) := by
      rw [div_le_div_iff₀ hh_pos hh_pos]; nlinarith
    linarith
  have hcomb := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_trans hsum_lo hdrop) (by norm_num : (0 : ℝ) ≤ 1 / 12))
    hh_pos.le
  linarith

end CasuCasu.FareyScaleDecomposition
