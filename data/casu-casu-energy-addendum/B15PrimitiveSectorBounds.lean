import Mathlib
import A11CoprimeReduction

/-!
# B15PrimitiveSectorBounds — Unconditional Product, Primitive-Product & Large-GCD Bounds

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `sorry`, zero extra axioms).

Proves:
1. `small_prod_card_le`: `#{1 ≤ d, e ≤ H : d * e ≤ Y} ≤ Y * (1 + log Y)` for `Y ≥ 1`.
2. `small_prod_sum_abs_le`: `|∑_{d * e ≤ Y} vaughanTerm X (d, e)| ≤ (3/2) * Y * (1 + log Y) / X`
   (plus corollary `small_prod_sum_abs_le_sqrt` at `Y = √X`).
3. `small_prim_prod_card_le`: `#{1 ≤ d, e ≤ H : d * e / gcd(d, e)² ≤ Y} ≤ 6 * H * √Y` for `Y ≥ 1`.
4. `small_prim_prod_sum_abs_le`: `|∑_{ab ≤ Y} vaughanTerm X (d, e)| ≤ 9 * H * √Y / X`
   (plus corollary `small_prim_prod_sum_abs_le_rpow` at `Y = X^(2ε)` giving `≤ 9 √eC X^(-1/2+ε)`).
5. `large_gcd_card_le`: `#{1 ≤ d, e ≤ H : G < gcd(d, e)} ≤ H² / G` for `G ≥ 1`.
6. `large_gcd_sum_abs_le`: `|∑_{G < gcd(d, e)} vaughanTerm X (d, e)| ≤ (3/2) * eC / G` for `X ≥ 2, G ≥ 1`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Real

set_option autoImplicit false

namespace CasuCasu.B15PrimitiveSectorBounds

open CasuCasu.EnergyToA11 CasuCasu.A11CoprimeReduction
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge

private lemma abs_vaughanTerm_le {X : ℝ} (hX : 0 < X) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    |vaughanTerm X (d, e)| ≤ 3 / (2 * X) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := mul_pos hd_pos he_pos
  have hmu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  unfold vaughanTerm
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hde_pos]
  calc (|(μ d : ℝ)| * |(μ e : ℝ)|) / ((d : ℝ) * (e : ℝ)) * |elemKStar ((d : ℝ) * (e : ℝ) / X)|
      ≤ (1 / ((d : ℝ) * (e : ℝ))) * ((3 / 2) * ((d : ℝ) * (e : ℝ) / X)) :=
        mul_le_mul
          (div_le_div_of_nonneg_right
            (by nlinarith [hmu d, hmu e, abs_nonneg (μ d : ℝ), abs_nonneg (μ e : ℝ)])
            hde_pos.le)
          (elemKStar_abs_le_three_halves_mul (div_pos hde_pos hX))
          (abs_nonneg _)
          (by positivity)
    _ = 3 / (2 * X) := by field_simp [hde_pos.ne', hX.ne']

/-- Elementary harmonic step inequality: `1 / b ≤ log b - log (b - 1)` for `b ≥ 2`. -/
private lemma inv_le_log_sub_log_pred {b : ℕ} (hb : 2 ≤ b) :
    (1 : ℝ) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
  have hexp : ((b - 1 : ℕ) : ℝ) / (b : ℝ) ≤ Real.exp (-(1 / (b : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (b : ℝ)))
    have heq : -(1 / (b : ℝ)) + 1 = ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
      rw [hcast]; field_simp [hb_pos.ne']; ring
    linarith
  have hlog := Real.log_le_log (div_pos hb1_pos hb_pos) hexp
  rw [Real.log_div hb1_pos.ne' hb_pos.ne', Real.log_exp] at hlog
  linarith

/-- Telescoping bound `∑_{b ∈ Icc (a + 1) M} 1 / b ≤ log M - log a` for `1 ≤ a ≤ M`. -/
private lemma sum_inv_Icc_succ_le_log {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ b ∈ Finset.Icc (a + 1) M, (1 : ℝ) / (b : ℝ) ≤ Real.log (M : ℝ) - Real.log (a : ℝ) := by
  induction M, haM using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (a + 1) a = ∅ := by
      ext b; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hins : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
    rw [hins, Finset.sum_insert hnot]
    have hstep := inv_le_log_sub_log_pred (b := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

/-- Elementary harmonic bound `∑_{d ∈ Icc 1 K} 1 / d ≤ 1 + log K` for `1 ≤ K`. -/
private lemma harmonic_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 := sum_inv_Icc_succ_le_log (a := 1) (M := K) le_rfl hK
  simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at h1 ⊢
  linarith

/-- Counting bound for small products:
`#{1 ≤ d, e ≤ H : d * e ≤ Y} ≤ Y * (1 + log Y)` for all `Y ≥ 1`. -/
theorem small_prod_card_le (H : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ((((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Y)).card : ℝ) ≤ Y * (1 + Real.log Y) := by
  have hY_pos : 0 < Y := by linarith
  set K : ℕ := ⌊Y⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hY)
  have hK_le : (K : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  set S_small := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Y)
  set T := (Finset.Icc 1 K).sigma (fun d => Finset.Icc 1 (K / d))
  have hcard_le : S_small.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x => ⟨x.1, x.2⟩) ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hprod, hle⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp he).1
      have hde_le : x.1 * x.2 ≤ K := Nat.le_floor (by push_cast; exact hle)
      have hdK : x.1 ≤ K := le_trans (Nat.le_mul_of_pos_right x.1 he1) hde_le
      have heK : x.2 ≤ K / x.1 :=
        (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdK⟩, Finset.mem_Icc.mpr ⟨he1, heK⟩⟩
    · intro x _ y _ hxy
      cases x; cases y; cases hxy; rfl
  have hcard_T : (T.card : ℝ) = ∑ d ∈ Finset.Icc 1 K, ((K / d : ℕ) : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => by simp [Nat.card_Icc]
  calc (S_small.card : ℝ)
      ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ d ∈ Finset.Icc 1 K, ((K / d : ℕ) : ℝ) := hcard_T
    _ ≤ ∑ d ∈ Finset.Icc 1 K, Y / (d : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        rw [le_div_iff₀ hd_pos]
        have hnat : (K / d) * d ≤ K := Nat.div_mul_le_self K d
        exact (by exact_mod_cast hnat : ((K / d : ℕ) : ℝ) * (d : ℝ) ≤ (K : ℝ)).trans hK_le
    _ = Y * ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ Y * (1 + Real.log (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hK1) hY_pos.le
    _ ≤ Y * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hK_pos hK_le]) hY_pos.le

/-- Unconditional small-product Vaughan sum bound:
`|∑_{1 ≤ d, e ≤ H, d * e ≤ Y} vaughanTerm X (d, e)| ≤ (3 / 2) * Y * (1 + log Y) / X`. -/
theorem small_prod_sum_abs_le (H : ℕ) {X Y : ℝ} (hX : 0 < X) (hY : 1 ≤ Y) :
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Y), vaughanTerm X x| ≤
      (3 / 2) * Y * (1 + Real.log Y) / X := by
  set S_small := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Y)
  calc |∑ x ∈ S_small, vaughanTerm X x|
      ≤ ∑ x ∈ S_small, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S_small, (3 / (2 * X)) :=
        Finset.sum_le_sum fun x hx =>
          abs_vaughanTerm_le hX
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
    _ = (S_small.card : ℝ) * (3 / (2 * X)) := by simp
    _ ≤ (Y * (1 + Real.log Y)) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right (small_prod_card_le H hY) (by positivity)
    _ = (3 / 2) * Y * (1 + Real.log Y) / X := by ring

/-- Corollary of `small_prod_sum_abs_le` at `Y = √X` giving `O(X^{-1/2} (1 + ½ log X))`. -/
theorem small_prod_sum_abs_le_sqrt {X : ℝ} (hX : 2 ≤ X) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => (x.1 : ℝ) * (x.2 : ℝ) ≤ Real.sqrt X), vaughanTerm X x| ≤
      (3 / 2) * X ^ (-(1 : ℝ) / 2) * (1 + (1 / 2) * Real.log X) := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hY : 1 ≤ Real.sqrt X := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hbd := small_prod_sum_abs_le H hX_pos hY
  have hlog : Real.log (Real.sqrt X) = (1 / 2) * Real.log X := by
    rw [Real.log_sqrt hX_pos.le]; ring
  have hpow : Real.sqrt X / X = X ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow X,
      show X ^ (1 / 2 : ℝ) / X = X ^ (1 / 2 : ℝ) / X ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hX_pos]
    norm_num
  rw [hlog] at hbd
  calc _ ≤ (3 / 2) * Real.sqrt X * (1 + (1 / 2) * Real.log X) / X := hbd
    _ = (3 / 2) * (Real.sqrt X / X) * (1 + (1 / 2) * Real.log X) := by ring
    _ = (3 / 2) * X ^ (-(1 : ℝ) / 2) * (1 + (1 / 2) * Real.log X) := by rw [hpow]

/-- Purely elementary telescoping bound `∑_{a ∈ Icc 1 K} log (S / a) ≤ S` for `K ≤ S`. -/
private lemma sum_log_div_le {K : ℕ} {S : ℝ} (hS : 0 < S) (hKS : (K : ℝ) ≤ S) :
    ∑ a ∈ Finset.Icc 1 K, Real.log (S / (a : ℝ)) ≤ S := by
  induction K with
  | zero => simp [hS.le]
  | succ m ih =>
    have hstep : ∑ a ∈ Finset.Icc 1 (m + 1), Real.log (S / (a : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) * (Real.log (S / ((m + 1 : ℕ) : ℝ)) + 1) := by
      clear ih hKS
      induction m with
      | zero => simp
      | succ k ihk =>
        have hins : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlog_ineq : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            1 / ((k + 1 : ℕ) : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
          have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            field_simp [hk1_pos.ne']; push_cast; ring
          linarith
        have hsplit : Real.log (S / ((k + 1 : ℕ) : ℝ)) =
            Real.log (S / ((k + 2 : ℕ) : ℝ)) +
              Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_mul (div_pos hS hk2_pos).ne' (div_pos hk2_pos hk1_pos).ne']
          congr 1; field_simp [hk1_pos.ne', hk2_pos.ne']
        have hmul_ineq : ((k + 1 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog_ineq hk1_pos.le
          field_simp [hk1_pos.ne'] at this; linarith
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hrew : ((k + 1 : ℕ) : ℝ) * (Real.log (S / ((k + 1 : ℕ) : ℝ)) + 1) =
            ((k + 1 : ℕ) : ℝ) * Real.log (S / ((k + 2 : ℕ) : ℝ)) +
              ((k + 1 : ℕ) : ℝ) * Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) +
              ((k + 1 : ℕ) : ℝ) := by rw [hsplit]; ring
        have hgoal_rew : ((k + 2 : ℕ) : ℝ) * (Real.log (S / ((k + 2 : ℕ) : ℝ)) + 1) =
            Real.log (S / ((k + 2 : ℕ) : ℝ)) +
              ((k + 1 : ℕ) : ℝ) * Real.log (S / ((k + 2 : ℕ) : ℝ)) + 1 +
              ((k + 1 : ℕ) : ℝ) := by rw [hcast]; ring
        linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hS hm1_pos)
    calc ∑ a ∈ Finset.Icc 1 (m + 1), Real.log (S / (a : ℝ))
        ≤ ((m + 1 : ℕ) : ℝ) * (Real.log (S / ((m + 1 : ℕ) : ℝ)) + 1) := hstep
      _ ≤ ((m + 1 : ℕ) : ℝ) * (S / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hm1_pos.le
      _ = S := mul_div_cancel₀ S hm1_pos.ne'

/-- Counting bound for small primitive products:
`#{1 ≤ d, e ≤ H : d * e / gcd(d, e)² ≤ Y} ≤ 6 * H * √Y` for all `H : ℕ` and `Y ≥ 1`. -/
theorem small_prim_prod_card_le (H : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ((((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ Y)).card : ℝ) ≤
      6 * (H : ℝ) * Real.sqrt Y := by
  have hY_pos : 0 < Y := by linarith
  have hsqrt_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  set K : ℕ := ⌊Real.sqrt Y⌋₊
  have hK_le : (K : ℝ) ≤ Real.sqrt Y := Nat.floor_le hsqrt_pos.le
  set S_prim := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ Y)
  set P_Y := ((Finset.Icc 1 ⌊Y⌋₊) ×ˢ (Finset.Icc 1 ⌊Y⌋₊)).filter
    (fun p => (p.1 : ℝ) * (p.2 : ℝ) ≤ Y)
  set T := P_Y.sigma (fun p => Finset.Icc 1 (H / max p.1 p.2))
  have hcard_le : S_prim.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun x => ⟨(x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2), Nat.gcd x.1 x.2⟩) ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hprod, hprim⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp he).1
      set g := Nat.gcd x.1 x.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 hd1
      set a := x.1 / g
      set b := x.2 / g
      have hmul1 : g * a = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hmul2 : g * b = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg_pos
      have hab_eq : x.1 * x.2 / g ^ 2 = a * b := by
        have : x.1 * x.2 = g ^ 2 * (a * b) := by
          calc x.1 * x.2 = (g * a) * (g * b) := by rw [hmul1, hmul2]
            _ = g ^ 2 * (a * b) := by ring
        rw [this, Nat.mul_div_cancel_left _ (pow_pos hg_pos 2)]
      rw [hab_eq] at hprim
      have hab_r : (a : ℝ) * (b : ℝ) ≤ Y := by exact_mod_cast hprim
      have ha_fl : a ≤ ⌊Y⌋₊ :=
        Nat.le_floor (by
          have : (a : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
            have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
            nlinarith
          exact this.trans hab_r)
      have hb_fl : b ≤ ⌊Y⌋₊ :=
        Nat.le_floor (by
          have : (b : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
            have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            nlinarith
          exact this.trans hab_r)
      have hmax_pos : 0 < max a b := lt_of_lt_of_le ha1 (le_max_left _ _)
      have hg_le : g ≤ H / max a b := (Nat.le_div_iff_mul_le hmax_pos).mpr <| by
        rw [max_def]; split_ifs
        · rw [hmul2]; exact (Finset.mem_Icc.mp he).2
        · rw [hmul1]; exact (Finset.mem_Icc.mp hd).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha1, ha_fl⟩, Finset.mem_Icc.mpr ⟨hb1, hb_fl⟩⟩,
           hab_r⟩,
         Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩⟩
    · intro x _ y _ hxy
      have h1 := congrArg (fun t : Σ _p : ℕ × ℕ, ℕ => (t.2 * t.1.1, t.2 * t.1.2)) hxy
      dsimp only at h1
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 y.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right y.1 y.2)] at h1
      exact h1
  have hsum_T : (T.card : ℝ) ≤ (H : ℝ) * ∑ p ∈ P_Y, (1 : ℝ) / (max p.1 p.2 : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha, hb⟩
    have hmax_pos : (0 : ℝ) < (max p.1 p.2 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Finset.mem_Icc.mp ha).1 (le_max_left _ _)
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hnat : (H / max p.1 p.2) * max p.1 p.2 ≤ H := Nat.div_mul_le_self H (max p.1 p.2)
    have hdiv : ((H / max p.1 p.2 : ℕ) : ℝ) ≤ (H : ℝ) / (max p.1 p.2 : ℝ) :=
      (le_div_iff₀ hmax_pos).mpr (by exact_mod_cast hnat)
    simpa [mul_one_div, div_eq_mul_inv] using hdiv
  set P_le := P_Y.filter (fun p => p.1 ≤ p.2)
  set P_ge := P_Y.filter (fun p => p.2 ≤ p.1)
  have hsym : ∑ p ∈ P_Y, (1 : ℝ) / (max p.1 p.2 : ℝ) ≤
      2 * ∑ p ∈ P_le, (1 : ℝ) / (p.2 : ℝ) := by
    have hcov : P_Y ⊆ P_le ∪ P_ge := fun p hp => by
      simp only [P_le, P_ge, Finset.mem_union, Finset.mem_filter]
      rcases le_total p.1 p.2 with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    have hnonneg : ∀ p ∈ P_le ∪ P_ge, (0 : ℝ) ≤ 1 / (max p.1 p.2 : ℝ) := fun _ _ => by positivity
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ => hnonneg p hp)
    have hui := Finset.sum_union_inter (s₁ := P_le) (s₂ := P_ge)
      (f := fun p : ℕ × ℕ => (1 : ℝ) / (max p.1 p.2 : ℝ))
    have hinter_nn : 0 ≤ ∑ p ∈ P_le ∩ P_ge, (1 : ℝ) / (max p.1 p.2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h1 : ∑ p ∈ P_Y, (1 : ℝ) / (max p.1 p.2 : ℝ) ≤
        ∑ p ∈ P_le, (1 : ℝ) / (max p.1 p.2 : ℝ) + ∑ p ∈ P_ge, (1 : ℝ) / (max p.1 p.2 : ℝ) := by
      linarith
    have hge_eq : ∑ p ∈ P_ge, (1 : ℝ) / (max p.1 p.2 : ℝ) =
        ∑ p ∈ P_le, (1 : ℝ) / (max p.1 p.2 : ℝ) := by
      refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpy, hle⟩
        rcases Finset.mem_filter.mp hpy with ⟨hprod, hmul⟩
        rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by linarith⟩, hle⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpy, hle⟩
        rcases Finset.mem_filter.mp hpy with ⟨hprod, hmul⟩
        rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by linarith⟩, hle⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro p _; dsimp only; rw [max_comm]
    have hle_eq : ∑ p ∈ P_le, (1 : ℝ) / (max p.1 p.2 : ℝ) =
        ∑ p ∈ P_le, (1 : ℝ) / (p.2 : ℝ) :=
      Finset.sum_congr rfl fun p hp => by
        rw [max_eq_right (Nat.cast_le.mpr (Finset.mem_filter.mp hp).2)]
    linarith
  set T_tri := (Finset.Icc 1 K).sigma (fun a => Finset.Icc a ⌊Y / (a : ℝ)⌋₊)
  have hP_le_bound : ∑ p ∈ P_le, (1 : ℝ) / (p.2 : ℝ) ≤ 3 * Real.sqrt Y := by
    have htri : ∑ p ∈ P_le, (1 : ℝ) / (p.2 : ℝ) =
        ∑ t ∈ T_tri, (1 : ℝ) / (t.2 : ℝ) := by
      refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun t => (t.1, t.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpy, hle⟩
        rcases Finset.mem_filter.mp hpy with ⟨hprod, hmul⟩
        have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
        have ha_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast ha1
        have ha_sq : (p.1 : ℝ) ^ 2 ≤ Y := by
          have : (p.1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hle
          nlinarith
        have haK : p.1 ≤ K := Nat.le_floor <| by
          calc (p.1 : ℝ) = Real.sqrt ((p.1 : ℝ) ^ 2) := (Real.sqrt_sq ha_pos.le).symm
            _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt ha_sq
        have hb_fl : p.2 ≤ ⌊Y / (p.1 : ℝ)⌋₊ :=
          Nat.le_floor ((le_div_iff₀ ha_pos).mpr (by linarith))
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haK⟩, Finset.mem_Icc.mpr ⟨hle, hb_fl⟩⟩
      · intro t ht
        rcases Finset.mem_sigma.mp ht with ⟨ha, hb⟩
        have ha1 : 1 ≤ t.1 := (Finset.mem_Icc.mp ha).1
        have ha_pos : (0 : ℝ) < (t.1 : ℝ) := by exact_mod_cast ha1
        have hb_lo : t.1 ≤ t.2 := (Finset.mem_Icc.mp hb).1
        have hb_hi : t.2 ≤ ⌊Y / (t.1 : ℝ)⌋₊ := (Finset.mem_Icc.mp hb).2
        have hmul : (t.1 : ℝ) * (t.2 : ℝ) ≤ Y := by
          have h1 : (t.2 : ℝ) ≤ Y / (t.1 : ℝ) :=
            (Nat.cast_le.mpr hb_hi).trans (Nat.floor_le (div_nonneg hY_pos.le ha_pos.le))
          have := (le_div_iff₀ ha_pos).mp h1
          linarith
        have ha_fl : t.1 ≤ ⌊Y⌋₊ :=
          Nat.le_floor (by
            have : (t.1 : ℝ) ≤ (t.2 : ℝ) := by exact_mod_cast hb_lo
            have : (1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast ha1
            nlinarith)
        have hb_fl : t.2 ≤ ⌊Y⌋₊ :=
          Nat.le_floor (by
            have : (1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast ha1
            nlinarith)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_fl⟩, Finset.mem_Icc.mpr ⟨by omega, hb_fl⟩⟩,
             hmul⟩,
           hb_lo⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; rfl
    rw [htri, Finset.sum_sigma]
    have hinner : ∀ a ∈ Finset.Icc 1 K,
        ∑ b ∈ Finset.Icc a ⌊Y / (a : ℝ)⌋₊, (1 : ℝ) / (b : ℝ) ≤
          1 + 2 * Real.log (Real.sqrt Y / (a : ℝ)) := fun a ha => by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have ha_sq : (a : ℝ) ^ 2 ≤ Y := by
        have ha_le_sq : (a : ℝ) ≤ Real.sqrt Y := (Nat.cast_le.mpr haK).trans hK_le
        calc (a : ℝ) ^ 2 ≤ (Real.sqrt Y) ^ 2 := by nlinarith
          _ = Y := Real.sq_sqrt hY_pos.le
      have ha_le_M : a ≤ ⌊Y / (a : ℝ)⌋₊ :=
        Nat.le_floor ((le_div_iff₀ ha_pos).mpr (by nlinarith))
      set M := ⌊Y / (a : ℝ)⌋₊
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le ha1 ha_le_M)
      have hM_le : (M : ℝ) ≤ Y / (a : ℝ) := Nat.floor_le (div_nonneg hY_pos.le ha_pos.le)
      have hsplit : Finset.Icc a M = insert a (Finset.Icc (a + 1) M) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hinv_le : (1 : ℝ) / (a : ℝ) ≤ 1 := by
        rw [div_le_one ha_pos]; exact_mod_cast ha1
      have htail := sum_inv_Icc_succ_le_log ha1 ha_le_M
      have hlog_eq : Real.log (M : ℝ) - Real.log (a : ℝ) ≤
          2 * Real.log (Real.sqrt Y / (a : ℝ)) := by
        have h1 : Real.log (M : ℝ) ≤ Real.log (Y / (a : ℝ)) := Real.log_le_log hM_pos hM_le
        have h2 : Real.log (Y / (a : ℝ)) - Real.log (a : ℝ) =
            2 * Real.log (Real.sqrt Y / (a : ℝ)) := by
          rw [Real.log_div hY_pos.ne' ha_pos.ne', Real.log_div hsqrt_pos.ne' ha_pos.ne',
            Real.log_sqrt hY_pos.le]
          ring
        linarith
      linarith
    calc ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc a ⌊Y / (a : ℝ)⌋₊, (1 : ℝ) / (b : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 K, (1 + 2 * Real.log (Real.sqrt Y / (a : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = (K : ℝ) + 2 * ∑ a ∈ Finset.Icc 1 K, Real.log (Real.sqrt Y / (a : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Nat.card_Icc]
      _ ≤ Real.sqrt Y + 2 * Real.sqrt Y := by
          have := sum_log_div_le hsqrt_pos hK_le
          linarith
      _ = 3 * Real.sqrt Y := by ring
  calc (S_prim.card : ℝ)
      ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (H : ℝ) * ∑ p ∈ P_Y, (1 : ℝ) / (max p.1 p.2 : ℝ) := hsum_T
    _ ≤ (H : ℝ) * (2 * ∑ p ∈ P_le, (1 : ℝ) / (p.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsym (Nat.cast_nonneg H)
    _ ≤ (H : ℝ) * (2 * (3 * Real.sqrt Y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg H)
    _ = 6 * (H : ℝ) * Real.sqrt Y := by ring

/-- Unconditional small-primitive-product Vaughan sum bound for `X ≥ 2`, `Y ≥ 1`:
`|∑_{1 ≤ d, e ≤ H, d * e / gcd(d, e)² ≤ Y} vaughanTerm X (d, e)| ≤ 9 * H * √Y / X`. -/
theorem small_prim_prod_sum_abs_le {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ Y), vaughanTerm X x| ≤
      9 * (H : ℝ) * Real.sqrt Y / X := by
  intro H
  have hX_pos : 0 < X := by linarith
  set S_prim := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
    (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ Y)
  calc |∑ x ∈ S_prim, vaughanTerm X x|
      ≤ ∑ x ∈ S_prim, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S_prim, (3 / (2 * X)) :=
        Finset.sum_le_sum fun x hx =>
          abs_vaughanTerm_le hX_pos
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
    _ = (S_prim.card : ℝ) * (3 / (2 * X)) := by simp
    _ ≤ (6 * (H : ℝ) * Real.sqrt Y) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right (small_prim_prod_card_le H hY) (by positivity)
    _ = 9 * (H : ℝ) * Real.sqrt Y / X := by ring

/-- Corollary of `small_prim_prod_sum_abs_le` at `Y = X ^ (2 * ε)`:
`|∑_{ab ≤ X^(2ε)} vaughanTerm X (d, e)| ≤ 9 * √eC * X ^ (-1 / 2 + ε)`. -/
theorem small_prim_prod_sum_abs_le_rpow {X ε : ℝ} (hX : 2 ≤ X) (hε : 0 ≤ ε) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => ((x.1 * x.2 / (Nat.gcd x.1 x.2) ^ 2 : ℕ) : ℝ) ≤ X ^ (2 * ε)), vaughanTerm X x| ≤
      9 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hY : 1 ≤ X ^ (2 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_Y : Real.sqrt (X ^ (2 * ε)) = X ^ ε := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hpow : X ^ (1 / 2 : ℝ) * X ^ ε / X = X ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hX_pos,
      show X ^ (1 / 2 + ε) / X = X ^ (1 / 2 + ε) / X ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hX_pos]
    congr 1; ring
  calc _ ≤ 9 * (H : ℝ) * Real.sqrt (X ^ (2 * ε)) / X := small_prim_prod_sum_abs_le hX hY
    _ ≤ 9 * Real.sqrt (PTATGKernelAndHybridBridge.eC * X) * X ^ ε / X := by
        rw [hsqrt_Y]
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le ε)
    _ = 9 * Real.sqrt PTATGKernelAndHybridBridge.eC * (X ^ (1 / 2 : ℝ) * X ^ ε / X) := by
        rw [Real.sqrt_mul (by unfold PTATGKernelAndHybridBridge.eC; norm_num), Real.sqrt_eq_rpow X]
        ring
    _ = 9 * Real.sqrt PTATGKernelAndHybridBridge.eC * X ^ (-1 / 2 + ε) := by rw [hpow]

/-- Telescoping bound `∑_{g ∈ Icc (G + 1) H} 1 / g² ≤ 1 / G` for `G ≥ 1`. -/
private lemma sum_inv_sq_Icc_gt_le {G H : ℕ} (hG : 1 ≤ G) :
    ∑ g ∈ Finset.Icc (G + 1) H, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / (G : ℝ) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  by_cases hGH : G ≤ H
  · have htel : ∑ g ∈ Finset.Icc (G + 1) H,
        ((1 : ℝ) / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ)) = 1 / (G : ℝ) - 1 / (H : ℝ) := by
      induction H, hGH using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc (G + 1) G = ∅ := by
          ext g; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, sub_self]
      | succ m hm ih =>
        have hins : Finset.Icc (G + 1) (m + 1) = insert (m + 1) (Finset.Icc (G + 1) m) := by
          ext g; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc ∑ g ∈ Finset.Icc (G + 1) H, (1 : ℝ) / (g : ℝ) ^ 2
        ≤ ∑ g ∈ Finset.Icc (G + 1) H, ((1 : ℝ) / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg2 : 2 ≤ g := by have := (Finset.mem_Icc.mp hg).1; omega
          have ha : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
          have hb : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
          have hcast : (g : ℝ) = ((g - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : g = (g - 1) + 1)
          have heq : (1 : ℝ) / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ) =
              1 / (((g - 1 : ℕ) : ℝ) * (g : ℝ)) := by
            field_simp [ha.ne', hb.ne']; linarith
          rw [heq]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) (by
            have : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
            nlinarith)
      _ = 1 / (G : ℝ) - 1 / (H : ℝ) := htel
      _ ≤ 1 / (G : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity]
  · have hempty : Finset.Icc (G + 1) H = ∅ := by
      ext g; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; positivity

/-- Counting bound for large common divisors:
`#{1 ≤ d, e ≤ H : G < gcd(d, e)} ≤ H² / G` for all `H : ℕ` and `G ≥ 1`. -/
theorem large_gcd_card_le (H G : ℕ) (hG : 1 ≤ G) :
    ((((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => G < Nat.gcd x.1 x.2)).card : ℝ) ≤ (H : ℝ) ^ 2 / (G : ℝ) := by
  set S_big := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => G < Nat.gcd x.1 x.2)
  set T := (Finset.Icc (G + 1) H).sigma (fun g => (Finset.Icc 1 (H / g)) ×ˢ (Finset.Icc 1 (H / g)))
  have hcard_le : S_big.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun x => ⟨Nat.gcd x.1 x.2, (x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2)⟩) ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hprod, hgt⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, he⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ x.2 := (Finset.mem_Icc.mp he).1
      set g := Nat.gcd x.1 x.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x.2 hd1
      have hgH : g ≤ H := (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)).trans (Finset.mem_Icc.mp hd).2
      have ha1 : 1 ≤ x.1 / g := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hb1 : 1 ≤ x.2 / g := Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg_pos
      have haH : x.1 / g ≤ H / g := Nat.div_le_div_right (Finset.mem_Icc.mp hd).2
      have hbH : x.2 / g ≤ H / g := Nat.div_le_div_right (Finset.mem_Icc.mp he).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hgt, hgH⟩,
         Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haH⟩, Finset.mem_Icc.mpr ⟨hb1, hbH⟩⟩⟩
    · intro x _ y _ hxy
      have h1 := congrArg (fun t : Σ _g : ℕ, ℕ × ℕ => (t.1 * t.2.1, t.1 * t.2.2)) hxy
      dsimp only at h1
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 y.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right y.1 y.2)] at h1
      exact h1
  calc (S_big.card : ℝ)
      ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ g ∈ Finset.Icc (G + 1) H, ((H / g : ℕ) : ℝ) ^ 2 := by
        rw [Finset.card_sigma, Nat.cast_sum]
        refine Finset.sum_congr rfl fun g _ => by
          simp [Finset.card_product, Nat.card_Icc, sq]
    _ ≤ ∑ g ∈ Finset.Icc (G + 1) H, (H : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hg).1; omega : 0 < g)
        have hdiv : ((H / g : ℕ) : ℝ) ≤ (H : ℝ) / (g : ℝ) :=
          (le_div_iff₀ hg_pos).mpr (by exact_mod_cast Nat.div_mul_le_self H g)
        calc ((H / g : ℕ) : ℝ) ^ 2 ≤ ((H : ℝ) / (g : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
          _ = (H : ℝ) ^ 2 / (g : ℝ) ^ 2 := div_pow _ _ 2
    _ = (H : ℝ) ^ 2 * ∑ g ∈ Finset.Icc (G + 1) H, (1 : ℝ) / (g : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (H : ℝ) ^ 2 * (1 / (G : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_gt_le hG) (sq_nonneg _)
    _ = (H : ℝ) ^ 2 / (G : ℝ) := by ring

/-- Unconditional large-gcd Vaughan tail bound:
`|∑_{1 ≤ d, e ≤ H, G < gcd(d, e)} vaughanTerm X (d, e)| ≤ (3 / 2) * eC / G`
for all `X ≥ 2` and `G ≥ 1`. -/
theorem large_gcd_sum_abs_le {X : ℝ} {G : ℕ} (hX : 2 ≤ X) (hG : 1 ≤ G) :
    let H : ℕ := Nat.floor (Real.sqrt (PTATGKernelAndHybridBridge.eC * X))
    |∑ x ∈ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter
      (fun x => G < Nat.gcd x.1 x.2), vaughanTerm X x| ≤
      (3 / 2) * PTATGKernelAndHybridBridge.eC / (G : ℝ) := by
  intro H
  have hX_pos : 0 < X := by linarith
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hH_sq : (H : ℝ) ^ 2 ≤ PTATGKernelAndHybridBridge.eC * X := by
    have hH_le : (H : ℝ) ≤ Real.sqrt (PTATGKernelAndHybridBridge.eC * X) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hCX_nn : 0 ≤ PTATGKernelAndHybridBridge.eC * X := by
      unfold PTATGKernelAndHybridBridge.eC; linarith
    calc (H : ℝ) ^ 2 ≤ (Real.sqrt (PTATGKernelAndHybridBridge.eC * X)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2
      _ = PTATGKernelAndHybridBridge.eC * X := Real.sq_sqrt hCX_nn
  set S_big := ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H)).filter (fun x => G < Nat.gcd x.1 x.2)
  calc |∑ x ∈ S_big, vaughanTerm X x|
      ≤ ∑ x ∈ S_big, |vaughanTerm X x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S_big, (3 / (2 * X)) :=
        Finset.sum_le_sum fun x hx =>
          abs_vaughanTerm_le hX_pos
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
    _ = (S_big.card : ℝ) * (3 / (2 * X)) := by simp
    _ ≤ ((H : ℝ) ^ 2 / (G : ℝ)) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right (large_gcd_card_le H G hG) (by positivity)
    _ ≤ ((PTATGKernelAndHybridBridge.eC * X) / (G : ℝ)) * (3 / (2 * X)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH_sq hG_pos.le) (by positivity)
    _ = (3 / 2) * PTATGKernelAndHybridBridge.eC / (G : ℝ) := by field_simp [hX_pos.ne', hG_pos.ne']

end CasuCasu.B15PrimitiveSectorBounds
