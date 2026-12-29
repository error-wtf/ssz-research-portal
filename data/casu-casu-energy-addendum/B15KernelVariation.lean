import Mathlib
import A11CoprimeReduction

/-!
# B15KernelVariation — Elementary Total-Variation Bounds for `elemKStar` and `psiKernel`

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib + `A11CoprimeReduction`.

Proves uniform amplitude, dyadic total-variation, and interval-integrability bounds for
`elemKStar` and `psiKernel X n t = elemKStar (t² n / X) / t²` using an elementary
finite-partition predicate `HasVarBoundOn` (avoiding Stieltjes measure boilerplate):
1. `sum_inv_Ico_le_inv_add_log`: elementary harmonic block bound.
2. `abs_elemKStar_le_uniform` & `abs_elemKStar_le_three`.
3. `hasVarBoundOn_elemWStar`: variation of `elemWStar ∘ φ` is `≤ 4` for monotone `φ`.
4. `hasVarBoundOn_elemKStar_dyadic`: variation `≤ 4 * (1 + log (25 / 4))` on `[G, 2G]`.
5. `abs_psiKernel_le_dyadic` & `hasVarBoundOn_psiKernel_dyadic`.
6. `intervalIntegrable_psiKernel` on `[a, b]` for `0 < a ≤ b`.
-/

open scoped BigOperators
open Finset Real MeasureTheory Set

set_option autoImplicit false

namespace CasuCasu.B15KernelVariation

open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge

/-- Alias for the Casu–Casu B15 bilinear kernel `K_W = K_*`. -/
noncomputable def elemKW (z : ℝ) : ℝ := elemKStar z

/-- Scaled kernel `ψ_{X, n}(t) = K_*(t² n / X) / t²`. -/
noncomputable def psiKernel (X : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  elemKStar (t ^ 2 * (n : ℝ) / X) / t ^ 2

/-- Elementary finite-partition total-variation bound for `f` on `[a, b]`. -/
def HasVarBoundOn (f : ℝ → ℝ) (a b B : ℝ) : Prop :=
  ∀ (k : ℕ) (ts : Fin (k + 1) → ℝ),
    a ≤ ts 0 → Monotone ts → ts (Fin.last k) ≤ b →
      ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)| ≤ B

/-- Total variation of `f` on `[a, b]` as the supremum over finite monotone partitions. -/
noncomputable def varOn (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
    a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ b ∧
      s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|}

private lemma varSet_nonempty (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
      a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ b ∧
        s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|}.Nonempty :=
  ⟨0, 0, fun _ => a, le_rfl, fun _ _ _ => le_rfl, hab, by simp⟩

lemma varOn_nonneg (f : ℝ → ℝ) (a b : ℝ) : 0 ≤ varOn f a b := by
  unfold varOn
  refine Real.sSup_nonneg ?_
  rintro s ⟨k, ts, _, _, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma varOn_le_of_hasVarBoundOn {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (h : HasVarBoundOn f a b B) : varOn f a b ≤ B := by
  refine csSup_le (varSet_nonempty f hab) ?_
  rintro s ⟨k, ts, h0, hm, hlast, rfl⟩
  exact h k ts h0 hm hlast

lemma abs_sub_le_varOn {f : ℝ → ℝ} {a b B x y : ℝ} (hB : HasVarBoundOn f a b B)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |f y - f x| ≤ varOn f a b := by
  have hbdd : BddAbove {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
      a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ b ∧
        s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|} :=
    ⟨B, by rintro s ⟨k, ts, h0, hm, hlast, rfl⟩; exact hB k ts h0 hm hlast⟩
  refine le_csSup hbdd ?_
  refine ⟨1, ![x, y], by simpa using hx, ?_, by simpa [Fin.last] using hy, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp

lemma hasVarBoundOn_mono_interval {f : ℝ → ℝ} {a b a' b' B : ℝ}
    (h : HasVarBoundOn f a b B) (ha : a ≤ a') (hb : b' ≤ b) :
    HasVarBoundOn f a' b' B := fun k ts h0 hm hlast =>
  h k ts (ha.trans h0) hm (hlast.trans hb)

lemma varOn_add_le {f : ℝ → ℝ} {a c b B : ℝ} (hB : HasVarBoundOn f a b B)
    (hac : a ≤ c) (hcb : c ≤ b) :
    varOn f a c + varOn f c b ≤ varOn f a b := by
  have hbdd : BddAbove {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
      a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ b ∧
        s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|} :=
    ⟨B, by rintro s ⟨k, ts, h0, hm, hlast, rfl⟩; exact hB k ts h0 hm hlast⟩
  have hstep : ∀ s₁ ∈ {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
        a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ c ∧
          s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|},
      ∀ s₂ ∈ {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
        c ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ b ∧
          s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|},
      s₁ + s₂ ≤ varOn f a b := by
    rintro s₁ ⟨k₁, ts₁, h10, h1m, h1last, rfl⟩ s₂ ⟨k₂, ts₂, h20, h2m, h2last, rfl⟩
    let ts : Fin (k₁ + k₂ + 2) → ℝ := fun i =>
      if h : i.val < k₁ + 1 then ts₁ ⟨i.val, h⟩
      else ts₂ ⟨i.val - (k₁ + 1), by omega⟩
    have hts0 : a ≤ ts 0 := by simp [ts, h10]
    have hts_last : ts (Fin.last (k₁ + k₂ + 1)) ≤ b := by
      have hn : ¬ (k₁ + k₂ + 1 < k₁ + 1) := by omega
      have hidx : (⟨k₁ + k₂ + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
        ext; simp [Fin.last]
      simp only [ts, Fin.val_last, hn, ↓reduceDIte, hidx]
      exact h2last
    have hts_m : Monotone ts := by
      intro i j hij
      dsimp only [ts]
      split_ifs with hi hj hj
      · exact h1m (Fin.mk_le_mk.mpr hij)
      · exact (h1m (Fin.le_last _)).trans (h1last.trans (h20.trans (h2m (Fin.zero_le _))))
      · omega
      · exact h2m (Fin.mk_le_mk.mpr (by omega))
    have hle := le_csSup hbdd ⟨k₁ + k₂ + 1, ts, hts0, hts_m, hts_last, rfl⟩
    let g : ℕ → ℝ := fun i =>
      if h : i < k₁ + k₂ + 1 then |f (ts ⟨i + 1, by omega⟩) - f (ts ⟨i, by omega⟩)| else 0
    have htot : (∑ i : Fin (k₁ + k₂ + 1), |f (ts i.succ) - f (ts i.castSucc)|) =
        ∑ i ∈ Finset.range (k₁ + k₂ + 1), g i := by
      refine Finset.sum_nbij' (fun i => i.val) (fun n => if h : n < k₁ + k₂ + 1 then ⟨n, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr i.isLt
      · intro _ _; exact Finset.mem_univ _
      · intro i _; simp [i.isLt]
      · intro n hn; simp [Finset.mem_range.mp hn]
      · intro i _
        dsimp only [g]
        rw [dite_eq_left i.isLt]
        rfl
    have hs1_eq : (∑ i : Fin k₁, |f (ts₁ i.succ) - f (ts₁ i.castSucc)|) =
        ∑ i ∈ Finset.Ico 0 k₁, g i := by
      rcases Nat.eq_zero_or_pos k₁ with hk1 | hk1
      · subst hk1; simp
      · refine Finset.sum_nbij' (fun i => i.val)
          (fun n => if h : n < k₁ then ⟨n, h⟩ else ⟨0, hk1⟩) ?_ ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩
        · intro _ _; exact Finset.mem_univ _
        · intro i _; simp [i.isLt]
        · intro n hn; simp [(Finset.mem_Ico.mp hn).2]
        · intro i _
          have hlt : i.val < k₁ + k₂ + 1 := by have := i.isLt; omega
          have hlt1 : i.val < k₁ + 1 := by have := i.isLt; omega
          have hlt2 : i.val + 1 < k₁ + 1 := by have := i.isLt; omega
          dsimp only [g]
          rw [dite_eq_left hlt]
          dsimp only [ts]
          rw [dite_eq_left hlt2, dite_eq_left hlt1]
          rfl
    have hs2_eq : (∑ j : Fin k₂, |f (ts₂ j.succ) - f (ts₂ j.castSucc)|) =
        ∑ i ∈ Finset.Ico (k₁ + 1) (k₁ + 1 + k₂), g i := by
      rcases Nat.eq_zero_or_pos k₂ with hk2 | hk2
      · subst hk2; simp
      · refine Finset.sum_nbij' (fun j => k₁ + 1 + j.val)
          (fun n => if h : n - (k₁ + 1) < k₂ then ⟨n - (k₁ + 1), h⟩ else ⟨0, hk2⟩) ?_ ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩
        · intro _ _; exact Finset.mem_univ _
        · intro j _; simp [j.isLt]
        · intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
          have hsub : n - (k₁ + 1) < k₂ := by omega
          simp [hsub]; omega
        · intro j _
          have hlt : k₁ + 1 + j.val < k₁ + k₂ + 1 := by have := j.isLt; omega
          have hn1 : ¬ (k₁ + 1 + j.val < k₁ + 1) := by omega
          have hn2 : ¬ (k₁ + 1 + j.val + 1 < k₁ + 1) := by omega
          dsimp only [g]
          rw [dite_eq_left hlt]
          dsimp only [ts]
          rw [dite_eq_right hn2, dite_eq_right hn1]
          have heq1 : (⟨k₁ + 1 + j.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := by
            ext; simp [Fin.castSucc]
          have heq2 : (⟨k₁ + 1 + j.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ := by
            ext; simp [Fin.succ]; omega
          rw [heq1, heq2]
    have hsplit : (∑ i : Fin k₁, |f (ts₁ i.succ) - f (ts₁ i.castSucc)|) +
        (∑ j : Fin k₂, |f (ts₂ j.succ) - f (ts₂ j.castSucc)|) ≤
        ∑ i : Fin (k₁ + k₂ + 1), |f (ts i.succ) - f (ts i.castSucc)| := by
      rw [htot, hs1_eq, hs2_eq]
      have hdisj : Disjoint (Finset.Ico 0 k₁) (Finset.Ico (k₁ + 1) (k₁ + 1 + k₂)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      have hsub : Finset.Ico 0 k₁ ∪ Finset.Ico (k₁ + 1) (k₁ + 1 + k₂) ⊆ Finset.range (k₁ + k₂ + 1) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hi ⊢
        omega
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
        dsimp only [g]; split_ifs
        · exact abs_nonneg _
        · exact le_rfl
    exact hsplit.trans hle
  have h1 : ∀ s₁ ∈ {s : ℝ | ∃ (k : ℕ) (ts : Fin (k + 1) → ℝ),
        a ≤ ts 0 ∧ Monotone ts ∧ ts (Fin.last k) ≤ c ∧
          s = ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|},
      s₁ + varOn f c b ≤ varOn f a b := fun s₁ hs₁ => by
    have h2 : varOn f c b ≤ varOn f a b - s₁ :=
      csSup_le (varSet_nonempty f hcb) fun s₂ hs₂ => by linarith [hstep s₁ hs₁ s₂ hs₂]
    linarith
  have h3 : varOn f a c ≤ varOn f a b - varOn f c b :=
    csSup_le (varSet_nonempty f hac) fun s₁ hs₁ => by linarith [h1 s₁ hs₁]
  linarith

lemma hasVarBoundOn_mono_bound {f : ℝ → ℝ} {a b B B' : ℝ}
    (h : HasVarBoundOn f a b B) (hBB' : B ≤ B') : HasVarBoundOn f a b B' :=
  fun k ts h0 hm hlast => (h k ts h0 hm hlast).trans hBB'

lemma hasVarBoundOn_add {f g : ℝ → ℝ} {a b B₁ B₂ : ℝ}
    (hf : HasVarBoundOn f a b B₁) (hg : HasVarBoundOn g a b B₂) :
    HasVarBoundOn (fun t => f t + g t) a b (B₁ + B₂) := by
  intro k ts h0 hm hlast
  calc ∑ i : Fin k, |(f (ts i.succ) + g (ts i.succ)) - (f (ts i.castSucc) + g (ts i.castSucc))|
      ≤ ∑ i : Fin k, (|f (ts i.succ) - f (ts i.castSucc)| + |g (ts i.succ) - g (ts i.castSucc)|) :=
        Finset.sum_le_sum fun i _ => by
          rw [show (f (ts i.succ) + g (ts i.succ)) - (f (ts i.castSucc) + g (ts i.castSucc)) =
              (f (ts i.succ) - f (ts i.castSucc)) + (g (ts i.succ) - g (ts i.castSucc)) by ring]
          exact abs_add_le _ _
    _ = (∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|) +
        (∑ i : Fin k, |g (ts i.succ) - g (ts i.castSucc)|) := Finset.sum_add_distrib
    _ ≤ B₁ + B₂ := add_le_add (hf k ts h0 hm hlast) (hg k ts h0 hm hlast)

lemma hasVarBoundOn_const_mul {f : ℝ → ℝ} {a b B c : ℝ}
    (hf : HasVarBoundOn f a b B) :
    HasVarBoundOn (fun t => c * f t) a b (|c| * B) := by
  intro k ts h0 hm hlast
  calc ∑ i : Fin k, |c * f (ts i.succ) - c * f (ts i.castSucc)|
      = |c| * ∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
    _ ≤ |c| * B := mul_le_mul_of_nonneg_left (hf k ts h0 hm hlast) (abs_nonneg c)

lemma hasVarBoundOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ} {B : ι → ℝ}
    (hf : ∀ m ∈ s, HasVarBoundOn (f m) a b (B m)) :
    HasVarBoundOn (fun t => ∑ m ∈ s, f m t) a b (∑ m ∈ s, B m) := by
  intro k ts h0 hm hlast
  calc ∑ i : Fin k, |(∑ m ∈ s, f m (ts i.succ)) - (∑ m ∈ s, f m (ts i.castSucc))|
      ≤ ∑ i : Fin k, ∑ m ∈ s, |f m (ts i.succ) - f m (ts i.castSucc)| :=
        Finset.sum_le_sum fun i _ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ s, ∑ i : Fin k, |f m (ts i.succ) - f m (ts i.castSucc)| := Finset.sum_comm
    _ ≤ ∑ m ∈ s, B m := Finset.sum_le_sum fun m hms => hf m hms k ts h0 hm hlast

lemma hasVarBoundOn_mul {f g : ℝ → ℝ} {a b Mf Mg Vf Vg : ℝ}
    (hMf : ∀ t ∈ Icc a b, |f t| ≤ Mf) (hMg : ∀ t ∈ Icc a b, |g t| ≤ Mg)
    (hMf_nn : 0 ≤ Mf) (hMg_nn : 0 ≤ Mg)
    (hf : HasVarBoundOn f a b Vf) (hg : HasVarBoundOn g a b Vg) :
    HasVarBoundOn (fun t => f t * g t) a b (Mf * Vg + Mg * Vf) := by
  intro k ts h0 hm hlast
  have hmem : ∀ j : Fin (k + 1), ts j ∈ Icc a b := fun j =>
    ⟨h0.trans (hm (Fin.zero_le j)), (hm (Fin.le_last j)).trans hlast⟩
  calc ∑ i : Fin k, |f (ts i.succ) * g (ts i.succ) - f (ts i.castSucc) * g (ts i.castSucc)|
      ≤ ∑ i : Fin k, (Mf * |g (ts i.succ) - g (ts i.castSucc)| +
          Mg * |f (ts i.succ) - f (ts i.castSucc)|) := Finset.sum_le_sum fun i _ => by
        have hrew : f (ts i.succ) * g (ts i.succ) - f (ts i.castSucc) * g (ts i.castSucc) =
            f (ts i.succ) * (g (ts i.succ) - g (ts i.castSucc)) +
              g (ts i.castSucc) * (f (ts i.succ) - f (ts i.castSucc)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hMf _ (hmem i.succ)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hMg _ (hmem i.castSucc)) (abs_nonneg _))
    _ = Mf * (∑ i : Fin k, |g (ts i.succ) - g (ts i.castSucc)|) +
        Mg * (∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Mf * Vg + Mg * Vf :=
        add_le_add (mul_le_mul_of_nonneg_left (hg k ts h0 hm hlast) hMf_nn)
          (mul_le_mul_of_nonneg_left (hf k ts h0 hm hlast) hMg_nn)

private lemma sum_telescope_fin {k : ℕ} (h : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (h i.succ - h i.castSucc) = h (Fin.last k) - h 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j => h j.castSucc)
    have hprev' : ∑ i : Fin m, (h i.castSucc.succ - h i.castSucc.castSucc) =
        h (Fin.last m).castSucc - h 0 := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using hprev
    rw [hprev']
    simp [Fin.last]

lemma hasVarBoundOn_monotone {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Icc a b)) :
    HasVarBoundOn f a b (f b - f a) := by
  intro k ts h0 hm hlast
  have hmem : ∀ j : Fin (k + 1), ts j ∈ Icc a b := fun j =>
    ⟨h0.trans (hm (Fin.zero_le j)), (hm (Fin.le_last j)).trans hlast⟩
  have hrew : (∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|) =
      ∑ i : Fin k, (f (ts i.succ) - f (ts i.castSucc)) :=
    Finset.sum_congr rfl fun i _ =>
      abs_of_nonneg (sub_nonneg.mpr (hf (hmem i.castSucc) (hmem i.succ) (hm i.castSucc_le_succ)))
  rw [hrew, sum_telescope_fin (fun j => f (ts j))]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, (hmem 0).1.trans (hmem 0).2⟩
  have hb_mem : b ∈ Icc a b := ⟨(hmem 0).1.trans (hmem 0).2, le_rfl⟩
  linarith [hf (hmem (Fin.last k)) hb_mem hlast, hf ha_mem (hmem 0) h0]

lemma hasVarBoundOn_antitone {f : ℝ → ℝ} {a b : ℝ} (hf : AntitoneOn f (Icc a b)) :
    HasVarBoundOn f a b (f a - f b) := by
  intro k ts h0 hm hlast
  have hmem : ∀ j : Fin (k + 1), ts j ∈ Icc a b := fun j =>
    ⟨h0.trans (hm (Fin.zero_le j)), (hm (Fin.le_last j)).trans hlast⟩
  have hrew : (∑ i : Fin k, |f (ts i.succ) - f (ts i.castSucc)|) =
      -(∑ i : Fin k, (f (ts i.succ) - f (ts i.castSucc))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (hf (hmem i.castSucc) (hmem i.succ) (hm i.castSucc_le_succ)))]
  rw [hrew, sum_telescope_fin (fun j => f (ts j))]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, (hmem 0).1.trans (hmem 0).2⟩
  have hb_mem : b ∈ Icc a b := ⟨(hmem 0).1.trans (hmem 0).2, le_rfl⟩
  linarith [hf (hmem (Fin.last k)) hb_mem hlast, hf ha_mem (hmem 0) h0]

/-- Elementary harmonic block bound: for `1 ≤ m₁ < m₂`,
`∑_{m ∈ Ico m₁ m₂} 1/m ≤ 1/m₁ + log ((m₂ - 1) / m₁)`. -/
lemma sum_inv_Ico_le_inv_add_log {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) :
    ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) ≤
      1 / (m₁ : ℝ) + Real.log (((m₂ - 1 : ℕ) : ℝ) / (m₁ : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m₁ + 1 ≤ m₂ by omega)
  induction d with
  | zero =>
    have hset : Finset.Ico m₁ (m₁ + 1 + 0) = {m₁} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_singleton]
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast h1
    simp [hm1_pos.ne']
  | succ d ih =>
    have hico : Finset.Ico m₁ (m₁ + 1 + (d + 1)) =
        insert (m₁ + 1 + d) (Finset.Ico m₁ (m₁ + 1 + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m₁ + 1 + d ∉ Finset.Ico m₁ (m₁ + 1 + d) := by
      simp only [Finset.mem_Ico]; omega
    rw [hico, Finset.sum_insert hnot]
    have hih := ih (by omega)
    set m : ℕ := m₁ + 1 + d
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast h1
    have hmp_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hstep : (1 : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hmp_pos hm_pos)
      rw [show ((m - 1 : ℕ) : ℝ) / (m : ℝ) = ((m : ℝ) / ((m - 1 : ℕ) : ℝ))⁻¹ by rw [inv_div],
          Real.log_inv, inv_div] at hlog
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ m)
      have heq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
        rw [hcast]; field_simp [hm_pos.ne']; ring
      linarith
    have hlog_add : Real.log (((m - 1 : ℕ) : ℝ) / (m₁ : ℝ)) +
        Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) = Real.log ((m : ℝ) / (m₁ : ℝ)) := by
      rw [← Real.log_mul (div_pos hmp_pos hm1_pos).ne' (div_pos hm_pos hmp_pos).ne']
      congr 1; field_simp [hm1_pos.ne', hmp_pos.ne']
    have hsub_eq : m₁ + 1 + (d + 1) - 1 = m := by omega
    rw [hsub_eq]
    have hsub_eq2 : m₁ + 1 + d - 1 = m - 1 := by omega
    rw [hsub_eq2] at hih
    linarith

lemma sum_inv_Ico_le_one_add_log {m₁ m₂ : ℕ} {R : ℝ}
    (h1 : 1 ≤ m₁) (hR : 1 ≤ R) (hbound : ((m₂ - 1 : ℕ) : ℝ) ≤ R * (m₁ : ℝ)) :
    ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log R := by
  by_cases h12 : m₁ < m₂
  · have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast h1
    have hmp_pos : (0 : ℝ) < ((m₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₂ - 1)
    have hinv_le : (1 : ℝ) / (m₁ : ℝ) ≤ 1 := (div_le_one hm1_pos).mpr (by exact_mod_cast h1)
    have hratio : ((m₂ - 1 : ℕ) : ℝ) / (m₁ : ℝ) ≤ R := (div_le_iff₀ hm1_pos).mpr hbound
    have hlog_le : Real.log (((m₂ - 1 : ℕ) : ℝ) / (m₁ : ℝ)) ≤ Real.log R :=
      Real.log_le_log (div_pos hmp_pos hm1_pos) hratio
    linarith [sum_inv_Ico_le_inv_add_log h1 h12]
  · have hempty : Finset.Ico m₁ m₂ = ∅ := Finset.Ico_eq_empty h12
    rw [hempty, Finset.sum_empty]
    linarith [Real.log_nonneg hR]

/-- Uniform amplitude bound `|K_*(z)| ≤ 1 + log (25 / 16)` for all `z > 0`. -/
theorem abs_elemKStar_le_uniform {z : ℝ} (hz : 0 < z) :
    |elemKStar z| ≤ 1 + Real.log (25 / 16 : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (25 / 16 : ℝ) := Real.log_nonneg (by norm_num)
  by_cases hbig : (6 : ℝ) / 5 ≤ z
  · by_cases hmid : z < 3 / 2
    · rw [elemKStar_eq_one_of_pos_band hbig hmid, abs_one]; linarith
    · by_cases htop : z < 15 / 8
      · rw [elemKStar_eq_neg_one_of_neg_band (by linarith) htop, abs_neg, abs_one]; linarith
      · have h0 : elemKStar z = 0 := by
          unfold elemKStar
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hge : (15 : ℝ) / 8 ≤ (m : ℝ) * z := by nlinarith
          unfold elemWStar
          rw [ite_eq_right (fun h => by linarith [h.2]),
              ite_eq_right (fun h => by linarith [h.2]), zero_div]
        rw [h0, abs_zero]; linarith
  · push Not at hbig
    rw [elemKStar_eq_harmonic_diff hz hbig]
    have hblock : ∀ α β : ℝ, 0 < α → z < α → β = (5 / 4 : ℝ) * α →
        ∑ m ∈ Finset.Ico (Nat.ceil (α / z)) (Nat.ceil (β / z)), (1 : ℝ) / (m : ℝ) ≤
          1 + Real.log (25 / 16 : ℝ) := by
      intro α β hα hzα hβα
      have hm1 : 1 ≤ Nat.ceil (α / z) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hα hz)).ne'
      have hbd : ((Nat.ceil (β / z) - 1 : ℕ) : ℝ) ≤ (25 / 16 : ℝ) * (Nat.ceil (α / z) : ℝ) := by
        by_cases hcb : Nat.ceil (β / z) = 0
        · rw [hcb]; simp
        · have hc_lt : ((Nat.ceil (β / z) - 1 : ℕ) : ℝ) < β / z :=
            Nat.lt_ceil.mp (by omega : Nat.ceil (β / z) - 1 < Nat.ceil (β / z))
          have ha_le : α / z ≤ (Nat.ceil (α / z) : ℝ) := Nat.le_ceil _
          have h54 : β / z = (5 / 4 : ℝ) * (α / z) := by rw [hβα]; ring
          have hαz_nn : 0 ≤ α / z := div_nonneg hα.le hz.le
          linarith
      exact sum_inv_Ico_le_one_add_log hm1 (by norm_num) hbd
    have hS1_nn : 0 ≤ ∑ m ∈ Finset.Ico (Nat.ceil (eA / z)) (Nat.ceil (eB / z)), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hS2_nn : 0 ≤ ∑ m ∈ Finset.Ico (Nat.ceil (eB / z)) (Nat.ceil (eC / z)), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hS1_le := hblock eA eB (by unfold eA; norm_num) (by unfold eA; exact hbig)
      (by unfold eA eB; norm_num)
    have hS2_le := hblock eB eC (by unfold eB; norm_num) (by unfold eB; linarith)
      (by unfold eB eC; norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_elemKStar_le_three {z : ℝ} (hz : 0 < z) : |elemKStar z| ≤ 3 := by
  have h1 := abs_elemKStar_le_uniform hz
  have hlog : Real.log (25 / 16 : ℝ) ≤ 25 / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma elemWStar_eq_step_comb (v : ℝ) :
    elemWStar v =
      (if (6 : ℝ) / 5 ≤ v then (1 : ℝ) else 0) +
      (-2 : ℝ) * (if (3 : ℝ) / 2 ≤ v then (1 : ℝ) else 0) +
      (if (15 : ℝ) / 8 ≤ v then (1 : ℝ) else 0) := by
  unfold elemWStar
  by_cases h1 : (6 : ℝ) / 5 ≤ v
  · by_cases h2 : (3 : ℝ) / 2 ≤ v
    · by_cases h3 : (15 : ℝ) / 8 ≤ v
      · simp [h1, h2, h3, show ¬ v < 3 / 2 by linarith, show ¬ v < 15 / 8 by linarith]; norm_num
      · simp [h1, h2, h3, show ¬ v < 3 / 2 by linarith, show v < 15 / 8 by linarith]; norm_num
    · have h3 : ¬ (15 : ℝ) / 8 ≤ v := by linarith
      simp [h1, h2, h3, show v < 3 / 2 by linarith]
  · have h2 : ¬ (3 : ℝ) / 2 ≤ v := by linarith
    have h3 : ¬ (15 : ℝ) / 8 ≤ v := by linarith
    simp [h1, h2, h3]

/-- For any `φ` monotone on `[a, b]`, `elemWStar ∘ φ` has total variation `≤ 4` on `[a, b]`. -/
theorem hasVarBoundOn_elemWStar {φ : ℝ → ℝ} {a b : ℝ} (hφ : MonotoneOn φ (Icc a b)) :
    HasVarBoundOn (fun t => elemWStar (φ t)) a b 4 := by
  have hstep : ∀ c : ℝ, HasVarBoundOn (fun t => if c ≤ φ t then (1 : ℝ) else 0) a b 1 := by
    intro c
    have hm : MonotoneOn (fun t => if c ≤ φ t then (1 : ℝ) else 0) (Icc a b) := by
      intro x hx y hy hxy
      have hφxy : φ x ≤ φ y := hφ hx hy hxy
      dsimp only
      split_ifs with h1 h2 <;> norm_num
      exact h2 (h1.trans hφxy)
    refine hasVarBoundOn_mono_bound (hasVarBoundOn_monotone hm) ?_
    split_ifs <;> norm_num
  have hcomb : HasVarBoundOn
      (fun t => ((if (6 : ℝ) / 5 ≤ φ t then (1 : ℝ) else 0) +
        (-2 : ℝ) * (if (3 : ℝ) / 2 ≤ φ t then (1 : ℝ) else 0)) +
        (if (15 : ℝ) / 8 ≤ φ t then (1 : ℝ) else 0)) a b
      ((1 + |(-2 : ℝ)| * 1) + 1) :=
    hasVarBoundOn_add (hasVarBoundOn_add (hstep (6 / 5)) (hasVarBoundOn_const_mul (hstep (3 / 2))))
      (hstep (15 / 8))
  have hnorm : (1 + |(-2 : ℝ)| * 1) + 1 = (4 : ℝ) := by norm_num
  rw [hnorm] at hcomb
  intro k ts h0 hm hlast
  simpa only [← elemWStar_eq_step_comb] using hcomb k ts h0 hm hlast

private lemma elemKStar_eq_Ico_sum {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b) :
    let zmin := a ^ 2 * (n : ℝ) / X
    let zmax := b ^ 2 * (n : ℝ) / X
    let m_lo := max 1 ⌈((6 : ℝ) / 5) / zmax⌉₊
    let m_hi := ⌊((15 : ℝ) / 8) / zmin⌋₊ + 1
    elemKStar (t ^ 2 * (n : ℝ) / X) =
      ∑ m ∈ Finset.Ico m_lo m_hi, elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ) := by
  intro zmin zmax m_lo m_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hzt_lo : zmin ≤ t ^ 2 * (n : ℝ) / X := by
    dsimp only [zmin]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ht.1 2) hn_pos.le) hX.le
  have hzt_hi : t ^ 2 * (n : ℝ) / X ≤ zmax := by
    dsimp only [zmax]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 2) hn_pos.le) hX.le
  have hzmin_pos : 0 < zmin := div_pos (mul_pos (sq_pos_of_pos ha) hn_pos) hX
  have hzt_pos : 0 < t ^ 2 * (n : ℝ) / X := lt_of_lt_of_le hzmin_pos hzt_lo
  have hzmax_pos : 0 < zmax := lt_of_lt_of_le hzt_pos hzt_hi
  unfold elemKStar
  set zt := t ^ 2 * (n : ℝ) / X
  have hfl_le : ⌊((15 : ℝ) / 8) / zt⌋₊ ≤ ⌊((15 : ℝ) / 8) / zmin⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left (by norm_num) hzmin_pos hzt_lo)
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
  · intro m hm hnot
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m < m_hi := by
      have := (Finset.mem_Icc.mp hm).2; dsimp only [m_hi]; omega
    have hlt_lo : m < m_lo := by
      by_contra hge; exact hnot (Finset.mem_Ico.mpr ⟨not_lt.mp hge, hm2⟩)
    have hlt_ceil : m < ⌈((6 : ℝ) / 5) / zmax⌉₊ := by
      dsimp only [m_lo] at hlt_lo; omega
    have hmz_lt : (m : ℝ) * zt < 6 / 5 := by
      have h1 : (m : ℝ) < ((6 : ℝ) / 5) / zmax := Nat.lt_ceil.mp hlt_ceil
      have h2 : (m : ℝ) * zmax < 6 / 5 := (lt_div_iff₀ hzmax_pos).mp h1
      nlinarith
    unfold elemWStar
    rw [ite_eq_right (fun h => by linarith [h.1]),
        ite_eq_right (fun h => by linarith [h.1]), zero_div]
  · intro m hm hnot
    have hmlo : m_lo ≤ m := (Finset.mem_Ico.mp hm).1
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 _) hmlo
    have hgt_fl : ⌊((15 : ℝ) / 8) / zt⌋₊ < m := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩)
    have hmz_gt : (15 : ℝ) / 8 < (m : ℝ) * zt := by
      have h1 : ((15 : ℝ) / 8) / zt < (m : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (by omega : ⌊((15 : ℝ) / 8) / zt⌋₊ + 1 ≤ m))
      exact (div_lt_iff₀ hzt_pos).mp h1
    unfold elemWStar
    rw [ite_eq_right (fun h => by linarith [h.2]),
        ite_eq_right (fun h => by linarith [h.2]), zero_div]

/-- Dyadic total-variation bound for `t ↦ K_*(t² n / X)` on `[G, 2G]`. -/
theorem hasVarBoundOn_elemKStar_dyadic {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {G : ℝ} (hG : 0 < G) :
    HasVarBoundOn (fun t => elemKStar (t ^ 2 * (n : ℝ) / X)) G (2 * G)
      (4 * (1 + Real.log (25 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set zmin := G ^ 2 * (n : ℝ) / X
  set zmax := (2 * G) ^ 2 * (n : ℝ) / X
  set m_lo := max 1 ⌈((6 : ℝ) / 5) / zmax⌉₊
  set m_hi := ⌊((15 : ℝ) / 8) / zmin⌋₊ + 1
  have hzmin_pos : 0 < zmin := div_pos (mul_pos (sq_pos_of_pos hG) hn_pos) hX
  have hzmax_pos : 0 < zmax := div_pos (mul_pos (sq_pos_of_pos (by linarith)) hn_pos) hX
  have hvar_sum : HasVarBoundOn
      (fun t => ∑ m ∈ Finset.Ico m_lo m_hi, elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ))
      G (2 * G) (∑ m ∈ Finset.Ico m_lo m_hi, (1 : ℝ) / (m : ℝ) * 4) := by
    refine hasVarBoundOn_sum (Finset.Ico m_lo m_hi) fun m hm => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := le_trans (le_max_left 1 _) (Finset.mem_Ico.mp hm).1
      exact_mod_cast this
    have hφ_mono : MonotoneOn (fun t : ℝ => (m : ℝ) * (t ^ 2 * (n : ℝ) / X)) (Icc G (2 * G)) := by
      intro x hx y hy hxy
      refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hG.le.trans hx.1) hxy 2) hn_pos.le) hX.le
    have hvw := hasVarBoundOn_const_mul (c := (1 : ℝ) / (m : ℝ)) (hasVarBoundOn_elemWStar hφ_mono)
    rw [abs_of_pos (div_pos zero_lt_one hm_pos)] at hvw
    simpa only [one_div_mul_eq_div] using hvw
  have hharm : ∑ m ∈ Finset.Ico m_lo m_hi, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (25 / 4 : ℝ) := by
    refine sum_inv_Ico_le_one_add_log (le_max_left 1 _) (by norm_num) ?_
    have hhi_le : ((m_hi - 1 : ℕ) : ℝ) ≤ ((15 : ℝ) / 8) / zmin := by
      have heq : m_hi - 1 = ⌊((15 : ℝ) / 8) / zmin⌋₊ := by dsimp only [m_hi]; omega
      rw [heq]; exact Nat.floor_le (by positivity)
    have hlo_ge : ((6 : ℝ) / 5) / zmax ≤ (m_lo : ℝ) := by
      have h1 : ((6 : ℝ) / 5) / zmax ≤ (⌈((6 : ℝ) / 5) / zmax⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈((6 : ℝ) / 5) / zmax⌉₊ : ℝ) ≤ (m_lo : ℝ) := by
        exact_mod_cast le_max_right 1 ⌈((6 : ℝ) / 5) / zmax⌉₊
      exact h1.trans h2
    have hratio_eq : ((15 : ℝ) / 8) / zmin = (25 / 4 : ℝ) * (((6 : ℝ) / 5) / zmax) := by
      dsimp only [zmin, zmax]
      field_simp [hG.ne', hn_pos.ne', hX.ne']
      ring
    linarith
  have hbound_le : ∑ m ∈ Finset.Ico m_lo m_hi, (1 : ℝ) / (m : ℝ) * 4 ≤
      4 * (1 + Real.log (25 / 4 : ℝ)) := by
    rw [← Finset.sum_mul]
    linarith
  intro k ts h0 hm hlast
  have hmem : ∀ j : Fin (k + 1), ts j ∈ Icc G (2 * G) := fun j =>
    ⟨h0.trans (hm (Fin.zero_le j)), (hm (Fin.le_last j)).trans hlast⟩
  have heq : (∑ i : Fin k, |elemKStar (ts i.succ ^ 2 * (n : ℝ) / X) -
      elemKStar (ts i.castSucc ^ 2 * (n : ℝ) / X)|) =
      ∑ i : Fin k,
        |(∑ m ∈ Finset.Ico m_lo m_hi, elemWStar ((m : ℝ) * (ts i.succ ^ 2 * (n : ℝ) / X)) / (m : ℝ)) -
         (∑ m ∈ Finset.Ico m_lo m_hi, elemWStar ((m : ℝ) * (ts i.castSucc ^ 2 * (n : ℝ) / X)) / (m : ℝ))| :=
    Finset.sum_congr rfl fun i _ => by
      rw [elemKStar_eq_Ico_sum hX hn hG (hmem i.succ),
          elemKStar_eq_Ico_sum hX hn hG (hmem i.castSucc)]
  rw [heq]
  exact (hvar_sum k ts h0 hm hlast).trans hbound_le

/-- Pointwise dyadic amplitude bound for `psiKernel X n` on `[G, 2G]`. -/
theorem abs_psiKernel_le_dyadic {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {G t : ℝ} (hG : 0 < G) (ht : t ∈ Icc G (2 * G)) :
    |psiKernel X n t| ≤ (1 + Real.log (25 / 16 : ℝ)) / G ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_pos : 0 < t := lt_of_lt_of_le hG ht.1
  have hz_pos : 0 < t ^ 2 * (n : ℝ) / X := div_pos (mul_pos (sq_pos_of_pos ht_pos) hn_pos) hX
  unfold psiKernel
  rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
  calc |elemKStar (t ^ 2 * (n : ℝ) / X)| / t ^ 2
      ≤ (1 + Real.log (25 / 16 : ℝ)) / t ^ 2 :=
        div_le_div_of_nonneg_right (abs_elemKStar_le_uniform hz_pos) (sq_nonneg t)
    _ ≤ (1 + Real.log (25 / 16 : ℝ)) / G ^ 2 :=
        div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)])
          (sq_pos_of_pos hG) (pow_le_pow_left₀ hG.le ht.1 2)

/-- Dyadic total-variation bound for `psiKernel X n` on `[G, 2G]`. -/
theorem hasVarBoundOn_psiKernel_dyadic {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {G : ℝ} (hG : 0 < G) :
    HasVarBoundOn (psiKernel X n) G (2 * G)
      ((4 * (1 + Real.log (25 / 4 : ℝ)) + (3 / 4) * (1 + Real.log (25 / 16 : ℝ))) / G ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M_K : ℝ := 1 + Real.log (25 / 16 : ℝ)
  set V_K : ℝ := 4 * (1 + Real.log (25 / 4 : ℝ))
  have hMK_nn : 0 ≤ M_K := by
    dsimp only [M_K]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25 / 16)]
  have hf_bd : ∀ t ∈ Icc G (2 * G), |elemKStar (t ^ 2 * (n : ℝ) / X)| ≤ M_K := fun t ht =>
    abs_elemKStar_le_uniform (div_pos (mul_pos (sq_pos_of_pos (lt_of_lt_of_le hG ht.1)) hn_pos) hX)
  have hg_bd : ∀ t ∈ Icc G (2 * G), |1 / t ^ 2| ≤ 1 / G ^ 2 := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hG ht.1
    rw [abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos ht_pos))]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hG) (pow_le_pow_left₀ hG.le ht.1 2)
  have hg_anti : AntitoneOn (fun t : ℝ => 1 / t ^ 2) (Icc G (2 * G)) := fun x hx y _ hxy =>
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (lt_of_lt_of_le hG hx.1))
      (pow_le_pow_left₀ (hG.le.trans hx.1) hxy 2)
  have hmul := hasVarBoundOn_mul hf_bd hg_bd hMK_nn (by positivity)
    (hasVarBoundOn_elemKStar_dyadic hX hn hG) (hasVarBoundOn_antitone hg_anti)
  have hconst : M_K * (1 / G ^ 2 - 1 / (2 * G) ^ 2) + (1 / G ^ 2) * V_K =
      (V_K + (3 / 4) * M_K) / G ^ 2 := by
    field_simp [hG.ne']; ring
  rw [hconst] at hmul
  intro k ts h0 hm hlast
  have h := hmul k ts h0 hm hlast
  have hrew : ∀ t : ℝ, elemKStar (t ^ 2 * (n : ℝ) / X) * (1 / t ^ 2) = psiKernel X n t := fun t => by
    unfold psiKernel; ring
  simpa only [hrew] using h

/-- Interval integrability of `psiKernel X n` on any `[a, b]` with `0 < a ≤ b`. -/
theorem intervalIntegrable_psiKernel {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (psiKernel X n) volume a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set zmin := a ^ 2 * (n : ℝ) / X
  set zmax := b ^ 2 * (n : ℝ) / X
  set m_lo := max 1 ⌈((6 : ℝ) / 5) / zmax⌉₊
  set m_hi := ⌊((15 : ℝ) / 8) / zmin⌋₊ + 1
  have hinv_int : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.div (continuous_pow 2).continuousOn
        fun t ht => (sq_pos_of_pos (lt_of_lt_of_le ha ht.1)).ne'
    exact hcont.intervalIntegrable
  have hstep_int : ∀ (m : ℕ) (c : ℝ), 1 ≤ m → 0 < c →
      IntervalIntegrable
        (fun t : ℝ => (if c ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) then (1 : ℝ) else 0) * (1 / t ^ 2))
        volume a b := by
    intro m c hm hc
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    set r : ℝ := Real.sqrt (c * X / ((m : ℝ) * (n : ℝ)))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hfun : (fun t : ℝ =>
        (if c ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) then (1 : ℝ) else 0) * (1 / t ^ 2)) =ᵐ[volume.restrict (uIoc a b)]
        (Ici r).indicator (fun t : ℝ => 1 / t ^ 2) := by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1.le
      have hiff : c ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) ↔ r ≤ t := by
        have h1 : c ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) ↔ c * X / ((m : ℝ) * (n : ℝ)) ≤ t ^ 2 := by
          rw [div_le_iff₀ (mul_pos hm_pos hn_pos)]
          have hrew : (m : ℝ) * (t ^ 2 * (n : ℝ) / X) = t ^ 2 * ((m : ℝ) * (n : ℝ)) / X := by ring
          rw [hrew, le_div_iff₀ hX]
        rw [h1]
        constructor
        · intro h
          calc r = Real.sqrt (c * X / ((m : ℝ) * (n : ℝ))) := rfl
            _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt h
            _ = t := Real.sqrt_sq ht_pos.le
        · intro h
          calc c * X / ((m : ℝ) * (n : ℝ)) = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ t ^ 2 := pow_le_pow_left₀ hr_nn h 2
      simp only [Set.indicator_apply, Set.mem_Ici, hiff]
      split_ifs <;> ring
    have hind_int : IntervalIntegrable ((Ici r).indicator (fun t : ℝ => 1 / t ^ 2)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hinv_int ⊢
      exact (hinv_int.indicator measurableSet_Ici)
    exact hind_int.congr_ae (hfun.symm.mono fun _ h => h)
  have hterm_int : ∀ m ∈ Finset.Ico m_lo m_hi,
      IntervalIntegrable
        (fun t : ℝ => (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2))
        volume a b := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 _) (Finset.mem_Ico.mp hm).1
    have hrew : (fun t : ℝ =>
        (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2)) =
        fun t : ℝ => ((1 : ℝ) / (m : ℝ)) *
          (((if (6 : ℝ) / 5 ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) then (1 : ℝ) else 0) * (1 / t ^ 2) +
            (-2 : ℝ) * ((if (3 : ℝ) / 2 ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) then (1 : ℝ) else 0) * (1 / t ^ 2))) +
            (if (15 : ℝ) / 8 ≤ (m : ℝ) * (t ^ 2 * (n : ℝ) / X) then (1 : ℝ) else 0) * (1 / t ^ 2)) := by
      ext t; rw [elemWStar_eq_step_comb]; ring
    rw [hrew]
    exact (((hstep_int m (6 / 5) hm1 (by norm_num)).add
      ((hstep_int m (3 / 2) hm1 (by norm_num)).const_mul (-2))).add
      (hstep_int m (15 / 8) hm1 (by norm_num))).const_mul ((1 : ℝ) / (m : ℝ))
  have hsum_int : IntervalIntegrable
      (fun t : ℝ => ∑ m ∈ Finset.Ico m_lo m_hi,
        (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2)) volume a b := by
    have haux : ∀ s : Finset ℕ,
        (∀ m ∈ s, IntervalIntegrable
          (fun t : ℝ => (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2))
          volume a b) →
        IntervalIntegrable
          (fun t : ℝ => ∑ m ∈ s,
            (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2))
          volume a b := by
      classical
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hms ih =>
        have heq : (fun t : ℝ => ∑ j ∈ insert m s,
            (elemWStar ((j : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (j : ℝ)) * (1 / t ^ 2)) =
            fun t : ℝ =>
              (elemWStar ((m : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (m : ℝ)) * (1 / t ^ 2) +
              ∑ j ∈ s, (elemWStar ((j : ℝ) * (t ^ 2 * (n : ℝ) / X)) / (j : ℝ)) * (1 / t ^ 2) := by
          ext t; exact Finset.sum_insert hms
        rw [heq]
        exact (hs m (Finset.mem_insert_self m s)).add
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact haux (Finset.Ico m_lo m_hi) hterm_int
  refine hsum_int.congr fun t ht => ?_
  rw [uIoc_of_le hab] at ht
  unfold psiKernel
  rw [elemKStar_eq_Ico_sum hX hn ha ⟨ht.1.le, ht.2⟩, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end CasuCasu.B15KernelVariation
