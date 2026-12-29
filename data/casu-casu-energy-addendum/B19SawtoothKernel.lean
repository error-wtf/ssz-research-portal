import Mathlib
import B19DyadicVaughan

/-!
# B19SawtoothKernel — Strict Sawtooth Kernel & Euler–Maclaurin Expansion (B19.3–B19.6)

Human research authors: Lino Casu & Carmen Casu (`LicenseRef-ACSL-1.4`).
AI role: Formalization and verification assistance only.
Toolchain: Lean `v4.35.0`, pure Mathlib (`56a00585`) + `B19DyadicVaughan`.
Status label: `UNCONDITIONAL_STRUCTURE` (zero `RiemannHypothesis`, zero `sorry`, zero custom axioms).

Formalizes:
1. `harmStrict v := ∑_{1 ≤ m < ⌈v⌉} 1/m`, `sawtoothLeft v := v - ⌈v⌉ + 1/2`,
   `sawtoothStd v := Int.fract v - 1/2`, `b19Sawtooth`, `b19SawtoothStd`.
2. `elemKStar_eq_harmStrict`: exact identity
   `elemKStar z = 2 * harmStrict (eB / z) - harmStrict (eA / z) - harmStrict (eC / z)` for `z > 0`.
3. `b19Gamma` (self-contained Euler–Maclaurin constant `lim_{n→∞} (H_{n-1} - log n + 1/(2n))`,
   which cancels identically in `2 - 1 - 1 = 0`) and `harmStrict_euler_maclaurin` (B19.3).
4. `elemKStar_eq_sawtooth_add_O_sq` (B19.4–B19.5):
   `|elemKStar z - z * b19Sawtooth (1 / z)| ≤ 6 * z ^ 2` for all `z > 0` (and in particular
   for `0 < z ≤ eA / 2`).
5. `b19Sawtooth_ae_eq_std`: `b19Sawtooth (X / n) = b19SawtoothStd (X / n)` off finitely many points.
6. `b19U_sawtooth_err_L2_le` (B19.6), `b19U_sawtoothStd_err_L2_le`, and the general subset
   version `subset_sawtooth_err_L2_le` (reused for B19.21).
-/

open scoped BigOperators
open Finset Real MeasureTheory Set

set_option autoImplicit false

namespace CasuCasu.B19SawtoothKernel

open CasuCasu.B15ProductCompression CasuCasu.B19DyadicVaughan
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge RH.A11.Elem

/-! ## Definitions -/

/-- Strict harmonic sum `H_strict(v) = ∑_{1 ≤ m < ⌈v⌉} 1 / m`. -/
noncomputable def harmStrict (v : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 (Nat.ceil v), (1 : ℝ) / (m : ℝ)

/-- Left-continuous centered sawtooth `ψ_-(v) = v - ⌈v⌉ + 1/2`. -/
noncomputable def sawtoothLeft (v : ℝ) : ℝ :=
  v - (Nat.ceil v : ℝ) + 1 / 2

/-- Standard right-continuous centered sawtooth `ψ(v) = {v} - 1/2`. -/
noncomputable def sawtoothStd (v : ℝ) : ℝ :=
  Int.fract v - 1 / 2

/-- Three-channel A11 sawtooth kernel using `sawtoothLeft`. -/
noncomputable def b19Sawtooth (v : ℝ) : ℝ :=
  sawtoothLeft (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
    2 * sawtoothLeft (RH.A11.Elem.eB * v) / RH.A11.Elem.eB +
    sawtoothLeft (RH.A11.Elem.eC * v) / RH.A11.Elem.eC

/-- Three-channel A11 sawtooth kernel using `sawtoothStd`. -/
noncomputable def b19SawtoothStd (v : ℝ) : ℝ :=
  sawtoothStd (RH.A11.Elem.eA * v) / RH.A11.Elem.eA -
    2 * sawtoothStd (RH.A11.Elem.eB * v) / RH.A11.Elem.eB +
    sawtoothStd (RH.A11.Elem.eC * v) / RH.A11.Elem.eC

/-! ## Exact Representation of `elemKStar` via `harmStrict` -/

/-- Exact representation: `K_*(z) = 2 H_strict(eB/z) - H_strict(eA/z) - H_strict(eC/z)`
for all `z > 0`. -/
theorem elemKStar_eq_harmStrict {z : ℝ} (hz : 0 < z) :
    elemKStar z =
      2 * harmStrict (RH.A11.Elem.eB / z) -
        harmStrict (RH.A11.Elem.eA / z) -
        harmStrict (RH.A11.Elem.eC / z) := by
  have hAB : Nat.ceil (RH.A11.Elem.eA / z) ≤ Nat.ceil (RH.A11.Elem.eB / z) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right elem_order.2.1.le hz.le)
  have hBC : Nat.ceil (RH.A11.Elem.eB / z) ≤ Nat.ceil (RH.A11.Elem.eC / z) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right elem_order.2.2.1.le hz.le)
  have hA1 : 1 ≤ Nat.ceil (RH.A11.Elem.eA / z) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos eA_pos hz)).ne'
  have hB1 : 1 ≤ Nat.ceil (RH.A11.Elem.eB / z) := hA1.trans hAB
  have hdiff1 :
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA / z)) (Nat.ceil (RH.A11.Elem.eB / z)),
        (1 : ℝ) / (m : ℝ) =
      harmStrict (RH.A11.Elem.eB / z) - harmStrict (RH.A11.Elem.eA / z) := by
    unfold harmStrict
    have hu := Finset.sum_Ico_consecutive (fun m : ℕ => (1 : ℝ) / (m : ℝ)) hA1 hAB
    linarith
  have hdiff2 :
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB / z)) (Nat.ceil (RH.A11.Elem.eC / z)),
        (1 : ℝ) / (m : ℝ) =
      harmStrict (RH.A11.Elem.eC / z) - harmStrict (RH.A11.Elem.eB / z) := by
    unfold harmStrict
    have hu := Finset.sum_Ico_consecutive (fun m : ℕ => (1 : ℝ) / (m : ℝ)) hB1 hBC
    linarith
  have hsub_tot :
      Finset.Ico (Nat.ceil (RH.A11.Elem.eA / z)) (Nat.ceil (RH.A11.Elem.eC / z)) ⊆
      Finset.Icc 1 ⌊((15 : ℝ) / 8) / z⌋₊ := by
    intro m hm
    rcases Finset.mem_Ico.mp hm with ⟨hlo, hhi⟩
    have hlt : (m : ℝ) < RH.A11.Elem.eC / z := Nat.lt_ceil.mp hhi
    exact Finset.mem_Icc.mpr ⟨hA1.trans hlo, Nat.le_floor (by unfold RH.A11.Elem.eC at hlt; linarith)⟩
  have hk_eq : elemKStar z =
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA / z)) (Nat.ceil (RH.A11.Elem.eC / z)),
        elemWStar ((m : ℝ) * z) / (m : ℝ) := by
    unfold elemKStar
    symm
    refine Finset.sum_subset hsub_tot fun m hm hnot => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hltA | hgeC
    · have h1 : (m : ℝ) < RH.A11.Elem.eA / z := Nat.lt_ceil.mp hltA
      have hmz : (m : ℝ) * z < 6 / 5 := by
        unfold RH.A11.Elem.eA at h1; exact (lt_div_iff₀ hz).mp h1
      unfold elemWStar
      rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]), zero_div]
    · have h1 : RH.A11.Elem.eC / z ≤ (m : ℝ) := (Nat.ceil_le).mp hgeC
      have hmz : 15 / 8 ≤ (m : ℝ) * z := by
        unfold RH.A11.Elem.eC at h1; exact (div_le_iff₀ hz).mp h1
      unfold elemWStar
      rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2]), zero_div]
  rw [hk_eq, ← Finset.Ico_union_Ico_eq_Ico hAB hBC,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hs1 :
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA / z)) (Nat.ceil (RH.A11.Elem.eB / z)),
        elemWStar ((m : ℝ) * z) / (m : ℝ) =
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eA / z)) (Nat.ceil (RH.A11.Elem.eB / z)),
        (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_Ico.mp hm with ⟨hlo, hhi⟩
    have h1 : 6 / 5 ≤ (m : ℝ) * z := (div_le_iff₀ hz).mp (by
      have := (Nat.ceil_le).mp hlo; unfold RH.A11.Elem.eA at this; exact this)
    have h2 : (m : ℝ) * z < 3 / 2 := (lt_div_iff₀ hz).mp (by
      have := Nat.lt_ceil.mp hhi; unfold RH.A11.Elem.eB at this; exact this)
    unfold elemWStar; rw [ite_eq_left ⟨h1, h2⟩]
  have hs2 :
      ∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB / z)) (Nat.ceil (RH.A11.Elem.eC / z)),
        elemWStar ((m : ℝ) * z) / (m : ℝ) =
      -∑ m ∈ Finset.Ico (Nat.ceil (RH.A11.Elem.eB / z)) (Nat.ceil (RH.A11.Elem.eC / z)),
        (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_Ico.mp hm with ⟨hlo, hhi⟩
    have h1 : 3 / 2 ≤ (m : ℝ) * z := (div_le_iff₀ hz).mp (by
      have := (Nat.ceil_le).mp hlo; unfold RH.A11.Elem.eB at this; exact this)
    have h2 : (m : ℝ) * z < 15 / 8 := (lt_div_iff₀ hz).mp (by
      have := Nat.lt_ceil.mp hhi; unfold RH.A11.Elem.eC at this; exact this)
    unfold elemWStar
    rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_left ⟨h1, h2⟩, neg_div]
  rw [hs1, hs2, hdiff1, hdiff2]; ring

/-! ## B19.3: Self-Contained Euler–Maclaurin Expansion of `harmStrict` -/

private noncomputable def emSeq (n : ℕ) : ℝ :=
  harmStrict (n : ℝ) - Real.log (n : ℝ) + 1 / (2 * (n : ℝ))

private noncomputable def emDiff (n : ℕ) : ℝ :=
  emSeq (n + 1) - emSeq n

private lemma emDiff_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ emDiff n ∧ emDiff n ≤ 1 / (3 * (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hh_diff : harmStrict ((n + 1 : ℕ) : ℝ) - harmStrict (n : ℝ) = 1 / (n : ℝ) := by
    unfold harmStrict
    rw [Nat.ceil_natCast, Nat.ceil_natCast]
    have hsplit : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  set t : ℝ := 1 / (2 * (n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 2 := by
    dsimp only [t]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let f : ℝ → ℝ := fun u => 2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))
  have hf_eq : emDiff n = f t := by
    unfold emDiff emSeq f
    have h1 : (1 + t) / (1 - t) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [t]; push_cast; field_simp [hn_pos.ne', (show 2 * (n : ℝ) + 1 ≠ 0 by positivity)]; ring
    have h2 : 2 * t / (1 - t ^ 2) = 1 / (2 * (n : ℝ)) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [t]; push_cast
      have hden : (2 * (n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hn_pos.ne', hn1_pos.ne', (show 2 * (n : ℝ) + 1 ≠ 0 by positivity), hden]
      ring
    rw [h1, h2, Real.log_div hn1_pos.ne' hn_pos.ne']
    have h3 : 1 / (n : ℝ) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) - 1 / (2 * (n : ℝ)) =
        1 / (2 * (n : ℝ)) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    linarith [hh_diff]
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u hu
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
        ((2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
      have hn : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u :=
        ((hasDerivAt_const u 1).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      exact (hn.div hd h1mu2.ne').congr_deriv (by ring)
    have hd_q : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u := by
      have hn : HasDerivAt (fun x : ℝ => 1 + x) 1 u :=
        ((hasDerivAt_const u 1).add (hasDerivAt_id u)).congr_deriv (by ring)
      have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
        ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact hn.div hd h1mu.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
      hd_q.log (div_pos h1pu h1mu).ne'
    refine (hd1.sub hd2).congr_deriv ?_
    have hne1 : 1 - u ≠ 0 := h1mu.ne'
    have hne2 : 1 + u ≠ 0 := h1pu.ne'
    have hne3 : 1 - u ^ 2 ≠ 0 := h1mu2.ne'
    field_simp [hne1, hne2, hne3]; ring
  have hf_lo : 0 ≤ f t := by
    have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hf_deriv u (interior_subset hu)).deriv]
        positivity
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨ht_pos.le, ht_le⟩ ht_pos.le
    simpa [f] using this
  have hf_hi : f t ≤ (8 / 3) * t ^ 3 := by
    let g : ℝ → ℝ := fun u => (8 / 3) * u ^ 3 - f u
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (8 * u ^ 2 - 4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
      intro u hu
      have hd1 : HasDerivAt (fun x : ℝ => (8 / 3) * x ^ 3) (8 * u ^ 2) u :=
        ((hasDerivAt_pow 3 u).const_mul (8 / 3)).congr_deriv (by ring)
      exact hd1.sub (hf_deriv u hu)
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith [hu'.1, hu'.2]
        have h1mu2_ge : (3 : ℝ) / 4 ≤ 1 - u ^ 2 := by linarith
        have h1mu2 : (9 : ℝ) / 16 ≤ (1 - u ^ 2) ^ 2 := by nlinarith
        have hle : 4 * u ^ 2 / (1 - u ^ 2) ^ 2 ≤ 8 * u ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg u]
        linarith
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨ht_pos.le, ht_le⟩ ht_pos.le
    have hg0 : g 0 = 0 := by simp [g, f]
    rw [hg0] at this; dsimp only [g] at this; linarith
  rw [hf_eq]
  refine ⟨hf_lo, hf_hi.trans ?_⟩
  have h1 : t ≤ 1 / (2 * (n : ℝ)) := by
    dsimp only [t]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc (8 / 3) * t ^ 3
      ≤ (8 / 3) * (1 / (2 * (n : ℝ))) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le h1 3) (by norm_num)
    _ = 1 / (3 * (n : ℝ) ^ 3) := by field_simp [hn_pos.ne']; ring

private lemma inv_cube_le_inv_sq_sub {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ 3 ≤ 1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : 1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 =
      (2 * (m : ℝ) + 1) / ((m : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hbase : ((m : ℝ) + 1) ^ 2 ≤ (2 * (m : ℝ) + 1) * (m : ℝ) := by nlinarith
  have := mul_le_mul_of_nonneg_left hbase (sq_nonneg (m : ℝ))
  linarith

private lemma emDiff_sum_le {n M : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range M, emDiff (n + k) ≤ 1 / (3 * (n : ℝ) ^ 2) := by
  have hterm : ∀ k ∈ Finset.range M,
      emDiff (n + k) ≤ (1 / 3) * (1 / ((n + k : ℕ) : ℝ) ^ 2 - 1 / ((n + k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k _
    have h1 := (emDiff_bounds (n := n + k) (by omega)).2
    have h2 := inv_cube_le_inv_sq_sub (m := n + k) (by omega)
    calc emDiff (n + k) ≤ 1 / (3 * ((n + k : ℕ) : ℝ) ^ 3) := h1
      _ = (1 / 3) * (1 / ((n + k : ℕ) : ℝ) ^ 3) := by ring
      _ ≤ (1 / 3) * (1 / ((n + k : ℕ) : ℝ) ^ 2 - 1 / ((n + k + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
  have htele : ∀ J : ℕ, ∑ k ∈ Finset.range J,
      (1 / ((n + k : ℕ) : ℝ) ^ 2 - 1 / ((n + k + 1 : ℕ) : ℝ) ^ 2) =
      1 / (n : ℝ) ^ 2 - 1 / ((n + J : ℕ) : ℝ) ^ 2 := by
    intro J; induction J with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have : n + j + 1 = n + (j + 1) := by omega
      rw [this]; ring
  calc ∑ k ∈ Finset.range M, emDiff (n + k)
      ≤ ∑ k ∈ Finset.range M,
          (1 / 3) * (1 / ((n + k : ℕ) : ℝ) ^ 2 - 1 / ((n + k + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = (1 / 3) * (1 / (n : ℝ) ^ 2 - 1 / ((n + M : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, htele M]
    _ ≤ (1 / 3) * (1 / (n : ℝ) ^ 2) := by
          have : 0 ≤ 1 / ((n + M : ℕ) : ℝ) ^ 2 := by positivity
          linarith
    _ = 1 / (3 * (n : ℝ) ^ 2) := by ring

private lemma emDiff_summable : Summable (fun k : ℕ => emDiff (k + 1)) := by
  refine summable_of_sum_range_le (c := emDiff 1 + 1 / 12)
    (fun k => (emDiff_bounds (by omega)).1) fun M => ?_
  cases M with
  | zero =>
    simp; have := (emDiff_bounds (n := 1) le_rfl).1; linarith
  | succ j =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ k ∈ Finset.range j, emDiff (k + 1 + 1) ≤ 1 / (3 * (2 : ℝ) ^ 2) := by
      have heq : (fun k : ℕ => emDiff (k + 1 + 1)) = fun k => emDiff (2 + k) := by
        funext k; congr 1; omega
      rw [heq]; exact emDiff_sum_le (n := 2) le_rfl
    norm_num at hsum; linarith

/-- Self-contained Euler–Mascheroni constant `γ = lim_{n→∞} (H_{n-1} - log n + 1/(2n))`,
defined via its rapidly convergent `O(n⁻³)` telescoping series. -/
noncomputable def b19Gamma : ℝ :=
  1 / 2 + ∑' k : ℕ, emDiff (k + 1)

private lemma emSeq_sub_b19Gamma_abs_le {n : ℕ} (hn : 2 ≤ n) :
    |emSeq n - b19Gamma| ≤ 1 / (3 * (n : ℝ) ^ 2) := by
  have h1 : emSeq n = 1 / 2 + ∑ k ∈ Finset.range (n - 1), emDiff (k + 1) := by
    have htele : ∑ k ∈ Finset.range (n - 1), emDiff (k + 1) = emSeq n - emSeq 1 := by
      have hn1 : 1 ≤ n := by omega
      clear hn
      have : ∀ m : ℕ, ∑ k ∈ Finset.range m, emDiff (k + 1) = emSeq (m + 1) - emSeq 1 := by
        intro m; induction m with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih]; unfold emDiff; ring
      have h := this (n - 1)
      rw [show n - 1 + 1 = n by omega] at h
      exact h
    have hseq1 : emSeq 1 = 1 / 2 := by unfold emSeq harmStrict; simp
    linarith
  have hsplit := emDiff_summable.sum_add_tsum_nat_add (n - 1)
  have hdiff_eq : b19Gamma - emSeq n = ∑' k : ℕ, emDiff (n + k) := by
    unfold b19Gamma
    have : ∑' k : ℕ, emDiff (k + (n - 1) + 1) = ∑' k : ℕ, emDiff (n + k) := by
      congr 1; funext k; congr 1; omega
    rw [h1, ← hsplit, this]; ring
  have hsumm_n : Summable (fun k : ℕ => emDiff (n + k)) := by
    have := (summable_nat_add_iff (n - 1)).mpr emDiff_summable
    refine this.congr fun k => ?_; congr 1; omega
  have hnn : 0 ≤ ∑' k : ℕ, emDiff (n + k) :=
    tsum_nonneg fun k => (emDiff_bounds (by omega)).1
  have hle : ∑' k : ℕ, emDiff (n + k) ≤ 1 / (3 * (n : ℝ) ^ 2) :=
    Real.tsum_le_of_sum_range_le (fun k => (emDiff_bounds (by omega)).1) (fun M => emDiff_sum_le hn)
  rw [abs_sub_comm, hdiff_eq, abs_of_nonneg hnn]
  exact hle

/-- B19.3: Uniform Euler–Maclaurin expansion of `harmStrict v` for all `v ≥ 2`. -/
theorem harmStrict_euler_maclaurin :
    ∃ C_em > 0, ∀ v : ℝ, 2 ≤ v →
      |harmStrict v - (Real.log v + b19Gamma - sawtoothLeft v / v)| ≤ C_em / v ^ 2 := by
  refine ⟨3, by norm_num, fun v hv => ?_⟩
  set N := Nat.ceil v
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := hv.trans (Nat.le_ceil v)
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hv_pos : 0 < v := by linarith
  have hN_ge_v : v ≤ (N : ℝ) := Nat.le_ceil v
  set θ : ℝ := (N : ℝ) - v
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    have := Nat.ceil_lt_add_one hv_pos.le
    linarith
  have hh_eq : harmStrict v = harmStrict (N : ℝ) := by
    unfold harmStrict; rw [Nat.ceil_natCast]
  have hsaw_eq : sawtoothLeft v = 1 / 2 - θ := by
    unfold sawtoothLeft; dsimp only [θ]; ring
  have hdecomp :
      harmStrict v - (Real.log v + b19Gamma - sawtoothLeft v / v) =
      (emSeq N - b19Gamma) +
      ((Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ)) +
      ((1 / 2 - θ) * θ / ((N : ℝ) * v)) := by
    rw [hh_eq, hsaw_eq]; unfold emSeq
    field_simp [hN_pos.ne', hv_pos.ne']
    dsimp only [θ]; ring
  rw [hdecomp]
  -- Bound term 1: |emSeq N - b19Gamma| ≤ 1 / v^2
  have hb1 : |emSeq N - b19Gamma| ≤ 1 / v ^ 2 := by
    have h1 := emSeq_sub_b19Gamma_abs_le hN2
    have h2 : 1 / (3 * (N : ℝ) ^ 2) ≤ 1 / v ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (by nlinarith)
    exact h1.trans h2
  -- Bound term 2: |(log N - log v) - θ/N| ≤ 1 / v^2
  have hb2 : |(Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ)| ≤ 1 / v ^ 2 := by
    set u : ℝ := θ / (N : ℝ)
    have hu0 : 0 ≤ u := div_nonneg hθ0 hN_pos.le
    have hu_half : u ≤ 1 / 2 := by
      dsimp only [u]; rw [div_le_iff₀ hN_pos]; linarith
    have hlog_eq : Real.log (N : ℝ) - Real.log v = -Real.log (1 - u) := by
      have h1mu : 1 - u = v / (N : ℝ) := by dsimp only [u, θ]; field_simp [hN_pos.ne']; ring
      rw [h1mu, Real.log_div hv_pos.ne' hN_pos.ne']; ring
    have hlo : 0 ≤ -Real.log (1 - u) - u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
      linarith
    have hhi : -Real.log (1 - u) - u ≤ u ^ 2 := by
      let φ : ℝ → ℝ := fun x => x + x ^ 2 + Real.log (1 - x)
      have hφ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt φ (1 + 2 * x - 1 / (1 - x)) x := by
        intro x hx
        have h1mx : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun t : ℝ => t + t ^ 2) (1 + 2 * x) x :=
          (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).congr_deriv (by ring))
        have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
          (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)).log h1mx.ne'
        exact (hd1.add hd2).congr_deriv (by ring)
      have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
        · exact fun x hx => (hφ_deriv x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hφ_deriv x hx').deriv]
          have h1mx : 0 < 1 - x := by linarith [hx'.2]
          have hrew : 1 + 2 * x - 1 / (1 - x) = x * (1 - 2 * x) / (1 - x) := by
            field_simp [h1mx.ne']; ring
          rw [hrew]
          exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.2])) h1mx.le
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu_half⟩ hu0
      have h0 : φ 0 = 0 := by simp [φ]
      rw [h0] at this; dsimp only [φ] at this; linarith
    rw [hlog_eq, abs_of_nonneg hlo]
    have hu2 : u ^ 2 ≤ 1 / v ^ 2 := by
      dsimp only [u]; rw [div_pow]
      calc θ ^ 2 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ 1 / v ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (by nlinarith)
    exact hhi.trans hu2
  -- Bound term 3: |(1/2 - θ) * θ / (N * v)| ≤ 1 / v^2
  have hb3 : |(1 / 2 - θ) * θ / ((N : ℝ) * v)| ≤ 1 / v ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hN_pos hv_pos), abs_of_nonneg hθ0]
    have hhalf : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |1 / 2 - θ| * θ / ((N : ℝ) * v)
        ≤ (1 / 2) * 1 / (v * v) := by
            refine div_le_div₀ (by norm_num) (by nlinarith) (mul_pos hv_pos hv_pos) ?_
            nlinarith
      _ ≤ 1 / v ^ 2 := by
            rw [← sq]
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg v)
  calc |(emSeq N - b19Gamma) +
          ((Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ)) +
          ((1 / 2 - θ) * θ / ((N : ℝ) * v))|
      ≤ |emSeq N - b19Gamma| +
          |(Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ)| +
          |(1 / 2 - θ) * θ / ((N : ℝ) * v)| := by
          linarith [abs_add_le ((emSeq N - b19Gamma) + ((Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ)))
              ((1 / 2 - θ) * θ / ((N : ℝ) * v)),
            abs_add_le (emSeq N - b19Gamma) ((Real.log (N : ℝ) - Real.log v) - θ / (N : ℝ))]
    _ ≤ 1 / v ^ 2 + 1 / v ^ 2 + 1 / v ^ 2 := by linarith
    _ = 3 / v ^ 2 := by ring

/-! ## B19.4–B19.5: Sawtooth Kernel Approximation -/

/-- `|sawtoothLeft v| ≤ 1/2` for all `v ≥ 0`. -/
lemma sawtoothLeft_abs_le {v : ℝ} (hv : 0 ≤ v) : |sawtoothLeft v| ≤ 1 / 2 := by
  unfold sawtoothLeft
  have h1 : v ≤ (Nat.ceil v : ℝ) := Nat.le_ceil v
  have h2 : (Nat.ceil v : ℝ) < v + 1 := Nat.ceil_lt_add_one hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `|sawtoothStd v| ≤ 1/2` for all `v : ℝ`. -/
lemma sawtoothStd_abs_le (v : ℝ) : |sawtoothStd v| ≤ 1 / 2 := by
  unfold sawtoothStd
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg v], by linarith [Int.fract_lt_one v]⟩

/-- B19.4–B19.5: Global quadratic approximation `|K_*(z) - z * b19Sawtooth (1 / z)| ≤ C * z²`
for all `z > 0` (covering `0 < z ≤ eA / 2` and beyond uniformly with `C = 6`). -/
theorem elemKStar_eq_sawtooth_add_O_sq :
    ∃ C > 0, ∀ z : ℝ, 0 < z →
      |elemKStar z - z * b19Sawtooth (1 / z)| ≤ C * z ^ 2 := by
  obtain ⟨C_em, hCem_pos, hEM⟩ := harmStrict_euler_maclaurin
  refine ⟨max 6 (C_em * (1 / RH.A11.Elem.eA ^ 2 + 2 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun z hz => ?_⟩
  by_cases hsmall : z ≤ RH.A11.Elem.eA / 2
  · have hA2 : 2 ≤ RH.A11.Elem.eA / z := by
      rw [le_div_iff₀ hz]; linarith
    have hB2 : 2 ≤ RH.A11.Elem.eB / z := hA2.trans (div_le_div_of_nonneg_right elem_order.2.1.le hz.le)
    have hC2 : 2 ≤ RH.A11.Elem.eC / z := hB2.trans (div_le_div_of_nonneg_right elem_order.2.2.1.le hz.le)
    have hlog_cancel :
        2 * Real.log (RH.A11.Elem.eB / z) - Real.log (RH.A11.Elem.eA / z) -
          Real.log (RH.A11.Elem.eC / z) = 0 := by
      rw [Real.log_div eB_pos.ne' hz.ne', Real.log_div eA_pos.ne' hz.ne',
          Real.log_div eC_pos.ne' hz.ne']
      have hsq : Real.log RH.A11.Elem.eB + Real.log RH.A11.Elem.eB =
          Real.log RH.A11.Elem.eA + Real.log RH.A11.Elem.eC := by
        rw [← Real.log_mul eB_pos.ne' eB_pos.ne', ← Real.log_mul eA_pos.ne' eC_pos.ne']
        congr 1; unfold RH.A11.Elem.eA RH.A11.Elem.eB RH.A11.Elem.eC; norm_num
      linarith
    have hdiff :
        elemKStar z - z * b19Sawtooth (1 / z) =
        2 * (harmStrict (RH.A11.Elem.eB / z) -
              (Real.log (RH.A11.Elem.eB / z) + b19Gamma -
                sawtoothLeft (RH.A11.Elem.eB / z) / (RH.A11.Elem.eB / z))) -
        (harmStrict (RH.A11.Elem.eA / z) -
              (Real.log (RH.A11.Elem.eA / z) + b19Gamma -
                sawtoothLeft (RH.A11.Elem.eA / z) / (RH.A11.Elem.eA / z))) -
        (harmStrict (RH.A11.Elem.eC / z) -
              (Real.log (RH.A11.Elem.eC / z) + b19Gamma -
                sawtoothLeft (RH.A11.Elem.eC / z) / (RH.A11.Elem.eC / z))) := by
      rw [elemKStar_eq_harmStrict hz]
      unfold b19Sawtooth
      simp only [mul_one_div]
      have hA_ne : RH.A11.Elem.eA ≠ 0 := eA_pos.ne'
      have hB_ne : RH.A11.Elem.eB ≠ 0 := eB_pos.ne'
      have hC_ne : RH.A11.Elem.eC ≠ 0 := eC_pos.ne'
      have hsaw : z * (sawtoothLeft (RH.A11.Elem.eA / z) / RH.A11.Elem.eA -
          2 * sawtoothLeft (RH.A11.Elem.eB / z) / RH.A11.Elem.eB +
          sawtoothLeft (RH.A11.Elem.eC / z) / RH.A11.Elem.eC) =
          sawtoothLeft (RH.A11.Elem.eA / z) / (RH.A11.Elem.eA / z) -
          2 * (sawtoothLeft (RH.A11.Elem.eB / z) / (RH.A11.Elem.eB / z)) +
          sawtoothLeft (RH.A11.Elem.eC / z) / (RH.A11.Elem.eC / z) := by
        field_simp [hz.ne', hA_ne, hB_ne, hC_ne]
      linarith [hlog_cancel, hsaw]
    rw [hdiff]
    have eA_bd := hEM _ hA2
    have eB_bd := hEM _ hB2
    have eC_bd := hEM _ hC2
    have htri : ∀ x y w : ℝ, |2 * x - y - w| ≤ 2 * |x| + |y| + |w| := fun x y w => by
      have h1 := abs_sub (2 * x - y) w
      have h2 := abs_sub (2 * x) y
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    calc |2 * _ - _ - _|
        ≤ 2 * (C_em / (RH.A11.Elem.eB / z) ^ 2) +
          C_em / (RH.A11.Elem.eA / z) ^ 2 +
          C_em / (RH.A11.Elem.eC / z) ^ 2 := by
            linarith [htri
              (harmStrict (RH.A11.Elem.eB / z) -
                (Real.log (RH.A11.Elem.eB / z) + b19Gamma -
                  sawtoothLeft (RH.A11.Elem.eB / z) / (RH.A11.Elem.eB / z)))
              (harmStrict (RH.A11.Elem.eA / z) -
                (Real.log (RH.A11.Elem.eA / z) + b19Gamma -
                  sawtoothLeft (RH.A11.Elem.eA / z) / (RH.A11.Elem.eA / z)))
              (harmStrict (RH.A11.Elem.eC / z) -
                (Real.log (RH.A11.Elem.eC / z) + b19Gamma -
                  sawtoothLeft (RH.A11.Elem.eC / z) / (RH.A11.Elem.eC / z)))]
      _ = C_em * (1 / RH.A11.Elem.eA ^ 2 + 2 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2) * z ^ 2 := by
            have hA_ne := eA_pos.ne'; have hB_ne := eB_pos.ne'; have hC_ne := eC_pos.ne'
            field_simp [hz.ne', hA_ne, hB_ne, hC_ne]; ring
      _ ≤ max 6 (C_em * (1 / RH.A11.Elem.eA ^ 2 + 2 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2)) * z ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg z)
  · push Not at hsmall
    have h1 : |elemKStar z| ≤ (3 / 2) * z := elemKStar_abs_le_three_halves_mul hz
    have h2 : |b19Sawtooth (1 / z)| ≤ 27 / 20 := by
      unfold b19Sawtooth
      have sA := sawtoothLeft_abs_le (mul_nonneg eA_pos.le (one_div_nonneg.mpr hz.le))
      have sB := sawtoothLeft_abs_le (mul_nonneg eB_pos.le (one_div_nonneg.mpr hz.le))
      have sC := sawtoothLeft_abs_le (mul_nonneg eC_pos.le (one_div_nonneg.mpr hz.le))
      have htri : ∀ x y w : ℝ, |x - y + w| ≤ |x| + |y| + |w| := fun x y w => by
        linarith [abs_add_le (x - y) w, abs_sub x y]
      have hbd := htri
        (sawtoothLeft (RH.A11.Elem.eA * (1 / z)) / RH.A11.Elem.eA)
        (2 * sawtoothLeft (RH.A11.Elem.eB * (1 / z)) / RH.A11.Elem.eB)
        (sawtoothLeft (RH.A11.Elem.eC * (1 / z)) / RH.A11.Elem.eC)
      rw [abs_div, abs_of_pos eA_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos eB_pos, abs_div, abs_of_pos eC_pos] at hbd
      unfold RH.A11.Elem.eA at hbd sA ⊢
      unfold RH.A11.Elem.eB at hbd sB ⊢
      unfold RH.A11.Elem.eC at hbd sC ⊢
      linarith
    have hz_gt : (3 / 5 : ℝ) < z := by unfold RH.A11.Elem.eA at hsmall; linarith
    calc |elemKStar z - z * b19Sawtooth (1 / z)|
        ≤ |elemKStar z| + |z * b19Sawtooth (1 / z)| := abs_sub _ _
      _ = |elemKStar z| + z * |b19Sawtooth (1 / z)| := by rw [abs_mul, abs_of_pos hz]
      _ ≤ (3 / 2) * z + z * (27 / 20) := by nlinarith
      _ = (57 / 20) * z := by ring
      _ ≤ 6 * z ^ 2 := by nlinarith
      _ ≤ max 6 (C_em * (1 / RH.A11.Elem.eA ^ 2 + 2 / RH.A11.Elem.eB ^ 2 + 1 / RH.A11.Elem.eC ^ 2)) * z ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg z)

/-! ## Measurability, A.E. Equality with `sawtoothStd`, and B19.6 -/

lemma harmStrict_measurable : Measurable harmStrict :=
  (show Monotone harmStrict from fun _ _ hxy =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy))
      (fun _ _ _ => by positivity)).measurable

lemma sawtoothLeft_measurable : Measurable sawtoothLeft :=
  measurable_id.sub (measurable_from_top.comp (Monotone.measurable Nat.ceil_mono)) |>.add measurable_const

lemma sawtoothStd_measurable : Measurable sawtoothStd :=
  measurable_fract.sub measurable_const

lemma b19Sawtooth_measurable : Measurable b19Sawtooth :=
  (((sawtoothLeft_measurable.comp (measurable_const.mul measurable_id)).div_const _).sub
    ((measurable_const.mul (sawtoothLeft_measurable.comp (measurable_const.mul measurable_id))).div_const _)).add
    ((sawtoothLeft_measurable.comp (measurable_const.mul measurable_id)).div_const _)

lemma b19SawtoothStd_measurable : Measurable b19SawtoothStd :=
  (((sawtoothStd_measurable.comp (measurable_const.mul measurable_id)).div_const _).sub
    ((measurable_const.mul (sawtoothStd_measurable.comp (measurable_const.mul measurable_id))).div_const _)).add
    ((sawtoothStd_measurable.comp (measurable_const.mul measurable_id)).div_const _)

lemma elemKStar_measurable : Measurable elemKStar := by
  have h1 : ∀ z : ℝ, 0 < z → elemKStar z =
      2 * harmStrict (RH.A11.Elem.eB / z) - harmStrict (RH.A11.Elem.eA / z) -
        harmStrict (RH.A11.Elem.eC / z) := fun _ hz => elemKStar_eq_harmStrict hz
  have h0 : ∀ z : ℝ, z ≤ 0 → elemKStar z = 0 := fun z hz => by
    unfold elemKStar
    have hfl : ⌊((15 : ℝ) / 8) / z⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos (by norm_num) hz) (by norm_num))
    rw [hfl]; simp
  have hpw : elemKStar = fun z : ℝ =>
      if 0 < z then
        2 * harmStrict (RH.A11.Elem.eB / z) - harmStrict (RH.A11.Elem.eA / z) -
          harmStrict (RH.A11.Elem.eC / z)
      else 0 := by
    funext z; by_cases hz : 0 < z
    · rw [ite_eq_left hz, h1 z hz]
    · rw [ite_eq_right hz, h0 z (not_lt.mp hz)]
  rw [hpw]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (harmStrict_measurable.comp (measurable_const.div measurable_id))).sub
    (harmStrict_measurable.comp (measurable_const.div measurable_id))).sub
    (harmStrict_measurable.comp (measurable_const.div measurable_id))

/-- `sawtoothLeft v = sawtoothStd v` for every non-integer `v ≥ 0`. -/
lemma sawtoothLeft_eq_sawtoothStd_of_not_int {v : ℝ} (hv : 0 ≤ v)
    (hni : ∀ k : ℤ, v ≠ (k : ℝ)) : sawtoothLeft v = sawtoothStd v := by
  unfold sawtoothLeft sawtoothStd Int.fract
  have hfl_lt : (⌊v⌋ : ℝ) < v :=
    lt_of_le_of_ne (Int.floor_le v) (fun h => hni ⌊v⌋ h.symm)
  have hceil : (Nat.ceil v : ℝ) = (⌊v⌋ : ℝ) + 1 := by
    have hfl_nn : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv
    have hnat : Nat.ceil v = ⌊v⌋.toNat + 1 := by
      refine Nat.ceil_eq_iff (Nat.succ_ne_zero _) |>.mpr ⟨?_, ?_⟩
      · have : (⌊v⌋.toNat : ℝ) = (⌊v⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nn
        push_cast; linarith
      · have : (⌊v⌋.toNat : ℝ) = (⌊v⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nn
        have := Int.lt_floor_add_one v
        push_cast; linarith
    rw [hnat]; push_cast
    have : (⌊v⌋.toNat : ℝ) = (⌊v⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl_nn
    linarith
  rw [hceil]; ring

/-- `sawtoothLeft (c * X / n) = sawtoothStd (c * X / n)` for a.e. `X` when `c > 0`, `n ≥ 1`. -/
lemma sawtoothLeft_scale_ae_eq_std {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ X : ℝ, 0 ≤ X → sawtoothLeft (c * X / (n : ℝ)) = sawtoothStd (c * X / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcnt : Set.Countable {X : ℝ | ∃ k : ℤ, c * X / (n : ℝ) = (k : ℝ)} := by
    have hsub : {X : ℝ | ∃ k : ℤ, c * X / (n : ℝ) = (k : ℝ)} ⊆
        Set.range (fun k : ℤ => (k : ℝ) * (n : ℝ) / c) := by
      rintro X ⟨k, hk⟩
      exact ⟨k, by field_simp [hc.ne', hn_pos.ne'] at hk ⊢; linarith⟩
    exact (Set.countable_range _).mono hsub
  have hnull : volume {X : ℝ | ∃ k : ℤ, c * X / (n : ℝ) = (k : ℝ)} = 0 := hcnt.measure_zero volume
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ hnull
  intro X hX
  simp only [Set.mem_ofPred_eq, not_forall] at hX
  rcases hX with ⟨hX0, hne⟩
  by_contra hnot
  exact hne (sawtoothLeft_eq_sawtoothStd_of_not_int (by positivity) (fun k hk => hnot ⟨k, hk⟩))

/-- For any finite set `S ⊆ Icc 1 ⌊Z⌋₊`, the sawtooth approximation error with `b19Sawtooth`
and `b19SawtoothStd` coincide almost everywhere on `[Y, 2Y]`. -/
lemma b19Sawtooth_sum_ae_eq_std (H : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) {Y : ℝ} (hY : 0 ≤ Y) :
    (fun X : ℝ => (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19Sawtooth (X / (n : ℝ))) =ᵐ[volume.restrict (Set.Ioc Y (2 * Y))]
    (fun X : ℝ => (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19SawtoothStd (X / (n : ℝ))) := by
  have hall : ∀ n ∈ S, ∀ᵐ X : ℝ, 0 ≤ X →
      b19Sawtooth (X / (n : ℝ)) = b19SawtoothStd (X / (n : ℝ)) := by
    intro n hn
    have hA := sawtoothLeft_scale_ae_eq_std eA_pos (hS n hn)
    have hB := sawtoothLeft_scale_ae_eq_std eB_pos (hS n hn)
    have hC := sawtoothLeft_scale_ae_eq_std eC_pos (hS n hn)
    filter_upwards [hA, hB, hC] with X hxA hxB hxC hX0
    unfold b19Sawtooth b19SawtoothStd
    have eqA : RH.A11.Elem.eA * (X / (n : ℝ)) = RH.A11.Elem.eA * X / (n : ℝ) := by ring
    have eqB : RH.A11.Elem.eB * (X / (n : ℝ)) = RH.A11.Elem.eB * X / (n : ℝ) := by ring
    have eqC : RH.A11.Elem.eC * (X / (n : ℝ)) = RH.A11.Elem.eC * X / (n : ℝ) := by ring
    rw [eqA, eqB, eqC, hxA hX0, hxB hX0, hxC hX0]
  have hfin : ∀ᵐ X : ℝ, ∀ n ∈ S, 0 ≤ X →
      b19Sawtooth (X / (n : ℝ)) = b19SawtoothStd (X / (n : ℝ)) :=
    (ae_ball_iff S.countable_toSet).mpr hall
  filter_upwards [ae_restrict_of_ae hfin, ae_restrict_mem measurableSet_Ioc] with X hX hXmem
  congr 1; refine Finset.sum_congr rfl fun n hn => ?_
  rw [hX n hn (hY.trans hXmem.1.le)]

/-- General subset version of B19.6 (reused for `b19U` and `b19V_mid`):
for any `S ⊆ Finset.Icc 1 ⌊Z⌋₊`, the `L²([Y, 2Y])` sawtooth approximation error is
`≤ C * Z⁴ * (1 + log Z)² / Y³`. -/
theorem subset_sawtooth_err_L2_le :
    ∃ C > 0, ∀ (Y Z : ℝ) (H : ℕ) (S : Finset ℕ),
      4 ≤ Y → 1 ≤ Z → S ⊆ Finset.Icc 1 (Nat.floor Z) →
      (∫ X in Y..(2 * Y),
        ((∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) -
          (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19Sawtooth (X / (n : ℝ))) ^ 2) ≤
      C * Z ^ 4 * (1 + Real.log Z) ^ 2 / Y ^ 3 := by
  obtain ⟨C₀, hC₀_pos, hK⟩ := elemKStar_eq_sawtooth_add_O_sq
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, fun Y Z H S hY hZ hS => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hM1 : 1 ≤ Nat.floor Z := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hZ).ne'
  set E : ℝ → ℝ := fun X =>
    (∑ n ∈ S, (vaughanCoeff H n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) -
      (1 / X) * ∑ n ∈ S, (vaughanCoeff H n : ℝ) * b19Sawtooth (X / (n : ℝ))
  have hpt : ∀ X ∈ Set.Icc Y (2 * Y),
      |E X| ≤ C₀ * Z ^ 2 * (1 + Real.log Z) / Y ^ 2 := by
    intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le hY_pos hX.1
    have hE_eq : E X = ∑ n ∈ S,
        ((vaughanCoeff H n : ℝ) / (n : ℝ)) *
          (elemKStar ((n : ℝ) / X) - ((n : ℝ) / X) * b19Sawtooth (X / (n : ℝ))) := by
      dsimp only [E]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).1
      field_simp [hn_pos.ne', hX_pos.ne']
    rw [hE_eq]
    have hterm : ∀ n ∈ S,
        |((vaughanCoeff H n : ℝ) / (n : ℝ)) *
          (elemKStar ((n : ℝ) / X) - ((n : ℝ) / X) * b19Sawtooth (X / (n : ℝ)))| ≤
        (C₀ * Z / Y ^ 2) * (n.divisors.card : ℝ) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (hS hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnI.1
      have hn_le_Z : (n : ℝ) ≤ Z := (by exact_mod_cast hnI.2 : (n : ℝ) ≤ (Nat.floor Z : ℝ)).trans (Nat.floor_le (by linarith))
      have hz_pos : 0 < (n : ℝ) / X := div_pos hn_pos hX_pos
      have hk_bd := hK ((n : ℝ) / X) hz_pos
      rw [one_div_div] at hk_bd
      rw [abs_mul, abs_div, abs_of_pos hn_pos]
      calc (|(vaughanCoeff H n : ℝ)| / (n : ℝ)) *
            |elemKStar ((n : ℝ) / X) - ((n : ℝ) / X) * b19Sawtooth (X / (n : ℝ))|
          ≤ ((n.divisors.card : ℝ) / (n : ℝ)) * (C₀ * ((n : ℝ) / X) ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors H n) hn_pos.le)
              hk_bd (abs_nonneg _) (by positivity)
        _ = (C₀ * (n : ℝ) / X ^ 2) * (n.divisors.card : ℝ) := by
            field_simp [hn_pos.ne', hX_pos.ne']
        _ ≤ (C₀ * Z / Y ^ 2) * (n.divisors.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_pos hY_pos) (by nlinarith [hX.1])
    have hlog_nn : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ]
    have htau_sum : ∑ n ∈ S, (n.divisors.card : ℝ) ≤ Z * (1 + Real.log Z) := by
      have h1 : ∑ n ∈ S, (n.divisors.card : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (Nat.floor Z), (n.divisors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)
      have h2 := sum_divisors_card_le hM1
      have hM_le : (Nat.floor Z : ℝ) ≤ Z := Nat.floor_le (by linarith)
      have hM_pos : (0 : ℝ) < (Nat.floor Z : ℝ) := by exact_mod_cast hM1
      have hlog_le : 1 + Real.log (Nat.floor Z : ℝ) ≤ 1 + Real.log Z := by
        linarith [Real.log_le_log hM_pos hM_le]
      have hlogM_nn : 0 ≤ 1 + Real.log (Nat.floor Z : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Nat.floor Z : ℝ) by exact_mod_cast hM1)]
      exact h1.trans (h2.trans (mul_le_mul hM_le hlog_le hlogM_nn (by linarith)))
    calc |∑ n ∈ S, _|
        ≤ ∑ n ∈ S, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (C₀ * Z / Y ^ 2) * (n.divisors.card : ℝ) := Finset.sum_le_sum hterm
      _ = (C₀ * Z / Y ^ 2) * ∑ n ∈ S, (n.divisors.card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (C₀ * Z / Y ^ 2) * (Z * (1 + Real.log Z)) :=
            mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = C₀ * Z ^ 2 * (1 + Real.log Z) / Y ^ 2 := by ring
  set B : ℝ := C₀ * Z ^ 2 * (1 + Real.log Z) / Y ^ 2
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ 1 + Real.log Z := by linarith [Real.log_nonneg hZ]
    positivity
  have hE_meas : Measurable E :=
    (Finset.measurable_sum S fun n _ =>
      measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))).sub
      ((measurable_const.div measurable_id).mul
        (Finset.measurable_sum S fun n _ =>
          measurable_const.mul (b19Sawtooth_measurable.comp (measurable_id.div_const _))))
  have hInt : IntervalIntegrable (fun X => E X ^ 2) volume Y (2 * Y) := by
    refine (intervalIntegrable_const (c := B ^ 2)).mono_fun
      (hE_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with X hX
    rw [Set.uIoc_of_le hY_le] at hX
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have := hpt X ⟨hX.1.le, hX.2⟩
    calc E X ^ 2 = |E X| ^ 2 := (sq_abs _).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∫ X in Y..(2 * Y), E X ^ 2
      ≤ ∫ _X in Y..(2 * Y), B ^ 2 := by
          refine intervalIntegral.integral_mono_on hY_le hInt (intervalIntegrable_const) ?_
          intro X hX
          calc E X ^ 2 = |E X| ^ 2 := (sq_abs _).symm
            _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hpt X hX) 2
    _ = Y * B ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = C₀ ^ 2 * Z ^ 4 * (1 + Real.log Z) ^ 2 / Y ^ 3 := by
          dsimp only [B]; field_simp [hY_pos.ne']

/-- B19.6: `L²([Y, 2Y])` sawtooth approximation error for `b19U (dyadicCutoff Y) Z`. -/
theorem b19U_sawtooth_err_L2_le :
    ∃ C > 0, ∀ Y Z : ℝ, 4 ≤ Y → 1 ≤ Z → Z ≤ Y ^ ((3 : ℝ) / 4) →
      (∫ X in Y..(2 * Y),
        (b19U (dyadicCutoff Y) Z X -
          (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
            (vaughanCoeff (dyadicCutoff Y) n : ℝ) * b19Sawtooth (X / (n : ℝ))) ^ 2) ≤
      C * Z ^ 4 * (1 + Real.log Z) ^ 2 / Y ^ 3 := by
  obtain ⟨C, hC_pos, hbd⟩ := subset_sawtooth_err_L2_le
  exact ⟨C, hC_pos, fun Y Z hY hZ _ => hbd Y Z (dyadicCutoff Y) (Finset.Icc 1 (Nat.floor Z)) hY hZ Finset.Subset.rfl⟩

/-- B19.6 with standard right-continuous sawtooth `b19SawtoothStd` (identical integral a.e.). -/
theorem b19U_sawtoothStd_err_L2_le :
    ∃ C > 0, ∀ Y Z : ℝ, 4 ≤ Y → 1 ≤ Z → Z ≤ Y ^ ((3 : ℝ) / 4) →
      (∫ X in Y..(2 * Y),
        (b19U (dyadicCutoff Y) Z X -
          (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
            (vaughanCoeff (dyadicCutoff Y) n : ℝ) * b19SawtoothStd (X / (n : ℝ))) ^ 2) ≤
      C * Z ^ 4 * (1 + Real.log Z) ^ 2 / Y ^ 3 := by
  obtain ⟨C, hC_pos, hbd⟩ := b19U_sawtooth_err_L2_le
  refine ⟨C, hC_pos, fun Y Z hY hZ hZY => ?_⟩
  have hY_le : Y ≤ 2 * Y := by linarith
  have hae := b19Sawtooth_sum_ae_eq_std (dyadicCutoff Y) (Finset.Icc 1 (Nat.floor Z))
    (fun _ hn => (Finset.mem_Icc.mp hn).1) (by linarith : 0 ≤ Y)
  have heq :
      (∫ X in Y..(2 * Y),
        (b19U (dyadicCutoff Y) Z X -
          (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
            (vaughanCoeff (dyadicCutoff Y) n : ℝ) * b19SawtoothStd (X / (n : ℝ))) ^ 2) =
      (∫ X in Y..(2 * Y),
        (b19U (dyadicCutoff Y) Z X -
          (1 / X) * ∑ n ∈ Finset.Icc 1 (Nat.floor Z),
            (vaughanCoeff (dyadicCutoff Y) n : ℝ) * b19Sawtooth (X / (n : ℝ))) ^ 2) := by
    rw [intervalIntegral.integral_of_le hY_le, intervalIntegral.integral_of_le hY_le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with X hX
    rw [hX]
  rw [heq]
  exact hbd Y Z hY hZ hZY

end CasuCasu.B19SawtoothKernel
