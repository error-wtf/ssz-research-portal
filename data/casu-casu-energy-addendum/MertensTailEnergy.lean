import Mathlib
import CasuCasuEnergyCore
import GramArithmeticEnergy

/-!
# MertensTailEnergy — Fourier Identity, Exact Finite Integral, Shell & Point Updates, B14 Split
Human research authors: Carmen Casu & Lino Philipp Casu.
AI-assisted Lean 4 formalization (`v4.35.0`, pure Mathlib + `CasuCasuEnergyCore` + `GramArithmeticEnergy`).
Status label: `UNCONDITIONAL_STRUCTURE` (with clearly separated conditional `B → ∞` limit theorems).

Implements §3 of `FORMALIZATION.md`:
- `fourier_cauchy_kernel`: `(1/π) ∫ ℝ, exp(i t u) / (1 + t²) dt = exp(-|u|)` (proved via Fourier inversion!)
- `finiteMertensEnergy_eq_integral`: genuine Bochner-integral identity
  `finiteMertensEnergy H N = 2 * ∫ x in Ioi (H : ℝ), (∑_{H < n ≤ min ⌊x⌋₊ (H+N)} μ(n))² / x³`
- `finiteMertensEnergy_eq_fourier_integral`:
  `finiteMertensEnergy H N = (1/π) ∫ ℝ, ‖D_{H,H+N}(t)‖² / (1 + t²) dt`
- `summable_moebius_div_sq`: absolute convergence of `∑ μ(m) / m²`
- `point_update_finite` (exact finite telescoping identity at index `n`)
- `shell_update_finite`:
  `J_{H, B} = J_{K, B} + 2 ∫_{Ioc H K} (M(x) - M(H))² / x³ dx + 2 Δ ∑_{K < n ≤ B} μ(n)/n² + Δ² / K²`
- `b14_prime_tail_split`: exact finite prime split `f - p^{-s} g` with cutoff `N / p`
- `b13_tail_energy_le_J_H`: upper comparison `E_tail ≤ (C_W / 2) * J_H` from `0 ≤ w(t) ≤ C_W / (1 + t²)`
- `mertens_energy_tendsto_of_bound` (`CONDITIONAL_TRANSFER`): `B → ∞` convergence to
  `2 ∫_{Ioi H} (M(x) - M(H))² / x³ dx` under an explicit classical Mertens hypothesis
  (NO axiom; classical de la Vallée Poussin / Vinogradov bound recorded as `PAPER_ONLY`).
-/

open scoped BigOperators ArithmeticFunction.Moebius FourierTransform
open Finset Real MeasureTheory Set Filter
set_option autoImplicit false

namespace CasuCasu.MertensTailEnergy

open CasuCasu.EnergyCore CasuCasu.GramArithmeticEnergy

/-! ## 3.1 Exact Fourier identity `(1/π) ∫ exp(i t u) / (1 + t²) dt = exp(-|u|)` -/

theorem fourier_exp_neg_abs (t : ℝ) :
    ∫ u : ℝ, Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ))) =
    (2 : ℂ) / (1 + (2 * ↑π * (t : ℂ)) ^ 2) := by
  have hsplit : Integrable (fun u : ℝ =>
      Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ)))) := by
    refine Integrable.mono' (g := fun u : ℝ => Real.exp (-|u|)) ?_ (by fun_prop) ?_
    · have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
        simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have h2 : IntegrableOn (fun u : ℝ => Real.exp u) (Iic 0) := by
        simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · exact h2.congr_fun (fun u hu => by simp [abs_of_nonpos (Set.mem_Iic.mp hu)]) measurableSet_Iic
      · exact h1.congr_fun (fun u hu => by simp [abs_of_pos (Set.mem_Ioi.mp hu)]) measurableSet_Ioi
    · filter_upwards with u
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((|u| : ℝ) : ℂ)).re = -|u| := by simp
      have hre2 : (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre1, hre2, Real.exp_zero, mul_one]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hsplit.integrableOn hsplit.integrableOn]
  set ω : ℂ := 2 * ↑π * (t : ℂ)
  have hpos_int : (∫ u in Ioi (0 : ℝ),
      Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ)))) =
      1 / (1 + Complex.I * ω) := by
    have hcongr : ∀ u ∈ Ioi (0 : ℝ),
        Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ))) =
        Complex.exp (-(1 + Complex.I * ω) * (u : ℂ)) := by
      intro u hu
      rw [← Complex.exp_add]; congr 1
      rw [abs_of_pos (Set.mem_Ioi.mp hu)]; dsimp only [ω]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hre : (-(1 + Complex.I * ω)).re < 0 := by
      simp [ω, Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp
    have h1 : (-(Complex.I * ω) + -1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [ω] at this
    have h2 : (1 + Complex.I * ω) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [ω] at this
    field_simp [h1, h2]; ring
  have hneg_int : (∫ u in Iic (0 : ℝ),
      Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ)))) =
      1 / (1 - Complex.I * ω) := by
    have hswap := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ =>
      Complex.exp (-((|u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * (u : ℂ) * (t : ℂ))))
    have hswap' : (∫ x in Ioi (0 : ℝ), Complex.exp (-((|-x| : ℝ) : ℂ)) *
        Complex.exp (-(2 * ↑π * Complex.I * ((-x : ℝ) : ℂ) * (t : ℂ)))) =
        ∫ x in Iic (0 : ℝ), Complex.exp (-((|x| : ℝ) : ℂ)) *
          Complex.exp (-(2 * ↑π * Complex.I * (x : ℂ) * (t : ℂ))) := by simpa using hswap
    rw [← hswap']
    have hcongr : ∀ u ∈ Ioi (0 : ℝ),
        Complex.exp (-((|-u| : ℝ) : ℂ)) * Complex.exp (-(2 * ↑π * Complex.I * ((-u : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(1 - Complex.I * ω) * (u : ℂ)) := by
      intro u hu
      rw [← Complex.exp_add]; congr 1
      rw [abs_neg, abs_of_pos (Set.mem_Ioi.mp hu)]; dsimp only [ω]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hre : (-(1 - Complex.I * ω)).re < 0 := by
      simp [ω, Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp
    have h1 : (-1 + Complex.I * ω) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [ω] at this
    have h2 : (1 - Complex.I * ω) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [ω] at this
    have hneg : -1 + Complex.I * ω = -(1 - Complex.I * ω) := by ring
    rw [show Complex.I * ω - 1 = -(1 - Complex.I * ω) by ring, div_neg, neg_div, neg_neg, one_div]
  rw [hneg_int, hpos_int]
  have h1 : (1 - Complex.I * ω) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [ω] at this
  have h2 : (1 + Complex.I * ω) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [ω] at this
  have h3 : (1 + ω ^ 2) ≠ 0 := by
    have hωR : (1 : ℝ) + (2 * π * t) ^ 2 > 0 := by positivity
    intro h; apply hωR.ne'; exact_mod_cast (by simpa [ω] using h : ((1 + (2 * π * t) ^ 2 : ℝ) : ℂ) = 0)
  field_simp [h1, h2, h3]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (2 * ω ^ 2) * hI

/-- Exact Fourier identity `(1 / π) * ∫_{-∞}^{∞} exp(i t u) / (1 + t²) dt = exp(-|u|)`. -/
theorem fourier_cauchy_kernel (u : ℝ) :
    ((1 / π : ℝ) : ℂ) * (∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) / (1 + (t : ℂ) ^ 2)) =
    (Real.exp (-|u|) : ℂ) := by
  let f : ℝ → ℂ := fun x => Complex.exp (-((|x| : ℝ) : ℂ))
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := by
    refine Integrable.mono' (g := fun x : ℝ => Real.exp (-|x|)) ?_ (by fun_prop) ?_
    · have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
        simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have h2 : IntegrableOn (fun x : ℝ => Real.exp x) (Iic 0) := by
        simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact (h2.congr_fun (fun x hx => by simp [abs_of_nonpos (Set.mem_Iic.mp hx)]) measurableSet_Iic).union
        (h1.congr_fun (fun x hx => by simp [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi)
    · filter_upwards with x; rw [Complex.norm_exp]; simp
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ = (2 : ℂ) / (1 + (2 * ↑π * (ξ : ℂ)) ^ 2) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • f v
        = ∫ v : ℝ, Complex.exp (-((|v| : ℝ) : ℂ)) *
            Complex.exp (-(2 * ↑π * Complex.I * (v : ℂ) * (ξ : ℂ))) := by
            apply MeasureTheory.integral_congr_ae; filter_upwards with v
            dsimp only [f]; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
      _ = (2 : ℂ) / (1 + (2 * ↑π * (ξ : ℂ)) ^ 2) := fourier_exp_neg_abs ξ
  have hF_int : Integrable (𝓕 f) := by
    have hfun : 𝓕 f = fun ξ : ℝ => (2 : ℂ) / (1 + (2 * ↑π * (ξ : ℂ)) ^ 2) := funext hF_eq
    rw [hfun]
    have hreal : Integrable (fun ξ : ℝ => 2 / (1 + (2 * π * ξ) ^ 2)) := by
      have h1 : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) := integrable_inv_one_add_sq
      have h2 := h1.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)
      simpa [div_eq_mul_inv] using h2.const_mul 2
    have hne : ∀ ξ : ℝ, (1 : ℂ) + (2 * ↑π * (ξ : ℂ)) ^ 2 ≠ 0 := fun ξ h => by
      have hpos : (0 : ℝ) < 1 + (2 * π * ξ) ^ 2 := by positivity
      apply hpos.ne'; exact_mod_cast (by simpa using h : ((1 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) = 0)
    refine Integrable.mono' hreal (Continuous.aestronglyMeasurable (by fun_prop (disch := assumption))) ?_
    filter_upwards with ξ
    rw [norm_div, Complex.norm_ofNat]
    have hpos : (0 : ℝ) < 1 + (2 * π * ξ) ^ 2 := by positivity
    have hnorm : ‖(1 : ℂ) + (2 * ↑π * (ξ : ℂ)) ^ 2‖ = 1 + (2 * π * ξ) ^ 2 := by
      have : (1 : ℂ) + (2 * ↑π * (ξ : ℂ)) ^ 2 = ((1 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) u
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [hF_eq] at hinv
  -- Change of variable t = 2 * π * ξ, dt = 2 * π * dξ
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) / (1 + (t : ℂ) ^ 2)) (2 * π)
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  calc ((1 / π : ℝ) : ℂ) * (∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) / (1 + (t : ℂ) ^ 2))
      = ((1 / π : ℝ) : ℂ) * ((2 * π : ℝ) •
          ∫ ξ : ℝ, Complex.exp (Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (u : ℂ)) /
            (1 + ((2 * π * ξ : ℝ) : ℂ) ^ 2)) := by
            congr 1
            rw [hsub, Complex.real_smul, Complex.real_smul, ← mul_assoc]
            have h2pi_eq : ((2 * π : ℝ) : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ h2pi_pos.ne', Complex.ofReal_one]
            rw [h2pi_eq, one_mul]
    _ = ∫ ξ : ℝ, Complex.exp ((↑(2 * π * (ξ * u)) : ℂ) * Complex.I) •
          ((2 : ℂ) / (1 + (2 * ↑π * (ξ : ℂ)) ^ 2)) := by
            rw [Complex.real_smul, ← mul_assoc, ← MeasureTheory.integral_const_mul]
            apply MeasureTheory.integral_congr_ae; filter_upwards with ξ
            rw [smul_eq_mul]; push_cast; field_simp
    _ = f u := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinv
    _ = (Real.exp (-|u|) : ℂ) := by
            dsimp only [f]; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-! ## 3.2 Exact finite Bochner-integral identity for `finiteMertensEnergy` -/

/-- Exact finite integral identity (genuine Bochner integral, handles terminal atom `[H+N, ∞)` automatically):
`finiteMertensEnergy H N = 2 * ∫ x in Ioi (H : ℝ), (∑_{n ∈ Ioc H (min ⌊x⌋₊ (H + N))} μ(n))² / x³`. -/
theorem finiteMertensEnergy_eq_integral (H N : ℕ) (hH : 1 ≤ H) :
    finiteMertensEnergy H N =
    2 * ∫ x in Ioi (H : ℝ),
      (∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ n : ℝ)) ^ 2 / x ^ 3 := by
  let S : ℝ → ℝ := fun x => ∑ i ∈ range N, mobiusTail H i * gramFun (H + i + 1) x
  have hS_int : ∀ i j : ℕ, IntegrableOn (fun x : ℝ => gramFun (H + i + 1) x * gramFun (H + j + 1) x) (Ioi (0 : ℝ)) := by
    intro i j
    let M : ℕ := max (H + i + 1) (H + j + 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1 : IntegrableOn (fun x : ℝ => 2 * x ^ (-(3 : ℝ))) (Ioi (M : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hM_pos).const_mul 2
    have h2 : IntegrableOn (Set.indicator (Ici (M : ℝ)) (fun x : ℝ => 2 * x ^ (-(3 : ℝ)))) (Ioi (0 : ℝ)) := by
      rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
      rw [Set.inter_comm, show Ioi (0 : ℝ) ∩ Ici (M : ℝ) = Ici (M : ℝ) from
            Set.inter_eq_right.mpr fun x hx => lt_of_lt_of_le hM_pos hx]
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    unfold gramFun; simp only [Set.indicator_apply, Set.mem_Ici]
    have hiff : (((H + i + 1 : ℕ) : ℝ) ≤ x ∧ ((H + j + 1 : ℕ) : ℝ) ≤ x) ↔ (M : ℝ) ≤ x := by
      dsimp only [M]; rw [Nat.cast_max, max_le_iff]
    by_cases hM : (M : ℝ) ≤ x
    · have ⟨a, b⟩ := hiff.mpr hM
      rw [ite_eq_left hM, ite_eq_left a, ite_eq_left b]
      symm
      calc Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) * (Real.sqrt 2 * x ^ (-(3 : ℝ) / 2))
          = (Real.sqrt 2 * Real.sqrt 2) * (x ^ (-(3 : ℝ) / 2) * x ^ (-(3 : ℝ) / 2)) := by ring
        _ = 2 * x ^ (-(3 : ℝ)) := by
            rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add hx]; norm_num
    · rw [ite_eq_right hM]
      by_cases a : ((H + i + 1 : ℕ) : ℝ) ≤ x
      · have b : ¬(((H + j + 1 : ℕ) : ℝ) ≤ x) := fun hb => hM (hiff.mp ⟨a, hb⟩)
        rw [ite_eq_left a, ite_eq_right b, mul_zero]
      · rw [ite_eq_right a, zero_mul]
  have hlhs : finiteMertensEnergy H N = ∫ x in Ioi (0 : ℝ), S x ^ 2 := by
    have hexp : ∀ x : ℝ, S x ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N,
        (mobiusTail H i * mobiusTail H j) * (gramFun (H + i + 1) x * gramFun (H + j + 1) x) := by
      intro x; unfold S; rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hS_int i j).const_mul _]
    unfold finiteMertensEnergy gramEnergy
    apply Finset.sum_congr rfl; intro i _
    rw [integral_finsetSum _ fun j _ => (hS_int i j).const_mul _]
    apply Finset.sum_congr rfl; intro j _
    rw [MeasureTheory.integral_const_mul, integral_gramFun_mul (by omega) (by omega)]
    unfold inverseSquareWeight
    rw [show max (H + i + 1) (H + j + 1) = H + max i j + 1 by omega]
  have hS_sq_pt : ∀ x ∈ Ioi (0 : ℝ),
      S x ^ 2 = 2 * ((∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ n : ℝ)) ^ 2 / x ^ 3) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hsum : S x = Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) *
        ∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ n : ℝ) := by
      unfold S gramFun
      have hfactor : ∑ i ∈ range N, mobiusTail H i * (if ((H + i + 1 : ℕ) : ℝ) ≤ x then Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) else 0) =
          Real.sqrt 2 * x ^ (-(3 : ℝ) / 2) *
          ∑ i ∈ (range N).filter (fun i => ((H + i + 1 : ℕ) : ℝ) ≤ x), mobiusTail H i := by
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      rw [hfactor]; congr 1
      refine Finset.sum_nbij' (fun i => H + i + 1) (fun n => n - H - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, hle⟩
        have hfl : H + i + 1 ≤ ⌊x⌋₊ := Nat.le_floor hle
        exact Finset.mem_Ioc.mpr ⟨by omega, le_min hfl (by have := mem_range.mp hir; omega)⟩
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
        refine Finset.mem_filter.mpr ⟨mem_range.mpr (by have := le_trans hhi (min_le_right _ _); omega), ?_⟩
        have h1 : n ≤ ⌊x⌋₊ := le_trans hhi (min_le_left _ _)
        rw [show H + (n - H - 1) + 1 = n by omega]
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx_pos.le)
      · intro i _; omega
      · intro n hn; have := (Finset.mem_Ioc.mp hn).1; omega
      · intro i _; rfl
    rw [hsum, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow : (x ^ (-(3 : ℝ) / 2)) ^ 2 = 1 / x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num [Real.rpow_neg hx_pos.le, one_div]
    rw [hpow]; ring
  have hzero_low : ∫ x in Ioc (0 : ℝ) (H : ℝ), S x ^ 2 = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have h0 : S x = 0 := by
      unfold S gramFun; apply Finset.sum_eq_zero; intro i _
      have hgt : x < ((H + i + 1 : ℕ) : ℝ) := by
        have h1 : x ≤ (H : ℝ) := hx.2
        have h2 : (H : ℝ) < ((H + i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : H < H + i + 1)
        linarith
      rw [ite_eq_right (not_le.mpr hgt), mul_zero]
    simp [h0]
  have hS_sq_int : IntegrableOn (fun x : ℝ => S x ^ 2) (Ioi (0 : ℝ)) := by
    have : (fun x : ℝ => S x ^ 2) = fun x => ∑ i ∈ range N, ∑ j ∈ range N,
        (mobiusTail H i * mobiusTail H j) * (gramFun (H + i + 1) x * gramFun (H + j + 1) x) := by
      funext x; unfold S; rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hS_int i j).const_mul _
  rw [hlhs, show Ioi (0 : ℝ) = Ioc (0 : ℝ) (H : ℝ) ∪ Ioi (H : ℝ) from
        (Ioc_union_Ioi_eq_Ioi (by exact_mod_cast (by omega : 0 ≤ H))).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hS_sq_int.mono_set Ioc_subset_Ioi_self)
        (hS_sq_int.mono_set (Ioi_subset_Ioi (by positivity))),
      hzero_low, zero_add]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hS_sq_pt x (lt_of_le_of_lt (by positivity) hx)),
      MeasureTheory.integral_const_mul]

/-- Exact finite Fourier-L² realization of `finiteMertensEnergy`:
`J_{H, H+N} = (1/π) * ∫ ℝ, ‖∑_{i < N} (μ(H+i+1) / (H+i+1)) * (H+i+1)^(-it)‖² / (1 + t²) dt`. -/
theorem finiteMertensEnergy_eq_fourier_integral (H N : ℕ) (hH : 1 ≤ H) :
    finiteMertensEnergy H N =
    (1 / π : ℝ) * ∫ t : ℝ,
      ‖∑ i ∈ range N, ((mobiusTail H i : ℂ) / ((H + i + 1 : ℕ) : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + i + 1 : ℕ) : ℝ) : ℂ)))‖ ^ 2 /
      (1 + t ^ 2) := by
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  let g : ℕ → ℕ → ℝ → ℂ := fun i j t =>
    (((mobiusTail H i / ((H + i + 1 : ℕ) : ℝ)) * (mobiusTail H j / ((H + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (t : ℂ) * ((Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)) : ℂ)) /
      (1 + (t : ℂ) ^ 2))
  have hg_int : ∀ i j : ℕ, Integrable (g i j) := by
    intro i j
    set c : ℝ := |(mobiusTail H i / ((H + i + 1 : ℕ) : ℝ)) * (mobiusTail H j / ((H + j + 1 : ℕ) : ℝ))|
    refine Integrable.mono' (g := fun t : ℝ => c * (1 + t ^ 2)⁻¹)
      (integrable_inv_one_add_sq.const_mul c) (by fun_prop) ?_
    filter_upwards with t
    dsimp only [g]
    have hcoeff_norm : ‖(((mobiusTail H i / ((H + i + 1 : ℕ) : ℝ)) *
        (mobiusTail H j / ((H + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ = c := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hcoeff_norm, norm_div, Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * ((Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have hd : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
      have : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hre, Real.exp_zero, hd]; simp [div_eq_mul_inv]
  have hpt : ∀ t : ℝ,
      ‖∑ i ∈ range N, ((mobiusTail H i : ℂ) / ((H + i + 1 : ℕ) : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + i + 1 : ℕ) : ℝ) : ℂ)))‖ ^ 2 /
      (1 + t ^ 2) =
      (∑ i ∈ range N, ∑ j ∈ range N, g i j t).re := by
    intro t
    have hdiv : ∀ z : ℂ, z.re / (1 + t ^ 2) = (z / (1 + (t : ℂ) ^ 2)).re := fun z => by
      have hr : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hr, Complex.div_ofReal_re]
    rw [hnorm_sq, hdiv]; congr 1
    rw [map_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + j + 1 : ℕ) : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((H + j + 1 : ℕ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
    rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, hconj]
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + i + 1 : ℕ) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log ((H + j + 1 : ℕ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * ((Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [g]
    have hcast : (((mobiusTail H i / ((H + i + 1 : ℕ) : ℝ)) * (mobiusTail H j / ((H + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((mobiusTail H i : ℂ) / ((H + i + 1 : ℕ) : ℂ)) * ((mobiusTail H j : ℂ) / ((H + j + 1 : ℕ) : ℂ)) := by
      simp [Complex.ofReal_natCast]
    rw [hcast]
    calc ((mobiusTail H i : ℂ) / ((H + i + 1 : ℕ) : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + i + 1 : ℕ) : ℝ) : ℂ))) *
            (((mobiusTail H j : ℂ) / ((H + j + 1 : ℕ) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log ((H + j + 1 : ℕ) : ℝ) : ℂ))) /
            (1 + (t : ℂ) ^ 2)
        = ((mobiusTail H i : ℂ) / ((H + i + 1 : ℕ) : ℂ)) *
            ((mobiusTail H j : ℂ) / ((H + j + 1 : ℕ) : ℂ)) *
            ((Complex.exp (-(Complex.I * (t : ℂ) * (Real.log ((H + i + 1 : ℕ) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log ((H + j + 1 : ℕ) : ℝ) : ℂ))) /
              (1 + (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hpt]
  rw [show (∫ t : ℝ, (∑ i ∈ range N, ∑ j ∈ range N, g i j t).re) =
        (∫ t : ℝ, ∑ i ∈ range N, ∑ j ∈ range N, g i j t).re from
        Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg_int i j)]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg_int i j]
  rw [Complex.re_sum, Finset.mul_sum]
  unfold finiteMertensEnergy gramEnergy
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum _ fun j _ => hg_int i j, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hpi : (1 / π : ℝ) * (∫ t : ℝ, g i j t).re = (((1 / π : ℝ) : ℂ) * ∫ t : ℝ, g i j t).re := by
    rw [Complex.re_ofReal_mul]
  rw [hpi]; dsimp only [g]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc,
      mul_comm ((1 / π : ℝ) : ℂ),
      mul_assoc _ ((1 / π : ℝ) : ℂ), ← Complex.ofReal_sub, fourier_cauchy_kernel]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hni_pos : (0 : ℝ) < ((H + i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + i + 1)
  have hnj_pos : (0 : ℝ) < ((H + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + j + 1)
  have hker : (1 / ((H + i + 1 : ℕ) : ℝ)) * (1 / ((H + j + 1 : ℕ) : ℝ)) *
      Real.exp (-|Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)|) =
      inverseSquareWeight H (max i j) := by
    unfold inverseSquareWeight
    rw [show H + max i j + 1 = max (H + i + 1) (H + j + 1) by omega]
    by_cases hle : i ≤ j
    · have hlog : Real.log ((H + i + 1 : ℕ) : ℝ) ≤ Real.log ((H + j + 1 : ℕ) : ℝ) :=
        Real.log_le_log hni_pos (by exact_mod_cast (by omega : H + i + 1 ≤ H + j + 1))
      rw [abs_of_nonneg (by linarith), max_eq_right (by omega : H + i + 1 ≤ H + j + 1),
          show -(Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)) =
            Real.log ((H + i + 1 : ℕ) : ℝ) - Real.log ((H + j + 1 : ℕ) : ℝ) by ring,
          Real.exp_sub, Real.exp_log hni_pos, Real.exp_log hnj_pos]
      field_simp
    · have hlog : Real.log ((H + j + 1 : ℕ) : ℝ) ≤ Real.log ((H + i + 1 : ℕ) : ℝ) :=
        Real.log_le_log hnj_pos (by exact_mod_cast (by omega : H + j + 1 ≤ H + i + 1))
      rw [abs_of_nonpos (by linarith), neg_neg, max_eq_left (by omega : H + j + 1 ≤ H + i + 1),
          Real.exp_sub, Real.exp_log hnj_pos, Real.exp_log hni_pos]
      field_simp
  symm
  calc (mobiusTail H i / ((H + i + 1 : ℕ) : ℝ)) * (mobiusTail H j / ((H + j + 1 : ℕ) : ℝ)) *
        Real.exp (-|Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)|)
      = mobiusTail H i * mobiusTail H j *
          ((1 / ((H + i + 1 : ℕ) : ℝ)) * (1 / ((H + j + 1 : ℕ) : ℝ)) *
            Real.exp (-|Real.log ((H + j + 1 : ℕ) : ℝ) - Real.log ((H + i + 1 : ℕ) : ℝ)|)) := by ring
    _ = mobiusTail H i * mobiusTail H j * inverseSquareWeight H (max i j) := by rw [hker]

/-! ## 3.3 Point update, shell update, B14 prime split, and B13 comparison -/

theorem summable_moebius_div_sq : Summable (fun m : ℕ => (μ m : ℝ) / (m : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)) ?_
  intro m
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)

/-- Exact finite point update:
`J_{n-1, n+N} - J_{n, n+N} = μ(n)² / n² + 2 * μ(n) * ∑_{m ∈ Ioc n (n+N)} μ(m) / m²`. -/
theorem point_update_finite {n N : ℕ} (hn : 1 ≤ n) :
    finiteMertensEnergy (n - 1) (N + 1) - finiteMertensEnergy n N =
    (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2 +
    2 * (μ n : ℝ) * ∑ m ∈ Finset.Ioc n (n + N), (μ m : ℝ) / (m : ℝ) ^ 2 := by
  unfold finiteMertensEnergy gramEnergy
  rw [Finset.sum_range_succ']
  have hshift : ∀ k, mobiusTail (n - 1) (k + 1) = mobiusTail n k := fun k => by
    unfold mobiusTail; rw [show n - 1 + (k + 1) + 1 = n + k + 1 by omega]
  have h0 : mobiusTail (n - 1) 0 = (μ n : ℝ) := by
    unfold mobiusTail; rw [show n - 1 + 0 + 1 = n by omega]
  have htop : (∑ j ∈ range (N + 1), mobiusTail (n - 1) 0 * mobiusTail (n - 1) j * inverseSquareWeight (n - 1) (max 0 j)) =
      (μ n : ℝ) ^ 2 / (n : ℝ) ^ 2 +
      (μ n : ℝ) * ∑ m ∈ Finset.Ioc n (n + N), (μ m : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ', h0, max_self, add_comm]
    congr 1
    · unfold inverseSquareWeight; rw [show n - 1 + 0 + 1 = n by omega]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun k => n + k + 1) (fun m => m - n - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩
      · intro m hm; exact mem_range.mpr (by have := Finset.mem_Ioc.mp hm; omega)
      · intro k _; omega
      · intro m hm; have := (Finset.mem_Ioc.mp hm).1; omega
      · intro k _
        rw [hshift k, Nat.zero_max]; unfold mobiusTail inverseSquareWeight
        rw [show n - 1 + (k + 1) + 1 = n + k + 1 by omega]; ring
  have hrest : (∑ i ∈ range N, ∑ j ∈ range (N + 1),
      mobiusTail (n - 1) (i + 1) * mobiusTail (n - 1) j * inverseSquareWeight (n - 1) (max (i + 1) j)) =
      (μ n : ℝ) * ∑ m ∈ Finset.Ioc n (n + N), (μ m : ℝ) / (m : ℝ) ^ 2 +
      ∑ i ∈ range N, ∑ j ∈ range N,
        mobiusTail n i * mobiusTail n j * inverseSquareWeight n (max i j) := by
    have hinner : ∀ i ∈ range N,
        (∑ j ∈ range (N + 1), mobiusTail (n - 1) (i + 1) * mobiusTail (n - 1) j *
          inverseSquareWeight (n - 1) (max (i + 1) j)) =
        (μ n : ℝ) * ((μ (n + i + 1) : ℝ) / ((n + i + 1 : ℕ) : ℝ) ^ 2) +
        ∑ j ∈ range N, mobiusTail n i * mobiusTail n j * inverseSquareWeight n (max i j) := by
      intro i _
      rw [Finset.sum_range_succ', h0, hshift i, Nat.max_zero, add_comm]
      congr 1
      · unfold mobiusTail inverseSquareWeight
        rw [show n - 1 + (i + 1) + 1 = n + i + 1 by omega]; ring
      · apply Finset.sum_congr rfl; intro j _
        rw [hshift j]; unfold inverseSquareWeight
        rw [show max (i + 1) (j + 1) = max i j + 1 by omega,
            show n - 1 + (max i j + 1) + 1 = n + max i j + 1 by omega]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_nbij' (fun i => n + i + 1) (fun m => m - n - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩
    · intro m hm; exact mem_range.mpr (by have := Finset.mem_Ioc.mp hm; omega)
    · intro i _; omega
    · intro m hm; have := (Finset.mem_Ioc.mp hm).1; omega
    · intro i _; rfl
  rw [htop, hrest]; ring

/-- Exact finite shell update: for `1 ≤ H < K ≤ B`, `Δ = ∑_{n ∈ Ioc H K} μ(n)`:
`J_{H, B} = J_{K, B} + 2 ∫_{Ioc H K} (M(x)-M(H))²/x³ + 2Δ ∑_{K<n≤B} μ(n)/n² + Δ²/K²`. -/
theorem shell_update_finite {H K B : ℕ} (hH : 1 ≤ H) (hHK : H < K) (hKB : K ≤ B) :
    let Δ := ∑ n ∈ Finset.Ioc H K, (μ n : ℝ)
    finiteMertensEnergy H (B - H) =
    finiteMertensEnergy K (B - K) +
    2 * (∫ x in Ioc (H : ℝ) (K : ℝ), (∑ n ∈ Finset.Ioc H ⌊x⌋₊, (μ n : ℝ)) ^ 2 / x ^ 3) +
    2 * Δ * (∑ n ∈ Finset.Ioc K B, (μ n : ℝ) / (n : ℝ) ^ 2) +
    Δ ^ 2 / (K : ℝ) ^ 2 := by
  intro Δ
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans (by omega : 0 < H) hHK)
  have hJ1 := finiteMertensEnergy_eq_integral H (B - H) hH
  have hJ2 := finiteMertensEnergy_eq_integral K (B - K) (by omega)
  rw [show H + (B - H) = B by omega] at hJ1
  rw [show K + (B - K) = B by omega] at hJ2
  have hbound_int : ∀ (M : ℕ), 1 ≤ M →
      IntegrableOn (fun x : ℝ => (∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3) (Ioi (M : ℝ)) := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    refine Integrable.mono' (g := fun x : ℝ => (B : ℝ) ^ 2 * x ^ (-(3 : ℝ)))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hM_pos).const_mul _) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine (Measurable.pow_const ?_ 2).div (measurable_id.pow_const 3)
      -- Piecewise constant on intervals [k, k+1)
      have : (fun x : ℝ => ∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (μ n : ℝ)) =
          fun x : ℝ => ∑ n ∈ Finset.Ioc M B, (if (n : ℝ) ≤ x then (μ n : ℝ) else 0) := by
        funext x; rw [← Finset.sum_filter]; congr 1; ext n
        simp only [Finset.mem_Ioc, Finset.mem_filter, le_min_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h3⟩, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by
            by_contra hx; push Not at hx
            have := Nat.floor_eq_zero.mpr (by linarith : x < 1)
            omega))⟩
        · rintro ⟨⟨h1, h3⟩, hle⟩
          exact ⟨h1, Nat.le_floor hle, h3⟩
      rw [this]
      exact Finset.measurable_sum _ fun n _ =>
        measurable_const.ite measurableSet_Ici measurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans hM_pos hx
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hx_pos 3)]
      have hsum_le : |∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (μ n : ℝ)| ≤ (B : ℝ) := by
        calc |∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (μ n : ℝ)|
            ≤ ∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), |(μ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (1 : ℝ) :=
                Finset.sum_le_sum fun n _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          _ ≤ (B : ℝ) := by simp
      have hsq_le : (∑ n ∈ Finset.Ioc M (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2; rwa [sq_abs] at this
      have hpow : x ^ (-(3 : ℝ)) = 1 / x ^ 3 := by
        rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      rw [hpow, mul_one_div]
      exact div_le_div_of_nonneg_right hsq_le (pow_pos hx_pos 3).le
  have hintH := hbound_int H hH
  rw [hJ1, show Ioi (H : ℝ) = Ioc (H : ℝ) (K : ℝ) ∪ Ioi (K : ℝ) from
        (Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hHK.le)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hintH.mono_set Ioc_subset_Ioi_self)
        (hintH.mono_set (Ioi_subset_Ioi (by exact_mod_cast hHK.le)))]
  have hlow_eq : ∫ x in Ioc (H : ℝ) (K : ℝ),
      (∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3 =
      ∫ x in Ioc (H : ℝ) (K : ℝ), (∑ n ∈ Finset.Ioc H ⌊x⌋₊, (μ n : ℝ)) ^ 2 / x ^ 3 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hfl : ⌊x⌋₊ ≤ B := le_trans (Nat.floor_le_of_le hx.2) hKB
    dsimp only; rw [min_eq_left hfl]
  have hhigh_eq : 2 * ∫ x in Ioi (K : ℝ),
      (∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3 =
      finiteMertensEnergy K (B - K) +
      2 * Δ * (∑ n ∈ Finset.Ioc K B, (μ n : ℝ) / (n : ℝ) ^ 2) +
      Δ ^ 2 / (K : ℝ) ^ 2 := by
    have hsplit_sum : ∀ x ∈ Ioi (K : ℝ),
        ∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ B), (μ n : ℝ) =
        Δ + ∑ n ∈ Finset.Ioc K (min ⌊x⌋₊ B), (μ n : ℝ) := by
      intro x hx
      have hK_le_fl : K ≤ ⌊x⌋₊ := Nat.le_floor (le_of_lt hx)
      have hK_le_min : K ≤ min ⌊x⌋₊ B := le_min hK_le_fl hKB
      have hu : Finset.Ioc H K ∪ Finset.Ioc K (min ⌊x⌋₊ B) = Finset.Ioc H (min ⌊x⌋₊ B) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Ioc H K) (Finset.Ioc K (min ⌊x⌋₊ B)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← hu, Finset.sum_union hd]
    have hexp_pt : ∀ x ∈ Ioi (K : ℝ),
        (∑ n ∈ Finset.Ioc H (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3 =
        (∑ n ∈ Finset.Ioc K (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3 +
        2 * Δ * (∑ n ∈ Finset.Ioc K B, (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0)) +
        Δ ^ 2 / (2 : ℝ) * (2 / x ^ 3) := by
      intro x hx
      rw [hsplit_sum x hx]
      have hcross : ∑ n ∈ Finset.Ioc K (min ⌊x⌋₊ B), (μ n : ℝ) =
          ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 else 0) := by
        simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
        congr 1; ext n; simp only [Finset.mem_Ioc, Finset.mem_filter, le_min_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, (Nat.cast_le.mpr h2).trans (Nat.floor_le (lt_trans hK_pos hx).le)⟩
        · rintro ⟨⟨h1, h3⟩, hle⟩; exact ⟨h1, Nat.le_floor hle, h3⟩
      have hcross' : ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0) =
          (∑ n ∈ Finset.Ioc K (min ⌊x⌋₊ B), (μ n : ℝ)) / x ^ 3 := by
        rw [hcross, Finset.sum_div]; apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
      rw [hcross']; ring
    have hint_K := hbound_int K (by omega)
    have hint_term : ∀ n ∈ Finset.Ioc K B,
        IntegrableOn (fun x : ℝ => (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0)) (Ioi (K : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans (by omega : 0 < K) (Finset.mem_Ioc.mp hn).1)
      have h1 : IntegrableOn (fun x : ℝ => x ^ (-(3 : ℝ))) (Ioi (n : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hn_pos
      have h2 : IntegrableOn (Set.indicator (Ici (n : ℝ)) (fun x : ℝ => x ^ (-(3 : ℝ)))) (Ioi (K : ℝ)) := by
        rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
        have hKn : (K : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        rw [Set.inter_comm, show Ioi (K : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) from
              Set.inter_eq_right.mpr fun x hx => lt_of_lt_of_le hKn hx]
        exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
      refine IntegrableOn.congr_fun (Integrable.const_mul h2 (μ n : ℝ)) (fun x hx => ?_) measurableSet_Ioi
      simp only [Set.indicator_apply, Set.mem_Ici]
      have hx_pos : 0 < x := lt_trans hK_pos hx
      split_ifs
      · congr 1; rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      · simp
    have hval_term : ∀ n ∈ Finset.Ioc K B,
        ∫ x in Ioi (K : ℝ), (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0) =
        (μ n : ℝ) / (2 * (n : ℝ) ^ 2) := by
      intro n hn
      have hKn : (K : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hK_pos hKn
      rw [MeasureTheory.integral_const_mul]
      have heq : ∫ x in Ioi (K : ℝ), (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0) =
          ∫ x in Ioi (n : ℝ), x ^ (-(3 : ℝ)) := by
        rw [show (fun x : ℝ => if (n : ℝ) ≤ x then 1 / x ^ 3 else 0) =
              Set.indicator (Ici (n : ℝ)) (fun x : ℝ => 1 / x ^ 3) from by
            funext x; simp [Set.indicator_apply, Set.mem_Ici]]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
            show Ioi (K : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) from
              Set.inter_eq_right.mpr fun x hx => lt_of_lt_of_le hKn hx,
            MeasureTheory.integral_Ici_eq_integral_Ioi]
        apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
        have hx_pos : 0 < x := lt_trans hn_pos hx
        dsimp only
        rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      rw [heq, integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hn_pos]
      rw [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hint_tail : IntegrableOn (fun x : ℝ => (2 : ℝ) / x ^ 3) (Ioi (K : ℝ)) := by
      refine IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hK_pos) 2)
        (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := lt_trans hK_pos hx
      rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hval_tail : ∫ x in Ioi (K : ℝ), (2 : ℝ) / x ^ 3 = 1 / (K : ℝ) ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
            have hx_pos : 0 < x := lt_trans hK_pos hx
            show (2 : ℝ) / x ^ 3 = 2 * x ^ (-(3 : ℝ))
            rw [Real.rpow_neg hx_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring),
          MeasureTheory.integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hK_pos,
          show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hK_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hexp_pt]
    have hint_cross : IntegrableOn (fun x : ℝ => 2 * Δ * ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0)) (Ioi (K : ℝ)) :=
      Integrable.const_mul (integrable_finsetSum _ hint_term) (2 * Δ)
    have hint_sq : IntegrableOn (fun x : ℝ => Δ ^ 2 / (2 : ℝ) * (2 / x ^ 3)) (Ioi (K : ℝ)) :=
      Integrable.const_mul hint_tail (Δ ^ 2 / 2)
    have hint_KC : IntegrableOn (fun x : ℝ => (∑ n ∈ Finset.Ioc K (min ⌊x⌋₊ B), (μ n : ℝ)) ^ 2 / x ^ 3 +
          2 * Δ * ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) * (if (n : ℝ) ≤ x then 1 / x ^ 3 else 0)) (Ioi (K : ℝ)) :=
      Integrable.add hint_K hint_cross
    rw [MeasureTheory.integral_add hint_KC hint_sq,
        MeasureTheory.integral_add hint_K hint_cross,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_finsetSum _ hint_term, Finset.sum_congr rfl hval_term, hval_tail, hJ2]
    have h2 : ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) / (2 * (n : ℝ) ^ 2) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.Ioc K B, (μ n : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    rw [h2]; ring
  rw [hlow_eq, mul_add, hhigh_eq]; ring

/-- B14 finite prime-cutoff identity: for prime `p` and cutoff `N`, extracting multiples of `p`
from `∑_{1 ≤ n ≤ N} μ(n) n^{-s}` produces `-p^{-s} ∑_{1 ≤ m ≤ N / p, p ∤ m} μ(m) m^{-s}`
with the exact reduced cutoff `N / p` (NOT `N`). -/
theorem b14_prime_tail_split (p N : ℕ) (hp : p.Prime) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) =
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ p ∣ n), (μ n : ℂ) * (n : ℂ) ^ (-s)) -
    (p : ℂ) ^ (-s) *
      ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m), (μ m : ℂ) * (m : ℂ) ^ (-s) := by
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ p ∣ n), (μ n : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), (μ n : ℂ) * (n : ℂ) ^ (-s)) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, sub_eq_add_neg]; congr 1
  have hfilt : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), (μ n : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ ¬ p ∣ n / p), (μ n : ℂ) * (n : ℂ) ^ (-s) := by
    symm; apply Finset.sum_subset
    · intro n hn; rcases mem_filter.mp hn with ⟨hI, h1, _⟩; exact mem_filter.mpr ⟨hI, h1⟩
    · intro n hn hnot
      rcases mem_filter.mp hn with ⟨hI, hp1⟩
      have hp2 : p ∣ n / p := by
        by_contra hnp; exact hnot (mem_filter.mpr ⟨hI, hp1, hnp⟩)
      have hpp : p * p ∣ n := by
        rcases hp2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have := Nat.mul_div_cancel' hp1; rw [hk] at this; linarith
      have hns : ¬ Squarefree n := fun hsf => hp.not_isUnit (hsf p hpp)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  rw [hfilt, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun n => n / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hI, hp1, hnp⟩
    have hn1 := (Finset.mem_Icc.mp hI).1
    have hnN := (Finset.mem_Icc.mp hI).2
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnN⟩, hnp⟩
    have hne : n / p ≠ 0 := by
      intro h0; have := Nat.mul_div_cancel' hp1; rw [h0, mul_zero] at this; omega
    exact Nat.pos_of_ne_zero hne
  · intro m hm
    rcases mem_filter.mp hm with ⟨hI, hnp⟩
    have hm1 := (Finset.mem_Icc.mp hI).1
    have hmN := (Finset.mem_Icc.mp hI).2
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm1, ?_⟩, dvd_mul_right p m, ?_⟩
    · exact (Nat.mul_le_mul_left p hmN).trans (Nat.mul_div_le N p)
    · rwa [Nat.mul_div_cancel_left m hp.pos]
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2.1
  · intro m _; exact Nat.mul_div_cancel_left m hp.pos
  · intro n hn
    rcases mem_filter.mp hn with ⟨_, hp1, hnp⟩
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp1
    have hcop : Nat.Coprime p (n / p) := hp.coprime_iff_not_dvd.mpr hnp
    have hmu : μ n = -μ (n / p) := by
      nth_rw 1 [← hmul]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]; ring
    have hpow : (n : ℂ) ^ (-s) = (p : ℂ) ^ (-s) * ((n / p : ℕ) : ℂ) ^ (-s) := by
      nth_rw 1 [← hmul]
      rw [Nat.cast_mul]
      have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg (n / p)) (-s)
      exact_mod_cast h
    rw [hmu, hpow]; push_cast; ring

/-- Upper comparison between any B13-type weighted tail energy and `J_H`:
if `0 ≤ w(t) ≤ C_W / (1 + t²)`, then `(1/(2π)) ∫ w(t) |E(t)|² dt ≤ (C_W / 2) * (1/π) ∫ |E(t)|² / (1 + t²) dt`. -/
theorem b13_tail_energy_le_J_H (w E : ℝ → ℝ) {CW : ℝ}
    (hw_le : ∀ t, w t ≤ CW / (1 + t ^ 2))
    (hint_w : Integrable (fun t => w t * (E t) ^ 2))
    (hint_J : Integrable (fun t => (E t) ^ 2 / (1 + t ^ 2))) :
    (1 / (2 * π) : ℝ) * ∫ t : ℝ, w t * (E t) ^ 2 ≤
    (CW / 2) * ((1 / π : ℝ) * ∫ t : ℝ, (E t) ^ 2 / (1 + t ^ 2)) := by
  have hle : ∫ t : ℝ, w t * (E t) ^ 2 ≤ CW * ∫ t : ℝ, (E t) ^ 2 / (1 + t ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hint_w (hint_J.const_mul CW) fun t => by
      have := mul_le_mul_of_nonneg_right (hw_le t) (sq_nonneg (E t))
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
  calc (1 / (2 * π) : ℝ) * ∫ t : ℝ, w t * (E t) ^ 2
      ≤ (1 / (2 * π) : ℝ) * (CW * ∫ t : ℝ, (E t) ^ 2 / (1 + t ^ 2)) := this
    _ = (CW / 2) * ((1 / π : ℝ) * ∫ t : ℝ, (E t) ^ 2 / (1 + t ^ 2)) := by field_simp

/-! ## 3.4 Conditional `B → ∞` limiting equality (`CONDITIONAL_TRANSFER` — explicit Mertens input!) -/

/-- Under ANY power-saving Mertens bound `|M(n)| ≤ C * n^α` with `α < 1`, the finite tail energies
`finiteMertensEnergy H N` converge as `N → ∞` to `2 * ∫_{Ioi H} (M(⌊x⌋₊) - M(H))² / x³ dx`.
(Note: classical de la Vallée Poussin / Vinogradov gives `M(x) ≪ x exp(-c √(log x))`, which is
even stronger; this theorem takes an explicit hypothesis and uses ZERO axioms.) -/
theorem mertens_energy_tendsto_of_power_bound (H : ℕ) (hH : 1 ≤ H)
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hM : ∀ n : ℕ, |∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)| ≤ C * (n : ℝ) ^ α) :
    Tendsto (fun N : ℕ => finiteMertensEnergy H N) atTop
      (nhds (2 * ∫ x in Ioi (H : ℝ), (∑ k ∈ Finset.Ioc H ⌊x⌋₊, (μ k : ℝ)) ^ 2 / x ^ 3)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let F : ℕ → ℝ → ℝ := fun N x => (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 / x ^ 3
  let f : ℝ → ℝ := fun x => (∑ k ∈ Finset.Ioc H ⌊x⌋₊, (μ k : ℝ)) ^ 2 / x ^ 3
  let bound : ℝ → ℝ := fun x => (4 * C ^ 2) * x ^ (2 * α - 3)
  have hbound_int : IntegrableOn bound (Ioi (H : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * α - 3 < -1) hH_pos).const_mul _
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioi (H : ℝ))) := by
    intro N
    refine Measurable.aestronglyMeasurable ?_
    refine (Measurable.pow_const ?_ 2).div (measurable_id.pow_const 3)
    have : (fun x : ℝ => ∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) =
        fun x : ℝ => ∑ k ∈ Finset.Ioc H (H + N), (if (k : ℝ) ≤ x then (μ k : ℝ) else 0) := by
      funext x; rw [← Finset.sum_filter]; congr 1; ext k
      simp only [Finset.mem_Ioc, Finset.mem_filter, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by
          by_contra hx; push Not at hx
          have := Nat.floor_eq_zero.mpr (by linarith : x < 1)
          omega))⟩
      · rintro ⟨⟨h1, h3⟩, hle⟩; exact ⟨h1, Nat.le_floor hle, h3⟩
    rw [this]
    exact Finset.measurable_sum _ fun k _ => measurable_const.ite measurableSet_Ici measurable_const
  have hF_bound : ∀ N, ∀ᵐ x ∂(volume.restrict (Ioi (H : ℝ))), ‖F N x‖ ≤ bound x := by
    intro N; filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans hH_pos hx
    have hfl_ge : H ≤ ⌊x⌋₊ := Nat.le_floor hx.le
    have hm_le : min ⌊x⌋₊ (H + N) ≤ ⌊x⌋₊ := min_le_left _ _
    have hm_ge : H ≤ min ⌊x⌋₊ (H + N) := le_min hfl_ge (by omega)
    have hsub : ∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ) =
        (∑ k ∈ Finset.Icc 1 (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) - (∑ k ∈ Finset.Icc 1 H, (μ k : ℝ)) := by
      have hu : Finset.Icc 1 H ∪ Finset.Ioc H (min ⌊x⌋₊ (H + N)) = Finset.Icc 1 (min ⌊x⌋₊ (H + N)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 1 H) (Finset.Ioc H (min ⌊x⌋₊ (H + N))) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have := Finset.sum_union hd (f := fun k => (μ k : ℝ)); rw [hu] at this; linarith
    have habs : |∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)| ≤ 2 * C * x ^ α := by
      rw [hsub]
      have h1 := hM (min ⌊x⌋₊ (H + N))
      have h2 := hM H
      have hp1 : ((min ⌊x⌋₊ (H + N) : ℕ) : ℝ) ^ α ≤ x ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le hx_pos.le)) hα0
      have hp2 : (H : ℝ) ^ α ≤ x ^ α := Real.rpow_le_rpow hH_pos.le hx.le hα0
      have htri := abs_sub (∑ k ∈ Finset.Icc 1 (min ⌊x⌋₊ (H + N)), (μ k : ℝ))
        (∑ k ∈ Finset.Icc 1 H, (μ k : ℝ))
      nlinarith
    rw [Real.norm_eq_abs]; dsimp only [F, bound]
    rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hx_pos 3)]
    have hsq : (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 ≤ (2 * C * x ^ α) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
    calc (∑ k ∈ Finset.Ioc H (min ⌊x⌋₊ (H + N)), (μ k : ℝ)) ^ 2 / x ^ 3
        ≤ (2 * C * x ^ α) ^ 2 / x ^ 3 := div_le_div_of_nonneg_right hsq (pow_pos hx_pos 3).le
      _ = 4 * C ^ 2 * x ^ (2 * α - 3) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx_pos.le,
              Real.rpow_sub hx_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi (H : ℝ))), Tendsto (fun N => F N x) atTop (nhds (f x)) := by
    filter_upwards with x
    refine tendsto_atTop_of_eventually_const (i₀ := ⌊x⌋₊) fun N hN => ?_
    dsimp only [F, f]
    rw [min_eq_left (by omega : ⌊x⌋₊ ≤ H + N)]
  have hdom := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  refine (hdom.const_mul 2).congr fun N => ?_
  exact (finiteMertensEnergy_eq_integral H N hH).symm

end CasuCasu.MertensTailEnergy
