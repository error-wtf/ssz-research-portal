# Universal SSZ Solution Family — Open Mathematical Structure (V36)

**Date:** 2026-12-28  
**Status:** `OPEN` (No fake closure claimed.)

## 1. What Is Verified on the Critical Vacuum Branch
- **Scale-covariant ODE (`V33`):** `dq/dt = q [1 + e^{2t}(3q−2)] / [2 − q + e^{2t}(4−3q)]` with `t = log b`.
- **Unique critical ratio:** `L* = ℓ/μ = 2.712474425435331` (`K* = μ/ℓ = 0.368667070414685`, inside V31 radial bounds `[0.283194, 0.393958]`).
- **Photon ring (`V34`) & ISCO (`V35`):** `R_ph/μ = 2.367884913831835`, `b_crit/μ = 4.876964976475622`, `R_ISCO/μ = 5.895111285053783`, `Λ/Ω = 0.530686956944521`.
- **Interval-certified algebraic root (`mpmath.iv`, `dps=60`):** `SSZ.V35.iscoP(q) = 192q⁵ − 732q⁴ + 1008q³ − 640q² + 190q − 21` has unique root `q_c ∈ [0.281697942723074357, 0.281697942723074413]` (`width = 5.55e-17`). Full ODE shooting interval enclosure remains `OPEN`.
- **Curvature behavior:** No throat (`dR/ds = 1−q > 1/3`), true central curvature singularity (`R⁴K → 304/81`, `R²R_scalar → 4/9`).

## 2. Boundary Conditions & Off-Critical Behavior
The critical branch satisfies the 1-parameter asymptotic far-field boundary condition `y(ρ) = −μ/ρ + O(ρ⁻⁵)` **simultaneously** with the inner separatrix expansion (`b → ∞`, 14-term symbolic series in `b⁻²`). Perturbing `K = μ/ℓ` away from `K*` at fixed far-field mass `μ` produces trajectories that leave the separatrix; determining whether they admit regular **coupled-matter (`T_μν ≠ 0`) interior cores** (matching cleanly at a stellar/compact-object surface `R_surf`) is **not yet solved**.

## 3. Concrete Requirements for a Universal Solution Family
1. **Covariant action & matter coupling (`T09`):** Resolve the weak-field phantom/ghost sign (`G^t_t = +q²/R²`, `ρ_eff < 0` when `W₄ → 0`) before coupling realistic matter EOS.
2. **Interior–exterior matching conditions:** Derive exact junction conditions (SSZ analogue of Israel–Darmois) for a regular interior core with `M(R_surf) = M`.
3. **2-parameter existence proof:** Prove existence of regular solutions across `(M, ℓ)` (either continuous `M` at fixed universal `ℓ_0`, or a first-principles derivation of `ℓ(M)`), showing how `R_ph/μ`, `b_crit/μ`, and `R_ISCO/μ` vary continuously with `L = ℓ/μ`.
4. **Mass-range test:** Check observational bounds from `1 M☉` (neutron stars/X-ray binaries) through `10¹⁰ M☉` (EHT `M87*`).
5. **Rigorous ODE interval enclosure:** Replace floating-point/80-dps shooting with verified interval/Taylor-model ODE integration.

## 4. Boundary on Reported External AI Check
Claude's independent numerical reproduction (`2.3679`, `4.8770`, `5.895`) constitutes **numerical agreement given the prescribed V33 flow equation**. It does **not** verify the derivation of that flow equation, its physical assumptions, ghost freedom, mass-family existence, or empirical validity.
