# Sgr A\* & M87\* Consistency Report (V36 Mass-Scaling Test)

**Date:** 2026-12-28  
**Core V36 ratio (`80-dps`):** `L* = ℓ/μ = 2.712474425435331`, `b_crit/μ = 4.876964976475622` vs Schwarzschild `3√3 = 5.196152422707` (`δ_M1_crit = −0.06142765`).

## 1. Exact Numbers Comparison

| Object / Independent Prior | `M` (`M☉`) | `D` | `μ = GM/c²` (m) | `ℓ` required if on crit. branch (m) | `θ_g` (µas) | Schw. shadow `2·3√3·θ_g` (µas) | M1 crit. shadow `2·b_crit·θ_g` (µas) | Observed EHT |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Sgr A\* (VLTI 2022)** (`10.1051/0004-6361/202142465`) | `4.297e6 ± 0.012e6` | `8277 ± 9 pc` | `6.345e9` | **`1.721e10`** | `5.1243` | `53.254` | `49.982` | `δ = -0.08 ± 0.09` (`51.8 ± 2.3 µas` ring) |
| **Sgr A\* (Keck 2019)** (`10.1126/science.aav8137`) | `3.964e6` | `7935 pc` | `5.853e9` | **`1.588e10`** | `4.9310` | `51.244` | `48.096` | `δ = -0.04 (+0.09/-0.10)` |
| **M87\* (Gebhardt 2011 dyn.)** (`10.1088/0004-637X/729/2/119`) | `6.6e9 ± 0.4e9` | `16.8 Mpc` | `9.746e12` | **`2.644e13`** | `3.8777` | `40.299` | `37.823` | `42 ± 3 µas` bright ring |
| **M87\* (EHT 2019 Paper I)** (*circular mass prior!*) | `6.5e9 ± 0.7e9` | `16.8 Mpc` | `9.598e12` | **`2.603e13`** | `3.8190` | `39.688` | `37.250` | `42 ± 3 µas` bright ring |

## 2. Two Key Findings

1. **Mass-ratio obstruction to fixed universal `ℓ_0` (`H1`):**
   - `M87* (Gebhardt 2011) / Sgr A* (VLTI 2022)` = **`1,535.96×`** (Paper I: `1,512.68×`).
   - Therefore a single constant `ℓ_0` **cannot** place both Sgr A\* and M87\* on the V33–V35 critical vacuum branch simultaneously.
2. **Conditional shadow test under `H2` (`ℓ(M) = L* · μ(M)`, *un-derived extra hypothesis!*):**
   - **Sgr A\*:** `δ_M1_crit = −0.0614` lies within `+0.206σ` (VLTI) and `−0.226σ` (Keck), while Schwarzschild (`δ = 0`) is `+0.889σ` / `+0.421σ` and **Kerr GR covers `δ ∈ [−0.08, 0]`**! Statistically indistinguishable (`sign_p = 0.25`).
   - **M87\* (independent Gebhardt 2011 mass):** Observed ring (`42 ± 3 µas`) divided by predicted shadow yields required GRMHD emission-ring offset factor `α_ring = 42 / d_shadow`:
     - Schwarzschild GR: `α_ring = 1.0422`
     - M1 critical branch: `α_ring = 1.1104`
     - Both sit inside typical GRMHD ring-factor expectations (~`1.0–1.15`), **but** full SSZ GRMHD radiative transfer is absent, and `H2` (`ℓ ∝ M`) is NOT derived from first principles!

## 3. Conclusion
Sgr A\* and M87\* do **not** falsify SSZ M1 under `H2`, **nor** do they validate it (zero statistical preference over Kerr GR, and `H1` fixed-`ℓ` cannot accommodate both on the critical branch). Resolving `V36` (`MASS_SCALING_DERIVATION.md`) is required before EHT can serve as a clean non-conditional test.
