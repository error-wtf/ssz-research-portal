# SSZ V57 — Relational Two-Body Dynamics, 3PN/4PM & PSR J0737-3039A/B

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** SymPy symbolic verification, 50/60-dps `mpmath` quadrature, and Lean 4.35.0-rc4 formalization (`zero sorry`, standard axioms only).  
**Status:** `PARTIALLY_SOLVED` / `OPEN` (`zero_c_nu_fitting = true`; full comparable-mass `c_ν` requires the still-`OPEN` covariant V56 action).

## Verified Key Numbers (`numerical/V57_TWOBODY_RESULTS.json`)
- **GR 2PN ADM & DS88 (`PSR J0737-3039A/B`, Kramer+2021):**
  - `omdot_1PN = 16.89937128 deg/yr`
  - `omdot_2PN (GR, e_t) = 0.00044017 deg/yr` (`fO = 0.00043920`)
  - `omdot_2PN (GR, ν=0) = 0.00048361 deg/yr` (`ν`-shift `= -4.344e-5 deg/yr`)
  - `omdot_LT (I_A = 1.30) = -0.00048968 deg/yr`
  - Total vs observed: `16.89932177` vs `16.899323(13)` (`+0.094 σ`).
- **V52 eccentricity reconciliation:** areal `e_R` gives `13/2 - 7/4 e_R²` vs DD time `e_t` giving `13/2 + 17/4 e_t²`, while `Δf₂(e) = +1/3 + e²/12` is identical in both!
- **M1 minus GR 2PN & 3PN (`PSR J0737-3039A/B`):**
  - `2PN test-mass`: `+2.472359e-5 deg/yr` (`1.90 σ_stat`)
  - `2PN static γ=δ 2-body (c_ν = -1/4)`: `+2.318318e-5 deg/yr`
  - `3PN test-mass`: `+1.634526e-9 deg/yr` (`1.26e-4 σ_stat`)
  - `LT span AP4→MPA1`: `1.506693e-4 deg/yr` (**`6.09×` M1–GR signal**; `I_A` precision needed: **`5.05%`**).
- **Exact 4PM null (`v = 1`) scattering deltas (`M1 − GR`):** `Δχ₁ = 0`, `Δχ₂ = π/4`, `Δχ₃ = 16/3`, `Δχ₄ = 631π/64`.
- **DEF (1992) phantom-scalar 3-case no-go & exact 1PN `k_1PN = 1 + (2/3)γ̄ - (1/3)β̄₁₂` (zero `ν` dependence after including `z³` radial-action term!).**
- **2PN `c_ν` formula:** `c_ν = -5 c_{p²} - c_{p_r²} - 3 c_{q³}`; remaining `(c_{p²}, c_{p_r²}, c_{q³})` require the covariant V56 action.
