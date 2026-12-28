# SSZ V56–V60 + V61–V70 + PTATG IX–X — Master Research Report

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** SymPy / NumPy / SciPy / `mpmath` symbolic & numerical verification, Lean 4.35.0-rc4 formalization, and dual-Nanoda replay (assistance only; zero target-value fitting; zero fake closures).  
**Date:** 2026-12-28  
**PDF Policy:** Zero `.pdf` files included anywhere in this bundle or portal directory.

## Formal Verification Receipt (Dual Nanoda)
- **Modules:** `36` Lean 4.35.0-rc4 modules compiled with `-DwarningAsError=true` (`leanchecker` `36/36` PASS)
- **Theorems:** `98` unique theorems verified identically by **two** independent `nanoda_bin` binaries
- **Axiom Allowlist:** `["Classical.choice", "Quot.sound", "propext"]` (0 `sorry`, 0 `admit`, 0 custom `axiom` in code)
- **Export SHA-256:** `463200c87b84b85e4c55f985e48b04f339bce374c0dc06fc50c88865e1718d09`
- **Dual-Nanoda Stdout SHA-256 (identical):** `4c1c7dbb0e1070f35bc1ab4e03dd5b0899d523f8916c2c2a0a898fa92423e0da`

## Honest Per-Frontier Status
| Track | Status | Headline Verified Result | Open Obligation |
| --- | --- | --- | --- |
| **V56 — Covariant Action** | `PARTIALLY_OBSTRUCTED / OPEN` | Effective NEC ≠ ghost separated; DBI causal (`0<c²<1`) but opposite `X²` sign vs V33 (`c_r²∈(1,3)`); khronometric BBN `s₀²=-1/3`; 7 counterexamples cataloged | Unified background-independent covariant action for M1 + V43 + V44 + V46 + V47 |
| **V57 — Two-Body & 3PN/4PM** | `PARTIALLY_SOLVED / OPEN` | Exact DS88 `+0.094σ` PSR J0737 match; DEF 3-case phantom no-go; `Δf₂=1/3+e²/12`; `Δχ₄(v=1)=631π/64`; LT EOS span `6.09×` M1–GR | Covariant determination of `(c_{p²}, c_{p_r²}, c_{q³})` & `I_A < 5.05%` |
| **V58 — Universal Scale & H₄** | `PARTIALLY_OBSTRUCTED / OPEN` | `T⁽⁴⁾` isotropy disproved (`‖D⁽⁴⁾‖_F²=128/135`); `Λ₋=|k|²-(h²/20)|k|⁴+(h²/18)H₄`; `K⁻¹/⁴` violates `β_PPN` by `+0.9197`; tidal overlap no-go | Local covariant non-singular dynamical scale yielding `L*=2.7124744` |
| **V59 — Raw-Data Forward** | `PARTIALLY_SOLVED / OPEN` | **V54 Erratum:** Zenodo `6515984` = maize genetics (NOT EHT!); NICER elongated+Doppler `C/dof=1.88` (`ΔC=-0.43`); GW150914 Tukey fix `ρ_net=23.483`; Merkle `3b451e94…68061` | Official EHT visibilities, NICER RMF/ARF/atmo, IMR GW waveform |
| **V60 & PTATG IX–X** | `STANDALONE_RH_OPEN` | Exact `C_L¹=32/(π²ln(5/4))`; RKHS No-Go; GCD coprime reduction `rel_err=1.26×10⁻¹⁴`; Plancherel `rel_err=2.30×10⁻⁶`; `ε>½` closed | Unconditional `sup_N O_{ε,N} < ∞` for `0<ε<½` (strictly separate from hybrid RH `55e7c15`) |
| **V61–V70 Relational Core** | `ALGEBRAIC_CORE / OPEN` | `H₄ᵀηH₄=I₄-½11ᵀ`; pair-null Lorentz selection; quarter-phase return; U(1) Bianchi; throat `R(μ)=eμ`; Wilson trace invariance | Full dynamical/quantum unification & continuum limit |
