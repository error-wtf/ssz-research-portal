# Empirical Reconstruction Report — Generations 1, 2, and 3

**Audit date:** 2026-12-28  
**Human authors of documented SSZ research:** Carmen Casu & Lino Casu (AI systems used as research/verification assistance only)  
**Core principle:** No parameter fitting to targets, no suppression of errors, no deletion of historical artifacts, strict separation of three empirical generations.

---

## 1. Summary Across Three Result Generations

| Generation | Dataset & Method | Headline Result | Status Class |
|---|---|---|---|
| **Gen 1 — Historical Replay** | `Segmented-Spacetime-Mass-Projection-Unified-Results` (`b9c4a22`, `real_data_emission_lines_clean.csv`, `final_validation_findings.py`) | `66/67` (98.5%), `46/47` (97.9%), `110/111` (99.1%) | `CONTAMINATED` / `HISTORICAL` |
| **Gen 2 — Corrected Historical Replay** | Restoring 516 cells corrupted by `37075636` & removing leaked `z_geom_hint` (`~0.620 × z_obs`) | **`0/67` (0.0%)**, **`0/47` (0.0%)**, **`0` valid wins in `110/111`** | `CONTAMINATED` (not redeemable without new real raw observations) |
| **Gen 3 — Anti-Circular Blind Literature Comparison** | Peer-reviewed primary literature (`ORIGINAL_OBSERVATION_MANIFEST.json`, `k = 0` fitted params, OS-isolated subprocess producers, SHA-256 hash-committed predictions) | `n = 8` non-conditional: **GR `χ² = 3.74`**, **SSZ M1 `χ² = 3.74`** (indistinguishable, `sign_p = 1.0`), **SSZ Historical `β=5/2` `χ² = 1.479 × 10⁹`** (`+38,462σ` on Mercury → falsified!). `incl_cond n = 10` (+2 EHT Sgr A\* priors, V36-conditional): GR `χ² = 4.707`, M1 critical branch `χ² = 3.833` (`sign_p = 0.25`, non-significant) | `REFERENCE_COMPATIBLE` (M1 weak-field) / `FALSIFIED_WITHIN_SCOPE` (Hist `β=5/2`) / `DATASET_CONDITIONAL` (EHT V34–V36) |

---

## 2. Why Generations 1 and 2 Cannot Validate SSZ Empirically

1. **Operator-precedence corruption (`37075636`, `fix_scientific_errors.py:73`):** `A & B == False` parsed as `(A & B) == False`, overwriting `173/177` rows (`672` cells). In `HEAD (a1a7545)`, `129/143` surviving original rows (`516` cells) remain corrupted with S2's orbital elements (`a_m = 1.45112e14 m`, `e = 0.884`, `P_year = 16.05`, `category = 'S-star orbital'`), including `S1`, `S8`, `3C279`, `3C273`, `PKS 1510-089`, `GW150914`, `PSR_B1913+16`, `Vega`–`Aldebaran`, `M87*_jet`, and `TON_618`.
2. **Naive deletion bug (`a45ce0c`, `remove_synthetic_data.py`):** Substring matching deleted `S2_SgrA*` (`'synthetic'` in description) and `PSR_J1748-2446ad` (`'test'` inside `'Fastest'`).
3. **`z_geom_hint` target leakage (4 distinct origins):**
   - Rows 0–8 of `b9c4a22` (all deleted in `a45ce0c`): genuine GR Schwarzschild pericenter redshift (`zh/z_gr_p ∈ [0.99859, 1.00005]`).
   - Rows 9–55 + 66 (47/47 of `_clean.csv`): median `zh/z_obs = 0.620253` (`38/47` within 0.2% of **`0.62`**, only `2/47` within 0.2% of `1/φ = 0.618034`, `0/47` within 0.01% of `1/φ`). `S12` and `S33` share identical dummy `z = 0.0003456789012345` yet differ in `zh` (`0.0002145` vs `0.0002144`). **22/47** rows contain keyboard-sequence dummy redshifts.
   - Rows 56–65 (`Vega`–`Aldebaran`): hardcoded `0.0`.
   - 284 NED continuum rows: 278 `M87` rows placed at `r_emit = 1.2e13 m = 0.6251 r_s` (**inside the event horizon**) with Newtonian `GM/(r c²) = 0.799863`.
4. **Forced default emission radius `r_emit = 3 r_s`:** Matches `segspace_kappa_sweep.py:4,38` (`--kappas 2.5,3,4,6`), imposing `z_gr = 0.22474487` uniformly on S-stars at 1000+ AU, pulsars, and main-sequence stars.
5. **Empirical fit parameters:** `A = 98.01`, `α = 2.7177e4`, `B = 1.96` trace to `segmented_mass.py:58` (`# Fit-Parameter aus dem Paper`); `process_eso_fits_to_csv.py:103-104` multiplied `M_kg` directly by `1.96` instead of `+1.96%`.
6. **Composite `110/111`:** Hardcoded sum in `final_validation_findings.py:39-70` combining `46/47` with `64/64` (a crash-free loop count `"Processed: 64/64 stellar systems / Failed: 0"` in `segmented-energy/full_output.md`, NOT a statistical test against GR; overlaps 3–5 objects).

---

## 3. Generation 3 — Redshift Separation & Emission Radii (Phases 5–6)

All Generation 3 evaluations enforce the invariant frequency transfer equation:

$$1 + z = \frac{(-k_\mu u^\mu)_{\mathrm{emit}}}{(-k_\mu u^\mu)_{\mathrm{obs}}}$$

and explicitly separate:
- Local static gravitational redshift (`SOLAR_GRS_HARPS_LFC_2020`, `GALILEO_ECCENTRIC_REDSHIFT_2018`, `SIRIUS_B_HST_STIS_2018`).
- Combined gravitational + transverse Doppler 1PN shift (`S2_PERICENTER_REDSHIFT_GRAVITY_2018`, `S2_PERICENTER_REDSHIFT_KECK_2019` — cluster-dependent on star S2, jointly fit with `M_BH`).
- Orbital 1PN precession / PPN `β` (`S2_SCHWARZSCHILD_PRECESSION_GRAVITY_2020`, `MERCURY_MESSENGER_PPN_BETA_2017`).
- Shapiro delay / PPN `γ` (`CASSINI_SHAPIRO_GAMMA_2003`).
- Critical photon-capture impact parameter (`EHT_SGRA_SHADOW_DELTA_{VLTI,KECK}_2022`, conditional on V36 critical branch `M_*`; `EHT_M87_SHADOW_DIAMETER_2019`, excluded from headline due to circular Paper I GR mass prior).
- **Quarantined cosmological redshifts:** `3C 273` (`z ≈ 0.1583`), `3C 279` (`z ≈ 0.5362`), `PKS 1510-089` (`z ≈ 0.360`) — strictly excluded from local gravitational tests.
- **Pending forward-model archive datasets:** `PSR J0030+0451`, `PSR J0740+6620`, `MAXI J1820+070` (NICER/XMM), and epoch-by-epoch `S1`/`S8` (Gillessen 2017) — raw event/epoch tables and SSZ ray-tracing/EOS forward models required.

Coordinate consistency check (**Phase 6**): Comparing isotropic `A_M1(u) = 1 - 2u + 2u² - (4/3)u³` directly against areal `A_Schw(w) = 1 - 2w` produces a spurious `21 m/s` coordinate-mixing offset at Sirius B (`w ≈ 2.67 × 10⁻⁴`). Converting via `w = u / √B_M1(u)` (`B_M1 = 1 + 2u + 2u² + ...`) yields exact areal expansion `A_M1(w) = 1 - 2w - (1/3)w³ + O(w⁴)`, matching Schwarzschild through `O(w²)` (`80.0226 km/s` for both vs observed `80.65 ± 0.77 km/s`). Note Sirius B radius sensitivity: `0.008098 R_☉` gives `80.023 km/s` (`z = -0.815`), whereas older Holberg `0.0084 R_☉` gives `77.145 km/s` (`-3.51 km/s` below observed).

---

## 4. Exact Generation 3 Scores (`SSZ_GR_BLIND_COMPARISON.json`)

| Observation | Observed ± σ | GR | SSZ M1 (V32–V36) | SSZ Hist (`β=5/2`) |
|---|---|---|---|---|
| `SOLAR_GRS_HARPS_LFC_2020` (m/s) | `638 ± 6` | `633.145` (`-0.809σ`) | `633.145` (`-0.809σ`) | `633.141` (`-0.810σ`) |
| `GALILEO_ECCENTRIC_REDSHIFT_2018` (`α`) | `1.9e-6 ± 2.48e-5` | `0` (`-0.077σ`) | `0` (`-0.077σ`) | `0` (`-0.077σ`) |
| `SIRIUS_B_HST_STIS_2018` (km/s) | `80.65 ± 0.77` | `80.0226` (`-0.815σ`) | `80.0226` (`-0.815σ`) | `79.9692` (`-0.884σ`) |
| `S2_PERICENTER_REDSHIFT_GRAVITY_2018` (`f`) | `0.90 ± 0.175` | `1.0` (`+0.572σ`) | `1.0` (`+0.572σ`) | `0.999747` (`+0.570σ`) |
| `S2_PERICENTER_REDSHIFT_KECK_2019` (`Υ`) | `0.88 ± 0.17` | `1.0` (`+0.706σ`) | `1.0` (`+0.706σ`) | `0.999755` (`+0.704σ`) |
| `S2_SCHWARZSCHILD_PRECESSION_GRAVITY_2020` (`f_SP`) | `1.10 ± 0.19` | `1.0` (`-0.526σ`) | `1.0` (`-0.526σ`) | **`0.5` (`-3.158σ`)** |
| `MERCURY_MESSENGER_PPN_BETA_2017` (`β-1`) | `-2.7e-5 ± 3.9e-5` | `0` (`+0.692σ`) | `0` (`+0.692σ`) | **`1.5` (`+38,462σ`)** |
| `CASSINI_SHAPIRO_GAMMA_2003` (`γ-1`) | `2.1e-5 ± 2.3e-5` | `0` (`-0.913σ`) | `0` (`-0.913σ`) | `0` (`-0.913σ`) |
| `EHT_SGRA_SHADOW_DELTA_VLTI_2022` (`δ`, *cond.*) | `-0.08 ± 0.09` | `0` (`+0.889σ`) | `-0.061428` (`+0.206σ`) | *not modeled* |
| `EHT_SGRA_SHADOW_DELTA_KECK_2022` (`δ`, *cond.*) | `-0.04 ± 0.095` | `0` (`+0.421σ`) | `-0.061428` (`-0.226σ`) | *not modeled* |
| `EHT_M87_SHADOW_DIAMETER_2019` (µas, *excl.*) | `42 ± 3` | `39.688` (`-0.771σ`) | `37.250` (`-1.583σ`) | *not modeled* |

**Key interpretation:** Weak-field `n = 8` tests **cannot distinguish SSZ M1 from GR** (both `χ² = 3.74`; the `1` nominal `wins_a` on Sirius B in `pairwise_comparisons` reflects an unobservable `O(w³)` numerical difference `~10⁻⁷ km/s`, `sign_p = 1.0`, NOT an empirical win). The historical areal metric (`β = 5/2`) is decisively falsified by Mercury MESSENGER and disfavored by S2 precession. The V34 critical-branch shadow shift (`δ = -0.061428`) lies within `0.23σ` of both EHT Sgr A\* priors (`sign_p = 0.25`, non-significant) **only under the unextended V36 critical-mass restriction `ℓ/μ ≈ 2.712474425`**, and GR Kerr spin itself covers `δ ∈ [-0.08, 0]`.

**Anti-circularity verification:** `ANTI_CIRCULARITY_CERTIFICATE.json` passes `10/10` isolated checks (AST leakage scan, hidden-target subprocess run, target permutation, target deletion, target replacement, input mutation, synthetic injection recovery labeled `SYNTHETIC_CONTROL`, cosmological negative control, independent 60-dps `mpmath` re-solve, and SHA-256 hash-commitment match). Note: raw FITS/UVFITS/X-ray event files remain on ESO/MAST/HEASARC/EHT archives and are not locally reduced here.
