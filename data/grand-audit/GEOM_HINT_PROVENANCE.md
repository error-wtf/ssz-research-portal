# `z_geom_hint`, Constants, and `r_emit = 3*r_s` — Complete Provenance & Target-Leakage Audit

**Audit scope:** `Segmented-Spacetime-Mass-Projection-Unified-Results` (full git history via `/mnt/Volume/github/Segmented-Spacetime-Mass-Projection-Unified-Results` @ `b68ee72`, 601 commits; `HEAD` @ `a1a7545`, confirmed byte-normalized identical on `real_data_full.csv`), `/mnt/Volume/Linos-Scripte/Segmented-Spacetime-Mass-Projection-Unified-Results/`, `/mnt/Volume/*.py`, `/mnt/Volume/github/segmented-energy/`, and `/mnt/Volume/github/ssz-all-tests/`.

**Bottom-line verdict:** **CONFIRMED SEVERE TARGET LEAKAGE, DUMMY DATA, AND BASELINE SABOTAGE.** Both headline redshift results — **66/67 (98.5%, p = 9.22×10⁻¹⁹)** and **46/47 (97.9%, p = 6.82×10⁻¹³)** — depend **100%** on `z_geom_hint` being fed verbatim into the SEG prediction while classical GR is evaluated at a globally hardcoded bogus radius `r_emit_m = 3 * r_s` (`z_gr = 0.224745`). Removing `z_geom_hint` collapses **both** results to **0/67 (0.0%)** and **0/47 (0.0%)**.

---

## 1. Is `z_geom_hint` equal to `z_obs / φ`? — Empirical Finding

**No — it is even more revealing.** Across the datasets, `z_geom_hint` has **four distinct, verifiable origins**, none of which is a derived `1/φ` formula from SSZ theory:

| Origin | Rows (`b9c4a22`, 127 rows) | Rows (`HEAD a1a7545`, 427 rows) | Rows (`real_data_emission_lines_clean.csv`, 47 rows) | True Generating Mechanism | Evidence |
|---|---:|---:|---:|---|---|
| **1. Exact GR pericenter redshift** | 9 (rows 0–8: `S2_SgrA*`, `S29`, `S38`, `S62`, `S4711..S4715`) | 0 (all 9 deleted in `a45ce0c`!) | 0 | $z_{\text{GR}}(r_p) = (1 - r_s/r_p)^{-1/2} - 1$ at $r_p = a(1-e)$ | `z_geom_hint / z_gr_p` $\in [0.99859, 1.00005]$ for all 9 rows (e.g., `S62`: `0.0023966` vs `0.0023965892`, ratio `1.00000`; `S4714`: `0.0033779` vs `0.0033779200`, ratio `0.99999`). |
| **2. Direct target leakage `≈ 0.620 × z_obs`** | 48 (rows 9–55 + row 66 `EHT_M87`) | 48 | **47 / 47 (100%)** | Hand-typed / LLM-generated $\approx 0.620 \cdot z_{\text{obs}}$ (NOT $1/\varphi = 0.618034$) | On the 47 clean rows: median ratio `0.620253`, mean `0.619854`. **38/47 within 0.2% of `0.62` vs only 2/47 within 0.2% of `1/φ` (0/47 within 0.01% of `1/φ`).** Fails $z_{\text{GR}}(r_p)$ by factors up to $9.32\times 10^6$ (`Cyg_X-1`). |
| **3. Hardcoded zero** | 10 (rows 56–65: `Vega`–`Aldebaran`) | 10 | 0 | Hardcoded `0.0` / `-0.0` | Beats GR evaluated at bogus $r_{\text{emit}} = 3 r_s$ (`z_gr = 0.224745`, i.e., 1.1–166 km radius for main-sequence stars and red supergiants!). |
| **4. Newtonian `GM/(r c²)` continuum (`8ce7b98`)** | 0 | 284 (278 `M87` + 6 `Sgr A*`) | 0 | `scripts/data_generators/calculate_z_geom_for_continuum.py` | **M87 (278 rows):** $M = 6.5\times10^9 M_\odot$, $r_{\text{emit}} = 1.2\times10^{13}\,\text{m} = 0.6251\,r_s$ (**INSIDE the Schwarzschild event horizon** $r_s = 1.920\times10^{13}\,\text{m}$!), yet Newtonian $GM/(rc^2) = 0.799863$ was written into `z_geom_hint`. **Sgr A\* (6 rows):** $r/r_s = 3.1004$, $z=0.0$, $z_{\text{geom}} = 0.161268$. |
| **5. Missing (`NaN`)** | 60 (rows 67–126) | 85 | 0 | Unpopulated | Pipeline falls back to `Δ(M)` formula. |

### Proof that Origin 2 is `~0.620 × z_obs` (manual/LLM-generated), NOT `1/φ`

- `S12_SgrA*` and `S33_SgrA*` share the **exact same keyboard-sequence dummy redshift** `z = 0.0003456789012345`, yet have **different** `z_geom_hint` values (`0.0002145` vs `0.0002144`). No deterministic Python formula `f(z)` can produce two different outputs from the exact same input.
- `GRS_1915+105`: `z = 0.300`, `z_geom_hint = 0.186` (`0.300 × 0.62 = 0.186` exactly; `0.300 / φ = 0.18541`, which would round to `0.185`).
- `G2_SgrA*`: `z = 0.01234`, `z_geom_hint = 0.007654` (`0.01234 × 0.62026 = 0.007654`; literal digit sequences `1234` and `7654`).
- `G1_SgrA*`: `z = 0.00876`, `z_geom_hint = 0.005432` (literal digit sequences `876` and `5432`).
- Why `~0.620`? Because rows 1–8 (`S29..S4715`) had genuine pericenter $z_{\text{GR}}(r_p) / z_{\text{tot}}(r_p) \approx 0.60\text{–}0.627$! Whoever generated rows 9–55 and 66 mimicked that ratio as $\approx 0.62 \cdot z_{\text{obs}}$ rounded to 3–4 significant digits.
- **22 of the 47 rows** in `data/real_data_emission_lines_clean.csv` contain explicit keyboard-sequence dummy redshifts (`0.000234123456789`, `0.0001987654321098`, `0.0003456789012345`, `0.0004567890123456`, `9.87654321098e-05`, etc.).
- Even `summary_full_pipeline_enriched.json` records `"med": {"seg": 0.00013127890123455202}`, which literally embeds the keyboard sequence **`789012345`** (`0.0003456789012345 − 0.0002144`).

Full per-row verification is written to [GEOM_HINT_REPRODUCTION.csv](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/GEOM_HINT_REPRODUCTION.csv) (also cross-checked across `b9c4a22`, `HEAD`, `emission_lines`, `emission_lines_clean`, `emission_lines_best`, and `real_data_continuum`).

---

## 2. Earliest File Origin & Git Timeline

- **2025-09-25** (`/mnt/Volume/Linos-Scripte/Segmented-Spacetime-Mass-Projection-Unified-Results/real_data_full.csv`, 67 rows): Already contains `z_geom_hint` (Origins 1–3), `r_emit_m = 3 * r_s` (`38071497974.22413` for Sgr A*), `N0 = 1.0000000028`, and all 22 keyboard-sequence dummy S-star redshifts. Also present is an unused 10,000-row `real_data_full_filled.csv` containing real ESO Archive URLs (`ivo://eso.org/ID?...`) where every row has `z = 0.0`, `ratio = 1.0`, `r_emit_m = 1.496e11` (1 AU).
- **Initial commit `b9c4a22`** (`real_data_full.csv`, 127 rows): Rows 0–66 match the 2025-09-25 file; rows 67–126 have `z_geom_hint = NaN`.
- **Commit `a45ce0c`** (2025-10-19): `remove_synthetic_data.py` strips 34 rows (177 → 143) using naive substring matching on `['synthetic', 'placeholder', 'template', 'dummy', 'test', 'mock', 'fake']`, accidentally deleting **both** `S2_SgrA*` (substring `'synthetic'` in description) and `PSR_J1748-2446ad` (substring `'test'` in `'Fastest'`!). All 9 Origin-1 rows disappear; all 48 Origin-2 rows survive.
- **Commit `2ca9129`**: Appends 284 NED continuum rows (278 M87 + 6 Sgr A*), expanding 143 → 427 rows.
- **Commit `8ce7b98`**: Runs `scripts/data_generators/calculate_z_geom_for_continuum.py`, populating `z_geom_hint = GM/(r*c^2)` for the 284 NED rows (putting M87 at `r = 0.6251 * r_s`, inside the horizon!).

---

## 3. Code-Level Target Leakage

| File & Lines | Mechanism | Severity |
|---|---|---|
| `perfect_paired_test.py:199-203, 245, 338-346` | Sets `z_grav_corrected = z_geom_hint` verbatim, then `(1 + z_geom_hint)*(1 + z_sr) - 1`. Compares against GR evaluated at bogus `r_emit_m = 3*r_s` (`z_gr = 0.224745`). | CRITICAL |
| `find_failing_object.py:58-63` | Sets `z_seg = z_geom_hint` directly (ignoring even `z_sr`) vs `z_gr = 0.224745`. | CRITICAL |
| `scripts/tests/test_horizon_hawking_predictions.py:147-153, 172-176` | Fallback 1 sets `z_grav = z_obs*0.85`, `z_SR = z_obs*0.15`, `z_geom_hint = z_seg`. Fallback 2 sets `z_grav = z_obs*0.9`, `z_SR = z_obs*0.1`, `z_geom_hint = z_obs*0.5`. Duplicated 4× in `ssz-all-tests/aggregated/Unified-Results/`. | CRITICAL |
| `scripts/process_eso_fits_to_csv.py:99-109, 165` | Writes `seg_prediction(...)` into `z_geom_hint` AND multiplies `M_kg` directly by `delta_M` (treating percentage offset `1.96%` as a `1.96×` mass multiplier!). | HIGH |
| `segspace_enhanced_test.py`, `segspace_all_in_one*.py`, `segspace_final_test.py` | Hybrid/hint modes plug CSV column `z_geom_hint` verbatim into `z_seg`. | CRITICAL |

---

## 4. Why `r_emit_m = 3 * r_s` Everywhere?

- Script responsible: **`segspace_kappa_sweep.py:4, 38`** (`--kappas 2.5,3,4,6`, `r["r_emit_m"] = f"{K*rs}"`), also mirrored in `scripts/data_generators/generate_thermal_spectrum.py:147` (`r_emit = 3 * r_s`).
- Exact 16-digit verification against `G = 6.67430e-11`, `c = 299792458.0`, `M_sun = 1.98847e30`:
  - `Sgr A*` (`4.297e6 M_sun`): `3 * r_s = 38071497974.224121` (CSV: `38071497974.22413`)
  - `3C279` (`8.4e8 M_sun`): `3 * r_s = 7442415242808.5332` (CSV: `7442415242808.535`)
  - `PKS_1510-089` (`3.2e8 M_sun`): `3 * r_s = 2835205806784.2031` (exact)
  - `PSR_B1913+16` (`1.4 M_sun`): `3 * r_s = 12404.025404680888` (exact)
  - `Vega` (`2.1 M_sun`): `3 * r_s = 18606.038107021333` (exact — putting a main-sequence A0V star at 18.6 km!)
- Physically, $r_{\text{ISCO}} = 3 r_s = 6GM/c^2$ applies only to Schwarzschild BH accretion disks, NOT to S-stars at ~1000 AU, pulsars, or main-sequence/supergiant stars (`Proxima Cen` at 1.09 km, `Betelgeuse` at 102.8 km). For every single row in `real_data_emission_lines_clean.csv` (47/47), this hardcodes the GR baseline to $z_{\text{GR}} = (1 - 1/3)^{-1/2} - 1 = 0.22474487$.
- **`r_s` vs `μ` (`r_s = 2μ`) cross-repo check:** Out of 1,660 Python files across 18 SSZ repos, 3 hits define `r_g = 2*G*M/c**2` (`calibration_2pn.py:47` in unified-results, `ssz-metric-pure/src/ssz_metric_pure/calibration_2pn.py:53`, `ssz-metric-pure/src/ssz_metric_pure/ssz_vs_gr_comparison.py:51`). In all three, `r_g` is simply nonstandard naming for the Schwarzschild radius $r_s$ (metric uses $1 - r_g/r$ and `calibration_2pn.py` uses $U = GM/(rc^2)$ correctly), so there is **naming confusion**, not a factor-2 math error in those three functions. Separately, `fill_missing_columns.py:54` defines `n_round = (r_emit_m / r_s)**(1/PHI)` whereas `generate_thermal_spectrum.py:151`, `import_real_observations.py:63`, and `update_synthetic_orbits.py:140` define `n_round = log(r_emit / r_s) / log(phi)` — two mutually incompatible definitions of `n_round`.

---

## 5. Constant Provenance Summary

Full structured ledger: [CONSTANT_PROVENANCE_LEDGER.json](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/CONSTANT_PROVENANCE_LEDGER.json).

| Constant | Value | Earliest Source | Classification | Key Issue |
|---|---|---|---|---|
| `A` | `98.01` | `Linos-Scripte/.../segmented_mass.py:58` (`# Fit-Parameter aus dem Paper`) | `empirically_calibrated` | Later rebranded in `perfect_paired_test.py:61` as "NOT arbitrary fitting!"; `98.01 = 9.9²`. |
| `α` (`ALPHA`) | `2.7177e4` (`27176.81`) `[1/m]` | `segmented_mass.py:58` (`# Fit-Parameter aus dem Paper`) | `empirically_calibrated` | $1/\alpha \approx 36.8\,\mu\text{m}$ ($M \sim 2.5\times10^{22}$ kg); `exp(-α r_s)` underflows to `0.0` for every star/BH. |
| `B` | `1.96` | `segmented_mass.py:58` (`# Fit-Parameter aus dem Paper`) | `empirically_calibrated` | `1.96 = 1.4²`. Used as `+1.96%` in `perfect_paired_test.py`, but erroneously as a `1.96×` mass multiplier in `process_eso_fits_to_csv.py:103-104`. |
| `φ` | `(1+√5)/2 ≈ 1.618034` | Mathematical constant | `conventional` | Postulated without derivation; CSV `z_geom_hint/z_obs` is `~0.620`, NOT `1/φ = 0.618034`. |
| `φ/2` | `0.809017` | `PHI_FUNDAMENTAL_GEOMETRY.md`, `perfect_paired_test.py:144-146` | `unexplained` | Bug at `perfect_paired_test.py:145`: tests `abs(x - phi_half_boundary * 2) < 0.5` with comment `# Near φ/2 ≈ 1.618 r_s`. |
| `1/φ` vs `0.620` | `0.618034` vs `0.620253` (median) | `real_data_full.csv` (2025-09-25) | `unexplained` | 38/47 within 0.2% of `0.62`; 2/47 within 0.2% of `1/φ`. |
| `r_emit / r_s` | `3.0` | `segspace_kappa_sweep.py:4, 38` | `conventional` | Schwarzschild ISCO misapplied to non-accretion objects. |
| `N0` | `1.0000000028` | `carmen_qed_incompleteness_demo.py:61` | `unexplained` | Unexplained "Earth baseline" ($N_0 - 1 = 2.8\times10^{-9} \approx 4\,GM_\oplus/(R_\oplus c^2)$). |
| `0.15` | `0.15` | `perfect_paired_test.py:237` | `unexplained` | Ad-hoc equilibrium multiplier for `x < 2.0`. |
| `0.32, 0.98` | `E/E_rest = 1 + 0.32(r_s/R)^0.98` | `final_validation_findings.py:90` | `empirically_calibrated` | Hardcoded print literal; weak-field binding energy trivially scales as $(r_s/R)^1$. |

See also [TARGET_LEAKAGE_AUDIT.json](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/TARGET_LEAKAGE_AUDIT.json).
