# Phase 2 & 3 Forensics — Commit `37075636` Data Corruption & Historical Result Replay

**Primary repository audited:** `Segmented-Spacetime-Mass-Projection-Unified-Results`
- Full git history inspected via `/mnt/Volume/github/Segmented-Spacetime-Mass-Projection-Unified-Results` (`b68ee72`, 601 commits, `shallow=false`).
- Current `HEAD` inspected via `/mnt/Volume/ssz-audit-clones/Segmented-Spacetime-Mass-Projection-Unified-Results` (`a1a7545`). Verified byte-normalized identical on `real_data_full.csv` to `b68ee72`.
- Cross-repo static scan: **1,660 Python files** across **18 SSZ repositories** (`ssz-audit-clones/*` excluding `rh-*`/`Riemann*`, plus `github/ssz-all-tests` and `github/segmented-energy`).

---

## 1. Commit `37075636f3309cc53395022db6e70535935bd46b` — The Catastrophic Operator-Precedence Corruption

### Root Cause
In `complete_all_missing_data.py` (commit `575ae20`), `S2` was mistakenly given `a_m = 1.0235e15 m` (a ~7.05× unit error vs `970 AU = 1.45112e14 m` from GRAVITY 2018 Table 1). Commit `37075636` (2025-10-19 09:27:48 +0200) added `scripts/data_generators/fix_scientific_errors.py` to fix `S2` and strip unphysical binary orbital params from isolated millisecond pulsar `PSR_B1937+21`.

**Buggy code (`scripts/data_generators/fix_scientific_errors.py:73`):**
```python
s2_mask = df['source'].str.contains('S2', case=False, na=False) & df['source'].str.contains('S2[0-9]', case=False, na=False) == False
```
In Python, bitwise `&` binds **tighter** than `==`. Python parsed line 73 as:
```python
s2_mask = (df['source'].str.contains('S2', case=False, na=False) & df['source'].str.contains('S2[0-9]', case=False, na=False)) == False
```
This evaluated to **`True` for EVERY row whose `source` did NOT match `S2[0-9]`** — i.e., **173 out of 177 rows**! Only **4 rows** escaped (`S21 shorter period orbit`, `S23 long period orbit`, `S24 moderate eccentricity`, `S27 orbital parameters`).

Lines 83–85 then overwrote `a_m = 145112000000000.0`, `e = 0.884`, `P_year = 16.05`, and `category = 'S-star orbital'` across all 173 matched rows. Lines 123–129 (FIX 2) then ran on the 12 `PSR_B1937+21_synthetic` rows, setting `a_m`, `e`, `P_year` to `NaN` and `category` to `'millisecond pulsar (isolated)'`.

**Why self-verification missed it (`fix_scientific_errors.py:163-166`):**
The verification block used `~` instead of `== False` (`~df['source'].str.contains('S2[0-9]', ...)`) and inspected only `s2_data['a_m'].iloc[0]`, printing `[OK]` and `"SCIENTIFIC CORRECTNESS RESTORED"`.

### Exact Cell & Row Accounting (`37075636^` → `37075636` → `HEAD a1a7545`)

- `git:37075636^:real_data_full.csv` is byte-normalized **identical** to `real_data_full.backup_fix_20251019_092701.csv`.
- `git:37075636:real_data_full.csv` is byte-normalized **identical** to `real_data_full.backup_synthetic_20251019_093220.csv`.

| Category | Rows (`37075636^`, total 177) | Changed Cells in `37075636` | Rows Surviving in `HEAD` (`a1a7545`, total 427) | Changed Cells Still Corrupted in `HEAD` |
|---|---:|---:|---:|---:|
| **Corrupted non-S2 rows** (123 had real pre-values; 28 were NaN!) | 151 | 604 (`a_m`, `e`, `P_year`, `category`) | **129** (22 deleted in `a45ce0c`) | **516** (129 × 4) |
| **`PSR_B1937+21_synthetic`** (corrupted by FIX 1, wiped by FIX 2) | 12 | 48 (`a_m`, `e`, `P_year`, `category`) | 0 (deleted in `a45ce0c`) | 0 |
| **Exact `source == 'S2'`** (intended GRAVITY 2018 fix) | 10 | 20 (`a_m`, `e`; `P_year`/`category` unchanged) | 10 | 0 (kept intended fix) |
| **Escaped `S2[0-9]` rows** (`S21`, `S23`, `S24`, `S27`) | 4 | 0 | 4 | 0 |
| **NED continuum rows** (added in `2ca9129`) | 0 | 0 | 284 | 0 (no orbital cols) |
| **Total** | **177** | **672 changed cells across 173 rows** | **427** (139 show `S-star orbital` & `1.45112e14`) | **516 corrupted cells across 129 rows** |

Examples of corrupted objects STILL carrying S2's orbital parameters (`a_m = 1.45112e14 m`, `e = 0.884`, `P_year = 16.05`, `category = 'S-star orbital'`) in `HEAD (a1a7545)`:
- `S1_SgrA*`, `S8_SgrA*`, `S12_SgrA*`–`S19_SgrA*`, `S31_SgrA*`–`S53_SgrA*`
- `3C273_jet`, `3C279_jet`, `PKS_1510-089`, `BL_Lac`, `M87*_jet`, `EHT_M87`
- `PSR_B1913+16` (Hulse–Taylor binary!), `PSR_J0737-3039A/B` (double pulsar!), `PSR_J1141-6545`, `PSR_B1534+12`
- `Vega`, `Sirius_A`, `Proxima_Cen`, `Alpha_Cen_A`, `Betelgeuse`, `Rigel`, `Spica`, `Antares`, `Polaris`, `Aldebaran`
- `GW150914_remnant`, `GW190521_remnant`, `GW170817`, `Cyg_X-1`, `GRS_1915+105`, `V404_Cyg`, `A0620-00`, `TON_618_central`, `Phoenix_A_central`

*(Note: Row 0 `S2_SgrA*` in `37075636^` was overwritten from `a_m = 1.530889e14, e = 0.8843, P_year = 16.0518` to `1.45112e14, 0.884, 16.05` and then accidentally deleted in `a45ce0c` when `remove_synthetic_data.py` matched the substring `'synthetic'` in its description. `remove_synthetic_data.py` also accidentally deleted `PSR_J1748-2446ad` because `'Fastest'` contains the substring `'test'`!)*

Complete enumerations:
- [CORRUPTED_ROWS.csv](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/CORRUPTED_ROWS.csv) (672 rows: every cell changed in `37075636`).
- [RESTORATION_DIFF.csv](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/RESTORATION_DIFF.csv) (536 rows: 516 cells to restore from `37075636^` + 20 kept `S2` fix cells; 143/143 surviving original rows uniquely matched; no invented values).

---

## 2. Mask Precision & Regression Tests

Tested in [REGRESSION_TEST_REPORT.json](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/REGRESSION_TEST_REPORT.json):
- **Buggy mask** (`contains('S2') & contains('S2[0-9]') == False`): matches **173/177** rows in `37075636^`.
- **Fixed-regex mask** (`contains('S2') & ~contains('S2[0-9]')`): **STILL imprecise!**
  - On the **actual** `37075636^` CSV it matches **11 rows** instead of 10 — catching the free-text description `'S2: z measured (2018 pericenter ~200 km/s/c); others: synthetic pericenter GR×SR'` on row 0 (`S2_SgrA*`).
  - On synthetic edge cases it produces **false positives** for `S2-star`, `S2_alt`, `S2A`, `S2b`, `SS2`, `PSR_S2`, `S2 (pericenter)`, and `NGC 1277 S2`.
- **Exact-identifier mask** (`df['source'].str.strip().str.upper() == 'S2'`): matches **10/10** intended `S2` rows in `37075636^` and passes **100%** of synthetic edge cases.

---

## 3. Downstream Artifacts Affected

Full inventory in [AFFECTED_ARTIFACTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/AFFECTED_ARTIFACTS.json).

**10 corrupted CSVs in `unified-results` (`HEAD a1a7545`):**
1. `real_data_full.csv` (427 rows: 139 `S-star orbital` / `1.45112e14`)
2. `data/real_data_emission_lines.csv` (143 rows: 139 corrupted+S2)
3. `data/real_data_emission_lines_clean.csv` (47 rows: **43/47** corrupted!)
4. `data/real_data_emission_lines_best.csv` (26 rows: **22/26** corrupted!)
5. `data/real_data_full_typed.csv` (427 rows: 139)
6. `out/_enhanced_debug.csv` (427 rows: 139)
7. `out/phi_step_debug_full.csv` (427 rows: 139)
8. `out/phi_step_results.csv` (427 rows: 139)
9. `out/phi_step_top50.csv` (50 rows: 43)
10. `segspace_pi_bridge_out/segspace_pi_bridge_debug.csv` (427 rows: 139)

**`ssz-research-portal` hits (26 files across `/mnt/Volume/ssz-research-portal` and `/home/error/ssz-research-portal`):**
- Live site files citing `110/111` / `99.1%`, `46/47` / `97.9%`, `z_geom_hint`, and `real_data_emission_lines*`: `observations.html`, `data/formula-candidates.json`, plus `data/proof-atlas/evidence/.../before/observations.html`.
- Existing audit scripts/reports under `/home/error/ssz-research-portal/research-audit/`.

---

## 4. Cross-Repo Static Scan (1,660 Python Files, 18 SSZ Repos)

Saved to `/home/error/.gemini/antigravity/scratch/ssz-grand-audit/forensics/static_scan_report.json` (5 files had pre-existing `SyntaxError`s: `SSZ-Transport-Bridge/tools/b6_mpmath_evans_v1.py`, `ssz-full-metric/tests/test_{energy_conditions,metric_core,ppn}.py`, `unified-results/scripts/utils/summarize_results.py`).

| Check | Hits | Real Bugs vs False Positives |
|---|---:|---|
| Unparenthesized `&`/`\|` with comparison (`==`, `!=`, etc.) | **1** | **1 CONFIRMED BUG**: `Segmented-Spacetime-Mass-Projection-Unified-Results/scripts/data_generators/fix_scientific_errors.py:73`. 0 others across 1,655 parsed files. |
| Pandas chained assignment (`df[...][...] = ...`) | 3 | **3 FALSE POSITIVES**: list-of-dicts (`rows[-1]["u_vec"]`), nested dict (`calibration_data['objects'][name]`), 2D array (`stable_matrix[i][j]`). |
| `r_s` vs `μ` / `r_g` factor-2 naming | 3 | **3 naming confusions (not math errors)**: `r_g = 2*G*M/c**2` used consistently as Schwarzschild radius in `calibration_2pn.py` (2 copies) and `ssz_vs_gr_comparison.py:51`. |
| Target leakage (`z_geom_hint = ... z_obs/z_seg`) | **10** | **10 REAL HITS**: `scripts/tests/test_horizon_hawking_predictions.py:153,176` + 4 duplicate copies in `ssz-all-tests/aggregated/Unified-Results/`. |

---

## 5. Historical Replay: `66/67`, `46/47`, and `110/111`

Exact replay data: [HISTORICAL_RESULT_REPLAY.json](file:///home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/HISTORICAL_RESULT_REPLAY.json).

| Headline Claim | Replayed Result | Exact p-value (2-sided) | Sole Loser | Without `z_geom_hint` (`ΔM` only) | What It Actually Is |
|---|---|---:|---|---:|---|
| **`66/67` (98.5%)** (`commands.md:538`, `summary_full_pipeline_enriched.json`) | **66/67** (98.51%) | `9.2157e-19` (matches `9.22e-19` & JSON exactly!) | **`3C279_jet`** (NOT `PSR_J1745-2900` as claimed in `commands.md`!) | **0/67 (0.0%)** | First 67 rows of `b9c4a22:real_data_full.csv` (9 exact GR pericenter, 48 `~0.620*z_obs` leakage, 10 hardcoded `0.0`) vs GR at bogus `3*r_s` (`z_gr = 0.224745`). **Pure SR alone beats SEG 64/67 times (SEG vs SR = 3/67)!** |
| **`46/47` (97.9%)** ("ESO Spectroscopy") | **46/47** (97.87%) | `6.821e-13` | **`3C279_jet`** | **0/47 (0.0%)** | **NOT ESO spectroscopy!** **47/47** rows match `b9c4a22[:67]` to `<1e-12` on `z`, `z_geom_hint`, and `r_emit_m`. **43/47** carry `37075636` corruption; **47/47** have `r_emit = 3*r_s`; **22/47** have keyboard-sequence dummy `z`; **47/47** have leaked `z_geom_hint ≈ 0.620*z_obs`. Even `S2_SgrA*` was excluded! |
| **`26/26` (100%)** (`_best.csv`) | **26/26** | — | None | **0/26 (0.0%)** | Further cherry-picked subset of the same 47 leaked rows. |
| **`73/143` (51.0%)** ("Mixed Catalog") | **73/143** (51.05%) | — | 70 rows | **16/143 (11.2%)** | Same corrupted 143 rows (`real_data_emission_lines.csv`); 57 of 73 wins come from `z_geom_hint`. Filtering to the `47` nonzero `z_geom_hint` rows created the illusory jump `51% → 97.9%`! |
| **`110/111` (99.1%)** ("Combined Validation") | Hardcoded dict literal in `final_validation_findings.py:39-70` | n/a | `3C279_jet` | n/a | **`46/47` (leaked, corrupted `real_data_full` subset) + `64/64` (`segmented-energy/full_output.md`: `"Processed: 64/64 stellar systems / Failed: 0"` — a crash-free loop over 64 hardcoded `(M, R)` tuples, NOT an empirical win vs GR!)**. Also double-counts **3–5 overlapping objects** (`A0620-00`, `Cyg_X-1`/`Cygnus X-1`, `GRS_1915+105`, plus `V404_Cyg`/`V404 Cygni` and `M87*_jet`/`M87*`). |

### Exact `3C279_jet` Failure Calculation
- `z_obs = 0.536`, `z_geom_hint = 0.332` (`0.332/0.536 = 0.6194`), `r_emit = 3 * r_s` → `z_gr = 0.224745`.
- `v_tot = 2.9334e8 m/s` (`0.9785c`), `v_los = 2.8710e8 m/s` (`0.9577c`) → `z_sr = γ(v_tot)(1 + v_los/c) - 1 = 8.486808`.
- `z_grsr = (1 + 0.224745)(1 + 8.486808) - 1 = 10.618919` (`|err| = 10.082919`).
- `z_seg = (1 + 0.332)(1 + 8.486808) - 1 = 11.636428` (`|err| = 11.100428`).
- Sole reason `3C279_jet` lost is that `0.332 > 0.224745` amplified the already huge `z_sr = 8.487` residual!
