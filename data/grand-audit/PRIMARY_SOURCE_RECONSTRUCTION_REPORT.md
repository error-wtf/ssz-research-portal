# Primary Source Reconstruction Report

**Date:** 2026-12-28  
**Policy:** Legacy CSV backups (`b9c4a22`, `37075636^`, `_clean.csv`) are forensic artifacts ONLY — **never ground truth**. Zero legacy rows are reused as observational data without independent primary-source provenance.

## Observation Program Status Matrix

| Program | Archive / Primary Sources | Verified Observable | Local Raw FITS Status | Current Classification |
|---|---|---|---|---|
| **ESO GRAVITY S-star spectroscopy & astrometry** | A&A 615 L15 (2018), A&A 636 L5 (2020), A&A 657 L12 (2022); Gillessen et al. ApJ 837 30 (2017) | S2 `f = 0.90 ± 0.09 ± 0.15`, `f_SP = 1.10 ± 0.19`, `M/R_0` (`4.297e6 M☉`, `8277 pc`) | Published summary tables verified; raw ESO FITS not reduced locally | `REFERENCE_COMPATIBLE` (summary) / `OPEN` (epoch-by-epoch S1/S8) |
| **ESO XSHOOTER** | ESO Science Archive (`archive.eso.org`) | Requires target-specific ObsID selection + telluric/barycentric reduction | **0 local raw XSHOOTER FITS verified** (legacy `_clean.csv` contained 0 real ESO rows!) | `OPEN` |
| **NASA NICER / HEASARC** | Riley 2019/2021, Miller 2019, Salmi 2024 (`ad5f1f`), Dittmann 2024 (`ad5f1e`), Kara 2019 (`s41586-018-0803-x`), Torres 2020, Atri 2020 | `PSR J0030+0451`, `PSR J0740+6620` (`M, R`), `MAXI J1820+070` reverberation lags | Published summaries only; GR pulse-profile/reflection models required | `DATASET_CONDITIONAL` |
| **Event Horizon Telescope (EHT)** | ApJL 875 L1 (2019, M87\*), ApJL 930 L17 (2022, Sgr A\*), Gebhardt et al. ApJ 729 119 (2011, M87\* dyn. mass `6.6 ± 0.4e9 M☉`) | Sgr A\* `δ = -0.08 ± 0.09` (VLTI), `-0.04 (+0.09/-0.10)` (Keck); M87\* ring `42 ± 3 µas` | Published summaries only; GRMHD emission-ring offset `α_ring` unmodeled | `DATASET_CONDITIONAL` (V36 restriction) |
| **GWOSC / LIGO-Virgo** | Abbott et al. PRL 116 061102 (2016, `GW150914`: `36+29 → 62 M☉`); `ssz-ligo-tests` (`GW240925`) | Inspiral/merger/ringdown strain `h(t)` | `GW240925` L1 off-source control equals background; SSZ rotating/QNM model unlocked | `OPEN` (`physical_qnm_claim_allowed = false`) |
| **Additional Primary Weak-Field Benchmarks** | HARPS-LFC Solar GRS (`10.1051/0004-6361/202038937`), Galileo (`10.1103/PhysRevLett.121.231101`), Sirius B (`10.1093/mnras/sty2404` + Bond 2017 `10.3847/1538-4357/aa6af8`), Mercury MESSENGER (`10.3847/1538-3881/aa5be2`), Cassini (`10.1038/nature01997`), Do et al. Keck (`10.1126/science.aav8137`) | Static redshift, `α`, `Υ`, `β - 1`, `γ - 1` | Verified peer-reviewed summaries; `k = 0` fitted params | `REFERENCE_COMPATIBLE` (M1) / `FALSIFIED_WITHIN_SCOPE` (Hist `β=5/2`) |
| **Cosmological Quasars (Quarantined)** | NED (`3C 273 z≈0.1583`, `3C 279 z≈0.5362`, `PKS 1510-089 z≈0.360`) | Cosmological expansion redshift | Excluded from local gravitational tests | `HISTORICAL` / Quarantined |

## Strict Anti-Circularity Rule
No synthetic control, no historical backup row, and no cosmological redshift enters `empirical_cases`. All real-data limitations (missing raw FITS reductions, GR-dependent inferred masses/radii, and unmodeled GRMHD/EOS physics) remain explicitly flagged.
