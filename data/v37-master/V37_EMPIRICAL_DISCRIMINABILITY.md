# V37 Empirical Discriminability, Clustered GLS & Raw Archive Controls

**Human research originators:** Carmen Casu & Lino Casu  
**Method:** Anti-circular target isolation; zero parameter fitting; no GR-inferred mass passed as independent ground truth without flagging.

## 1. Clustered GLS Sweep (Generation 3 Literature Benchmarks)

Source: `empirical/V37_CLUSTERED_STATS.json` (`k = 0` fit parameters; EHT VLTI + Keck share the 2017 Sgr A\* image and are clustered with unknown correlation `ρ ∈ [0, 0.95]`).

### Non-conditional Headline (`7` clusters, `8` observables)
| `ρ` | GR `χ²_GLS` | SSZ M1 `χ²_GLS` | `Δχ²` (M1 − GR) |
| ---: | ---: | ---: | ---: |
| 0.00 | 3.7396 | 3.7396 | `−2.01 × 10⁻⁶` |
| 0.25 | 3.5794 | 3.5794 | `−2.01 × 10⁻⁶` |
| 0.50 | 3.4766 | 3.4766 | `−2.01 × 10⁻⁶` |
| 0.75 | 3.4169 | 3.4169 | `−2.01 × 10⁻⁶` |
| 0.90 | 3.4341 | 3.4341 | `−2.01 × 10⁻⁶` |
| 0.95 | 3.5132 | 3.5131 | `−2.01 × 10⁻⁶` |

*Conclusion:* GR and SSZ M1 are empirically indistinguishable across all tested weak-field benchmarks (`Δχ² ≈ 0`). If M1 pays a `k = 1` complexity penalty for fixing `L*`, `ΔAIC ≈ +2.00`, `ΔBIC ≈ +1.95` favoring GR. Historical `β = 5/2` areal metric remains excluded (`χ² = 1.479 × 10⁹`).

### Including Conditional Critical-Branch EHT Sgr A\* (`8` clusters, `10` observables)
| `ρ` | GR `χ²_GLS` | SSZ M1 `χ²_GLS` | `Δχ²` (M1 − GR) |
| ---: | ---: | ---: | ---: |
| 0.00 | 4.7070 | 3.8330 | `−0.8740` |
| 0.25 | 4.4117 | 3.7039 | `−0.7078` |
| 0.50 | 4.2674 | 3.6632 | `−0.6042` |
| 0.75 | 4.3449 | 3.7901 | `−0.5548` |
| 0.90 | 4.9800 | 4.3669 | `−0.6131` |
| 0.95 | 6.1418 | 5.3787 | `−0.7631` |

*Conclusion:* Not statistically significant (`< 1σ`), and conditional on assuming Sgr A\* lies on the critical vacuum branch (which conflicts with a single universal `ℓ₀` covering both Sgr A\* and M87\*, mass ratio `1,536×`).

## 2. Prospective Statistical Power (`V37_POWER_ANALYSIS.json` + `codex-empirical/results.json`)

- **EHT Sgr A\* shadow shift** (critical branch `δ = −0.061428` vs GR `0`):
  - VLTI alone (`σ = 0.09`): separation `0.683σ`, two-sided `α = 0.05` power = **`10.48%`** (`5σ` power = `7.9 × 10⁻⁶`).
  - Keck alone (`σ = 0.095`): separation `0.647σ`, power = **`9.91%`**.
  - Combined GLS: **`15.58%`** at `ρ = 0` down to **`10.48%`** at `ρ = 0.95`.
  - Required precision for `3σ` / `5σ` separation on `δ = −6.14%`: `σ ≤ 2.05%` / `σ ≤ 1.23%`, plus breaking the Kerr spin and GRMHD emission-ring degeneracy (`α ~ 1.0–1.1`).
- **M87\* non-circular stellar-dynamics check (Gebhardt 2011, `6.6 ± 0.4 × 10⁹ M☉`, `17.9 Mpc`):** `d_shadow,GR = 37.82 μas`, `d_shadow,M1(crit) = 35.50 μas` vs observed `42 ± 3 μas` (`α_needed`: `1.11` GR vs `1.18` M1).
- **High-priority intermediate-field flag (`PSR J0737-3039A/B`):** static test-mass 2PN periastron-advance difference `+1.853 × 10⁻⁵ deg/yr` is `1.43×` Kramer et al. (2021) `σ_stat = 1.3 × 10⁻⁵ deg/yr` — **not a valid falsification yet**, because it requires a comparable-mass two-body M1 EOM plus NS EOS `I_A` / Lense-Thirring control (`~10⁻⁴ deg/yr`).

## 3. Real Public Raw Data Processing Controls (`codex-empirical/`)

SHA-256-pinned downloads verified (no credentials, no synthetic substitution, no SSZ waveform/spot/visibility likelihood claimed):

1. **GWOSC `GW150914-v3` 4 kHz strain (32 s H1 + L1):**
   - `H1.txt.gz` (`fefe8717…4dfc`), `L1.txt.gz` (`43d30a71…d7c`).
   - Whitened 35–350 Hz cross-correlation: `r = −0.648` at `H1 − L1 = +7.324 ms` (`0/49` off-source controls exceed); bandpass-only 35–350 Hz had `31/49` exceedances. Explicitly noted as a processing control, NOT a discovery significance or GW-speed measurement.
2. **NICER `PSR J0030+0451` cleaned events (Bogdanov et al., Zenodo `3524232`):**
   - `nicer.fits` (`d9e4a2b7…07b`), `1,581,519` photons (`975,569` PI 25–99; `605,950` PI 100–300).
   - First/second harmonic modulation amplitudes: `(0.09224, 0.21117)` and `(0.04732, 0.09044)`. Full physical likelihood still requires response matrix, background, exposure, timing model, and spot geometry.
3. **Unresolved raw archive endpoints (logged transparently):** ESO TAP (`HTTP 400`), SIMBAD TAP (`HTTP 404`), VizieR/HEASARC (unreachable in sandbox); full forward models for ESO GRAVITY, XSHOOTER, EHT visibilities, and GWOSC waveforms remain **`OPEN`**.
