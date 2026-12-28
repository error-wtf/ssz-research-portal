# Open Scientific Problems and Falsifiers — SSZ & RH Research Corpus

**Audit date:** 2026-12-28  
**Human research originators:** Carmen Casu & Lino Casu

---

## 1. SSZ Core Theory & Strong-Field Closure (`OPEN`)

| ID | Open Problem | Current Status | Explicit Falsifier |
|---|---|---|---|
| `SSZ-OP-01` | **Mass-family problem (`V36` / `T09`)**: Extend the critical vacuum branch (`ℓ/μ ≈ 2.712474425435331`) to a continuous family of arbitrary astrophysical masses `M` at fixed universal `ℓ` (requires regular coupled matter interior solutions & matching). | `OPEN` | Proof that no regular interior matching yields a viable mass range `1 M_☉` to `10¹⁰ M_☉` at single fixed `ℓ`, OR EHT/ngEHT shadow constraint ruling out `δ(M)` across distinct BH masses. |
| `SSZ-OP-02` | **Effective phantom/ghost sector (`Phase 11`)**: In weak-field M1 with `W_4 → 0` (harmonic `y`), SymPy 4D Einstein tensor gives `G^t_t = +q²/R²` (`ρ_eff < 0`), violating WEC/NEC/DEC. Derive full action, canonical kinetic sign, Hamiltonian constraint algebra, and ghost-free proof. | `OPEN` | Negative-norm propagating degree of freedom (Ostrogradsky/Boulware-Deser ghost) around flat/weak-field background. |
| `SSZ-OP-03` | **Curvature singularities**: Both P0 areal (`K ~ 9/(4r⁴) → +∞`) and V33 M1 critical branch (`R⁴ K → 304/81`, `R² R_scalar → 4/9`) have genuine curvature singularities. Resolve whether matter coupling removes them. | `OPEN` | Keep all "singularity-free" / "horizonless regular object" claims retired unless an explicit bounded-curvature coupled solution is constructed. |
| `SSZ-OP-04` | **Rotating / Kerr-equivalent solution & frame dragging**: Replace buggy `metric_kerr_ssz.py` (which triple-counts gravity at `a = 0`). | `OPEN` | Incompatibility with LAGEOS/Gravity Probe B frame dragging, binary pulsar spin-orbit precession, or EHT ring asymmetry. |
| `SSZ-OP-05` | **Gravitational waves & QNM spectrum (`ssz-ligo-tests`, `SSZ_FULL_CLOSURE` P5)**: Reconcile `ε_220` conflict (`3%`/`31%`/`39%`), P5 `K_scalar = -0.05587` pocket, `56` vs `1751` grid discrepancy, and `GW240925` L1 background parity. (`physical_qnm_claim_allowed = false`.) | `OPEN` | Verified GWTC-3/O4 ringdown deviations exceeding statistical/systematic bounds once a true linearized perturbation theory exists. |
| `SSZ-OP-06` | **2PN / 3PN Solar System & Binary Pulsar tests**: Derive exact `O(w³)` / 2PN and dipolar radiation predictions in a covariant action formulation. | `OPEN` | Violation of double-pulsar timing (PSR J0737-3039A/B) or future BepiColombo/ngEHT constraints. |
| `SSZ-OP-07` | **Interval-certified numerical bounds for `V32–V36`**: Convert floating-point `mpmath`/`SciPy` results (`R_ph/μ`, `b_crit/μ`, `R_ISCO/μ`, `L_star`) into rigorous interval-arithmetic / Lean-certified enclosures. | `OPEN` | Enclosure failing to cover `2.3678849138 ± 1e-9` etc. |
| `SSZ-OP-08` | **Cross-repo bug remediation**: Fix `metric_kerr_ssz.py`, `calibration_2pn.py` (`β=2`), `ssz-ligo-tests` `F002`/`F021`, `ssz-lensing` optical index (half GR), `frequency-curvature-validation` `Ξ_max=0.8` (`G_eff ≈ 2.589 G`), `ssz-metric-pure` stale docstrings, `ssz-trajectories` `[80,120]` blend drift, `g79-cygnus-tests` misattributed citation, `SSZ-Transport-Bridge` (B6/B4_REVERSAL/B8_INVERSE), `SSZ-Spectroscopy-Bridge` (G182/G183 `NOT_PASS`, G161/G190 `BLOCKED`). | `OPEN` | Automated CI gate catching regressions. |

## 2. Empirical Data & Forward-Model Gaps (`OPEN` / `DATASET_CONDITIONAL`)

| ID | Gap | Required Next Step |
|---|---|---|
| `EMP-OP-01` | **Raw ESO/MAST/HEASARC/EHT FITS reduction**: Current Gen 3 uses peer-reviewed summary tables only. | Build raw-data ingestion manifest with archive ObsIDs, SHA-256 verification, and barycentric/convective modeling from scratch. |
| `EMP-OP-02` | **NICER `PSR J0030+0451` / `PSR J0740+6620` / `MAXI J1820+070`**: Radius/compactness inferred via GR pulse-profile/reflection ray tracing. | Implement SSZ oblate ray-tracing + nuclear EOS + Kerr-equivalent reflection forward model; test directly on raw X-ray event files. |
| `EMP-OP-03` | **S1/S8 & outer S-stars (`Gillessen 2017`)**: Only summary orbital elements checked; corrupted `a_m` in `unified-results` retired. | Obtain full epoch-by-epoch astrometry + RV tables; fit blindly with separate train/validation splits. |
| `EMP-OP-04` | **Cosmological expansion / dark-energy/dark-matter tests**: Historical `3C 273`/`3C 279`/`PKS 1510-089` quarantined. | Derive an actual covariant FLRW-like SSZ cosmological action before testing quasars/SN Ia/CMB/BAO. |
| `EMP-OP-05` | **Strong-field EHT GRMHD emission-ring offset**: `M87*` shadow (`39.69 µas` GR, `37.25 µas` M1 crit vs `42 ± 3 µas` ring) omits astrophysical ring factor `α ≈ 1.05–1.10`. | Couple V34–V36 ray tracing to GRMHD synchrotron emission models with independent stellar-dynamical `M/D` priors (NOT Paper I ring-inferred mass). |

## 3. Mathematics & RH Research (`OPEN`)

| ID | Gap | Status | Falsifier |
|---|---|---|---|
| `RH-OP-01` | **Standalone PTATG origin bound `(PT)`**: Prove `T_W(X) ≥ -C_ε X^{-1/2+ε}` pointwise at torus origin `z = 1`, plus analytic Mellin-Landau bridge (`ptatg_implies_RH`) and B10 partial-summation / divisor / Borel–Cantelli Lean formalization. | `OPEN` | Counterexample violating `T_W(X) ≥ -C_ε X^{-1/2+ε}` for arbitrarily large `X` (would simultaneously falsify RH!). |
| `RH-OP-02` | **Standalone CM-Theta route**: Independent Lean formalization of `exists_formal_parameter`/`exists_log_theta`, `thetaProducts_normal_form`, `Data.depth_indicator_jet`, `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`. | `OPEN` | Breakdown of integral CM realization without external `grh-compact`. |
| `RH-OP-03` | **Host-local `nanoda` kernel replay & B11–B13 re-verification**: `nanoda` is not installed on this host (committed `nanoda.txt` receipts exist on `beweise@876028e`); local `/home/error/beweise-repo` checkout (`53fd8b2`) contains an outdated failing untracked B11 draft (`11` errors). | `OPEN` | Any failure of `nanoda` replay against `origin/main = 876028e`. |
| `RH-OP-04` | **Hybrid RH (`55e7c15`) provenance transparency**: Clearly keep `HybridB4.hybrid_riemannHypothesis` labeled as a valid **hybrid** delegation to external `lsernau/grh-lean@72fead1` (`eventually_primeError_le_rpow` & `entireL_ne_zero_of_primeError_le`), NOT a standalone Casu–Casu proof. | Active policy | Any document presenting `55e7c15` as independent of external `grh-compact`. |
