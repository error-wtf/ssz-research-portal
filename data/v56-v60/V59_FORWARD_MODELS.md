# SSZ V59 — Independent Raw-Data Forward Models and Empirical Discrimination

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI assistance:** Numerical forward modeling (`numpy`, `scipy`, `astropy`), exact algebraic checks, SHA-256 provenance verification, and cryptographic blind-prediction commitment registry.  
**Epistemic rule:** Zero synthetic data presented as observations; zero SSZ target-value fitting; strict SHA-256 verification of all raw inputs; honest documentation of every unmodeled systematic, approximation breakdown, and erratum.

## Artifacts Produced
- Forward-model script: [v59_raw_forward_models.py](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/empirical/v59_raw_forward_models.py)
- Machine-readable results: [V59_RAW_FORWARD_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/empirical/V59_RAW_FORWARD_RESULTS.json)
- Blind-prediction commitment registry: [V59_BLIND_PREDICTION_COMMITMENTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/raw_data_manifests/V59_BLIND_PREDICTION_COMMITMENTS.json)
- Prior baseline (read-only): [V54_RAW_DATA_LIKELIHOOD_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v51_v55/V54_RAW_DATA_LIKELIHOOD_RESULTS.json)

## 0. Raw-Input SHA-256 Verification (Read-Only)
| File | SHA-256 | Status |
| --- | --- | --- |
| `H1.txt.gz` (GWOSC GW150914-v3, 4096 Hz, 32 s) | `fefe8717306109460b6c9cff74da6beb9e80ee624824b4b09bdd2c54ce9b4dfc` | `VERIFIED` |
| `L1.txt.gz` (GWOSC GW150914-v3, 4096 Hz, 32 s) | `43d30a710d6ed4a8f27d13f45182f3825cbe99f87287b518618c8ff0e25e0d7c` | `VERIFIED` |
| `nicer.fits` (Zenodo 3524232, 1,581,519 photons) | `d9e4a2b73200d7a49b27f3b51eabe3361d36a4f85ff247262d9c580bd7af507b` | `VERIFIED` |

---

## 1. GWOSC GW150914-v3 — 3.5PN TaylorF2 with Joint `(Mc_det, eta, t_c, phi_c)` Profiling

### Upgrades over V54
1. **3.5PN TaylorF2 phase** (Blanchet 2014 Eq. 318 / Buonanno et al. 2009 Eq. 3.18): $\psi_0, \psi_2, \psi_3, \psi_4(1+\delta\varphi_2), \psi_5, \psi_{5L}, \psi_6, \psi_{6L}, \psi_7$. Exact rational derivation of $\psi_4$ and $\psi_5$ from energy balance passes at $\eta \in \{0, 1/4\}$, and all coefficients $\psi_2\text{--}\psi_7$ were verified bit-for-bit against LALSuite's `XLALSimInspiralTaylorF2Phasing_2..7PNCoeff`.
2. **Exact Tukey window normalization fix:** V54 omitted $1/\sqrt{\langle w^2\rangle}$ on `rfft(seg * win)`. Restoring it (`win_rms = 0.918559`) rescales the fixed-`(30.9, 0.247)` 2PN GR $\rho_{\text{net}}$ from V54's `19.752` to `21.504` (`19.752 / 0.918559 = 21.503`).
3. **Joint `(Mc_det, eta, t_c, phi_c)` profiling** over $\mathcal{M}_c \in [20, 42]\,M_\odot$, $\eta \in [0.08, 0.25]$, with physical light-travel coincidence $|t_H - t_L| \le \lceil 0.0105 \times 4096 \rceil / 4096 = 10.742\text{ ms}$, coherent phase check $\Delta\phi_{HL} = \phi_H - \phi_L$, and exact whitened residual RMS in `[35, 250] Hz` (unit Gaussian noise expectation $= 1.000$). Matched-filter inner-product cross-check error is $\le 4.99 \times 10^{-13}$.

### Key Results (`[35, 250] Hz`, PSD from 29 disjoint 1 s segments outside `[14, 17) s`)
- **Fixed 2PN GR `(30.9, 0.247)`:** $\rho_H = 17.816$, $\rho_L = 12.043$, $\rho_{\text{net}} = 21.504$, $\Delta t_{H-L} = +7.080\text{ ms}$, $\Delta\phi_{HL} = +2.870\text{ rad}$ ($|\cos\Delta\phi_{HL}| = 0.963$), whitened RMS $(1.080, 1.023) \to (0.991, 0.981)$.
- **Joint 2PN GR:** $\mathcal{M}_c = 28.137\,M_\odot$, $\eta = 0.2500$, $\rho_{\text{net}} = 23.483$, $\Delta t_{H-L} = +6.836\text{ ms}$, $\Delta\phi_{HL} = +2.606\text{ rad}$, residual RMS $(0.974, 0.971)$.
- **Fixed 3.5PN GR `(30.9, 0.247)`:** collapses to $\rho_{\text{net}} = 12.764$ ($\Delta t = +4.883\text{ ms}$).

| `dphi2` | Best `Mc_det` [$M_\odot$] | Best `eta` | `rho_H` | `rho_L` | `rho_net` | `Delta ln L` vs GR | `dt_H-L` [ms] | `dphi_HL` [rad] | Res RMS (H, L) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `-0.50000` | `22.000` | `0.2500` | `16.26` | `10.37` | `19.283` | `-15.50` | `+6.348` | `+2.191` | `(1.006, 0.992)` |
| `-0.20000` | `22.427` | `0.2500` | `16.63` | `10.66` | `19.759` | `-6.20` | `+6.348` | `+2.186` | `(1.003, 0.990)` |
| `-0.10000` | `22.615` | `0.2500` | `16.74` | `10.78` | `19.916` | `-3.10` | `+6.348` | `+2.188` | `(1.002, 0.989)` |
| `0.00000` (GR) | `22.804` | `0.2500` | `16.85` | `10.90` | `20.070` | `0.00` | `+6.348` | `+2.191` | `(1.001, 0.989)` |
| `+0.06667` | `23.017` | `0.2500` | `16.89` | `11.02` | `20.165` | `+1.90` | `+6.348` | `+2.201` | `(1.000, 0.988)` |
| `+0.10000` | `22.994` | `0.2500` | `16.96` | `11.01` | `20.224` | `+3.09` | `+6.348` | `+2.193` | `(1.000, 0.988)` |
| `+0.20000` | `23.187` | `0.2500` | `17.07` | `11.12` | `20.375` | `+6.16` | `+6.348` | `+2.195` | `(0.999, 0.987)` |
| `+0.50000` | `23.687` | `0.2500` | `17.42` | `11.40` | `20.819` | `+15.30` | `+6.592` | `+2.364` | `(0.995, 0.985)` |

### Six Disjoint Off-Event 4 s Controls (Symmetric)
| Window | Fixed `(30.9, 0.247)` `rho_net` | Jointly Profiled `rho_net` | Best `(Mc, eta)` | `dt_H-L` [ms] |
| :---: | ---: | ---: | :---: | ---: |
| `[00, 04) s` | `5.759` | `7.131` | `(20.37, 0.250)` | `-0.732` |
| `[04, 08) s` | `5.508` | `6.723` | `(20.00, 0.182)` | `-7.324` |
| `[08, 12) s` | `5.425` | `6.034` | `(42.00, 0.182)` | `+10.742` |
| `[18, 22) s` | `5.227` | `5.929` | `(25.61, 0.112)` | `+9.033` |
| `[22, 26) s` | `5.677` | `6.070` | `(37.27, 0.110)` | `+10.742` |
| `[26, 30) s` | `5.334` | `6.288` | `(42.00, 0.138)` | `+1.709` |

### Why 3.5PN Still Drifts Monotonically in `dphi2` (Band-Truncation Diagnostic)
For GW150914 ($M_{\text{det}} \approx 71.5\,M_\odot$), $f_{\text{ISCO}} = 61.5\text{ Hz}$ and $v(250\text{ Hz}) = 0.652$. In that post-ISCO regime, the asymptotic TaylorF2 3PN/3.5PN series diverges ($\psi_6 v^6 = -71.93$, $\psi_7 v^7 = +55.35$ at $v = 0.65$), flipping the sign of $d\Psi/df$ near $46\text{ Hz}$! On `[35, 120] Hz`, 2PN peaks cleanly at `Mc = 30.9` (`18.99`), while 3.5PN already shifts down to `25–28` (`18.65`); on `[35, 160]` and `[35, 250] Hz`, 3.5PN at `30.9` collapses (`14.93` $\to$ `12.76`) while `22.8` rises (`19.61` $\to$ `19.92`). **Honest verdict:** `OPEN` — inspiral-only TaylorF2 *cannot* run a valid 2PN phasing test on GW150914 without an IMR waveform (`SEOBNRv4` / `IMRPhenomXPHM`), spins, and Bayesian priors; and `dphi2` remains a generic probe because the covariant M1 tensor GW action is still `OPEN`.

---

## 2. NICER PSR J0030+0451 — Exact Poisson Cash Deviance, Finite Spots + SR Doppler

### Upgrades over V54
- **Exact Poisson likelihood / Cash deviance** $C = 2\sum_i [\lambda_i - k_i + k_i \ln(k_i / \lambda_i)]$ on 1,581,519 real photons (`975,569` in `PI 25–99`, `605,950` in `PI 100–300`, 32 phase bins each = 64 bins total), with non-negative amplitudes solved per band via strictly convex Richardson–Lucy EM (cross-checked against `L-BFGS-B`).
- **Shared geometry across both energy bands** (eliminating V54's unphysical separate-band geometry).
- **Exact null-geodesic ray-tracing** with the $s = 1 - y^2$ substitution eliminating the $\alpha = \pi/2$ inverse-square-root singularity (`n_grid = 300`, exact `cos(pi/2)=0` limb endpoint, 2048-bin uniform-$\psi$ O(1) LUT). Weak-field check at $w = 0.01$: GR $\psi_{\max} = 1.59119\text{ rad}$, M1 $1.59124\text{ rad}$, Beloborodov $\arccos(-0.02) = 1.59080\text{ rad}$, $|\text{M1}-\text{GR}| = 4.12\times 10^{-5}\text{ rad}$.
- **Finite circular and elongated (elliptical) dual hot spots** using equal-solid-angle Gauss–Legendre sub-pixel quadrature (`4x10` for DE, `10x24` for cross-seeded `L-BFGS-B` polish, `14x32 = 448` reported, verified against `20x48 = 960` sub-pixels!) **plus special-relativistic rotational Doppler beaming** $\delta^3$ ($\delta = \sqrt{1-\beta^2}/(1-\beta_{\text{los}})$, $\beta_{\text{eq}} = 2\pi R / (c P_{\text{spin}} \sqrt{A(w)})$, $P_{\text{spin}} = 4.87\text{ ms}$, $R = 12.7\text{ km}$).
- **Symmetric global optimization:** `differential_evolution` (identical fixed seed structure) + cross-seeded `L-BFGS-B` polishing (`GR <-> M1` and neighbor `w` seeds), eliminating V54's `w = 0.16` local-minimum trap.

### Model Progression Summary
| Model | dof | Best GR (`w`, `C`, `C/dof`) | Best M1 `W4=0` (`w`, `C`, `C/dof`) | `Delta C` (`M1 - GR`) | Max `dQuad` (`14x32` vs `20x48`) |
| --- | ---: | :---: | :---: | ---: | ---: |
| Point spots, shared geom, no Doppler | `53` | `(0.16, 775.12, 14.62)` | `(0.14, 787.99, 14.87)` | `+12.87` | `0.000` |
| Finite circular spots + SR Doppler $\delta^3$ | `51` | `(0.14, 172.92, 3.39)` | `(0.14, 173.59, 3.40)` | `+0.67` | `0.902` |
| Finite elongated spots + SR Doppler $\delta^3$ | `47` | `(0.14, 88.67, 1.89)` | `(0.14, 88.25, 1.88)` | `-0.43` | `0.401` |

### Full Compactness Scan — Cash Deviance (`C_stat`, `14x32` sub-pixels)
| `w = mu/R` | Point GR | Point M1 | `dC` | Circ GR | Circ M1 | `dC` | Elon GR | Elon M1 | `dC` |
| :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `0.14` | `788.72` | `787.99` | `-0.74` | `172.92` | `173.59` | `+0.67` | `88.67` | `88.25` | `-0.43` |
| `0.16` | `775.12` | `932.87` | `+157.75` | `176.16` | `195.68` | `+19.52` | `94.77` | `88.70` | `-6.08` |
| `0.18` | `798.69` | `796.63` | `-2.06` | `190.65` | `194.42` | `+3.77` | `95.45` | `95.57` | `+0.12` |
| `0.20` | `807.98` | `814.24` | `+6.26` | `189.97` | `208.49` | `+18.51` | `88.98` | `98.07` | `+9.09` |
| `0.22` | `827.72` | `849.11` | `+21.39` | `207.31` | `220.89` | `+13.58` | `88.76` | `89.48` | `+0.72` |
| `0.24` | `872.82` | `1007.73` | `+134.92` | `232.49` | `260.53` | `+28.04` | `90.11` | `101.31` | `+11.20` |

### Key Scientific Takeaways & Missing-Physics Boundary
1. Moving from point spots $\to$ finite circular + Doppler $\to$ **finite elongated + Doppler** collapses Cash deviance by **$8.8\times$** (`775` $\to$ `173` $\to$ **`88.25`**, `C/dof = 1.88`) and independently recovers two strongly elongated spots ($q_1 \approx 2.1, q_2 \approx 2.8\text{--}3.0$) in the same (southern) hemisphere ($\theta_1 \approx 143^\circ, \theta_2 \approx 136^\circ$, $i \approx 33^\circ$), qualitatively matching Riley+2019 / Miller+2019!
2. Once finite elongated spots + SR Doppler are included, **GR and M1 (`W4=0`) are empirically indistinguishable** ($\Delta C = -0.43$, and circular $\Delta C = +0.67$). Note two residual optimizer diagnostics recorded transparently: (a) the discontinuous occultation step in `pt_shared` left `w=0.16, 0.24` M1 in worse local minima despite cross-seeding; (b) `circ_dop` at `w=0.14` GR had `em_vs_lbfgs_max_err = 4.2e-2` (all other rows $\le 1.7\times 10^{-3}$; `elon_dop` best rows $\le 1.0\times 10^{-3}$).
3. **Documented instrument boundary:** Direct read-only API query of Zenodo `3524232` confirms it contains **only 2 files** (`J0030+0451_merged_phase_0.25-3keV.fits` and `AAS19945R1_ReadMe`) — **zero RMF, ARF, background spectrum, or H-atmosphere tables**. Rotational oblateness (AlGendy–Morsink) and energy-dependent atmospheric beaming $I(E,\mu)$ remain missing identically for both GR and M1.

---

## 3. Public Repository Metadata Audit (V54 Erratum!)

> [!CAUTION]
> **V54 FALSE-POSITIVE CORRECTED:** V54 only peeked 400 bytes of `https://zenodo.org/api/records/6515984`, observed `HTTP 200`, and mislabeled it as EHT Sgr A\*. Full metadata inspection proves Zenodo **`6515984`** (`10.1093/genetics/iyac080`) is *"Variation in leaf transcriptome responses to elevated ozone corresponds with physiological sensitivity to ozone across maize inbred lines"* (`128` files, `1.948 GB`, `is_EHT_SgrA_dataset = false`)!

| Endpoint | HTTP / Status | Key Finding |
| --- | --- | --- |
| Zenodo `3524232` (`10.5281/zenodo.3524232`) | `200 OK` | **2 files only** (`J0030+0451_merged_phase_0.25-3keV.fits`, `AAS19945R1_ReadMe`); **0 RMF/ARF/bkg/atmo files**. |
| Zenodo `6515984` (`10.1093/genetics/iyac080`) | `200 OK` | **NOT EHT Sgr A\*** — maize ozone-response genetics (128 files, 1.948 GB). |
| CyVerse `10.25739/m140-ct59` (`2022-D02-01`) | Timeout (SSL) | Official EHT 2022 Sgr A\* calibrated visibility release; SSL handshake timed out within 10 s. |
| Zenodo `10004382` (`10.5281/zenodo.10004382`) | `200 OK` | *Resolve* dynamic reconstructions of Sgr A\* (2017 EHT data; 3 files, **53.44 GB** total; derived, not raw visibilities; **0 downloaded**). |

---

## 4. Cryptographic Blind Prediction Protocol Registry

All 4 forward predictions in [V59_BLIND_PREDICTION_COMMITMENTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/raw_data_manifests/V59_BLIND_PREDICTION_COMMITMENTS.json) were freshly computed from first principles, canonicalized (`sort_keys=True, separators=(',', ':')`), hashed with SHA-256, and independently re-verified.

- **Merkle Root SHA-256:** `3b451e949ccaedec8d9501297663161e7d777d06fb830ee6dad984a105f68061`

| Commitment ID | Canonical SHA-256 | Core Pre-Registered Prediction (`M1 - GR` or Ratio) | Status |
| --- | --- | --- | --- |
| `SSZ-V59-BLIND-01-S2-2034` | `c459246af40b104018d40776fcccac8fef6521d48e6e589cff986b3ec7974aaf` | $\Delta v_z = +2.221\text{ mm/s}$, $\Delta\phi_{2\text{PN}} = +0.05475''/\text{orbit}$ (static `W4=0`) | Below current precision |
| `SSZ-V59-BLIND-02-BEPICOLOMBO-MORE` | `7d46fb96dfa23f94c424699f1f643038b3631531ee28332133c6dbec2fe84d7e` | $\beta=\gamma=1$; $\Delta\dot\omega_{2\text{PN}} = +3.855\times 10^{-7}\,''/\text{cy}$; Shapiro $+10.264\text{ ps}$ asymptotic 1-way (`+20.527 ps` round-trip; V37 finite-distance `+10.177 ps`) | Below MORE precision |
| `SSZ-V59-BLIND-03-EHT-SGRA-M87-RATIO` | `53bcadf736213d89d5f60be851ece50c0de0f57b3919256b2e95f00ffd79b510` | Fixed $\ell_0$ tuned to Sgr A\* ($L^*=2.7125$) predicts $(b_{\text{crit}}/\mu)_{\text{M87}} / (b_{\text{crit}}/\mu)_{\text{SgrA}} = 1.11474$ (`+11.47%` swing vs GR/`W4=0` `1.00000`); tuned to M87\* destroys Sgr A\* vacuum photon ring! | Decisive (spin $a_*$ open) |
| `SSZ-V59-BLIND-04-PSR-J0737-3039AB` | `1c7f8bccb7b1b64976d63a949d374795e7f936199be6726a8b4a4f8649e4f1a2` | $\dot\omega_{1\text{PN}}=16.899371^\circ/\text{yr}$; $\Delta\dot\omega_{2\text{PN}}^{\text{tm}} = +2.4724\times 10^{-5}\,^\circ/\text{yr}$ (`1.90 σ_stat`), scaled by $(1 + c_\nu \nu)$ with $\nu=0.24970$ | Conditional on $I_A < 2.5\%$ & covariant $c_\nu$ |
