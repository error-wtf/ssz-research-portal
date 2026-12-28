# SSZ V50 — Consolidated Theory, Formal Proof Graph & Empirical Roadmap (V31–V50)

**Human research originators:** Carmen Casu & Lino Casu  
**AI assistance:** Symbolic verification (SymPy), numerical ODE/BVP/quadrature verification (SciPy `DOP853`, `quad`, `brentq`), 160-bit validated ball arithmetic (`python-flint` / Arb), and Lean 4.35.0-rc4 formal verification (`leanchecker` + dual `nanoda_bin`).  
**Epistemic rule:** Zero target-value fitting; zero silent promotion of conditional/obstructed/open claims. Standalone Casu–Casu PTATG RH remains **`OPEN`**.

## 1. Consolidated V31–V50 Architecture

| Range | Domain | Epistemic Status | Key Verified Results & Obstructions |
| --- | --- | --- | --- |
| **V31–V36** | Static M1 critical vacuum branch | `FORMALLY_VERIFIED` (algebraic) + `ARB_ENCLOSED` (finite ODE) | `L* = 2.7124744254`, `R_ph/μ = [2.367884913832 ± 2.37e-13]`, `R_ISCO/μ = [5.895111285054 ± 3.76e-13]`, `Λ/Ω = [0.53068695694452 ± 2.55e-15]`. 34 theorems dual-Nanoda PASS. |
| **V37** | Areal conversion, far-field series, 2PN/3PN | `VERIFIED` | `A_diff = B_diff = 0`, `Δz = x³/6`, `Δα = (π/4) x_b²`, 2-leg Shapiro `Δt = (π/2) μ²/b`. Fixed `w = u·exp(−u)` sign error & epicyclic `J²`/`A_ser`. |
| **V38** | Scalar lift `X + ℓ² X²` | `OBSTRUCTED` | Recovers V33 ODE, but static radial speed `c_∥ = 1.5275 c` at `b = 1`. |
| **V39** | Causal static scalar action | `STATIC_CAUSAL_DYNAMIC_OBSTRUCTION` | `H_39 ≥ 0`, static `c_∥ = c`, `c_⊥ ∈ (c/√3, c]`; dynamically obstructed by V46. |
| **V40** | Static 2nd variation & scaling symmetry | `FORMALLY_VERIFIED` (algebraic identity) | Exact scaling `lin_EL(1−ρy') = −ρ d/dρ(EL(y))`, ground-state factorization `δ²W ≥ 0` on `q < 2/3` (`ψ > 1/3`). |
| **V41–V42** | Relativistic polytrope (`p = κn², ε = n + κn²`) | `FORMALLY_VERIFIED` (bounds) + `NUMERICALLY_REPRODUCED` | 40 stars across `λ = ℓ/a₀ ∈ {0, 0.5, 1, 2}`. At `λ = 1`: turning point `δ⋆ = 1.29847`, `μ⋆/a₀ = 0.435925`, `C⋆ = 0.38917`, binding peak `+0.1078`. At `λ = 2, δ = 2`: `F_s/(2r_s) = 1.4178 > 1` still continues (`C = 0.7479`), confirming `F_s < 2ρ_s` is sufficient, not necessary. |
| **V43** | Slow rotation & real frame-dragging BVP | `CONDITIONAL` (on added `S_rot`) | Solved `(R⁴ ω̄')' = 4 R⁴ e⁻²ʸ (u+u²) ω̄` on all 40 V42 profiles. Weak-field `I/(μR_s²) = 0.26165 → 0.261382` (exact Lane-Emden `n=1`, Lean integral verified). At `δ⋆`: `I/(μR_s²) = 0.3900`, `ω_c/Ω = 0.9687`. Exterior matches `1 + 0.3 x²` to 6 digits at weak field. |
| **V44** | Tensor GW target & scalar tidal tensor | `OPEN` | Tidal tensor `R_{0x0x} = R_{0y0y} = ÿ, R_{0z0z} = 2ÿ` & flux `≥ 0` verified; dynamical tensor action & coupled physical QNMs remain `OPEN`. |
| **V45** | Constraints, DOF count & background independence | `OBSTRUCTED` / `OPEN` | Canonical DOF counts (GR `2`, V39 `1`, EH+M1 `3`) & relational time normalization verified; naive EH+M1 violates Hamiltonian constraint (`H = E_y > 0`). |
| **V46** | Nonlinear hyperbolicity & dynamic causality | `OBSTRUCTED` | Positive definite iff `6d² < 1+2b²`; `P(1) = 6d(d−4b) < 0` gives `u_+ > 1` for `0 < d < 4b`. Shared-time check: `P^{00} = −(1+6b²) < 0` and `u_− < 0 < u_+` in sampled hyperbolic grid (flat auxiliary `t` stays timelike). |
| **V47** | Homogeneous FLRW cosmology | `OBSTRUCTED` | Opposite-sign dust equation `a''/a = +4πG(ε+3p)`, `H² = C₀/a² − 8πGε`. For `Ω_m = 0.3`: bounce at `a_min = 0.2308` (`z = 3.33`), `Δμ = −0.102 mag` (`z=0.5`) to `+0.526 mag` (`z=3.0`) vs flat ΛCDM. Stability `|ℓH|/c < 1/√6`. |
| **V48** | Anti-circular equicorrelated Fisher engine | `ARCHITECTURE_VERIFIED` / `LIKELIHOODS_OPEN` | Exact `N_eff(20, 0.2) = 25/6 = 4.1667`, `D = 4.0825 σ`. 8-program matrix wired; raw public controls executed for GWOSC `GW150914-v3` & NICER `PSR J0030+0451`. |
| **V49** | Unified formal proof graph (`M = (F, A, B, E, O)`) | `FORMALLY_VERIFIED` | Non-promotion invariants proved in Lean (`obstructed_not_closed`, `open_not_closed`). |
| **V50** | Consolidated ledger & root conjunction | `FORMALLY_VERIFIED_WITH_EXPLICIT_OPEN_PROBLEMS` | `V50Consolidated.lean` imports all 12 `V37–V49` modules into one root module and proves `v50_not_yet_fully_closed`. |

## 2. Explicit Remaining Scientific Frontiers (Post-V50)

1. **Unified covariant action (V45+):** Must simultaneously yield static M1, slow rotation (V43), luminal tensor GWs (V44), dynamic causality without `0 < d < 4b` superluminal modes (V46), and viable high-`z` cosmology (V47).
2. **Comparable-mass two-body M1 EOM:** Needed to evaluate the `+2.472×10⁻⁵ deg/yr` (`1.90× σ_stat`) static test-mass flag for `PSR J0737-3039A/B` against NS EOS / Lense-Thirring terms.
3. **Universal scale `ℓ`:** Fixed `ℓ₀` cannot put both Sgr A\* and M87\* (`1,536×` mass ratio) on the critical vacuum branch.
4. **Full raw-data forward likelihoods:** ESO GRAVITY/XSHOOTER, EHT visibilities, NICER spot geometry, GWOSC waveforms.
5. **Standalone Casu–Casu PTATG RH proof:** Unconditional bound `T_W(X) ≥ −C_ε X^{−1/2+ε}` (distinct from hybrid RH `55e7c15`).
