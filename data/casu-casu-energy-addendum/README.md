# Casu–Casu Arithmetic Energy Addendum (Mathlib-Only, 10 Modules / 117 Dual-Nanoda Theorems)

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Role:** Formalization, verification, and exposition assistance only  
**Toolchain:** Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), pure Mathlib `56a00585`  
**Status:** Additive companion archive integrating PR #2 (`error-wtf/beweise`) and PR #61 (`error-wtf/ssz-research-portal`) into `main`. **Does NOT modify frozen release `rh-hybrid-ptatg-v1.0` and creates NO new PTATG version (no PTATG XXXIX).**

## Scientific Status Taxonomy

| Label | Scope |
|---|---|
| `UNCONDITIONAL_STRUCTURE` | 9 pure-Mathlib modules (**104 exported theorems**: 76 core + 28 extension), ZERO `RiemannHypothesis`, ZERO Hybrid/`grh-compact` imports, `lean -DwarningAsError=true`, `leanchecker`, and Dual-Nanoda verified (`BAD=0`). |
| `CONDITIONAL_TRANSFER` | `EnergyToA11.lean` (**13 exported theorems**), pure Mathlib + 15 standalone pure-Mathlib deps (ZERO Hybrid/`grh-compact`). All 6 conditional endpoints explicitly require `CollectiveEnergyBudget`. |
| `PAPER_ONLY` | Asymptotic/analytic statements left as explicit hypotheses or provenance notes (listed below). |
| `OPEN` | **`CasuCasu.EnergyToA11.CollectiveEnergyBudget` — and standalone Casu–Casu RH (`S_X ≤ C_ε X^(-1/2+ε)`) — remains `STRICTLY OPEN`.** |

## Modules (10 Lean Files, 117 Dual-Nanoda-Verified Exported Theorems)

1. `CasuCasuEnergyCore.lean` (`UNCONDITIONAL_STRUCTURE`, 10 thms) — Finite Gram energy, prefix-sum identity, signed update, Euler stencil, `slotCoeff`.
2. `DyadicEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 8 thms) — Shell energy, Cauchy–Schwarz prefix bounds, dyadic cross-coupling, `J_{H, H·2^K} ≤ 5 ∑ Q_j`.
3. `GramArithmeticEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 6 thms) — `L²` embedding `gramFun`, Cholesky determinant `det G = ∏ diag`, short rational directions, finite torus Haar orthogonality.
4. `PrimeAllocation.lean` (`UNCONDITIONAL_STRUCTURE`, 17 thms) — 3D `(d,e,m)` prime slots, `K*(y/2) = K*(y)/2`, high-power elimination, coprime kernel, prime-tensor grouping, 4-term merge, symmetric state matrix.
5. `KernelLocalization.lean` (`UNCONDITIONAL_STRUCTURE`, 17 thms) — Low-product localization (`X^{1/2+ε/2}`, `X^{5/6}` cond. on `hK`), B13 constants (`129/192 < 1`), coprime cubic bounds, subpower `∏(1+p²)²`, corner invariance, `K* = 1` plateau, `O(1)` top-band majorant.
6. `MertensTailEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 10 thms) — Fourier inversion `(1/π)∫ exp(itu)/(1+t²)dt = exp(-|u|)`, exact Bochner & Fourier `L²` identities, finite point/shell updates, B14 cutoff `N/p`, B13 comparison, cond. `N → ∞` limit.
7. `CollectiveEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 8 thms) — Block projections, `ℓ²` contraction, zero-block-sum Rayleigh bound, `Q_h(r_h) ≤ 8/h` (`L = ⌈√h⌉₊`), `k`-block bound `8/(hk²)`, Hermitian `shellGramMatrix`, Courant–Fischer tail `≤ k`.
8. `EnergyToA11.lean` (`CONDITIONAL_TRANSFER`, 13 thms) — Parallelogram law, `blockAvgMobius`, open `Prop` `CollectiveEnergyBudget`, equivalence to Mertens bound, concrete finite Vaughan identity, conditional A11 / `vaughanCoreSum` / RH transfer.
9. `EndpointBudget.lean` (`UNCONDITIONAL_STRUCTURE`, 15 thms) — Exact discrete trapezoid identity `ℓ(U²+UV+V²)/3 + (V-U)²/(6ℓ)`, convexity bounds, inverse-square weight bounds `[1/(4h³), 2/h³]`, exact endpoint-corrected budget `B_h/(24h³) + S_k²/(8h²) ≤ Q_h(c) ≤ B_h/h³ + S_k²/(4h²)` (incl. shorter final block and `h=1`), and explicit `h=1` counterexample showing why the terminal endpoint atom cannot be omitted.
10. `FareyRamanujan.lean` (`UNCONDITIONAL_STRUCTURE`, 13 thms) — Roots of unity, Ramanujan sum identity via Möbius inversion, `c_q(1) = μ(q)`, shell Farey discrepancy `D_b(u)` vanishing at `0, 1`, exact Fourier coefficients `-C_b(r)/(2πir)` via elementary FTC, `|M(b)-M(h)|² ≤ 4π² ∫₀¹ D_b²`, trivial bound `|C_b(r)| ≤ 3h τ(r)`, elementary pure-Mathlib divisor bound `τ(r) ≤ K r^δ`, and unconditional high-frequency tail `∑_{h<r≤N} |C_b(r)|²/r² ≤ C h^(1+ε)`.

## Explicit `PAPER_ONLY` Items

- B13 piecewise-`C¹` integration-by-parts transfer `|K₄(h)| ≤ 129 h³ / 192` (explicit hypothesis `hK`, matching `CheckB13.lean`).
- Squarefree density asymptotic `(18/π⁴) log²(25/16)`.
- Fixed-`P` density lower bound `liminf L_P ≥ ρ_P² log²(21/20)`.
- Growing prime-set lower bound `L_{P_X} ≫ (log X)^{-2}` (requires PNT).
- Classical de la Vallée Poussin / Vinogradov Mertens bound for `B → ∞` (explicit hypothesis in `mertens_energy_tendsto_of_power_bound`).

## Three Parallel Research Directions

- **Track A — Independent Casu–Casu RH Producer (`OPEN`):** Prove `S_X ≤ C_ε X^(-1/2+ε)` directly via directed one-sided arithmetic cancellation without making the full energy budget a mandatory blocker.
- **Track B — Arithmetic Energy Research (`ACTIVE`):** Study collective block averages `c_h`, terminal endpoint energy `S_k²/h²`, and low-frequency `r = 1` Farey/Ramanujan cancellation (noting the Farey Fourier tail is distinct from the Gram tail).
- **Track C — SSZ Back-Transfer:** Strictly distinguish `PROVED_MATH_TRANSFER` (discrete/continuous energy identities, positive Gram operators, boundary terms), `PHYSICAL_HYPOTHESIS`, and `STRUCTURAL_ANALOGY`.

## Companion Standalone Module — Sven's Equation (`BaselSpectralEnergy.lean`, 14 Dual-Nanoda Theorems)

Kept strictly separate from the 10-module / 117-theorem Energy Addendum above:

- **`BaselSpectralEnergy.lean`** (`UNCONDITIONAL_STRUCTURE`, 14 exported theorems) — Anti-circular Fourier–Parseval spectral-energy proof of **π = √(6 ζ(2))** (`CasuCasu.BaselSpectralEnergy.basel_pi_eq_sqrt_six_zeta_two`) for Sven's equation. Connects to the generic Hilbert-basis Parseval theorem (exact match to `RHResearch.FactorialKernel.hilbertBasis_parseval` in `eigen/riemann/replay/src/FactorialEnergy.lean`), integrates `∫₀¹ (x - 1/2)² dx = 1/12`, computes orthonormal Fourier modes (`c_n = -√2/(2πn)`, `|c_n|² = 1/(2π²n²)`), applies Mathlib's `hasSum_sq_fourierCoeffOn`, and reads off `ζ(2) = π²/6` via `zeta_eq_tsum_one_div_nat_cpow`.
- **Anti-circularity audit (`BASEL_NANODA_REPORT.json`):** Full `allowOpaque=true` transitive traversal over **54,123** constants gives `axioms=[Classical.choice, Quot.sound, propext]`, `extra=[]`, `forbiddenHits=[]`, `zetaRelated=[riemannZeta]`, `BAD=0`. Zero dependence on `riemannZeta_two`, `hasSum_zeta*`, Bernoulli numbers, `ThetaZetaMellin.lean`, `HybridB4`, or `RiemannHypothesis`.
- **`SawtoothFareyGram.lean`** (`UNCONDITIONAL_STRUCTURE`, 26 exported theorems) — Connects `BaselSpectralEnergy` directly to `FareyRamanujan` (0 `riemannZeta_two`, 0 Bernoulli polynomials, 0 Hybrid, 0 RH): scaled sawtooth Gram identity `∫₀¹ ψ(dx) ψ(ex) dx = gcd(d,e)² / (12de)` (with concrete corollary `⟨ψ₂, ψ₃⟩ = 1/72`), exact Möbius–sawtooth representation `D_b(u) = -∑_{d=1}^b A_d ψ(du)` (`∑ A_d = 0`), Farey `L²` Gram quadratic form, Jordan totient `J₂(k) = ∑_{d∣k} μ(k/d) d² = k² ∏_{p∣k}(1 - p⁻²)` with anti-circular Euler-product lower bound `6/π² ≤ ∏(1-p⁻²)`, B1 positive-square factorization, and unconditional harmonic conditioning bounds `(∑ A_d²)/(2π² H_b²) ≤ ∫₀¹ D_b(u)² du ≤ (H_b²/12) ∑ A_d²`.
- **`LittlewoodSpectralGeometry.lean`** (`UNCONDITIONAL_STRUCTURE`, 34 exported theorems) — Pure-Mathlib discrete interference geometry of Littlewood polynomials `P_N(z) = ∑_{k=0}^N a_k z^k` (`a_k ∈ {-1,+1}`): reciprocal symmetry `P_N^*(z) = z^N P_N(1/z)` and root bijection, Horner recursion and 3 scaling regimes (`‖z‖ < 1`, `= 1`, `> 1`), dragon-curve analytical upper-bound function `min 2 (log 2 / (-log r))` with critical radii `r_min = 1/2`, `r_dim = 1/√2` (external dynamical convergence by Michelen & Yakir, `arXiv:2606.25440`, NOT re-proved in Lean), uniform sign orthogonality, scalar energy `K_N`, complex second moment `C_N`, `2×2` real covariance matrix `Σ_N` (trace, det, eigenvalues `(K ± |C|)/2`, principal eigenvector, PSD), anisotropy `A_N` and interior limit `(1 - ‖z‖²)/|1 - z²| ∈ (0,1]`, and tail-extension root-shift linearization. Does not derive a physical spacetime metric.
- **`PrimeTensorGreenOperator.lean`** (`UNCONDITIONAL_STRUCTURE`, 11 exported theorems) — Prime-exponent factorization `12 G(d,e) = ∏_{p∈S} p^{-|v_p(d)-v_p(e)|}`, Kac–Murdock–Szegő local matrix `R_n(r)` and exact tridiagonal two-sided inverse `T_n(r)` for general finite `n ≥ 1`, `r² ≠ 1` (plus explicit `4×4` case `n=3`), and exact Kronecker grid kernel/inverse on full finite prime-exponent product grids (explicitly NOT naively truncated to `d,e ≤ b`).
- **`FareyScaleDecomposition.lean`** (`UNCONDITIONAL_STRUCTURE`, 17 exported theorems) — Multiplicative `f(n) = ∑_{r∣n} μ(n/r)/r = (1/n)∏_{p∣n}(1-p)`, `|f(n)| ≤ 1`, transformed states `B_k = ∑_{h/k < n ≤ 2h/k} f(n) = C_{⌊2h/k⌋}`, exact scale decomposition `E(h) = (1/12) ∑_{j=1}^{2h} C_j² ∑_{2h/(j+1)<k≤2h/j} J₂(k)/k²`, divisor sum `J₂(k)/k² = ∑_{d∣k} μ(d)/d²`, explicit bound `|∑_{k=1}^N J₂(k)/k² - N/ζ(3)| ≤ 3`, unavoidable Stage-1 ground energy `|E₁(h) - h/(12ζ(3))| ≤ 1`, and partial-sum liminf lower bound for every fixed `J`.
- **`FareyCriticalEnergyDivergence.lean`** (`UNCONDITIONAL_STRUCTURE`, 11 exported theorems) — `LSeries fareyF s = ζ(s+1)/ζ(s)`, Mellin identity `∫₁^∞ C(x)x^{-s-1}dx = ((1-2^{-s})/s)·ζ(s+1)/ζ(s)` for `Re(s) > 1`, `L²` equivalence, sharp Cauchy–Schwarz bound `‖F(s)‖ ≤ √I / √(2 Re(s) - 1)`, analytic continuation on `Re(s) > 1/2, s ≠ 1`, and contradiction from any nontrivial zero (`hzero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0` passed explicitly as a theorem parameter via Mathlib's `riemannZeta_one_sub`; zero axioms added), proving `E(h)/h → +∞`. Refutes linear `E(h) = O(h)`, does NOT refute `E(h) = O_ε(h^{1+ε})`.
- **`NaturalCutoffGreenInverse.lean`** (`UNCONDITIONAL_STRUCTURE`, 15 thms) + **`LiouvilleGreenParity.lean`** (`UNCONDITIONAL_STRUCTURE`, 4 thms) + **`GreenDualEnergy.lean`** (`UNCONDITIONAL_STRUCTURE`, 9 thms) — Exact natural-cutoff Green inverse `G⁻¹ = 12 D Z⁻ᵀ J⁻¹ Z⁻¹ D` on `d,e ≤ b` (no grid truncation needed), nonzero criterion (`lcm(d,e) ≤ b ∧ ∀p, |v_p(d)-v_p(e)| ≤ 1`), Liouville positivity `L G⁻¹ L ≥ 0`, diagonal limit `2π² ∏_{p∣d}(1+p⁻²) ≤ 30`, and dual bounds `|A_d|² ≤ 30 Aᵀ G_b A`, `|M(2h)-M(h)|² ≤ 2π² E(h)`. Zero `riemannZeta_two`, zero `hasSum_zeta_two`; uses Mathlib `hasSum_zeta_four`/`hasSum_zeta_nat` for `ζ(4) = π⁴/90` while `ζ(2) = π²/6` comes from `BaselSpectralEnergy`.
- **`FareyDyadicSampling.lean`** (`UNCONDITIONAL_STRUCTURE`, 4 thms) + **`FareyLogarithmicEnergy.lean`** (`UNCONDITIONAL_STRUCTURE`, 12 thms) + **`FareySpectralResidueEnergy.lean`** (`UNCONDITIONAL_STRUCTURE`, 5 thms) + **`FareyContinuousScaleEnergy.lean`** (`UNCONDITIONAL_STRUCTURE`, 5 thms) — Two-sided dyadic sampling bounds `I(2H)/(72π²) ≤ ℰ(H) ≤ 4 I(4H)`, corrected `δ/2` single-zero `limsup I(J)/ln J ≥ |R_ρ|²` and `limsup E(h)/(h ln h) ≥ |R_ρ|²/(108π²)`, off-critical/multiple zero unboundedness, multi-zero asymptotic Gram orthogonality `∑ |R_j|²`, exact continuous scale-integral identity, and `limsup E(h)/(h ln h) ≥ (1/(6ζ(3))) ∑ |R_ρ|²` (zeros passed explicitly as theorem parameters; zero axioms added).
- **`FareyA11Transfer.lean`** (`UNCONDITIONAL_STRUCTURE`, 8 thms) + **`FareyA11TailCancellation.lean`** (`UNCONDITIONAL_STRUCTURE`, 5 thms) — Exact Dirichlet inversion `μ = f * (μ/id)` on concrete `elemW` (`6/5, 3/2, 15/8`), uniform `|T_f(Y)| ≤ 1 + ln(25/16)`, unconditional tail bound `|R_K(X)| ≤ (1 + ln(25/16))/K` (`O(X⁻¹/²)` at `K = ⌊√X⌋₊`), exact tail swap, and reduced cutoff `K_X = ⌊√X e^{-a√(log X)}⌋₊` conditional explicitly on `MertensExpBound C_M c`. Short signed sum `k ≤ K_X` and standalone Casu–Casu RH remain `STRICTLY OPEN`.
- **Full `allowOpaque=true` re-audit (`ALLOW_OPAQUE_TRANSITIVE_AUDIT.json`):** Re-verified all **12/12** corpora including opaque theorem proof terms (**297** companion theorems + 6 frozen Hybrid targets: `energy_uncond_76`: 55,002, `energy_cond_13`: 61,124, `energy_ext_28`: 43,800, `basel_spectral_energy_14`: 54,123, `sawtooth_farey_gram_26`: 43,568, `littlewood_spectral_geometry_34`: 19,877, `farey_green_scale_39`: 60,759, `green_dual_energy_28`: 56,388, `farey_log_spectral_26`: 60,800, `farey_a11_ext_13`: 19,275, `hybrid_direct_closure`: 208,162, `hybrid_producer_5`: 208,144 — all `noneCnt=0`, `BAD=0`).
- **Mode energy shares (verified sum = 1):** `n=1`: `60.79%`, `n=2`: `15.20%`, `n=3`: `6.75%`, `n=4`: `3.80%`, `n=5`: `2.43%`, `n=6`: `1.69%`, tail `n ≥ 7`: `9.33%` (first 6 modes = `90.67%`).

## Verification & Provenance Files

- `ADDENDUM_NANODA_REPORT.json` — Original immutable receipt for Modules 1–8 (89 Dual-Nanoda theorems).
- `ADDENDUM_EXT_NANODA_REPORT.json` — Extension receipt for Modules 9–10 (28 Dual-Nanoda theorems).
- `BASEL_NANODA_REPORT.json` — Anti-circular Dual-Nanoda receipt for companion module `BaselSpectralEnergy.lean` (14 Dual-Nanoda theorems, `allowOpaque=true` audit over 54,123 constants).
- `SAWTOOTH_FAREY_GRAM_NANODA_REPORT.json` — Dual-Nanoda receipt for bridge module `SawtoothFareyGram.lean` (26 Dual-Nanoda theorems, `allowOpaque=true` audit over 43,568 constants).
- `LITTLEWOOD_SPECTRAL_GEOMETRY_NANODA_REPORT.json` — Dual-Nanoda receipt for standalone companion module `LittlewoodSpectralGeometry.lean` (34 Dual-Nanoda theorems, `allowOpaque=true` audit over 19,877 constants).
- `FAREY_GREEN_SCALE_NANODA_REPORT.json` — Dual-Nanoda receipt for companion extension modules `PrimeTensorGreenOperator.lean`, `FareyScaleDecomposition.lean`, and `FareyCriticalEnergyDivergence.lean` (39 Dual-Nanoda theorems, `allowOpaque=true` audit over 60,759 constants).
- `GREEN_DUAL_ENERGY_NANODA_REPORT.json` — Dual-Nanoda receipt for `NaturalCutoffGreenInverse.lean`, `LiouvilleGreenParity.lean`, and `GreenDualEnergy.lean` (28 Dual-Nanoda theorems, `allowOpaque=true` audit over 56,388 constants).
- `FAREY_LOG_SPECTRAL_NANODA_REPORT.json` — Dual-Nanoda receipt for `FareyDyadicSampling.lean`, `FareyLogarithmicEnergy.lean`, `FareySpectralResidueEnergy.lean`, and `FareyContinuousScaleEnergy.lean` (26 Dual-Nanoda theorems, `allowOpaque=true` audit over 60,800 constants).
- `FAREY_A11_EXT_NANODA_REPORT.json` — Dual-Nanoda receipt for `FareyA11Transfer.lean` and `FareyA11TailCancellation.lean` (13 Dual-Nanoda theorems, `allowOpaque=true` audit over 19,275 constants).
- `ALLOW_OPAQUE_TRANSITIVE_AUDIT.json` — Complete `allowOpaque=true` transitive constant & axiom re-audit across all **12/12** Energy Addendum, Basel, Sawtooth–Farey–Gram, Littlewood, Farey–Green–Scale, Green–Dual–Energy, Farey–Log–Spectral, Farey–A11, and frozen Hybrid–PTATG corpora (all `BAD=0`).
- `ADDENDUM_COMPILE_AUDIT.txt` — Complete compiler, grep, transitive audit, `leanchecker`, and Dual-Nanoda logs.
- `verify_energy_addendum.py` & `ENERGY_NUMERICAL_CHECKS.json` — Reproducible exact rational (`30/30` for `h=1..30`) and numeric checks (incl. `h=100,000` high-frequency share `0.44%` and Farey Fourier error `≤ 2.2e-15`).
- `PR2_CONSOLIDATED_SPEC.md` — Preserved analytical specification from PR #2 (`research/casu-casu-energy-addendum-20261229`).
- `SHA256SUMS` — Non-self-referential SHA-256 checksums for all published files (40 entries).
