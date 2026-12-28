# Casu–Casu Energy Addendum (Mathlib-Only Formalization)

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Role:** Formalization and verification assistance only  
**Toolchain:** Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), pure Mathlib `56a00585`  
**Status:** Additive companion archive — **does NOT modify frozen release `rh-hybrid-ptatg-v1.0` and does NOT create PTATG XXXIX.**

## Scientific Status Taxonomy

| Label | Meaning |
|---|---|
| `UNCONDITIONAL_STRUCTURE` | 7 pure-Mathlib modules (**76 exported theorems**), ZERO `RiemannHypothesis`, ZERO Hybrid/`grh-compact` imports, `lean -DwarningAsError=true`, `leanchecker`, and Dual-Nanoda verified (`visited=55,008, BAD=0`). |
| `CONDITIONAL_TRANSFER` | `EnergyToA11.lean` (**13 exported theorems**), using only pure Mathlib + 15 copied standalone pure-Mathlib dependencies (ZERO Hybrid/`grh-compact`), `leanchecker` and Dual-Nanoda verified (`visited=61,130, BAD=0`). All 6 conditional endpoints explicitly require `CollectiveEnergyBudget` as a hypothesis. |
| `PAPER_ONLY` | Asymptotic/analytic statements left outside this formalization as explicit hypotheses or provenance notes (listed below). |
| `OPEN` | **`CasuCasu.EnergyToA11.CollectiveEnergyBudget` (and therefore standalone Casu–Casu RH) remains `STRICTLY OPEN`.** Nothing here asserts or proves `CollectiveEnergyBudget` or an unconditional RH theorem. |

## Modules (8 Lean Files, 89 Dual-Nanoda-Verified Exported Theorems)

1. `CasuCasuEnergyCore.lean` (`UNCONDITIONAL_STRUCTURE`, 10 thms) — Finite Gram energy, exact prefix-sum identity, inverse-square tail weights, signed update, Euler stencil, and `slotCoeff`.
2. `DyadicEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 8 thms) — Shell energy, Cauchy–Schwarz prefix bounds, dyadic cross-coupling, and `J_{H, H·2^K} ≤ 5 ∑ Q_j`.
3. `GramArithmeticEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 6 thms) — `L²` Gram embedding `gramFun`, exact Cholesky/determinant factorization `det G = ∏ diag`, short rational directions bound, and finite torus Haar orthogonality.
4. `PrimeAllocation.lean` (`UNCONDITIONAL_STRUCTURE`, 17 thms) — Exact 3D `(d,e,m)` prime-slot allocation, harmonic-band doubling identity (`K*(y/2) = K*(y)/2` on `[5/4, 15/8)`), high-power elimination, coprime kernel, prime-tensor grouping, 4-term merge rule, and symmetric state-block matrix.
5. `KernelLocalization.lean` (`UNCONDITIONAL_STRUCTURE`, 17 thms) — Harmonic & divisor-pair counting, low-product localization (`X^{1/2+ε/2}` for A11, `X^{5/6}` for B13 given `|K₄(h)| ≤ 129 h³/192`), exact B13 Bernoulli/variation constants (`129/192 < 1`), coprime cubic bounds (`∏(1+p²)`, `∏(1+p²)²`), subpower product bound for `p ≤ (log X)^θ`, corner invariance, `K* = 1` plateau on `[5H/6, 7H/8]`, and unconditional `O(1)` top-band majorant.
6. `MertensTailEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 10 thms, incl. conditional `B → ∞` limit under explicit Mertens hypothesis) — Fourier identity `(1/π) ∫ exp(itu)/(1+t²) dt = exp(-|u|)` proved via Mathlib Fourier inversion, exact Bochner integral identity for `finiteMertensEnergy`, Fourier `L²` identity, `∑ μ(m)/m²` summability, finite point update, finite shell update, B14 exact prime-tail split (cutoff `N/p`), B13 tail-energy comparison, and conditional `N → ∞` dominated-convergence limit.
7. `CollectiveEnergy.lean` (`UNCONDITIONAL_STRUCTURE`, 8 thms) — Block projections, `ℓ²` contraction, zero-block-sum Rayleigh bound, unconditional Möbius high-frequency bound `Q_h(r_h) ≤ 8/h` (`L = ⌈√h⌉₊`), general `k`-block complement bound `8/(h·k²)`, Hermitian `shellGramMatrix`, and Courant–Fischer eigenvalue tail bound `#{j : λ_j > 8/(h·k²)} ≤ k`.
8. `EnergyToA11.lean` (`CONDITIONAL_TRANSFER`, 13 thms) — Parallelogram law, `blockAvgMobius`, explicit open `Prop` `CollectiveEnergyBudget`, `CollectiveEnergyBudget ↔ Mertens power bound` equivalence, conditional global energy bound, concrete independent finite Vaughan identity (`moebius_eq_neg_vaughan_sum`, `elemT_eq_neg_vaughanCoreSum_add_rem`, `vaughanRem_abs_le`), conditional A11 and `vaughanCoreSum` producers, and `riemannHypothesis_of_collective_energy_budget (hbudget : CollectiveEnergyBudget) : RiemannHypothesis`.

## Explicit `PAPER_ONLY` Items

- B13 piecewise-`C¹` integration-by-parts transfer `|K₄(h)| ≤ 129 h³ / 192` (kept as explicit hypothesis `hK`, matching B13's `CheckB13.lean` boundary).
- Squarefree density asymptotic `(18/π⁴) log²(25/16)` (requires `Q(x) = 6x/π² + O(√x)`).
- Fixed-`P` density lower bound `liminf L_P ≥ ρ_P² log²(21/20)`.
- Growing prime-set lower bound `L_{P_X} ≫ (log X)^{-2}` (requires PNT).
- Classical de la Vallée Poussin / Vinogradov Mertens bound for `B → ∞` (passed as an explicit hypothesis in `mertens_energy_tendsto_of_power_bound`).

## Verification Artifacts

- `ADDENDUM_NANODA_REPORT.json` — Machine-readable verification receipt (SHA-256 hashes of all 8 modules, toolchain binaries, Nanoda binaries, both local `.export` archives, and byte-identical stdout hashes).
- `ADDENDUM_COMPILE_AUDIT.txt` — Complete compiler, grep, transitive audit, `leanchecker`, and Dual-Nanoda log.
- `SHA256SUMS` — Non-self-referential SHA-256 checksums for all published files in this directory.

*(The two local `.export` proof archives — `379,878,205` and `442,078,514` bytes — and compiled `.olean` files are kept locally and excluded from Git.)*
