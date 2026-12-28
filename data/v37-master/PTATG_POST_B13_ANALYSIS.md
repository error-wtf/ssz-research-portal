# PTATG Post-B13 Quantitative Analysis & Standalone RH Status

**Human research originators:** Carmen Casu & Lino Casu  
**AI assistance:** Mathematical formalization and computational diagnostics (Antigravity / Codex / Lean 4.35.0-rc4 + Nanoda).  
**Status of standalone RH proof:** **`OPEN`** — numerical exploration never proves asymptotic zero locations.

## 1. Verified Formal Base (B11–B13, Lean 4.35.0-rc4 + Nanoda)

| Module | Theorems | Constants Checked | Axiom Check | Nanoda Receipt (`stdout-sha256`) |
| --- | ---: | ---: | --- | --- |
| `rh-green-v11-b11` | 17 | 75 | `propext, Quot.sound, Classical.choice` only | `cb6ec7e6…131f2` |
| `rh-green-v11-b12` | 22 | 43 | `propext, Quot.sound, Classical.choice` only | `64d665e4…c50fc` |
| `rh-green-v11-b13` | 19 | 36 | `propext, Quot.sound, Classical.choice` only | `1d1dcaa1…45fbd` |

## 2. Numerical Diagnostic Probe (`X ∈ [50, 2×10⁶]`, 120 Grid Points)

Source: `formal/ptatg_probe_results.json` (diagnostic only, NOT a proof).

- **Exact B11/B12 split identity error:** `max |T_W - (S_y + L_y)| = 5.30 × 10⁻²⁰` (machine precision).
- **Oscillatory cancellations (`X ≥ 1000`):**
  - Sign changes: `T_W`: 72, `S_y`: 71, `L_y`: 68 (`40` positive, `46` negative for `T_W`).
  - `max √X |T_W(X)| = 1.388 × 10⁻³`, `max √X |S_y(X)| = 4.335 × 10⁻⁴`, `max √X |L_y(X)| = 1.057 × 10⁻³`.
  - Median cancellation ratio `|T_W| / (|S_y| + |L_y|) ≈ 1.000` for `X ≥ 10⁵`, minimum `3.32 × 10⁻³`.
- **Empirical log-log scaling (`X ≥ 10⁴`):**
  - `slope(log |L_y| vs log log X) = -7.456`, `slope(log |S_y| vs log log X) = -6.777`.
  - `slope(log |T_W| vs log X) = -0.558` (finite-range sample, consistent with `O(X^{-1/2})`, proves nothing asymptotically).
- **40-zero explicit formula sanity check (`X ≥ 1000`):** correlation `0.999876`, max `√X` discrepancy `2.46 × 10⁻⁵`.
- **B13 bilinear kernel bound:** verified across `X ∈ {100, 400, 1024, 10000}` (`max |K|/h³ = 0.0845 < 129/192 = 0.6719` at `X=100`).

## 3. Exact Remaining Gap for Standalone PTATG RH

The open mathematical obligation remains the one-sided pointwise bound:
\[
T_W(X) = \sum_{n \ge 1} \frac{\mu(n)}{n} W(n/X) \ge -C_\varepsilon X^{-1/2+\varepsilon} \qquad (X \to \infty).
\]
Equivalently, in the hybrid separation:
- **Hybrid RH (`55e7c15`, `HybridAdapter18480.lean`)**: `PASS` via live replay with external theorem `eventually_primeError_le_rpow` (`grh-compact` `New/Main.lean:149`) and `entireL_ne_zero_of_primeError_le` (`New/Endgame/OneSidedCriterion.lean:28`).
- **Standalone Casu–Casu PTATG RH**: **`OPEN`** — requires an unconditional analytical bound on the B13 bilinear core sums `B_Q` (or an independent proof of the CM-Theta/Hecke-height theorem) without importing the external prime-error producer or assuming RH.
