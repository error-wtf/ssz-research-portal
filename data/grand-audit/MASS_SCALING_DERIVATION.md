# Mass-Scaling Derivation & Status of `ℓ` (V36)

**Date:** 2026-12-28  
**Reference value (80-dps `mpmath` + RK4 + DOP853 + Radau):** `L* = ℓ / μ = 2.712474425435331`, where `μ = GM / c²`.

## 1. Exact Scaling Symmetry of the V33 Vacuum ODE

The V33 dimensionless vacuum flow equation in `t = log b`:

$$\frac{dq}{dt} = q\,\frac{1 + e^{2t}(3q - 2)}{2 - q + e^{2t}(4 - 3q)}$$

is strictly invariant under the geometric rescaling

$$(\rho, \ell, \mu) \longmapsto (\lambda \rho, \lambda \ell, \lambda \mu), \qquad \lambda > 0.$$

Therefore, for the **unique critical separatrix** connecting the regular far-field branch (`y = -μ/ρ + O(ρ⁻⁵)`) to the inner asymptotic branch, the dimensionless ratio

$$L_* \equiv \frac{\ell}{\mu} \approx 2.712474425435331$$

is **mathematically fixed** as an eigenvalue of the vacuum boundary-value problem. Consequently:

$$M_* = \frac{\ell c^2}{L_* G}.$$

## 2. Classification of the Three Possible Interpretations of `ℓ`

| Hypothesis | Definition of `ℓ` | Derived or Extra Assumption? | Physical Consequence | Status |
|---|---|---|---|---|
| **H1: Universal constant `ℓ = ℓ_0`** | Single fixed fundamental length (e.g., `ℓ_P`, `ƛ_p`) | Standard constant assumption | Selects **only one critical mass** `M_*`. Cannot simultaneously place Sgr A\* (`4.297×10⁶ M☉`, `ℓ = 1.721×10¹⁰ m`) and M87\* (`6.6×10⁹ M☉`, `ℓ = 2.644×10¹³ m`, ratio `1,536×`) on the critical vacuum branch. | `OPEN` (no mass family without off-critical matter solutions) |
| **H2: Dynamical/mass-proportional `ℓ(M) = α·μ(M)`** | Effective scale proportional to gravitational radius `μ` (`α = L_*`) | **Extra hypothesis — NOT derived from vacuum ODE alone!** | Makes `δ = -0.061428` scale-invariant across all BH masses, matching Sgr A\* within `0.23σ` and M87\* with `α_ring = 1.110`. Requires an independent covariant origin (e.g., horizon-scale renormalization or self-consistent matter coupling). | `OPEN` / Extra hypothesis |
| **H3: Off-critical / coupled matter branches (`ℓ/μ ≠ L_*`)** | Fixed `ℓ_0`, varying `M` via coupled interior matter (`T_μν ≠ 0`) matching onto non-critical exterior | Requires solving `T09` & full covariant field equations | If regular interior solutions match onto a 1-parameter family of exterior ODE trajectories with `K = μ/ℓ ≠ K_*`, a true continuous mass family emerges without altering `ℓ_0`. Currently **unproven**. | `OPEN` |

## 3. Strict Scientific Policy
**No arbitrary mass-dependent fit `ℓ(M)` is introduced.** Any claim that `M_*` generalizes to arbitrary astrophysical black holes without either deriving `ℓ(M)` from first principles or constructing regular off-critical coupled solutions is explicitly disallowed.
