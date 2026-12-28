# SSZ V56 — Covariant Causal Segmentation Action Classification

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** SymPy/NumPy symbolic verification and Lean 4.35.0-rc4 formalization (zero `sorry`, standard axioms only).  
**Status:** `PARTIALLY_OBSTRUCTED` / `OPEN` (effective NEC vs. dynamical ghost rigorously separated; 7 candidate classes classified/counterexampled; unified covariant background-independent action reproducing M1 + V43 + V44 + V46 + V47 without ghost or strong-coupling obstruction remains **OPEN**).

---

## 1. Exact Exponential-Metric Ricci Identity & Effective NEC vs. Dynamical Ghost

For the static isotropic M1 (`W4 = 0`) metric
$$ds^2 = -e^{-2y(r)} dt^2 + e^{2y(r)}\bigl(dr^2 + r^2 d\Omega^2\bigr), \qquad y'' + \frac{2}{r}y' = 0,$$
SymPy computes the exact Ricci tensor, Ricci scalar, and effective Einstein-frame stress-energy (`8πG = 1`):
- $R_{rr} = -2 (y')^2$ (all other components $0$ modulo the harmonic equation).
- $R = -2 e^{-2y} (y')^2$.
- $\rho_{\mathrm{eff}} = -e^{-2y}(y')^2$, $p_r^{\mathrm{eff}} = -e^{-2y}(y')^2$, $p_t^{\mathrm{eff}} = +e^{-2y}(y')^2$.
- $\rho_{\mathrm{eff}} + p_r^{\mathrm{eff}} = -2 e^{-2y}(y')^2 < 0$ (exact effective NEC violation).

**Crucial distinction:** Effective NEC violation in $G_{\mu\nu} = 8\pi G T_{\mu\nu}^{\mathrm{eff}}$ alone does **not** imply a propagating ghost ($Q_S < 0$) in non-minimally coupled or modified-matter formulations. For any conformal scalar-tensor action $S = \int\sqrt{-g}\,[F(Y)R + P(Y)X]$ (with $X = -\frac{1}{2}g^{\mu\nu}\nabla_\mu Y\nabla_\nu Y$), transforming to Einstein frame $\tilde g_{\mu\nu} = F(Y)g_{\mu\nu}$ yields the exact kinetic coefficient:
$$K_E(Y) = \frac{P_X}{F} + \frac{3}{2}\left(\frac{F_Y}{F}\right)^2.$$
- Pure Brans–Dicke / $f(R)$ ($P_X = 0, F > 0, F_Y \neq 0$) keeps $K_E > 0$ (ghost-free).
- Reproducing the exact static exponential metric ($\sigma = -1 \implies K_E = -2$) forces
  $$P_X = -2F - \frac{3}{2}\frac{F_Y^2}{F} < 0,$$
  so **no** conformally coupled single-scalar $F(Y)R + P(Y)X$ action realizes the exact static exponential metric without an Einstein-frame kinetic ghost.

---

## 2. K-Essence Concavity No-Go, DBI Causal Completion & Sign Mismatch

For general $P(X)$ with $X = -\frac{1}{2}g^{\mu\nu}\nabla_\mu Y\nabla_\nu Y$:
- Static radial characteristic speed ($X < 0$): $c_r^2 = \dfrac{P_X + 2XP_{XX}}{P_X}$.
- Cosmological FLRW sound speed ($X > 0$): $c_s^2 = \dfrac{P_X}{P_X + 2XP_{XX}}$.

Exact verified results (`numerical/V56_COVARIANT_ACTION_RESULTS.json`):

| Candidate | $P(X)$ | Static $c_r^2$ ($X<0$) | FLRW $c_s^2$ ($X>0$) | V33 ODE compatibility |
| --- | --- | --- | --- | --- |
| V33 quartic | $X - 2\ell^2 X^2$ | $\dfrac{1+6\ell^2 s}{1+2\ell^2 s} \in (1,3)$ (**superluminal**) | $\dfrac{1-4\ell^2 X}{1-12\ell^2 X}$ (diverges at $X=\frac{1}{12\ell^2}$) | Exact (by construction) |
| Causal DBI | $-\Lambda^4\!\left(\sqrt{1-2X/\Lambda^4}-1\right)$ | $\dfrac{\Lambda^4}{\Lambda^4-2X}\in(0,1)$ (causal) | $1-\dfrac{2X}{\Lambda^4}\in(0,1)$ (causal) | **Opposite $X^2$ sign** ($P_{XX}>0$) |
| Anti-DBI | $+\Lambda^4\!\left(\sqrt{1+2X/\Lambda^4}-1\right)$ | $\dfrac{\Lambda^4}{\Lambda^4+2X} > 1$ (**superluminal**) | $1+\dfrac{2X}{\Lambda^4} > 1$ (**superluminal**) | Matches sign, violates causality |
| Cuscuton | $\mu_c^2\sqrt{2X}$ | Instantaneous / non-dynamical | $P_X+2XP_{XX}\equiv 0$ (0 extra DOF) | No smooth static V33 $Y'(r)$ |

---

## 3. Einstein-Aether & Khronometric (`GW170817`-Luminal) Limits

From Jacobson–Mattingly / Foster–Jacobson:
- $c_T^2 = (1 - c_{13})^{-1}$, so GW170817 ($c_T = 1$) fixes $c_{13} = 0$ ($c_3 = -c_1$).
- $G_N / G_{\text{ae}} = (1 - c_{14}/2)^{-1}$; $G_{\text{cosmo}}/G_{\text{ae}} = (1 + (c_{13}+3c_2)/2)^{-1}$.
- In hypersurface-orthogonal khronometric gravity ($\alpha_K = c_{14}, \beta_K = c_{13} = 0, \lambda_K = c_2$):
  - Matching V51's static exponential metric lapse equation requires $\alpha_K = 2$, reproducing the exact strong-coupling divergence $G_N/G_{\text{ae}} \to \infty$ and $s_0^2 \to 0$.
  - Imposing exact BBN equality $G_{\text{cosmo}} = G_N$ forces $\lambda_K = -\alpha_K/3$, which yields $s_0^2 = -\frac{1}{3} < 0$ (**Laplacian/gradient instability**).
  - Causal Einstein-aether corners exist for $0 < \alpha_K \ll 1, \lambda_K > 0$ (with small $|G_{\text{cosmo}}/G_N - 1|$), but they depart from GR only at $O(\alpha_K)$ and do **not** produce M1's $R_{\text{ph}} = 2.368\,\mu$.

---

## 4. Counterexamples & Remaining Open Viable Routes

Seven explicit counterexamples are cataloged in `counterexamples/V56_COUNTEREXAMPLES.json` (`CE-V56-01` through `CE-V56-07`). The remaining **unexcluded** (but **unsolved**) directions are:
1. **Luminal Horndeski with kinetic gravity braiding** ($G_{4,X}=0, G_5=\text{const}$, retaining $G_3(Y,X)\Box Y$).
2. **Kinetic-density / bimetric formulations** built on $C^{\mu\nu} = \sqrt{-g}\,g^{\mu\nu}$ (with exact identity $\det C = \det g$ formalized in `V56CovariantSegmentationAction.lean`).
3. **Non-endpoint-factorized 4-channel relational traversal dynamics** (`V61–V67`, Hadamard–Lorentz bridge $J = I_4 - \frac{1}{2}\mathbf 1\mathbf 1^\top$).
4. **Higher-derivative / non-local EFT** valid below an explicit UV cutoff $\Lambda$.
