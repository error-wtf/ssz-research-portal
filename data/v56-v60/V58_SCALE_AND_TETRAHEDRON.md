# SSZ V58 — Universal Gravitational Segmentation Scale and Geometric Universality

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**Computational Artifacts:**
- Symbolic/numerical driver: [v58_universal_scale.py](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/symbolic/v58_universal_scale.py)
- Verified machine-readable output: [V58_UNIVERSAL_SCALE_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/numerical/V58_UNIVERSAL_SCALE_RESULTS.json)
- Read-only upstream inputs verified: [V53_UNIVERSAL_SCALE_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v51_v55/V53_UNIVERSAL_SCALE_RESULTS.json), [v53_universal_scale_analysis.py](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v51_v55/v53_universal_scale_analysis.py), [V42_V50_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v50/V42_V50_RESULTS.json)

**Epistemic standard:** Zero numerology; zero object-specific parameter fitting; exact SymPy 1.14.0 tensor/series proofs, 50-dps `mpmath` evaluation, and SciPy `DOP853` (`rtol=1e-11, atol=1e-13`) ODE integrations.

---

## 1. Algebraic & Tensor Proof of Regular Tetrahedral Isotropy (and Exact $k=4$ Disproof)

### 1.1 Exact Geometry and Symmetry Group $T_d$
Embed the regular tetrahedron in $\mathbb{R}^3$ via its cube-diagonal unit vectors:
$$\mathbf{n}_1 = \frac{1}{\sqrt{3}}(1,1,1),\quad \mathbf{n}_2 = \frac{1}{\sqrt{3}}(1,-1,-1),\quad \mathbf{n}_3 = \frac{1}{\sqrt{3}}(-1,1,-1),\quad \mathbf{n}_4 = \frac{1}{\sqrt{3}}(-1,-1,1).$$
Verified symbolically:
- $|\mathbf{n}_a|^2 = 1$ for all $a \in \{1,2,3,4\}$,
- $\mathbf{n}_a \cdot \mathbf{n}_b = -\tfrac{1}{3}$ for $a \neq b$ (tetrahedral angle $\arccos(-\tfrac{1}{3}) = 109.47122063^\circ$, edge length $2\sqrt{6}/3$),
- All $4! = 24$ permutations of $\{\mathbf{n}_1,\dots,\mathbf{n}_4\}$ are realized by orthogonal matrices $R \in O(3)$: **12 proper rotations ($T$, $\det R = +1$)** and **12 improper reflections/rotoreflections ($\det R = -1$)**, confirming the full point group is $T_d$ (order 24).

### 1.2 Exact Moment Tensors $T^{(k)}_{i_1\cdots i_k} = \sum_{a=1}^4 n_{a,i_1}\cdots n_{a,i_k}$ and $M^{(k)} = \frac{1}{4}T^{(k)}$

| Rank $k$ | Exact Tensor $T^{(k)}$ (cube-diagonal basis) | Exact $S^2$ Target $\sum 1 \cdot \langle u^{\otimes k}\rangle_{S^2}$ | Isotropic? | Norm $\|M^{(k)} - M^{(k)}_{\text{iso}}\|_F^2$ |
| ---: | --- | --- | :---: | ---: |
| **1** | $T_i = 0$ | $0$ | **YES** | $0$ |
| **2** | $T_{ij} = \frac{4}{3}\delta_{ij}$ | $\frac{4}{3}\delta_{ij}$ | **YES** | $0$ |
| **3** | $T_{ijk} = \frac{4\sqrt{3}}{9}|\varepsilon_{ijk}|$ (6 perms of $(0,1,2)$) | $0$ | **NO** ($O(3)\!\to\! T_d$) | $\frac{2}{9}$ |
| **4** | $T_{ijkl} = \frac{4}{9}(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}) - \frac{8}{9}\delta_{ijkl}$ | $\frac{4}{15}(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})$ | **NO** ($O(3)\!\to\! O_h$) | $\frac{8}{135}$ |
| **5** | non-zero (odd) | $0$ | **NO** | $\frac{20}{81}$ |
| **6** | non-zero (even) | isotropic rank-6 | **NO** | $\frac{184}{1701}$ |

**Theorem 1.1 (Exact Disproof of 4th-Rank Isotropy of the Regular Tetrahedron in $\mathbb{R}^3$).**  
Contrary to the informal assumption that $T^{(4)}$ of a regular tetrahedron is isotropic, SymPy proves identically:
- $T_{0000} = T_{1111} = T_{2222} = \frac{4}{9}$ and $T_{0011} = T_{0022} = T_{1122} = \frac{4}{9}$, so $T_{0000}/T_{0011} = 1 \neq 3$.
- Subtracting the unique isotropic target $T^{(4)}_{\text{iso},ijkl} = \frac{4}{15}(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})$ leaves a **completely symmetric, traceless** ($\delta^{kl} D_{ijkl} = 0$) $\ell = 4$ harmonic tensor $D_{ijkl}$ with orientation-invariant Frobenius norm squared
  $$\|D^{(4)}\|_F^2 = \frac{128}{135} \quad \text{(identical in both cube-diagonal and vertex-up embeddings!)}.$$
- Equivalently, the regular tetrahedron in $\mathbb{R}^3$ is a **spherical 2-design**, NOT a 3-design and NOT a 4-design.

### 1.3 Directional Polynomials and Crucial Link to V33

1. **Order $O(\Phi^2)$ (strictly isotropic):**  
   $$g_2(\mathbf{u}) := \frac{1}{4}\sum_{a=1}^4 (\mathbf{n}_a\cdot\mathbf{u})^2 = \frac{1}{3}|\mathbf{u}|^2.$$
2. **Order $O(\Phi^3)$ (non-zero $T_d$ anisotropy if odd terms exist):**  
   $$g_3(\mathbf{u}) := \frac{1}{4}\sum_{a=1}^4 (\mathbf{n}_a\cdot\mathbf{u})^3 = \frac{2\sqrt{3}}{3}\,u_x u_y u_z, \qquad \langle g_3\rangle_{S^2} = 0.$$
   - Exact stabilizer in $O(3)$ is $T_d$ ($g_3(R\mathbf{u}) = +g_3(\mathbf{u})$ for all 24 $R \in T_d$); flips sign under parity $-\mathbb{I}$ and under $R_z(\pi/2) \in SO(3)$.
   - Ranges over $[-\frac{2}{9}, +\frac{2}{9}]$ (max at vertices $+\mathbf{n}_a$, min at $-\mathbf{n}_a$, zero along coordinate axes $(1,0,0)$).
3. **Order $O(\Phi^4)$ — Two Distinct Ways to Build the V33 Quartic Term:**
   - **Direct 4-direction average (ANISOTROPIC!):**
     $$g_4(\mathbf{u}) := \frac{1}{4}\sum_{a=1}^4 (\mathbf{n}_a\cdot\mathbf{u})^4 = \frac{1}{9}\Bigl(3|\mathbf{u}|^4 - 2(u_x^4 + u_y^4 + u_z^4)\Bigr), \qquad \langle g_4\rangle_{S^2} = \frac{1}{5}.$$
     Because $k=4$ is even, $g_4$ is invariant under the full octahedral group $O_h$ (including parity and $R_z(\pi/2)$), NOT $O(3)$. Its extrema on $S^2$ are $\min = \frac{1}{9}$ (coordinate/edge-midpoint axes), saddle $\frac{2}{9}$ (face diagonals), $\max = \frac{7}{27}$ (vertices $\pm\mathbf{n}_a$) — a ratio of $\mathbf{7/3 = 2.333}$ (**$-44.44\%$ to $+29.63\%$** around the spherical mean $\frac{1}{5}$!).
   - **Squared 2nd-moment average (strictly $O(3)$-ISOTROPIC!):**
     $$\Bigl[\frac{1}{4}\sum_{a=1}^4 (\mathbf{n}_a\cdot\nabla Y)^2\Bigr]^2 = \frac{1}{9}\bigl|\nabla Y\bigr|^4.$$
     This reproduces the isotropic V33 quartic term $\frac{1}{2}\ell^2(\nabla Y)^4$ **exactly** without any $T_d$ or $O_h$ residual!
   - **Continuous $SO(3)$ Haar-averaged ensemble:** By Schur's lemma, averaging over uniformly random orientations $R \in SO(3)$ annihilates $T^{(3)}$ and every traceless $\ell \ge 1$ harmonic (including $D^{(4)}$), restoring exact isotropy at every order $k$ with $\langle g_4(R\mathbf{u})\rangle_{SO(3)} = \frac{1}{5}|\mathbf{u}|^4$.

### 1.4 Exact Spherical Design Comparison

| Polytope ($d$, $N$) | $t$-design | `err1^2` | `err2^2` | `err3^2` | `err4^2` | `err5^2` | `err6^2` |
| --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Equilateral triangle ($\mathbb{R}^2, 3$) | 2 | 0 | 0 | $1/4$ | **0** | — | — |
| Regular tetrahedron ($\mathbb{R}^3, 4$) | 2 | 0 | 0 | $2/9$ | $8/135$ | $20/81$ | $184/1701$ |
| Regular octahedron ($\mathbb{R}^3, 6$) | 3 | 0 | 0 | 0 | $2/15$ | 0 | $4/21$ |
| Regular cube ($\mathbb{R}^3, 8$) | 3 | 0 | 0 | 0 | $8/135$ | 0 | $184/1701$ |
| Cuboctahedron / tet edges ($\mathbb{R}^3, 12$) | 3 | 0 | 0 | 0 | $1/120$ | 0 | $23/672$ |
| **Regular icosahedron ($\mathbb{R}^3, 12$)** | **5** | **0** | **0** | **0** | **0** | **0** | $16/525$ |
| Regular 4-simplex ($\mathbb{R}^4, 5$) | 2 | 0 | 0 | $3/16$ | $5/64$ | — | — |

The regular icosahedron ($H_3$ symmetry, coordinates $(0,\pm 1,\pm\varphi)$ cyclic) is the minimal Platonic spherical 5-design in $\mathbb{R}^3$, achieving exact $k=4$ (and $k=5$) isotropy. Notice the cube shares the exact same even-moment anisotropy (`8/135`, `184/1701`) as the tetrahedron because $C_8 = T_4 \cup (-T_4)$.

### 1.5 Recursive / Renormalization Fixed Points & Anti-Numerology Audit
For $f(x) = 1 + 1/x$: the unique positive fixed point is the golden ratio $\varphi = \frac{1+\sqrt{5}}{2} = 1.61803398874989484820458683437\dots$ with multiplier $f'(\varphi) = -\varphi^{-2} = -0.38196601125010515$ ($|f'(\varphi)| < 1$, linearly attracting).

Comparing against $L_* = 2.712474425435331$ (continued fraction $[2; 1, 2, 2, 10, 1, 5, 5, 13, 1, \dots]$):

| Constant | Value | $L_* - \text{val}$ | Rel. diff (%) | Exact match? |
| --- | ---: | ---: | ---: | :---: |
| $\varphi$ | $1.6180339887$ | $+1.094440$ | $+67.64\%$ | **NO** |
| $\varphi^2$ | $2.6180339887$ | $+0.094440$ | $+3.61\%$ | **NO** |
| $\varphi^3$ | $4.2360679775$ | $-1.523594$ | $-35.97\%$ | **NO** |
| $1 + \sqrt{2}$ (silver) | $2.4142135624$ | $+0.298261$ | $+12.35\%$ | **NO** |
| Supergolden ($x^3-x^2-1=0$) | $1.4655712319$ | $+1.246903$ | $+85.08\%$ | **NO** |
| $e$ | $2.7182818285$ | $-0.005807$ | $-0.214\%$ | **NO** |
| $\sqrt{7}$ | $2.6457513111$ | $+0.066723$ | $+2.52\%$ | **NO** |

**Exact non-numerological roles of $\varphi$:** (i) attracting fixed point of $x = 1 + 1/x$; (ii) coordinate generator of the $H_3$ icosahedron (minimal Platonic 5-design in $\mathbb{R}^3$); and (iii) exact algebraic $W_4 = 0$ ISCO root $q_{\text{ISCO}} = (3-\sqrt{5})/4 = 1/(2\varphi^2)$, giving $R_{\text{ISCO}}/\mu = 2\varphi^2 \exp(1/(2\varphi^2)) = 6.3379402648563467226$ (matching V53 JSON to $8.9\times 10^{-16}$). No link to $L_*$ exists.

---

## 2. Exact Classification Theorem of Curvature-Invariant Scaling Families

### 2.1 Curvature Invariants Computed Directly in SymPy
From the Schwarzschild metric $ds^2 = -(1-2\mu/r)dt^2 + (1-2\mu/r)^{-1}dr^2 + r^2 d\Omega^2$:
- $R_{ab} = 0$, $R = 0$, $C_{abcd} = R_{abcd}$,
- $K = R_{abcd}R^{abcd} = C^2 = \dfrac{48\mu^2}{r^6}$,
- $I_3 = R^{ab}{}_{cd}R^{cd}{}_{ef}R^{ef}{}_{ab} = \dfrac{96\mu^3}{r^9}$, with $I_3^2 / K^3 = \frac{1}{12} = \text{const}$ (Petrov type D vacuum has only **one** independent algebraic real invariant $\mu/r^3$),
- $I_2 = \nabla_e R_{abcd}\nabla^e R^{abcd} = \dfrac{720\mu^2(r - 2\mu)}{r^9}$,
- $g^{ab}\nabla_a K\,\nabla_b K = \dfrac{82944\mu^4(r - 2\mu)}{r^{15}}$,
- **Dimensional correction flag:** $\bigl(K / (dK/dr)^2\bigr)^{1/2} = \dfrac{\sqrt{3}\,r^4}{72\mu}$ has dimension $[L^3]$ (NOT dimensionless and NOT $r/6$!). The true length-dimension $[L]$ ratio is
  $$\ell_{\nabla K} := \left(\frac{K^2}{g^{ab}\nabla_a K\,\nabla_b K}\right)^{1/2} = \frac{r}{6\sqrt{1 - 2\mu/r}} \xrightarrow{r\gg 2\mu} \frac{r}{6}.$$
- **Cartan/Karlhede pair $(K, I_2)$:**
  $$\sqrt{\frac{K}{I_2}} = \frac{r}{\sqrt{15(1 - 2\mu/r)}},\qquad W := \frac{K^{3/2}}{I_2} = \frac{4\sqrt{3}}{15}\frac{\mu}{r - 2\mu} \xrightarrow{r\gg 2\mu} \frac{4\sqrt{3}}{15}\frac{\mu}{r}.$$

From flat FLRW $ds^2 = -d\tau^2 + a(\tau)^2 d\mathbf{x}^2$:
- $R = 12H^2 + 6\dot{H}$ (de Sitter: $12H^2$, EdS: $3H^2$, radiation: $0$),
- $K = 12H^4 + 12(H^2 + \dot{H})^2$ (de Sitter: $24H^4$, EdS: $15H^4$, radiation: $24H^4$).

### 2.2 Theorem 2.1 — Exact Kretschmann Family $\ell_{\text{eff}} = \alpha L_0^{1-4p} K^{-p}$
In the V33 quartic ratio $\varepsilon_4(r) := \ell_{\text{eff}}^2 (\mu/r^2)^2$:
$$\varepsilon_4(r) = \alpha^2 \cdot 48^{-2p}\, L_0^{2-8p}\, \mu^{2-4p}\, r^{12p-4} = \alpha^2 \cdot 48^{-2p}\left(\frac{L_0}{\mu}\right)^{2-8p}\left(\frac{\mu}{r}\right)^{4-12p},$$
and at $r = 2\mu$:
$$\frac{\ell_{\text{eff}}(2\mu)}{\mu} = \alpha \left(\frac{4}{3}\right)^p \left(\frac{L_0}{\mu}\right)^{1-4p}.$$

1. **Uniqueness of mass-universal exponent:** $L_0$ drops out **if and only if** $1 - 4p = 0 \iff p = \tfrac{1}{4}$.
2. **Exact 1PN violation at $p = \tfrac{1}{4}$ (and refinement of V53 shorthand):** At $p = \tfrac{1}{4}$, $r^{12p-4} = r^{-1}$ and $\varepsilon_4 = c_K (\mu/r)$ with $c_K = \alpha^2/\sqrt{48} = L_H^2 / 8$ (where $L_H = \ell_{\text{eff}}(2\mu)/\mu$). Solving the isotropic M1+V33 weak-field series in SymPy yields:
   $$A(z) = 1 - 2z + (2 + 2c_K)z^2 + \left(-\tfrac{4}{3}-\tfrac{19}{3}c_K-8c_K^2\right)z^3, \quad B(z) = 1 + 2z + (2 - 2c_K)z^2 + O(z^3),$$
   $$A(U) = 1 - 2U + 2c_K U^2 + \left(-\tfrac{1}{3}-\tfrac{1}{3}c_K-8c_K^2\right)U^3, \quad U = \mu/R.$$
   **Exact refinement of V53's shorthand "Cassini":** in the isotropic M1 ansatz ($A = e^{2Y}, B = e^{-2Y}$), $p = \tfrac{1}{4}$ preserves **$\gamma_{\text{PPN}} = 1$** identically at $O(U)$, while shifting **$\beta_{\text{PPN}} = 1 + c_K = 1 + L_H^2/8$**. At $L_H = L_* = 2.7124744$ ($\alpha = 2.524242$):
   - $c_K = \beta_{\text{PPN}} - 1 = \mathbf{+0.919690}$ — **violates MESSENGER** ($|\beta-1| \le 1.8\times 10^{-5}$) by **$\mathbf{51{,}093.9\times}$**!
   - Nordtvedt $\eta_N = 4\beta - \gamma - 3 = 4c_K = \mathbf{3.678759}$ — **violates LLR** ($|\eta_N| \le 4.4\times 10^{-4}$) by **$\mathbf{8{,}360.8\times}$**!
   - Mercury 1PN perihelion precession factor $(2+2\gamma-\beta)/3 = 1 - c_K/3 = \mathbf{0.693437}$ (**$-30.66\%$ shift**!).
   - Enforcing MESSENGER forces $\alpha \le 0.011167$ ($L_H \le 0.01200$), destroying the $L_*$ branch and collapsing back to $W_4 = 0$ ($b_{\text{crit}}/\mu = 5.4366$, $+4.63\%$ vs GR).
3. **Failure for ALL $p \neq \tfrac{1}{4}$:** Across the BH span ($10\,M_\odot \to \text{M87}^*$, ratio $6.5\times 10^8$, $8.813$ decades) and Earth$\to\text{M87}^*$ ($2.164\times 10^{15}$, $15.335$ decades), $\ell_{\text{eff}}/\mu \propto \mu^{4p-1}$ shifts by $(4p-1)\Delta\log_{10}\mu$ decades:

| $p$ | $L_0$ exp. | $\varepsilon_4$ PN order | $\Delta\log_{10}(\ell/\mu)$ BHs | $\Delta\log_{10}(\ell/\mu)$ Earth$\to$M87* | Both zero-$g$ $\to 0$? |
| ---: | ---: | --- | ---: | ---: | :---: |
| $-1$ | $+5$ | $u^{16}$ | $-44.06$ | $-76.68$ | YES |
| $-1/2$ | $+3$ | $u^{10}$ | $-26.44$ | $-46.01$ | YES |
| $0$ | $+1$ | $u^4$ (4PN) | $-8.81$ | $-15.34$ | YES |
| $1/8$ | $+1/2$ | $u^{2.5}$ | $-4.41$ | $-7.67$ | YES |
| **$1/4$** | **$0$** | **$u^1$ (1PN $\beta$!)** | **$0.00$** | **$0.00$** | YES |
| $1/3$ | $-1/3$ | $u^0$ (0PN!) | $+2.94$ | $+5.11$ | NO ($r\!\to\!\infty$) |
| $1/2$ | $-1$ | $u^{-2}$ | $+8.81$ | $+15.34$ | NO ($\mu\!\to\!0, r\!\to\!\infty$) |
| $1$ | $-3$ | $u^{-8}$ | $+26.44$ | $+46.01$ | NO |

### 2.3 Theorem 2.2 — General Derivative/Polynomial Curvature No-Go & Overlap No-Go
- **General invariant** $I = c\,\mu^m / r^{2m+s}$ ($[I] = L^{-(2m+s)}$): mass universality fixes $p = 1/(2m+s)$, forcing
  $$N_{\text{PN}} = \frac{2(m+s)}{2m+s}.$$
  - For **all** algebraic Riemann invariants ($s = 0$: $K$, $C^2$, $I_3$, $R^m$, any algebraic $f(\text{Riem})$): **$N_{\text{PN}} = 1$ identically** (1PN violation!).
  - For first-derivative $I_2 = (\nabla R)^2$ ($m=2, s=2$): **$N_{\text{PN}} = \frac{4}{3}$** (still $< 2$; 1PN-violating!).
  - Only derivative **ratios** eliminating $m$ ($m_{\text{eff}} = 0$, e.g. $\sqrt{K/I_2} \sim r$) reach $N_{\text{PN}} = 2$, and Cartan/Karlhede products $\ell_{\text{eff}} = \alpha \sqrt{K/I_2}\,(K^{3/2}/I_2)^n$ achieve **$N_{\text{PN}} = 2 + 2n$** ($4\text{PN}$ at $n=1$).
- **Ricci matter invariants ($R, R_{ab}R^{ab}$):** vanish identically in vacuum ($R_{ab}=0$), so $\ell_{\text{eff}} \propto R^{-p}$ either vanishes identically in vacuum ($p < 0$, reverting to $W_4=0$) or diverges ($p > 0$).
- **Arbitrary-function tidal-curvature overlap no-go:** Even allowing an arbitrary smooth function $\ell_{\text{eff}} = L_0\,g(L_0^2 \mu/r^3)$ built from algebraic curvature invariants, the ordering of $\mu/r^3$ ($\text{m}^{-2}$) is:
  $$\underbrace{1.357\times 10^{-27}}_{\text{M87}^* (2\mu)} < \underbrace{2.367\times 10^{-25}}_{\text{Earth GPS}} < \underbrace{1.071\times 10^{-24}}_{\text{Cassini }1.6R_\odot} < \underbrace{4.385\times 10^{-24}}_{\text{Sun limb}} < \underbrace{1.715\times 10^{-23}}_{\text{Earth surface}} < \underbrace{3.105\times 10^{-21}}_{\text{Sgr A}^* (2\mu)}.$$
  Solar-System tests sit **strictly inside** the horizon band $[\text{M87}^*, \text{Sgr A}^*]$, blocking any algebraic curvature switch-off between the two EHT black holes!

### 2.4 Scale-Invariant 2PN & Nonlocal Candidates (Exact SymPy + DOP853)
1. **$\ell_{\text{eff}} = \alpha r$ (F5; covariantized as $\alpha |K|/|\nabla K| = \frac{\alpha r}{6\sqrt{1-2\mu/r}}$, F4):**
   - $\gamma_{\text{PPN}} = 1$, $\beta_{\text{PPN}} = 1$, exact areal expansion $A(U) = 1 - 2U + \frac{4\alpha^2 - 1}{3} U^3 + O(U^4)$ ($\alpha = \frac{1}{2}$ cancels the 2PN $U^3$ residual against GR!).
   - Mass-universal DOP853 ODE sweep ($p + 2\alpha^2 e^{2Y} z^2 p^3 = F$, $dY/dz=-p$, $dF/dz = -\alpha^2 e^{2Y} z^2 p^4$):
     - $\alpha = 0$: $R_{\text{ph}}/\mu = 3.2974$, $b_{\text{crit}}/\mu = 5.4366$ ($+4.63\%$ vs GR)
     - $\alpha = 0.5$: $R_{\text{ph}}/\mu = 3.1845$, $b_{\text{crit}}/\mu = 5.3239$ ($+2.46\%$ vs GR)
     - $\alpha = 0.75$: $R_{\text{ph}}/\mu = 3.0594$, $b_{\text{crit}}/\mu = 5.1940$ ($-0.04\%$ vs GR)
     - $\alpha = 1.0$: $R_{\text{ph}}/\mu = 2.9073$, $b_{\text{crit}}/\mu = 5.0291$ ($-3.22\%$ vs GR)
     - $\alpha = 1.5$: $R_{\text{ph}}/\mu = 2.5719$, $b_{\text{crit}}/\mu = 4.6376$ ($-10.75\%$ vs GR)
   - **Obstruction:** Plain $r$ is non-covariant; covariant $|K|/|\nabla K|$ requires 6th-order metric derivatives and diverges at $r=2\mu$, multi-body tidal saddles ($\nabla K=0$), and de Sitter space.
2. **$\ell_{\text{eff}} = \alpha |Y|/|\nabla Y|$ (sigma-model $\mathcal{L} = \frac{1}{2}(1+\alpha^2 Y^2)(\nabla Y)^2$):**
   - Exact canonical transform $d\tilde{Y} = \sqrt{1+\alpha^2 Y^2}\,dY \implies \tilde{Y} = -\mu/r$. $\gamma_{\text{PPN}}=\beta_{\text{PPN}}=1$, $A(U) = 1 - 2U + \frac{\alpha^2-1}{3}U^3 + O(U^4)$ ($\alpha=1$ cancels 2PN; gives $b_{\text{crit}}/\mu = 5.2099$, $+0.264\%$ vs GR). Breaks shift symmetry and removes the $L_*$ quartic self-interaction.
3. **Quasilocal Misner–Sharp mass $\ell_{\text{eff}} = L_* G M_{\text{MS}}/c^2$ (F6):**
   - Exact universal $L = L_*$ across all isolated bodies, 4PN suppressed ($\gamma = \beta = 1$), exact reproduction of V53 $L_*$ values ($R_{\text{ph}}/\mu = 2.36788491$, $b_{\text{crit}}/\mu = 4.87696498$).
   - **Obstruction:** Nonlocal (requires an enclosing 2-sphere), and at the Hubble sphere $R = c/H_0$ gives $\ell H_0/c = L_*/2 = 1.3562 > 0.4082$ (violating V47's stability bound, diverging as $R^3$ beyond $c/H_0$).

---

## 3. Uniform Evaluation Across All 8 Astrophysical Regimes & Zero-Gravity Limit

All families applied **unchanged** with no object-specific retuning. Entries show `L_eff = ell_eff/mu` (top) and `eps4 = ell_eff^2 (mu/r^2)^2` (bottom). For Cosmology ($H_0 = 70\,\text{km/s/Mpc}$, $c/H_0 = 1.3215\times 10^{26}\,\text{m}$, V47 bound $\ell_{\max} = c/(\sqrt{6}H_0) = 5.3951\times 10^{25}\,\text{m}$), entries show `ell_eff*H0/c` and `eps4_cosmo`.

| Regime ($r$, $u=\mu/r$) | `F0a` ($\ell_0^{\text{SgrA*}}$) | `F0b` ($\ell_0^{\text{M87*}}$) | `F1` ($\alpha_* K^{-1/4}$) | `F2` ($\ell_P^3 K^{1/2}$) | `F3b` ($R^{-1/2}$) | `F5` ($\ell=r$) | `F6` ($L_* M_{\text{MS}}$) | `F7` (Cartan $n\!=\!1$) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **Earth surf.** ($6.37\times 10^6$, $6.96\times 10^{-10}$) | $3.88\times 10^{12}$ / $3.54\times 10^{-12}$ | $5.87\times 10^{15}$ / $8.09\times 10^{-6}$ | $5.22\times 10^{13}$ / $6.40\times 10^{-10}$ | $1.13\times 10^{-124}$ / $3.00\times 10^{-285}$ | $2.22\times 10^{13}$ / $1.16\times 10^{-10}$ | $1.44\times 10^9$ / $4.85\times 10^{-19}$ | **$2.712$** / $1.73\times 10^{-36}$ | $2.712$ / $1.73\times 10^{-36}$ |
| **Earth GPS** ($2.66\times 10^7$, $1.67\times 10^{-10}$) | $3.88\times 10^{12}$ / $1.17\times 10^{-14}$ | $5.87\times 10^{15}$ / $2.68\times 10^{-8}$ | $4.44\times 10^{14}$ / $1.54\times 10^{-10}$ | $1.56\times 10^{-126}$ / $1.89\times 10^{-291}$ | **DIV** ($R\!=\!0$) | $5.99\times 10^9$ / $2.79\times 10^{-20}$ | **$2.712$** / $5.72\times 10^{-39}$ | $2.712$ / $5.72\times 10^{-39}$ |
| **Sun 1 AU** ($1.50\times 10^{11}$, $9.87\times 10^{-9}$) | $1.17\times 10^7$ / $1.29\times 10^{-18}$ | $1.76\times 10^{10}$ / $2.95\times 10^{-12}$ | $9.78\times 10^{11}$ / $9.08\times 10^{-9}$ | $8.74\times 10^{-138}$ / $7.25\times 10^{-307}$ | **DIV** ($R\!=\!0$) | $1.01\times 10^8$ / $9.74\times 10^{-17}$ | **$2.712$** / $6.98\times 10^{-32}$ | $2.712$ / $6.98\times 10^{-32}$ |
| **Sun limb** ($6.96\times 10^8$, $2.12\times 10^{-6}$) | $1.17\times 10^7$ / $2.76\times 10^{-9}$ | $1.76\times 10^{10}$ / **$6.31\times 10^{-3}$** | $3.10\times 10^8$ / $1.95\times 10^{-6}$ | $8.69\times 10^{-131}$ / $1.53\times 10^{-283}$ | $1.32\times 10^8$ / $3.54\times 10^{-7}$ | $4.71\times 10^5$ / $4.51\times 10^{-12}$ | **$2.712$** / $1.49\times 10^{-22}$ | $2.712$ / $1.49\times 10^{-22}$ |
| **Sirius B** ($5.65\times 10^6$, $2.66\times 10^{-4}$) | $1.14\times 10^7$ / **$0.657$** | $1.73\times 10^{10}$ / **$1.50\times 10^6$** | $2.21\times 10^5$ / $2.45\times 10^{-4}$ | $1.62\times 10^{-124}$ / $1.32\times 10^{-262}$ | $9.41\times 10^4$ / $4.43\times 10^{-5}$ | $3.76\times 10^3$ / $7.08\times 10^{-8}$ | **$2.712$** / $3.69\times 10^{-14}$ | $2.715$ / $3.69\times 10^{-14}$ |
| **NS** ($1.2\times 10^4$, $0.172$) | $8.33\times 10^6$ / **$6.10\times 10^{10}$** | $1.26\times 10^{10}$ / **$1.40\times 10^{17}$** | $13.41$ / **$0.158$** | $1.69\times 10^{-116}$ / $2.52\times 10^{-235}$ | $5.71$ / $0.0287$ | $5.80$ / $0.0297$ | **$2.712$** / $6.48\times 10^{-3}$ | $5.112$ / $0.0230$ |
| **BH $10M_\odot$** ($2\mu$, $0.5$) | $1.17\times 10^6$ / **$8.49\times 10^{10}$** | $1.76\times 10^9$ / **$1.94\times 10^{17}$** | **$2.712$** / $0.460$ | $1.14\times 10^{-117}$ / $8.06\times 10^{-236}$ | **DIV** ($R\!=\!0$) | $2.000$ / $0.250$ | **$2.712$** / $0.460$ | **DIV** ($I_2\!=\!0$) |
| **Sgr A\*** ($2\mu$, $0.5$) | **$2.712$** / $0.460$ | $4103.1$ / **$1.05\times 10^6$** | **$2.712$** / $0.460$ | $1.43\times 10^{-134}$ / $1.28\times 10^{-269}$ | **DIV** ($R\!=\!0$) | $2.000$ / $0.250$ | **$2.712$** / $0.460$ | **DIV** ($I_2\!=\!0$) |
| **M87\*** ($2\mu$, $0.5$) | **$0.00179$** / $2.01\times 10^{-7}$ | **$2.712$** / $0.460$ | **$2.712$** / $0.460$ | $4.14\times 10^{-144}$ / $1.07\times 10^{-288}$ | **DIV** ($R\!=\!0$) | $2.000$ / $0.250$ | **$2.712$** / $0.460$ | **DIV** ($I_2\!=\!0$) |
| **Cosmo $H_0\!=\!70$** ($\ell H_0/c$, $\varepsilon_4$) | $1.30\times 10^{-16}$ / $1.70\times 10^{-32}$ | $1.97\times 10^{-13}$ / $3.88\times 10^{-26}$ | **$1.140$** (dS) / $1.30$ | $8.96\times 10^{-183}$ / $0$ | **$0.577$** (EdS) / $0.333$ | **$1.000$** / $1.000$ | **$1.356$** / $1.839$ | **DIV** ($\nabla R\!=\!0$) |

*(Fixed Planck `F0c` gives $\varepsilon_4 \le 7.5\times 10^{-80}$ across all 10 rows — completely unobservable; `F3` = $\ell_P^3 R$ vanishes in vacuum and is $\le 1.9\times 10^{-235}$ inside NS. Note `F0a` at M87* gives $L_{\text{eff}} = 0.001793$ using $6.5\times 10^9/4.297\times 10^6 = 1512.7$, matching V53's rounded ratio 1536 $\to 0.001766$. Also note `F1`, `F3b`, `F5`, and `F6` all violate the V47 cosmological stability bound $\ell H_0/c \le 1/\sqrt{6} = 0.4082$!)*

### 3.1 Zero-Gravity Limits ($\mu \to 0$, $r \to \infty$, $H_0 \to 0$)
For $\ell_{\text{eff}} \propto L_0^{1-4p} K^{-p}$, $\ell_{\text{eff}}|\nabla Y| \propto \mu^{1-2p}\,r^{6p-2}$:
- **Both** $\mu \to 0$ (fixed $r$) **and** $r \to \infty$ (fixed $\mu$) vanish iff **$p < \tfrac{1}{3}$**.
- For $p \in [\tfrac{1}{3}, \tfrac{1}{2})$, $\mu \to 0$ vanishes but $r \to \infty$ fails; for $p \ge \tfrac{1}{2}$, $\mu \to 0$ fails (numerically verified: `F1(p=1/4)` $= 9.590\times 10^{-16}$ in both limits, whereas `p=1/2` gives `0.1443` at $\mu = 10^{-30}, r=1$ and `1.443e29` at $\mu=1, r=10^{30}$!).
- `F0*`, `F2`, `F4`, `F5`, `F6`, `F7` all satisfy $\ell_{\text{eff}}|\nabla Y| \to 0$ cleanly in both isolated limits ($\le 10^{-20}$ to $10^{-254}$).
- As $H_0 \to 0$ (Minkowski), only `F0*`, `F2`, and `F3` send $\ell_{\text{eff}} H_0/c \to 0$; scale-free `F1` ($1.1405$), `F3b` ($0.5774$), `F5` ($1.0$), and `F6` ($1.3562$) keep $\ell_{\text{eff}} H_0/c = O(1)$ constants exceeding V47's bound $0.4082$.

---

## 4. Per-Claim Honest Status Summary

| Claim ID | Statement | Status |
| --- | --- | --- |
| C1 | Regular tetrahedron $T^{(1)} = 0$, $T^{(2)} = \frac{4}{3}I_3$ ($O(\Phi^2)$ isotropic) | **PROVED** |
| C2 | Regular tetrahedron $T^{(3)} = \frac{4\sqrt{3}}{9}|\varepsilon_{ijk}| \neq 0$ ($O(3) \to T_d$ breaking) | **PROVED** |
| C3 | Regular tetrahedron $T^{(4)}$ isotropic in $\mathbb{R}^3$ | **DISPROVED** ($T_{0000}/T_{0011} = 1 \neq 3$, $\|D^{(4)}\|_F^2 = 128/135$) |
| C4 | V33 isotropic $(\nabla Y)^4$ arises from $[T^{(2)}\text{-avg}]^2$, NOT direct $T^{(4)}\text{-avg}$ | **PROVED** |
| C5 | Regular icosahedron ($H_3$, $N=12$) is minimal Platonic 5-design in $\mathbb{R}^3$ | **PROVED** (`err2=err3=err4=err5=0`) |
| C6 | Golden ratio $\varphi$ (or $\varphi^2, e, \sqrt{7},$ silver, supergolden) equals $L_*$ | **REJECTED** (min gap $-0.214\%$ to $e$, $+3.61\%$ to $\varphi^2$) |
| C7 | $\ell_{\text{eff}} = \alpha L_0^{1-4p} K^{-p}$: unique mass-universal $p = 1/4$ violates 1PN | **PROVED** ($\beta-1 = L_H^2/8 = +0.9197$, $5.1\times 10^4\times$ MESSENGER; $\gamma=1$ intact at $O(U)$) |
| C8 | Any algebraic Riemann invariant ($s=0$) forces $N_{\text{PN}}=1$; $(\nabla R)^2$ gives $N_{\text{PN}}=4/3$ | **PROVED** |
| C9 | Arbitrary smooth $\ell_{\text{eff}} = L_0 g(L_0^2 \mu/r^3)$ blocked by tidal-curvature overlap | **PROVED** (GPS/Cassini/Sun limb/Earth lie strictly inside $[\text{M87}^*, \text{Sgr A}^*]$) |
| C10 | Covariant-derivative 2PN/4PN ratios (`F4`, `F7`) | **CONDITIONAL / OBSTRUCTED** (higher-derivative; diverge at $r=2\mu$, saddles, de Sitter) |
| C11 | Quasilocal Misner–Sharp scale `F6` ($\ell = L_* M_{\text{MS}}$) | **VIABLE_NONLOCAL_OPEN** (universal & 4PN-clean, nonlocal, exceeds V47 at $c/H_0$) |
| C12 | Universal local, covariant, ghost-free, non-singular scale yielding $L_*$ across all 8 regimes | **OPEN** |
