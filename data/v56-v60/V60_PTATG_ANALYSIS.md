# SSZ V60 — Independent PTATG Arithmetic Pointwise Closure Attempt & Barrier Characterization

**Human research authors:** Carmen Casu & Lino Philipp Casu  
**AI assistance:** SymPy 1.14.0 symbolic derivations, `mpmath` 1.4.1 (50-dps verification), NumPy 2.4.6 deterministic sieves/quadrature/SVD.  
**Artifacts:**
- Script: [v60_ptatg_pointwise.py](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/symbolic/v60_ptatg_pointwise.py)
- Machine-readable results & DAG: [V60_PTATG_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/numerical/V60_PTATG_RESULTS.json)
- Read-only verified inputs: [V55_PTATG_BARRIER_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v51_v55/V55_PTATG_BARRIER_RESULTS.json), [v55_ptatg_barrier_analysis.py](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/v51_v55/v55_ptatg_barrier_analysis.py), [PTATG_POST_B13_ANALYSIS.md](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/formal/PTATG_POST_B13_ANALYSIS.md), [NANODA_LIVE_REPLAY_REPORT.json](file:///home/error/.gemini/antigravity/scratch/ssz-v37-closure/master/formal/NANODA_LIVE_REPLAY_REPORT.json)

> [!IMPORTANT]
> **Strict Anti-Circularity & Status Declaration:**  
> This work **never assumes RH** and **never imports** `grh-compact` / `eventually_primeError_le_rpow`.  
> **Standalone Casu–Casu PTATG RH status: `OPEN`.**  
> All symbolic proofs and high-precision computations below establish exact constants, exact analytic identities, and exact quantitative no-go/barrier theorems; they do **not** claim an unconditional proof of $T_W(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ or $M(x) = O_\varepsilon(x^{1/2+\varepsilon})$.

---

## Summary of Results Across Directions A–F

| Direction | Focus | Status | Key Exact Result |
| :--- | :--- | :--- | :--- |
| **F (V55 exact constants)** | Exact closed-form $C_{L^1}$ and $C_W$ for unit-integral 4-fold B-spline window | **PROVED (SymPy + 50-dps `mpmath`)** | $C_{L^1} = \dfrac{32}{\pi^2 \log(5/4)}$ and closed-form $C_W \in \frac{6}{\pi^2}\mathbb{Q}\!\left[\frac{1}{\log(5/4)}, \left(\frac{4}{5}\right)^{1/4}\right]$; `abs_err = 0.0` at 50 dps; matches V55 to `3.49e-16` / `9.14e-17` |
| **A (RKHS / Sobolev on $\mathbb{T}^{\mathcal{P}}$)** | Weighted-Sobolev pointwise localization at $z=1$ | **NO-GO THEOREM (SymPy algebraic)** | For every positive weight $w_n>0$ (hence every $\mathbb{T}^{\mathcal{P}}$-translation-invariant RKHS), $B(w)^2 - \|c\|_1^2 = \frac{1}{2}\sum_{n,m}(|c_n|\sqrt{w_n/w_m} - |c_m|\sqrt{w_m/w_n})^2 \ge 0$ with unique optimum $w_n^* = \alpha/|c_n|$, collapsing back to $C_{L^1} = O(1)$ |
| **B (Directed Möbius correlation)** | Exact Mellin/Fourier representation with $M_H(t)^2$ vs $|M_H(t)|^2$ | **EXACT IDENTITY + BARRIER AUDIT** | Verified $-T_W(X) = \frac{1}{2\pi}\int \hat{k}(t) X^{-it} M_H(t)^2 dt$ on both $\operatorname{Re}(s)=0$ and zero-residue $\operatorname{Re}(s)=-1/2$ to `~1e-6` (`T_max=1600`); undirected majorants lose $X^{1/2}$ on $\operatorname{Re}(s)=0$ (`317.93` vs `0.00171` at $X=10^5$) and cannot bypass $O(1)$ Montgomery–Vaughan off-diagonal unconditionally on $\operatorname{Re}(s)=-1/2$ |
| **D (Buchstab & B13 bilinear core $B_Q$)** | Exact $T_W = S_y + L_y$ and Vaughan/B13 bounds up to $X = 10^5$ | **BARRIER QUANTIFIED** | Unconditional Type-I short strips (`slope = -0.544`) and low-height directions (`Q=10`, `slope = -0.457`) decay as $O_Q(X^{-1/2})$; on the Type-II core $B_{10}$, triangle (`slope = +0.091`), unsigned CS (`+0.080`), and spectral-norm (`+0.068`) bounds stay $\Theta(1)$ (full $X^{1/2}$ power gap). Signed row-CS drops only as `slope = -0.168` (limited theoretically to $O(X^{-1/4+\varepsilon})$ even under RH for individual rows) |
| **C (Euler product on $\operatorname{Re}(s)=1/2$)** | Partial products $P_y(s)=\prod_{p\le y}(1-p^{-s})$, $y \le 10^5$ | **BARRIER EXHIBITED** | PNT main term $-\operatorname{Ei}((1-s)\log y) \sim -y^{1/2-it}/((1/2-it)\log y)$ drives monotonic collapse at $s=1/2$ (`5.80e-32` vs $1/\zeta(1/2)=-0.6848$) and growing amplitude/phase oscillations at $s=\frac{1}{2}+10i$ (`156.5×`) and $s=\frac{1}{2}+i\gamma_1$ (`36.7×`), contrasted with $\operatorname{Re}(s)=3/2$ (`max/min = 1.0007`) |
| **E (Anti-circularity DAG)** | Strict separation of proved, hybrid external, and open obligations | **VERIFIED ACYCLIC, ZERO LEAKS** | 9 Tier-(i) proved nodes, 3 Tier-(ii) hybrid external RH nodes (`55e7c15`), 3 Tier-(iii) open nodes; zero Tier-(ii) $\to$ Tier-(i)/(iii) leakage; `OPEN_STANDALONE_PTATG_RH` unreachable from proved nodes |

---

## 1. Exact Closed-Form Proof of the V55 B-Spline Constants (Direction F)

### Normalization Note
The V55 window uses the **unit-integral** 4-fold B-spline on $[0, 4a]$ with $R = \frac{5}{4}$, $L = \log\!\left(\frac{5}{4}\right)$, $a = \frac{L}{4}$:
$$\phi_{\mathrm{V55}}(u) = \frac{1}{6 a^4} \sum_{j=0}^{4} (-1)^j \binom{4}{j} \max(u - ja, 0)^3, \qquad W_{\mathrm{V55}}(v) = \phi'_{\mathrm{V55}}(\log v).$$
Relative to the B11–B13 unnormalized window (`ptatg_recursion_probe.py`), $\phi_{\mathrm{V55}} = a^{-4} \phi_{\mathrm{B11}}$, so $C_{L^1}$ scales by $a^{-4}$, $C_W$ scales by $a^{-8}$, and the B13 cubic kernel bound $\frac{129}{192}$ scales to $\frac{129}{192 a^4} \approx 69373.097264$.

### Exact Piecewise Structure & Unimodality
Substituting $u = a(k + s)$ with $s \in (0, 1)$ on each subinterval $[ka, (k+1)a]$ ($k=0,1,2,3$), SymPy confirms:

- $k=0$ ($[0, a]$): $\phi'(u) = \dfrac{u^2}{2a^4} = \dfrac{s^2}{2a^2} > 0$,
- $k=1$ ($[a, 2a]$): $\phi'(u) = \dfrac{-(u-2a)(3u-2a)}{2a^4} = \dfrac{(1-s)(1+3s)}{2a^2} > 0$,
- $k=2$ ($[2a, 3a]$): $\phi'(u) = \dfrac{(3u-10a)(u-2a)}{2a^4} = -\dfrac{s(4-3s)}{2a^2} < 0$,
- $k=3$ ($[3a, 4a]$): $\phi'(u) = -\dfrac{(u-4a)^2}{2a^4} = -\dfrac{(1-s)^2}{2a^2} < 0$.

Also verified identically: $\phi(0) = \phi(4a) = 0$, $\int_0^{4a} \phi(u)\,du = 1$, $C^1$ continuity at $u = a, 2a, 3a$, exact antisymmetry $\phi'(4a - u) = -\phi'(u)$, unique interior zero at $u = 2a$, and peak value $\phi(2a) = \frac{2}{3a}$.

### Theorem 1 (Exact Closed Forms for $C_{L^1}$ and $C_W$)
1. **Exact $L^1$ triangle constant:** Because $\phi' > 0$ on $(0, 2a)$ and $\phi' < 0$ on $(2a, 4a)$,
   $$I_{L^1} = \int_0^{4a} |\phi'(u)|\,du = 2\phi(2a) = \frac{4}{3a} = \frac{16}{3\log(5/4)},$$
   $$C_{L^1} = \frac{6}{\pi^2} I_{L^1} = \frac{8}{\pi^2 a} = \frac{32}{\pi^2 \log(5/4)}.$$
2. **Exact $L^2$ Haar constant:** Writing $r = e^{-a} = (4/5)^{1/4}$ (so $r^4 = 4/5$) and integrating the four piecewise quartics against $e^{-u}$ gives:
   $$I_W = \int_0^{4a} |\phi'(u)|^2 e^{-u}\,du = \frac{-2\!\left(-2a^2 r^3 + 2a^2 r + 12a r^3 + 36a r^2 + 12a r + 3r^4 + 24r^3 - 24r - 3\right)}{a^8}.$$
   Reducing $r^4 = 4/5$ gives the exact representation in $a$ and $r = (4/5)^{1/4}$:
   $$I_W = \frac{6}{5a^8} - \frac{4(a^2 + 6a - 12)}{a^8} r - \frac{72}{a^7} r^2 + \frac{4(a^2 - 6a - 12)}{a^8} r^3,$$
   or equivalently in $L = \log(5/4) = 4a$ and $r = (4/5)^{1/4}$:
   $$I_W = \frac{393216}{5L^8} - \frac{16384(L^2 + 24L - 192)}{L^8} r - \frac{1179648}{L^7} r^2 + \frac{16384(L^2 - 24L - 192)}{L^8} r^3,$$
   and $C_W = \dfrac{6}{\pi^2} I_W$.
   (The flat small-$a$ limit is $\int_0^{4a} |\phi'(u)|^2\,du = \frac{2}{3a^3} \approx 3840.039514$, and $I_W = \frac{2}{3a^3} - \frac{4}{3a^2} + \frac{32}{21a} - \frac{80}{63} + \frac{907}{1080}a + O(a^2)$.)

### 50-dps Verification & Match to V55

| Constant | Exact closed form (50 dps) | `mpmath` quadrature `abs_err` | V55 JSON value | Rel. error vs V55 |
| :--- | :--- | ---: | ---: | ---: |
| $I_{L^1}$ | `23.900907294530932196762918656418091741802411648756` | `0.0` | — | — |
| $C_{L^1}$ | `14.530009303245954043947414400462392348254012565201` | `0.0` | `14.530009303245949` | `3.49e-16` |
| $I_W$ | `3437.6904208891650394312965543060987328990737133709` | `0.0` | — | — |
| $C_W$ | `2089.8651746424991052720334137462943572606925612501` | `0.0` | `2089.865174642499` | `9.14e-17` |
| $C_{L^1}/\sqrt{C_W}$ | `0.31783868693175666134733242978288572536422209446928` | — | `0.31783868693175654` | `3.75e-16` |

---

## 2. No-Go Theorem: Diagonal Weighted-Sobolev / RKHS Localization on $\mathbb{T}^{\mathcal{P}}$ (Direction A)

Let $F_X(z) = \sum_{n \in S_X} c_n \chi_z(n)$ on the infinite polytorus $\mathbb{T}^{\mathcal{P}}$ with $c_n = \frac{\mu(n)}{n} W(n/X)$, so $F_X(1) = T_W(X)$. Equip $\operatorname{span}\{\chi_\cdot(n) : n \in S_X\}$ with any positive diagonal weight sequence $w = (w_n)_{n \in S_X}$, $w_n > 0$:
$$\langle f, g \rangle_{\mathcal{H}_w} = \sum_{n \in S_X} w_n \hat{f}(n)\overline{\hat{g}(n)}.$$

### Theorem 2 (Exact Optimal Weight & Collapse to $L^1$)
1. The exact reproducing kernel at the arithmetic origin $z=1$ is
   $$K_w(z, 1) = \sum_{n \in S_X} w_n^{-1} \chi_z(n), \qquad \|K_w(\cdot, 1)\|_{\mathcal{H}_w}^2 = K_w(1, 1) = \sum_{n \in S_X} w_n^{-1}.$$
2. Cauchy–Schwarz gives $|F_X(1)| \le B(w) := \left(\sum_{n \in S_X} |c_n|^2 w_n\right)^{1/2}\left(\sum_{n \in S_X} w_n^{-1}\right)^{1/2}$.
3. **Exact Lagrange sum-of-squares identity** (verified symbolically to `0` in SymPy for $N=4$, and numerically on 80 active unweighted-$L^2$ terms at $X=1000$: `lhs = rhs = 29.701143565412494`, `rel_err = 0.0`):
   $$B(w)^2 - \left(\sum_{n \in S_X} |c_n|\right)^2 = \frac{1}{2} \sum_{n,m \in S_X} \left(|c_n|\sqrt{\frac{w_n}{w_m}} - |c_m|\sqrt{\frac{w_m}{w_n}}\right)^2 \ge 0.$$
4. **Unique minimizer:** The Lagrangian gradient vanishes (and the sum of squares vanishes) if and only if $w_n^* = \alpha / |c_n|$ ($\alpha > 0$) on the active support $\{c_n \neq 0\}$ (and $w_n \to +\infty$ if zero-coefficient indices are included). Moreover, the Hessian of $\log B(w)^2$ at $w_n^* = 1/|c_n|$ along relative perturbations $u_n = |c_n| v_n$ is
   $$\frac{2}{L_1^2}\left(L_1 \sum_n |c_n| u_n^2 - \left(\sum_n |c_n| u_n\right)^2\right) = \frac{2}{L_1^2}\operatorname{Var}_p(u) \ge 0, \qquad p_n = \frac{|c_n|}{L_1},$$
   strictly positive modulo the trivial scale direction $u = \text{const}$.
5. **Consequence:** $\inf_{w > 0} B(w) = \|c\|_{\ell^1} \to C_{L^1} = \frac{32}{\pi^2\log(5/4)} \approx 14.530009 = O(1)$ — **no decay whatsoever**. By character orthogonality on $\mathbb{T}^{\mathcal{P}}$, every $\mathbb{T}^{\mathcal{P}}$-translation-invariant Hermitian inner product is diagonal in $\{\chi_z(n)\}$, so *all* translation-invariant RKHS / weighted-Sobolev norms fail to improve upon the triangle inequality. Escaping $C_{L^1}$ requires a *non*-translation-invariant kernel $M_{nm}$ ($n \neq m$) encoding off-diagonal sign correlations equivalent to bounding $T_W(X)$ itself.

### Numerical Comparison at $X = 100{,}000$ (`|T_W| = 0.00171352`, `L1 = 14.520170`)

| Weight family $w_n$ | Support | $\|F_X\|_{\mathcal{H}_w}$ | $\|K_w(\cdot,1)\|_{\mathcal{H}_w}$ | $B(w)$ | $B(w)/L^1$ | Asymptotic limit |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| Optimal $1/|c_n|$ (active) | 15,200 | 3.8105 | 3.8105 | **14.5202** | **1.0000** | $C_{L^1} = 14.530009$ |
| Smooth envelope $n/|W(n/X)|$ | 24,999 | 3.8105 | 4.8889 | 18.6292 | 1.2830 | $\sqrt{\zeta(2)}\,C_{L^1} = 18.635461$ |
| Unweighted $L^2$ ($w_n = 1$) | 25,001 | 0.1445 | 158.1170 | 22.8508 | 1.5737 | $\frac{1}{2}\sqrt{C_W} = 22.857522$ |
| Power Sobolev $(n/X)^2$ | 25,001 | 0.1616 | 141.4243 | 22.8491 | 1.5736 | — |
| Log Sobolev $(\log n)^2$ | 25,001 | 1.6797 | 13.5978 | 22.8402 | 1.5730 | — |
| Multiplicative $2^{\Omega(n)}$ | 25,001 | 0.3914 | 60.6441 | 23.7358 | 1.6347 | — |

---

## 3. Directed Möbius Correlation & Exact Mellin Identities (Direction B)

For $H = \lfloor\sqrt{RX}\rfloor$, every $n \in (X, RX]$ (for $X > R$) satisfies $H < n < (H+1)^2$, giving the exact Vaughan/B13 identity $\mu(n) = -\sum_{d,e\le H, de\mid n} \mu(d)\mu(e)$ and hence $T_W(X) = -\sum_{d,e\le H} \frac{\mu(d)\mu(e)}{de} K(de/X)$, where $K(h) = \sum_{m\ge 1} \frac{1}{m} W(mh)$.

Because $\widetilde{W}(s) = -s\left(\frac{e^{as}-1}{as}\right)^4$ has a simple zero at $s=0$ that cancels the simple pole of $\zeta(1+s)$, the product $\widetilde{W}(s)\zeta(1+s)$ is **entire** and decays as $O(|t|^{-3}\log|t|)$ on $\operatorname{Re}(s)=0$ (and $O(|t|^{-3+1/4+\varepsilon})$ on $\operatorname{Re}(s)=-1/2$). Hence **both** vertical-line representations hold identically with **zero residue**:

1. **Line $\operatorname{Re}(s) = 0$:**
   $$-T_W(X) = \frac{1}{2\pi}\int_{-\infty}^{\infty} \hat{k}(t) X^{-it} M_H(t)^2\,dt, \qquad M_H(t) = \sum_{d=1}^{H} \frac{\mu(d)}{d^{1-it}}, \quad \hat{k}(t) = \widetilde{W}(-it)\zeta(1-it).$$
2. **Shifted line $\operatorname{Re}(s) = -1/2$ (zero residue!):**
   $$-T_W(X) = \frac{X^{-1/2}}{2\pi}\int_{-\infty}^{\infty} \hat{k}_{1/2}(t) X^{-it} \left(M_H^{(1/2)}(t)\right)^2 dt, \qquad M_H^{(1/2)}(t) = \sum_{d=1}^{H} \frac{\mu(d)}{d^{1/2-it}}, \quad \hat{k}_{1/2}(t) = \widetilde{W}(-\tfrac{1}{2}-it)\zeta(\tfrac{1}{2}-it).$$

Evaluated with 13,840 composite Gauss–Legendre nodes on $[0, 1600]$ (exploiting Hermitian symmetry):

| $X$ | $H$ | $-T_W(X)$ | Err ($\operatorname{Re}s=0$) | $I_{\mathrm{undir}}^{(0)}$ | Err ($\operatorname{Re}s=-\frac{1}{2}$) | $I_{\mathrm{undir}}^{(1/2)}$ | $\sqrt{X}\,I_{\mathrm{undir}}^{(1/2)}$ | `MV offdiag` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 200 | 15 | `-9.85933` | `7.12e-5` | `320.08` | `6.80e-5` | `36.107` | `510.62` | `2.916` |
| 1,000 | 35 | `+2.56682` | `6.26e-5` | `319.28` | `6.56e-5` | `17.568` | `555.54` | `3.568` |
| 5,000 | 79 | `-0.81472` | `2.13e-5` | `318.55` | `2.17e-5` | `8.248` | `583.19` | `4.147` |
| 10,000 | 111 | `+0.00933` | `1.31e-5` | `318.40` | `1.36e-5` | `6.066` | `606.65` | `4.352` |
| 50,000 | 250 | `-0.21150` | `9.24e-7` | `318.02` | `2.23e-6` | `2.856` | `638.66` | `4.920` |
| 100,000 | 353 | `+0.00171` | `9.35e-7` | `317.93` | `1.99e-6` | `2.051` | `648.65` | `5.142` |

- **Why undirected $|M_H(t)|^2$ fails unconditionally:**
  - On $\operatorname{Re}(s)=0$, replacing directed $M_H(t)^2$ (which has negative real part on `~11%` of $[0,200]$ and cancels with $X^{-it}$ down to `0.00171` at $X=10^5$) by $|M_H(t)|^2$ locks the integral at `~317.93 = Theta(1)` (a cancellation ratio of `5.39e-6` at $X=10^5$).
  - On $\operatorname{Re}(s)=-1/2$, $\operatorname{Re}((M_H^{(1/2)})^2)$ is negative on `~42–44%` of $[0,200]$. While $I_{\mathrm{undir}}^{(1/2)}$ appears empirically to scale like $O(X^{-1/2}\log X)$ (just as RH would imply via $|M_H^{(1/2)}(t)| \ll_\varepsilon H^\varepsilon(1+|t|)^\varepsilon$), it **cannot** be bounded unconditionally at that scale: $\hat{k}_{1/2}$ is concentrated on $|t| = O(1) \ll H$, so the Montgomery–Vaughan mean-value theorem $\int_{-T}^T |M_H^{(1/2)}(t)|^2\,dt = (2T + O(H))\sum_{d\le H}\mu(d)^2/d$ is dominated by the $O(H)$ off-diagonal term (`diag * H / sqrt(X)` grows with $\log X$, yielding $O(\log X)$ times $1$ — losing the entire $X^{-1/2}$ factor!).

---

## 4. Buchstab Split & B13 Vaughan Bilinear Core $B_Q$ Gap (Direction D)

For every $X \in \{200, 500, 1000, 2000, 5000, 10000, 25000, 50000, 100000\}$, exact machine-precision checks passed:
- Buchstab split $T_W(X) = S_y(X) + L_y(X)$ (`y = sqrt(RX)`): `max split_err = 1.78e-15`, direct recursion $L_y(X) = -\sum_{y < p \le RX} T_W(X/p)/p$: `max recursion_err = 1.61e-15`.
- Vaughan bilinear identity $T_W(X) = -\sum_{d,e\le H} A(d,e)$: `max vaughan_err = 1.78e-15`.
- B13 cubic kernel bound: `max |K(h)|/h^3 = 9252.07 <= 129/(192 a^4) = 69373.10`.

### Exact B13 Decomposition ($Q = 10$, $D = \lfloor X^{1/3} \rfloor$, $H = \lfloor \sqrt{RX} \rfloor$)

| $X$ | $H$ | $D$ | $T_W$ | `short_tri` | `low_tri` | $B_{10}$ | `tri_core` | `cs_unsigned` | `cs_signed` | `spectral_bound` | $\|K_{\mathrm{core}}\|_{\mathrm{op}}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 200 | 15 | 5 | `+9.85933` | 15.1926 | 4.6479 | `-1.41526` | 7.2382 | 7.6705 | 7.0177 | 9.2008 | 1.31440 |
| 1,000 | 35 | 9 | `-2.56682` | 8.5389 | 3.5737 | `+1.09960` | 13.8816 | 15.0223 | 5.8976 | 13.8587 | 0.81522 |
| 5,000 | 79 | 17 | `+0.81472` | 7.0083 | 1.5409 | `-1.33235` | 16.1847 | 17.0443 | 3.6317 | 15.1777 | 0.39941 |
| 10,000 | 111 | 21 | `-0.00933` | 4.7260 | 1.2506 | `+0.10157` | 18.5394 | 19.2268 | 3.5967 | 16.1370 | 0.28816 |
| 25,000 | 176 | 29 | `-0.05317` | 2.3802 | 0.7692 | `+0.32983` | 19.6860 | 20.1736 | 2.9070 | 16.7965 | 0.19087 |
| 50,000 | 250 | 36 | `+0.21150` | 2.0068 | 0.5557 | `-0.15625` | 20.9242 | 21.4359 | 2.6413 | 18.2682 | 0.14052 |
| 100,000 | 353 | 46 | `-0.00171` | 1.3769 | 0.4086 | `+0.05487` | 21.4947 | 21.9192 | 2.2380 | 18.5005 | 0.10055 |

### Empirical Log–Log Scaling Exponents ($X \in [5000, 100000]$, $Q = 10$)
- **Unconditional B13 Type-I / low-direction terms:** `short_strip_tri_slope = -0.5438`, `low_dir_tri_slope = -0.4568` — cleanly matching $O_Q(X^{-1/2})$.
- **Type-II bilinear core $B_{10}$ majorants:**
  - `tri_core_slope = +0.0906` ($\to \Theta(1)$ as $D/H \to 0$; ratio `tri_core / |T_W| = 12,544` at $X=10^5$, core cancellation ratio `0.00255`).
  - `cs_unsigned_core_slope = +0.0804` ($\to \Theta(1)$).
  - `spectral_bound_slope = +0.0683` ($\to \Theta(1)$: although $\|K_{\mathrm{core}}\|_{\mathrm{op}}$ decays with slope `-0.4573`, multiplying by $\|\mu_{(D,H]}\|_2^2 \sim \frac{6}{\pi^2} H \sim X^{+1/2}$ cancels the entire decay!).
  - `cs_signed_core_slope = -0.1684`: keeping $\mu(e)$ cancellation inside each $d$-row and applying Cauchy–Schwarz over $d$ yields an empirical sub-half slope (even assuming RH inside every individual row sum, row-wise Cauchy–Schwarz hits at best $O(X^{-1/4+\varepsilon})$, still losing an $X^{1/4}$ factor across $d$!).
- **Comparison with unconditional Vinogradov–Korobov scale** $\exp(-c (\log X)^{3/5}(\log\log X)^{-1/5})$ (illustrative $c = 0.1$; actual proven $c > 0$ is smaller): at $X = 10^{100}$, $\log_{10}(\mathrm{VK}/X^{-1/2}) = +49.19$ orders of magnitude — illustrating the chasm between sub-power unconditional bounds and the required $X^{-1/2+\varepsilon}$.

---

## 5. Partial Euler Products on the Critical Line $\operatorname{Re}(s) = 1/2$ (Direction C)

From $\log P_y(s) = \sum_{p\le y}\log(1-p^{-s}) = -\sum_{p\le y} p^{-s} - \frac{1}{2}\sum_{p\le y} p^{-2s} - \cdots$, on $\operatorname{Re}(s)=1/2$ the prime sum is governed by the PNT main term $-\operatorname{Ei}((1-s)\log y) \sim -y^{1/2-it}/((1/2-it)\log y)$, whose modulus diverges as $O(y^{1/2}/\log y)$. Evaluated across all **9,592 primes** $p \le 100{,}000$:

| Point $s$ | Exact $1/\zeta(s)$ | $\min |P_y|$ ($y\in[10^3,10^5]$) | $\max |P_y|$ | `max/min` | $\log|P_y|$ span | Phase span (rad) | $|\Delta_{\mathrm{obs}} - \Delta_{\mathrm{PNT,Ei}}|$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $\frac{1}{2} + 14.134725i$ (zero $\rho_1$) | $\infty$ (pole of $1/\zeta$) | `4.5651` | `167.4436` | `36.68×` | `3.602` | `3.460` | `0.5314` |
| $\frac{1}{2} + 10i$ | `0.64371 + 0.04806i` | `0.04425` | `6.9279` | `156.55×` | `5.053` | `4.712` | `0.00724` |
| $\frac{1}{2} + 0i$ | `-0.68477` | `5.80e-32` | `6.14e-7` | `1.06e25×` | `57.621` | `0.000` | `0.01662` |
| $\frac{1}{2} + 21.022040i$ (zero $\rho_2$) | $\infty$ (pole of $1/\zeta$) | `5.1924` | `58.9861` | `11.36×` | `2.430` | `2.551` | `0.4863` |
| **Control:** $\frac{3}{2} + 10i$ | `0.77787 + 0.05825i` | `0.77972` | `0.78029` | **`1.0007×`** | `0.00073` | `0.00081` | `3.56e-5` |

At $s = \frac{1}{2}$, $P_y(1/2)$ collapses monotonically to $5.80 \times 10^{-32}$ by $y = 100{,}000$ while $1/\zeta(1/2) = -0.684765$ is finite and strictly negative — ruling out critical-line Euler-product approximation by an elementary calculation. At $s = \frac{1}{2} + 10i$, $|P_y(s) - 1/\zeta(s)| = 0.6352$ at $y = 100{,}000$ (almost 100% relative error) and grows exponentially in $\log y$ along the PNT spiral (`Δ_obs = -2.411 + 1.784i` vs `Δ_PNT,Ei = -2.406 + 1.779i`). Also verified: $\sum_{p\le 10^5} p^{-1/2} = 70.0505$ (vs $2\sqrt{y}/\log y = 54.9344$) and $\sum_{p\le 10^5} p^{-1} = 2.70527$ (vs $\log\log y + M = 2.70497$).

---

## 6. Anti-Circularity Dependency Audit (Direction E)

Programmatically verified in [V60_PTATG_RESULTS.json](file:///home/error/.gemini/antigravity/scratch/ssz-v56-v60/numerical/V60_PTATG_RESULTS.json) (`is_acyclic = true`, `tier_ii_leaks_to_tier_i = []`, `tier_ii_leaks_to_tier_iii = []`, `standalone_ptatg_rh_closed_by_proved_nodes = false`):

```mermaid
flowchart TD
  subgraph T1["Tier (i) — Proved Unconditional Casu-Casu Results"]
    AX["AXIOMS_STD_LEAN (propext, Quot.sound, Classical.choice)"]
    B11["PTATG_B11 (17 thms, Nanoda cb6ec7e6...)"]
    B12["PTATG_B12 (22 thms, Nanoda 64d665e4...)"]
    B13["PTATG_B13 (19 thms, Nanoda 1d1dcaa1...)"]
    V55["V55_HAAR_MARKOV_BARRIER (Dual Nanoda a02ec383...)"]
    V60C["V60_EXACT_BSPLINE_CONSTANTS (SymPy + 50-dps mpmath)"]
    V60R["V60_RKHS_DIAGONAL_NOGO (SymPy Lagrange SoS)"]
    V60M["V60_DIRECTED_MELLIN_AND_BILINEAR_AUDIT"]
    V60E["V60_EULER_PRODUCT_BARRIER"]
  end

  subgraph T2["Tier (ii) — Hybrid External RH Path (SEPARATED)"]
    EXT1["EXT_GRH_COMPACT_PRIME_ERROR (eventually_primeError_le_rpow)"]
    EXT2["EXT_ONE_SIDED_CRITERION (entireL_ne_zero_of_primeError_le)"]
    HYB["HYBRID_RH_55E7C15 (HybridAdapter18480.lean — NOT standalone)"]
  end

  subgraph T3["Tier (iii) — Exact Open Unconditional Gap"]
    OBQ["OPEN_B13_CORE_B_Q_BOUND (OPEN: B_Q <= C_eps X^{-1/2+eps})"]
    OTW["OPEN_ONE_SIDED_TW_BOUND (OPEN: T_W >= -C_eps X^{-1/2+eps})"]
    ORH["OPEN_STANDALONE_PTATG_RH (STRICTLY OPEN)"]
  end

  AX --> B11 --> B12 --> B13
  AX --> V55 --> V60C --> V60R
  B13 --> V60M
  EXT1 --> HYB
  EXT2 --> HYB
  B13 --> OTW
  OBQ --> OTW --> ORH
```

### Exact Remaining Obligation
Standalone Casu–Casu PTATG RH remains **`OPEN`**. Closing it unconditionally requires a genuinely non-circular proof of `OPEN_B13_CORE_B_Q_BOUND` — i.e., bounding the directed bilinear Type-II core sum $B_Q(X)$ by $C_\varepsilon X^{-1/2+\varepsilon}$ (or equivalently one-sided $T_W(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ / two-sided $M(x) = O_\varepsilon(x^{1/2+\varepsilon})$) — without invoking $\mathbb{T}^{\mathcal{P}}$-translation-invariant RKHS/Sobolev norms, finite Haar $L^{2k}$ Markov bounds, undirected $|M_H(t)|^2$ majorants, critical-line Euler products, or the external `eventually_primeError_le_rpow` theorem.
