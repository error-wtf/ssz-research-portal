# A Machine-Verified Hybrid Route to the Riemann Hypothesis via Littlewood–Perron Transfer, Finite Abel Summation and the Casu–Casu A11 Framework

**Authors:** Carmen Casu and Lino Philipp Casu  
**Release Tag (base freeze):** `rh-hybrid-ptatg-v1.0-base` (`error-wtf/beweise@6cdb37e637b0aa0553bd5ee9ce0ee2f0753de940`, `error-wtf/ssz-research-portal@bacd2dbe3912fbc63c5f46fc7a7e0e1195e600f6`)  
**Final Publication Freeze:** `rh-hybrid-ptatg-v1.0`  
**Formal Toolchain:** Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`  
**External Arithmetic Dependency:** `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/`, rewriting of Levent Alpöge's Lean proof, Apache 2.0)  
**Date:** 28 December 2026  

---

## 1. Abstract

We present a complete, parameter-free, machine-verified hybrid derivation of Mathlib's `RiemannHypothesis` in Lean `v4.35.0` (`PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis`), together with five standalone exported arithmetic producer theorems (`PTATGHybridArithmeticProducer`) recovering both the one-sided and two-sided power bounds on the Casu–Casu A11 two-box Möbius window $T_*(X)$ and the coupled finite Vaughan prime-tensor core sum $S_X$. Rather than invoking an external final theorem (`New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, `Challenge`, or `HybridB4.hybrid_riemannHypothesis`), the proof routes the external zero-free half-plane $\zeta(s)\neq 0$ ($\operatorname{Re}s>\frac12$, $s\neq 1$) from `HybridAdapter18480.lean` through a self-contained, unconditionally formalized analytic chain: Euler–Maclaurin continuation (`riemannZeta_EM_bound`), an explicit Euler logarithm with $C_0=2$ and $C_1=3$, Borel–Carathéodory and Hadamard three-circles bounds, an elementary $\arctan$-based rectangular Perron contour integral (no general residue theory), a term-by-term Möbius–Dirichlet swap and Cauchy rectangle shift yielding $|M(n)|\le K_\delta n^{1/2+\delta}$, finite Abel summation without requiring $\sum_{n=1}^\infty \mu(n)/n=0$, the exact A11 second-difference identity, the formal `A11-DIRECT` consumer (`RH.A11.Closure.riemannHypothesis_of_elem_producer`), and an exact finite Vaughan back-transfer over `Finset` with zero assumed splitting hypothesis. The final theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`, passes `lean -DwarningAsError=true`, `leanchecker`, a 208,162-constant transitive dependency audit (`forbiddenHits=[]`, `BAD=0`), and byte-identical Dual-Nanoda replay across two independent `nanoda_bin` binaries (`4.9 GiB` export, SHA-256 `f6929dec7e3438f63546f1074e478765024c9845946df01ba24ea0a0bfaa0171`, stdout SHA-256 `265f30f01d9b59433867bc66c502e6535417f5d0ee395efd80afb772c5b8fc30`). We state explicitly that because the external zero-free half-plane together with the functional equation already implies the Riemann Hypothesis, this release is a **verified hybrid bridge** and **not** a mathematically independent proof. The standalone Casu–Casu PTATG proof programme without external Hybrid input remains `STRICTLY OPEN`.

---

## 2. Introduction and Historical Context

The Riemann Hypothesis (RH), stated in Riemann (1859), asserts that every non-trivial zero $s\in\mathbb C$ of the Riemann zeta function $\zeta(s)$ satisfies $\operatorname{Re}(s)=\frac12$. In Mathlib4, this is formalized as:
```lean
RiemannHypothesis : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → ¬(∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2
```
Classical analytic number theory (Littlewood 1912; Titchmarsh 1986, Theorem 14.25) connects the zero-free half-plane $\operatorname{Re}(s)>\frac12$ to power-saving bounds on the Mertens summatory function $M(x)=\sum_{n\le x}\mu(n)=O_\delta(x^{1/2+\delta})$, which in turn control finite Möbius windows via partial summation.

Within the Casu–Casu research programme (**Prime Torus Arithmetic Tensor Geometry**, PTATG, and the `A11-DIRECT` elementary window framework), a formal consumer `RH.A11.Closure.riemannHypothesis_of_elem_producer` was developed earlier on Lean `v4.35.0-rc4` requiring a one-sided arithmetic producer bound $-C_\varepsilon X^{-1/2+\varepsilon}\le T_*(X)$ for $X\ge 1$. Separately, `HybridAdapter18480.lean` specialized the pinned external Lean `v4.35.0` formalization `lsernau/grh-lean@72fead1` (`grh-compact/`, a rewriting of Levent Alpöge's proof with Claude) to modulus $Q=18480$ and prime $d\equiv 9239 \pmod{18480}$.

This paper documents the exact, zero-parameter integration of both pipelines on a unified Lean `v4.35.0` toolchain, eliminating all intermediate hypotheses (`hEM`, `hlog`, `hcontour`, `h_littlewood`, `h_a11`, `helemT`, `RH_target`, and `hsplit`), alongside the formal extraction of the two-sided and one-sided Vaughan prime-tensor core-sum bounds.

---

## 3. Mathematical Definitions and Notation

We fix the exact A11 two-box constants:
$$A = \frac{6}{5}, \qquad B = \frac{3}{2}, \qquad C = \frac{15}{8}, \qquad R = \frac{5}{4} = \frac{B}{A} = \frac{C}{B}.$$
Define the step window $W_*:\mathbb R\to\mathbb R$ (`elemW` / `elemWStar`):
$$W_*(v) = \mathbf 1_{[A,B)}(v) - \mathbf 1_{[B,C)}(v) = \begin{cases} +1, & \frac65 \le v < \frac32,\\ -1, & \frac32 \le v < \frac{15}8,\\ 0, & \text{otherwise.} \end{cases}$$
Let $\mu:\mathbb N\to\mathbb Z$ denote the Möbius function (`ArithmeticFunction.moebius`), $\Lambda:\mathbb N\to\mathbb R$ the von Mangoldt function (`ArithmeticFunction.vonMangoldt`), and define:
- The Mertens sum $M(n) = \sum_{1\le k\le n} \mu(k)$ (`mertensSum`).
- The weighted Mertens sum $M_1(N) = \sum_{0\le n < N,\, n\neq 0} \frac{\mu(n)}{n}$ (`mertensHarm`).
- The elementary A11 producer $T_*(X) = \sum_{n\ge 1} \frac{\mu(n)}{n} W_*(n/X)$ (`elemT`).
- The bilinear Vaughan kernel $K_*(y) = \sum_{m=1}^{\lfloor C/y\rfloor} \frac{W_*(my)}{m}$ (`elemKStar`).
- For $X\ge 2$ and $0<\varepsilon<\frac12$, set $H=\lfloor\sqrt{CX}\rfloor$ and $D=\lfloor X^\varepsilon\rfloor$. Define the finite partition of $[1,H]^2$:
  $$\begin{aligned}
  \mathcal S_{D,H} &= \{(d,e)\in[1,H]^2 : d\le D \lor e\le D\},\\
  \mathcal B_{D,H} &= \{(d,e)\in(D,H]^2 : \max(d,e)/\gcd(d,e)\le D\},\\
  \mathcal C_{D,H} &= \{(d,e)\in(D,H]^2 : \max(d,e)/\gcd(d,e) > D\}.
  \end{aligned}$$
  With summand $A_X(d,e)=\frac{\mu(d)\mu(e)}{de}K_*(de/X)$, set
  $$S_X = \sum_{(d,e)\in\mathcal C_{D,H}} A_X(d,e), \qquad \mathcal R_X = -\left(\sum_{(d,e)\in\mathcal S_{D,H}} A_X(d,e) + \sum_{(d,e)\in\mathcal B_{D,H}} A_X(d,e)\right).$$
- The holomorphically continued reciprocal zeta function (`invZetaCont`):
  $$F(s) = \begin{cases} 0, & s=1,\\ \zeta(s)^{-1}, & s\neq 1. \end{cases}$$

---

## 4. External Arithmetic Producer and Dependency Provenance

The external zero-free half-plane originates from `lsernau/grh-lean` at pinned commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/`, Apache 2.0, Copyright 2026 Anthropic, PBC; rewriting of Levent Alpöge's Lean proof, with Claude). It builds on Lean `v4.35.0` and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

`grh-compact/src/New/Main.lean` proves `eventually_primeError_le_rpow` and `entireL_ne_zero_of_primeError_le` for valid `Parameters` tuples, without requiring any custom axioms (`[propext, Classical.choice, Quot.sound]`). No file from `grh-compact` is modified; our isolated build links solely against its compiled `v4.35.0` `.olean` library, with zero mixing of `.olean` artifacts from `v4.35.0-rc4`.

---

## 5. Casu–Casu Hybrid Adapter

`HybridAdapter18480.lean` (SHA-256 `fb90a5e4…985`, namespace `HybridB4`) instantiates `Parameters` at modulus $N_0 = Q = 18480$ with prime $d\equiv 9239\pmod{18480}$ (`parameters18480`), proving:
1. `primeError_eq_R_dQ`: exact equality between `primeError d 18480 x` and the centered remainder $R_{d,Q}(x) = \sum_{n\le x,\, n\equiv 1\,(Q)} \Lambda(n)(1-n/d)(1/n - 1/x) - \frac{\ln x}{\varphi(Q)} - c_d$.
2. `eventually_R_dQ_le_rpow`: for every $\varepsilon>0$, eventually $R_{d,18480}(x) \le x^{-1/2+\varepsilon}$ (choosing $\eta = \min(\varepsilon/16, 1/200)$).
3. `hybrid_riemannZeta_ne_zero_of_half_lt_re`: $\forall s\in\mathbb C,\ \frac12 < \operatorname{Re}s \land s\neq 1 \implies \zeta(s)\neq 0$.

Only theorem (3) is imported by `PTATGHybridDirectClosure.lean` and `PTATGHybridArithmeticProducer.lean`.

---

## 6. Zero-Free Half-Plane Theorem

The interface theorem consumed by our analytical pipeline is verbatim:
```lean
HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re
  {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0
```
For the independent verification record, `HybridAdapter18480.lean` itself passes an internal audit (`HYBRID_AUDIT visited=207729 forbiddenHits=[] BAD=0`). Notice that combining this statement with the functional equation $\xi(s)=\xi(1-s)$ already yields RH; we do **not** bypass the Littlewood–Perron–Abel–A11 chain, yet we explicitly record that this external hypothesis carries the core mathematical strength of RH.

---

## 7. Holomorphic Reciprocal Zeta Continuation

In Mathlib, `riemannZeta 1` carries a junk value rather than a pole marker. In `PTATGPerronAndZetaLog.lean`, we define `invZetaCont s := if s = 1 then 0 else (riemannZeta s)⁻¹`.

**Theorem (`hasDerivAt_invZetaCont_one`).** `HasDerivAt invZetaCont 1 1`.  
*Proof.* By Mathlib's `riemannZeta_residue_one`, $(s-1)\zeta(s)\to 1$ as $s\to 1$ ($s\neq 1$). Hence the difference quotient $\frac{F(1+t)-F(1)}{t} = \frac{1}{(1+t-1)\zeta(1+t)} \to 1$ as $t\to 0$, $t\neq 0$. $\square$

**Theorem (`invZetaCont_differentiableOn`).** Under `h_zf`, `invZetaCont` is complex-differentiable on $\{s\in\mathbb C : \frac12 < \operatorname{Re}s\}$.  
*Proof.* At $s=1$, apply `hasDerivAt_invZetaCont_one`. For $s\neq 1$ with $\operatorname{Re}s>\frac12$, $\zeta$ is differentiable and nonzero by `h_zf`. $\square$

---

## 8. Euler Logarithm and Euler–Maclaurin Estimates

### 8.1 Unconditional Euler–Maclaurin Continuation (`hEM` eliminated)
In `PTATGPerronClosure.lean`, define for $n\in\mathbb N$ and $s\in\mathbb C$:
$$e_n(s) = (n+1)^{-s} - \int_{n+1}^{n+2} v^{-s}\,dv.$$
For $s\neq 1$ and $v\in[n+1,n+2]$, FTC gives $(n+1)^{-s}-v^{-s}=s\int_{n+1}^v u^{-s-1}\,du$, so
$$\|e_n(s)\| \le \|s\|\int_{n+1}^{n+2} u^{-\operatorname{Re}s-1}\,du \le \|s\|(n+1)^{-\operatorname{Re}s-1}.$$
By the Weierstrass $M$-test (`Complex.differentiableOn_tsum_of_summable_norm`), $D(s)=\sum_{n=0}^\infty e_n(s)$ is holomorphic on $\{s:\operatorname{Re}s>0\}$. For $\operatorname{Re}s>1$, telescoping yields $\sum_{n=0}^\infty \int_{n+1}^{n+2} v^{-s}\,dv = (s-1)^{-1}$, hence $\zeta(s)=(s-1)^{-1}+D(s)$. Because $\{s:\operatorname{Re}s>0\}\setminus\{1\}$ is open and path-connected, the identity principle (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) extends $\zeta(s)=(s-1)^{-1}+D(s)$ to all $\operatorname{Re}s>0$, $s\neq 1$.

**Theorem (`riemannZeta_EM_bound`).** For all $s\in\mathbb C$ with $\operatorname{Re}s>0$ and $s\neq 1$,
$$\|\zeta(s)\| \le \frac{\|s\|}{\|s-1\|} + \frac{\|s\|}{\operatorname{Re}s}.$$
*Proof.* If $\|s\|\ge 1$, then $\|D(s)\|\le \|s\|\int_1^\infty u^{-\operatorname{Re}s-1}\,du = \|s\|/\operatorname{Re}s$ and $\|(s-1)^{-1}\|\le \|s\|/\|s-1\|$. If $\|s\|<1$, write $(s-1)^{-1}+D(s)=\frac{s}{s-1}+(D(s)-1)$ and subtract $1 = \sum_{n=0}^\infty s\int_{n+1}^{n+2} u^{-s-1}\,du$; each difference equals $-s\int_{n+1}^{n+2}\int_v^{n+2} u^{-s-1}\,du\,dv$, bounded in norm by $\|s\|\int_{n+1}^{n+2} u^{-\operatorname{Re}s-1}\,du$, telescoping again to $\|s\|/\operatorname{Re}s$. $\square$

### 8.2 Explicit Euler Logarithm (`C₀ = 2`, `C₁ = 3`; `hlog` eliminated)
On $\operatorname{Re}s>1$, define (`eulerLog`):
$$L_E(s) = \sum_{n=0}^\infty \frac{\Lambda(n+2)}{\ln(n+2)}(n+2)^{-s}.$$
Since $0\le \Lambda(n+2)/\ln(n+2)\le 1$ (`ArithmeticFunction.vonMangoldt_le_log`), integral comparison gives
$$\|L_E(s)\| \le \sum_{n=0}^\infty (n+2)^{-\operatorname{Re}s} \le \int_1^\infty v^{-\operatorname{Re}s}\,dv = \frac{1}{\operatorname{Re}s-1}.$$
In particular, for $\operatorname{Re}s\ge \frac32$, $\|L_E(s)\|\le 2$ ($C_0=2$). Term-by-term differentiation (`hasDerivAt_tsum_of_isPreconnected`) combined with Mathlib's `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div` yields $L_E'(s)=\zeta'(s)/\zeta(s)$. Hence $\exp(L_E(s))/\zeta(s)$ has derivative $0$ on the connected half-plane $\operatorname{Re}s>1$; evaluating along $s=k+2\to\infty$ gives $\exp(L_E(s))=\zeta(s)$ everywhere on $\operatorname{Re}s>1$.

For $|t|\ge 4$, $0<a<\frac12$, set $z_t=2+it$ and $r_3=\frac32-\frac{a}{4}$. Then $1\notin B(z_t,r_3)$ and $\zeta\neq 0$ on $B(z_t,r_3)$. By `exists_holomorphic_log_zeta_on_disk` (using Mathlib's `DifferentiableOn.isExactOn_ball`), there exists a holomorphic $L_t$ on $B(z_t,r_3)$ with $\exp(L_t)=\zeta$ and $L_t(z_t)=L_E(z_t)$. On the convex disk $B(z_t,1)\subseteq\{s:\operatorname{Re}s>1\}$, $(L_t-L_E)'=0$, so $L_t=L_E$ on $B(z_t,1)\supseteq\partial B(z_t,\frac12)$, giving $\|L_t(s)\|\le 2$ on the sphere of radius $\frac12$. On $B(z_t,r_3)$, `zeta_poly_bound_three_mul` and `riemannZeta_EM_bound` give $\|\zeta(s)\|\le 3(|t|+\frac72)\le |t|^3$ for $|t|\ge 4$, hence $\operatorname{Re}L_t(s)\le 3\ln|t|$ ($C_1=3$).

---

## 9. Borel–Carathéodory and Hadamard Estimates

In `PTATGLittlewoodPerron.lean`, for concentric radii $r_0=\frac12 < r_1=\frac32-a < r_2=\frac32-\frac{a}{2} < r_3=\frac32-\frac{a}{4}$ centered at $z_t=2+it$:
- `borelCaratheodory_concentric` (from Mathlib's `BorelCaratheodory` lemma) transfers $\operatorname{Re}L_t(s)\le M=3\ln|t|$ on $B(z_t,r_3)$ and $\|L_t(z_t)\|\le C_0=2$ into a uniform bound on $\max_{|s-z_t|\le r_2}\|L_t(s)\|$.
- `hadamard_three_circles` (from Mathlib's `HadamardThreeLines` and `AbsMax`) interpolates between $\partial B(z_t,r_0)$ and $\partial B(z_t,r_2)$, yielding
  $$\max_{|s-z_t|\le r_1} \|L_t(s)\| \le C_a (\ln|t|)^\theta, \qquad \theta = \frac{\ln(r_1/r_0)}{\ln(r_2/r_0)} \in (0,1).$$

---

## 10. Littlewood Reciprocal Zeta Bound

Since $\theta<1$, `sublinear_log_pow_le_eta_log` proves that for every $\eta>0$, $C_a(\ln|t|)^\theta \le \eta\ln|t|$ for all $|t|\ge T_0(a,\eta)$. Combining this with `littlewood_inv_zeta_of_log_disk`, the Dirichlet bound $\|F(s)\|=\|L(\mu,s)\|\le\sum_{n\ge 1} n^{-2}\le 2$ for $\operatorname{Re}s\ge 2$, and compactness on $[1/2+a,2]\times[-T_0,T_0]$ gives:

**Theorem (`littlewood_inv_zeta_global`).** Under `h_zf`, for all $0<a<\frac12$ and $\eta>0$, there exists $C_L\ge 0$ such that for every $s\in\mathbb C$ with $\operatorname{Re}s\ge\frac12+a$,
$$\|F(s)\| \le C_L (1 + |\operatorname{Im}s|)^\eta.$$

---

## 11. Elementary Rectangular Perron Contour

To avoid building general residue theory, `PTATGPerronClosure.lean` evaluates the boundary integral of $1/s$ around $\mathcal R=[a,b]\times[-T,T]$ ($a,b\neq 0$, $T>0$) by the elementary fundamental theorem of calculus:
- Vertical sides: $\int_{-T}^T \frac{i}{c+it}\,dt = 2i\arctan(T/c)$ (odd real part integrates to $0$).
- Horizontal sides: $\int_a^b \left(\frac{1}{\sigma-iT}-\frac{1}{\sigma+iT}\right)d\sigma = 2i\bigl(\arctan(b/T)-\arctan(a/T)\bigr)$.
- Applying Mathlib's `Real.arctan_inv_of_pos` and `Real.arctan_inv_of_neg` yields $\arctan(T/x)+\arctan(x/T)=\frac{\pi}{2}\operatorname{sgn}(x)$, giving:

**Theorem (`integral_boundary_rect_inv_eq`).**
$$\oint_{\partial\mathcal R}\frac{ds}{s} = i\pi\bigl(\operatorname{sgn}b - \operatorname{sgn}a\bigr) = \begin{cases} 2\pi i, & a<0<b,\\ 0, & 0<a<b. \end{cases}$$

Writing $\frac{e^{us}}{s} = \frac{1}{s} + \operatorname{perronRem}_u(s)$, where `differentiable_perronRem` proves $\operatorname{perronRem}_u(s)=(e^{us}-1)/s$ (value $u$ at $0$) is entire via Mathlib's `dslope`, Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` gives `integral_boundary_rect_exp_div_eq`:
$$\oint_{\partial\mathcal R}\frac{e^{us}}{s}\,ds = i\pi\bigl(\operatorname{sgn}b - \operatorname{sgn}a\bigr).$$

---

## 12. Quantitative Truncated Perron Kernel

Define $P_T(y) = \frac{1}{2\pi i}\int_{2-iT}^{2+iT} \frac{y^s}{s}\,ds$ (`perronKernel`).

**Theorem (`truncated_perron_kernel_bound`).** For all $y>0$, $y\neq 1$, and $T>0$,
$$\left|P_T(y) - \mathbf 1_{y>1}\right| \le \frac{y^2}{\pi T |\ln y|}.$$
*Proof.* For $y>1$, close $\mathcal R=[-R,2]\times[-T,T]$ ($R\ge 1$): the rectangle integral equals $2\pi i$; each horizontal side is bounded by $\int_{-R}^2 e^{(\ln y)\sigma}/T\,d\sigma \le y^2/(T\ln y)$ (`perron_horiz_left_le`), and the left vertical edge satisfies $\le (2T/R)y^{-R}\to 0$ as $R\to\infty$ (`perron_vert_left_tendsto`). For $0<y<1$, close $[2,R]\times[-T,T]$ ($R\ge 2$): the integral equals $0$, each horizontal edge is $\le y^2/(T|\ln y|)$ (`perron_horiz_right_le`), and the right vertical edge satisfies $\le (2T/R)y^R\to 0$ (`perron_vert_right_tendsto`). Dividing by $2\pi$ concludes both cases. $\square$

---

## 13. Möbius Dirichlet Series

**Theorem (`LSeries_moebius_eq_invZetaCont`).** For all $s\in\mathbb C$ with $\operatorname{Re}s>1$,
$$L(\mu, s) = \sum_{n=1}^\infty \frac{\mu(n)}{n^s} = F(s).$$
*Proof.* Directly from Mathlib's `ArithmeticFunction.LSeries_zeta_eq_riemannZeta` and `ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius`. $\square$

On the line $\operatorname{Re}s=2$ with $x>0$ and $T>0$, each summand satisfies $\|\mu(n)(x/n)^{2+it}/(2+it)\|\le \frac{x^2}{2}n^{-2}$, which is integrable on $[-T,T]$ and summable over $n\ge 1$. Hence `MeasureTheory.integral_tsum_of_summable_integral_norm` proves the exact swap `perron_sum_integral_swap`:
$$\frac{1}{2\pi i}\int_{2-iT}^{2+iT} F(s)\frac{x^s}{s}\,ds = \sum_{n=1}^\infty \mu(n) P_T(x/n).$$

---

## 14. Mertens Power Bound

**Theorem (`mertens_bound_of_zero_free`).** Under `h_zf`, for every $0<\delta<\frac12$, there exists $K\ge 0$ such that for all $n\in\mathbb N$,
$$|M(n)| \le K n^{1/2+\delta}.$$
*Proof.* Set $a=\delta/2$, $\sigma_0=\frac12+a$, $\eta=\delta/8$. For $N\ge 1$, choose the half-integer $x=N+\frac12$ and $T=x^4$. Combining `perron_sum_integral_swap`, `truncated_perron_kernel_bound`, `perron_near_sum_48` ($\sum_{\mathrm{near}}\le 48x^2$), `perron_far_sum_le` ($\le\frac{2}{\ln 2}x^2$), and `(48 + 2/ln 2)/π < 16.198` (`perron_error_const_lt_16198`) gives $\|M(N)-I(2,T)\|\le 16.198\,x^{-2}$. Since $F(s)x^s/s$ is holomorphic on $[\sigma_0,2]\times[-T,T]$, Cauchy's rectangle theorem shifts the contour to $\operatorname{Re}s=\sigma_0$. Using `littlewood_inv_zeta_global`:
- Vertical edge: $\le K_V x^{\sigma_0} T^\eta = K_V x^{1/2+\delta}$ (`perron_vertical_integral_bound`, `perron_vertical_at_x4`).
- Horizontal edges: $\le 2K_H x^2 T^{-1+\eta} \le 2K_H x^{1/2+\delta}$ (`perron_horizontal_at_x4`).
Since $x^{1/2+\delta}\le 2N^{1/2+\delta}$ for $N\ge 1$, setting $K=2(K_V+2K_H+17)$ establishes the claim for all $N\in\mathbb N$. $\square$

Specializing `h_zf` to `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` exports `PTATGHybridArithmeticProducer.mertens_bound_of_hybrid`.

---

## 15. Finite Abel Summation

In `PTATGKernelAndHybridBridge.lean`, for any integers $1\le N\le T$, exact discrete Abel summation (`mertensHarm_sub_eq_abel`) states:
$$M_1(T) - M_1(N) = \frac{M(T-1)}{T} - \frac{M(N-1)}{N} + \sum_{n=N}^{T-1} \frac{M(n)}{n(n+1)}.$$
Under $|M(n)|\le K n^{1/2+\varepsilon/2}$ ($0<\varepsilon<\frac12$, $\alpha=\frac12+\frac{\varepsilon}{2}<\frac34$), integral comparison yields `mertensHarm_interval_abs_le_five_mul`:
$$|M_1(T) - M_1(N)| \le 5K N^{-1/2+\varepsilon}.$$
Critically, no infinite series identity $\sum_{n=1}^\infty \mu(n)/n=0$ is required.

---

## 16. Exact A11 Window Identity and Finite Vaughan Back-Transfer

In `ElemArithmeticReduction.lean`, `elemT_eq_second_diff_mertensHarm` proves for all $X>0$:
$$T_*(X) = 2M_1(\lceil BX\rceil) - M_1(\lceil AX\rceil) - M_1(\lceil CX\rceil) = \bigl(M_1(\lceil BX\rceil)-M_1(\lceil AX\rceil)\bigr) - \bigl(M_1(\lceil CX\rceil)-M_1(\lceil BX\rceil)\bigr).$$
Applying `mertensHarm_interval_abs_le_five_mul` yields `elemT_abs_le_ten_mul`:
$$|T_*(X)| \le 10K_{\varepsilon/2} X^{-1/2+\varepsilon} \qquad (X\ge 1),$$
exported in `PTATGHybridArithmeticProducer.lean` as `elemT_abs_bound_of_hybrid` (two-sided) and `a11_producer_of_hybrid` (one-sided).

For the actual finite Vaughan prime-tensor core sum $S_X$, let $\mu_{\le H}(k)=\mu(k)\mathbf 1_{k\le H}$ and $\mu_{>H}=\mu-\mu_{\le H}$. Since $\mu*\zeta=\mathbf 1$,
$$\mu_{>H}*\mu_{>H}*\zeta = \mu - 2\mu_{\le H} + \mu_{\le H}*\mu_{\le H}*\zeta.$$
For $X\ge 2$ and $H=\lfloor\sqrt{CX}\rfloor$, `a11_vaughan_cutoff_bounds` gives $H < AX$ and $CX < (H+1)^2$, so for every $n\in[\lceil AX\rceil,\lceil CX\rceil)$ both $\mu_{\le H}(n)=0$ and $(\mu_{>H}*\mu_{>H}*\zeta)(n)=0$. Hence (`moebius_eq_neg_vaughan_sum`):
$$\mu(n) = -\sum_{\substack{1\le d,e\le H\\ de\mid n}} \mu(d)\mu(e).$$
Exchanging the finite sums and reindexing $n=dem$ yields `elemT_eq_neg_vaughanCoreSum_add_rem`:
$$T_*(X) = -S_X + \mathcal R_X \qquad (X\ge 2),$$
with zero `hsplit` assumption. Using `elemTerm_abs_le_three_halves_div_X` ($|A_X(d,e)|\le \frac{3}{2X}$), $|\mathcal S_{D,H}|\le 2DH$, and `rational_direction_rem_bound` ($|\sum_{\mathcal B_{D,H}} A_X|\le 3\sqrt{C}X^{-1/2+\varepsilon}$), we prove `vaughanRem_abs_le`:
$$|\mathcal R_X| \le 6\sqrt{\frac{15}{8}}\, X^{-1/2+\varepsilon}.$$
Therefore `vaughan_core_pair_abs_bound_of_hybrid` and `vaughan_core_pair_producer_of_hybrid` establish:
$$|S_X| \le \left(10K_{\varepsilon/2} + 6\sqrt{\frac{15}{8}}\right) X^{-1/2+\varepsilon} \qquad (X\ge 2).$$

---

## 17. Parameter-Free Formal Closure

Verbatim source of `PTATGHybridDirectClosure.lean` (SHA-256 `18b3bbc9688eb89c0ecf03c477a69a9e91f708e855510ed17c8dbf48bed131e1`, unmodified from base tag `rh-hybrid-ptatg-v1.0-base`):

```lean
theorem hybrid_ptatg_riemannHypothesis : RiemannHypothesis := by
  refine riemannHypothesis_of_elem_producer fun ε hε0 hε1 => ?_
  obtain ⟨K, hK, hM⟩ := PTATGPerronClosure.mertens_bound_of_zero_free
    (fun s hs hs1 => HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re hs hs1)
    (ε / 2) (by linarith) (by linarith)
  have hInt := PTATGKernelAndHybridBridge.mertensHarm_interval_abs_le_five_mul hε0 hε1 hK hM
  have hT := PTATGKernelAndHybridBridge.elemT_abs_le_ten_mul hε0 hε1 hK hInt
  refine ⟨10 * K, fun X hX => ?_⟩
  rw [elemT_eq_second_diff_mertensHarm (by linarith : 0 < X)]
  have h := (abs_le.mp (hT X hX)).1
  have heA : eA = PTATGKernelAndHybridBridge.eA := by unfold eA PTATGKernelAndHybridBridge.eA; norm_num
  have heB : eB = PTATGKernelAndHybridBridge.eB := by unfold eB PTATGKernelAndHybridBridge.eB; norm_num
  have heC : eC = PTATGKernelAndHybridBridge.eC := by unfold eC PTATGKernelAndHybridBridge.eC; norm_num
  have hm : ∀ N : ℕ, mertensHarm N = PTATGKernelAndHybridBridge.mertensHarm N := fun N => by
    unfold mertensHarm PTATGKernelAndHybridBridge.mertensHarm; rfl
  rw [heA, heB, heC, hm, hm, hm]
  linarith
```

All seven previously open interface parameters (`hEM`, `hlog`, `hcontour`, `h_littlewood`, `h_a11`, `helemT`, `RH_target`) are eliminated.

---

## 18. Transitive Dependency and Axiom Audit

Both `PTATGHybridDirectClosure.lean` and `PTATGHybridArithmeticProducer.lean` execute a compile-time DFS over both the types (`ci.type.getUsedConstants`) and proof terms (`ci.value? true`) of all transitively reachable declarations:

| Module | Constants visited | Allowed axioms | Extra axioms | Forbidden hits | `BAD` |
|---|---|---|---|---|---|
| `PTATGHybridDirectClosure` | `208,162` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `0` |
| `PTATGHybridArithmeticProducer` | `208,144` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `0` |
| `HybridAdapter18480` (reference) | `207,729` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `0` |

Forbidden roots checked: `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, `Challenge`, `HybridB4.hybrid_riemannHypothesis` (and `PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis` for the producer module).

---

## 19. Independent Proof-Checker Architecture

Each theorem export is checked through four independent layers:
1. `lean -DwarningAsError=true` (`v4.35.0`, SHA-256 `bf8d54e4…eb38`).
2. `leanchecker` (`v4.35.0`, SHA-256 `12c38901…ddb6`) — Lean's standalone kernel replay checker.
3. `leanexport` (`v4.35.0`, SHA-256 `f6a6483d…c074`) — dumps all transitively reachable kernel terms.
4. **Dual-Nanoda replay** across two distinct Rust `nanoda_bin` executables:
   - `nanoda_1`: `v4.35.0` toolchain binary (`cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5`)
   - `nanoda_2`: independent release build (`5f80a70394503bd2eb254f8d0276cbb689ccf03afd6bc6567745ea96ce53df35`)
   with `unpermitted_axiom_hard_error: true` and strict byte-for-byte `diff -u` on pretty-printed stdout.

For `PTATGPerronClosure` (7 theorems): export `419 MiB` (`b483e262…cf75`), stdout `2808a48f…aebb` (`identical: true`).  
For `PTATGHybridDirectClosure` (1 theorem): export `4.9 GiB` (`f6929dec…0171`), stdout `265f30f0…fc30` (`identical: true`).  
For `PTATGHybridArithmeticProducer` (5 theorems): export `4.9 GiB` (`411cc440…303e6`), stdout `deece331…03fe7` (`identical: true`).

---

## 20. Reproducibility and Computational Requirements

Verification was executed on Linux (`x86_64`, 16-thread `11th Gen Intel(R) Core(TM) i9-11900K @ 3.50GHz`, `62 GiB` RAM + swap). Measured resource profile:
- Rebuilding `grh-compact@72fead1` (if not cached): ~1–2 h on 12 cores, ~`24 GiB` RAM (per upstream README); Mathlib from scratch ~85 min.
- Compiling `PTATGPerronClosure`, `PTATGHybridDirectClosure`, `PTATGHybridArithmeticProducer`: < 2 min total, < `4 GiB` RAM.
- `leanchecker PTATGPerronClosure` / `PTATGHybridDirectClosure` / `PTATGHybridArithmeticProducer`: < 3 min each.
- `leanexport` (`4.9 GiB` output): ~4 min.
- Dual-Nanoda replay (`4.9 GiB` export): ~`5.0 GiB` peak RSS per single-threaded `nanoda_bin` process, ~`50 min` total for both binaries sequentially.
- Storage: keep ~`15–20 GiB` free for local `.export` files during replay; large `.export`/`.olean` files are excluded from Git history and preserved locally with `LOCAL_EXPORTS_SHA256SUMS`.

Full step-by-step instructions appear in `REPRODUCE.md`.

---

## 21. Limitations and Independence

We maintain a strict three-track distinction:
- **Track A — Original Hybrid Proof (`HybridB4.hybrid_riemannHypothesis`):** Formally compiled against `grh-compact@72fead1` (`v4.35.0`). Separate external `leanchecker` replay of `HybridAdapter18480` itself is marked `NOT RUN`.
- **Track B — Zero-Parameter Hybrid–PTATG Closure & Exported Producer (`PTATGHybridDirectClosure`, `PTATGHybridArithmeticProducer`):** Parameter-free, `leanchecker`- and Dual-Nanoda-verified (`PASS_BOTH_NANODA_BINARIES`, `nanoda_stdout_identical: true` for both modules). **Not mathematically independent** of `grh-compact@72fead1`: `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` together with the functional equation already implies RH.
- **Track C — Independent Casu–Casu PTATG Programme (`B1–B14 × PTATG I–XXXVIII × A11-DIRECT`):** **`STRICTLY OPEN`**. Zero Hybrid imports. Closing it unconditionally requires proving $S_X \le C'_\varepsilon X^{-1/2+\varepsilon}$ (or `hprod`) without external zero-free input.

Independent third-party reproduction and peer review of this release have **not** yet taken place.

---

## 22. Historical Development of the Casu–Casu Framework

Within the publicly committed `error-wtf/beweise` and `error-wtf/ssz-research-portal` repositories, the framework progressed through:
1. Elementary window construction `A11-DIRECT` (`RH_A11/`: `ElementaryMellinKernel`, `ElemMellinDirichlet`, `ElemVaughanKernel`, `ElemArithmeticReduction`, `A11DirectClosure`).
2. Prime Torus Arithmetic Tensor Geometry and B1–B14 decompositions (Möbius inversion, Haar orthogonality, short-factor and rational-direction localization, critical scale energy transfer).
3. PTATG I–XXXVIII (exact causal Volterra dynamics, delay equations, Mertens convolution, parity compensation, quantitative off-axis obstruction) and the consolidated unified closure bridge (`data/ptatg-unified/`, 16 modules / 119 Dual-Nanoda theorems including `PTATGLiouvilleParityTensor`, `PTATGCoupledPairAndPlateaus`, `PTATGKernelAndHybridBridge`, `PTATGLittlewoodPerron`, `PTATGPerronAndZetaLog`, and `PTATGPerronClosure`).
4. Hybrid integration (`HybridAdapter18480.lean`, `PTATGHybridDirectClosure.lean`, `PTATGHybridArithmeticProducer.lean`) on unified Lean `v4.35.0`, culminating in release freeze `rh-hybrid-ptatg-v1.0`.

---

## 23. Author Contributions

- **Human research authors (Carmen Casu & Lino Philipp Casu):** Originated the Casu–Casu Prime Torus Arithmetic Tensor Geometry programme, the A11-DIRECT elementary window approach, the mathematical direction to combine the verified `grh-compact` specialization with the PTATG/Littlewood–Perron/finite-Abel pipeline, the `arctan`-based contour and Euler-logarithm simplifications, the Vaughan back-transfer extraction, and all release-integrity and honesty requirements.
- **AI-assisted drafting, implementation, and formalization:** Text drafting, Lean `v4.35.0` formalization of `PTATGPerronClosure`, `PTATGHybridDirectClosure`, and `PTATGHybridArithmeticProducer`, verification scripts, audit tooling, and portal publication were produced with AI coding assistance under human direction and review.
- **External mathematical and formal foundations:** Cited in Section 24; not claimed as Casu–Casu work.

---

## 24. References

1. B. Riemann, *Über die Anzahl der Primzahlen unter einer gegebenen Größe*, Monatsberichte der Königlich Preußischen Akademie der Wissenschaften zu Berlin, November 1859.
2. J. E. Littlewood, *Quelques conséquences de l'hypothèse que la fonction $\zeta(s)$ de Riemann n'a pas de zéros dans le demi-plan $\operatorname{Re}(s)>\frac12$*, C. R. Acad. Sci. Paris **154** (1912), 263–266.
3. E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (revised by D. R. Heath-Brown), Oxford University Press, 1986.
4. L. Alpöge (with Claude), *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4* (compact edition, `grh-compact`), `lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache License 2.0 (2026). See also `README.md`, `NOTICE`, and `ATTRIBUTION.md` in that repository.
5. The Mathlib Community, *Mathlib4*, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache License 2.0.
6. The Lean 4 Development Team, *Lean 4* (`v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Apache License 2.0.
7. Nanoda kernel verifier (`nanoda_bin`), binaries pinned by SHA-256 in `DEPENDENCY_LOCK.json`.
8. C. Casu and L. P. Casu, *beweise* repository, `https://github.com/error-wtf/beweise` (base freeze `6cdb37e637b0aa0553bd5ee9ce0ee2f0753de940`).
9. C. Casu and L. P. Casu, *ssz-research-portal* repository, `https://github.com/error-wtf/ssz-research-portal` (base freeze `bacd2dbe3912fbc63c5f46fc7a7e0e1195e600f6`).

---

## 25. Technical Appendices

### Appendix A. Verified Key Source Files (`Lean v4.35.0`)
| File | SHA-256 | Role |
|---|---|---|
| `HybridAdapter18480.lean` | `fb90a5e4ac053a582854b01dbc290c6af27961ee075b2a6086861f41e9f41985` | `Q=18480, d≡9239` external adapter |
| `PTATGPerronClosure.lean` | `14385ff6a1555a1c7e0443293ffc179999d380297ae9ff4ad73467e2af1099b7` | `arctan` rect, EM, Euler log, Littlewood–Mertens |
| `PTATGHybridDirectClosure.lean` | `18b3bbc9688eb89c0ecf03c477a69a9e91f708e855510ed17c8dbf48bed131e1` | Zero-parameter `hybrid_ptatg_riemannHypothesis` |
| `PTATGHybridArithmeticProducer.lean` | `6de54d454cf4bd81eb72274832f007651218fa1f1424194fe5cfa9f8ac6614a5` | 5 exported producer theorems + finite Vaughan |
| `ElemArithmeticReduction.lean` | `186d406109255affee9d4e89eea1a853791f08fa4827f8b86ae0be6b788a841d` | `elemT_eq_second_diff_mertensHarm` |
| `A11DirectClosure.lean` | `bfe1921da6c181a7e6ba5f839b418ca1b4db6e4567ab9209eade7b467556942a` | `riemannHypothesis_of_elem_producer` |
| `ElemVaughanKernel.lean` | `8a0b91363df0ef475700f739b3e2f8f54b72274ad57f12f34b624c58a5ddcfa5` | `elemK` harmonic intervals |

### Appendix B. Verified Export & Dual-Nanoda Checksums
| Artifact | Size | SHA-256 |
|---|---|---|
| `ptatg_perron_closure_proofs.export` | `419 MiB` | `b483e26213bedf72055251cc58057b5722a7e36e4695bc012472ffd3a002cf75` |
| `ptatg_perron_closure` Dual-Nanoda stdout | identical | `2808a48f6320bfcbc4d3f9a771acaddbff96b0093f36696879e511db3d81aebb` |
| `ptatg_hybrid_direct_closure_proofs.export` | `4.9 GiB` | `f6929dec7e3438f63546f1074e478765024c9845946df01ba24ea0a0bfaa0171` |
| `ptatg_hybrid_direct_closure` Dual-Nanoda stdout | identical | `265f30f01d9b59433867bc66c502e6535417f5d0ee395efd80afb772c5b8fc30` |
| `ptatg_hybrid_arithmetic_producer_proofs.export` | `4.9 GiB` | `411cc4407e84315a788059b62f7921cbc26fb64d3fb5c37af785c287809303e6` |
| `ptatg_hybrid_arithmetic_producer` Dual-Nanoda stdout | identical | `deece33143c53ef4dd4155d2ea248610fde8c54081a216a23ebdf2655b503fe7` |

### Appendix C. Exported Producer Theorem Signatures (`PTATGHybridArithmeticProducer`)
```lean
theorem mertens_bound_of_hybrid :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |mertensSum n| ≤ K * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)

theorem elemT_abs_bound_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → |elemT X| ≤ K * X ^ (-1 / 2 + ε)

theorem a11_producer_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ elemT X

theorem vaughan_core_pair_abs_bound_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 2 ≤ X → |vaughanCoreSum X ε| ≤ K * X ^ (-1 / 2 + ε)

theorem vaughan_core_pair_producer_of_hybrid :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → vaughanCoreSum X ε ≤ C * X ^ (-1 / 2 + ε)
```
