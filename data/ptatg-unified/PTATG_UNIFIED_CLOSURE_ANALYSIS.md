# Unified Composition: `A11-DIRECT` × `B1–B14` × `PTATG I–XXXVIII`

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** Symbolic/numerical verification (NumPy/mpmath at 50 dps), Lean 4.35.0-rc4 formalization, `leanchecker` / `leanexport` / Dual-Nanoda replay, and portal integration.  
**Scope:** Freezes **`PTATG I–XXXVIII`** (no PTATG XXXIX+ introduced) and directly unites the existing `beweise@4db0b5a` formal assets (`A11-DIRECT`, `B1–B14`, original PTATG Vaughan identity) with the Mertens convolution reconstruction, unconditional `σ = 1` boundary stability, exact parity compensation (`+1` decay gain), and source nonvanishing.

> **Honest Status Boundary:**  
> - **Separate Hybrid Proof (`HybridAdapter18480.lean @ 55e7c15 / 72fead1`):** **NOT imported** here (depends on external `eventually_primeError_le_rpow`).  
> - **Single Remaining Open Obligation:** Unconditional signed cancellation on core pairs $\mathcal{C}_X$:  
>   $$\sum_{(d,e)\in \mathcal{C}_X} A_X(d,e) \le C'_\varepsilon X^{-1/2+\varepsilon} \quad\Longrightarrow\quad T_*(X) \ge -(C'_\varepsilon + 12\sqrt{C}) X^{-1/2+\varepsilon}.$$  
>   (Equivalently, in the boundary formulation: $\forall \sigma \in (\frac{1}{2},1),\,\forall \delta > 0:\; \|R_U\|_2 = O_{\sigma,\delta}(e^{\delta U})$.)  
> - **Standalone Casu–Casu PTATG RH:** **`OPEN`**.

---

## 1. Existing Verified `beweise@4db0b5a` Building Blocks (Not Re-Derived)

| Asset | Exact Path / Symbol | Role |
|---|---|---|
| **A11-DIRECT Consumer** | `RH_A11/A11DirectClosure.lean` — `RH.A11.Closure.riemannHypothesis_of_elem_producer` | Proves Mathlib's `RiemannHypothesis` solely from `∀ ε ∈ (0,1/2), ∃ C, ∀ X ≥ 1, -C X^{-1/2+ε} ≤ elemT X` |
| **A11 Elementary Reduction** | `RH_A11/ElemArithmeticReduction.lean` — `elemT_eq_second_diff_mertensHarm` | `T_*(X) = 2 M₁(⌈BX⌉) - M₁(⌈AX⌉) - M₁(⌈CX⌉)` (`A=6/5, B=3/2, C=15/8, R=5/4`) |
| **A11 Linear Vaughan Kernel** | `RH_A11/ElemVaughanKernel.lean` — `abs_elemK_le_linear` | Formalized `|K_*(y)| ≤ 4y` (tightened here via BV variation `Var(G_*) = 3` to **`|K_*(h)| ≤ 3h`**) |
| **B13 Localization** | `docs/rh-green-v11-b13/VaughanLocalization.lean` | Short-factor & rational-direction removal (`q(d,e) = max(d,e)/gcd(d,e) ≤ Q`) |
| **B14 Critical Scale Transfer** | `docs/rh-green-v11-b14/ScaleTransfer.lean` | `∀ η > 0: E_{1/2}(N) = O_η(N^η)` $\iff$ `∀ δ > 0: sup_N E_{1/2+δ}(N) < ∞` |
| **Hybrid B4 (Separate)** | `docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean` (`55e7c15`) | Separate external-bound hybrid proof; **strictly isolated** |

---

## 2. Direct `A11-DIRECT` × `PTATG/B13` Vaughan Composition

With $A = 6/5,\; B = 3/2,\; C = 15/8,\; R = 5/4$, $W_*(v) = \mathbf{1}_{[A,B)}(v) - \mathbf{1}_{[B,C)}(v)$, and $H = \lfloor \sqrt{CX} \rfloor$:
- For all $X \ge 2$, $H < AX$ and $(H+1)^2 > CX$, so the exact identity $\mu = 2b - b*b*1 + (\mu-b)*(\mu-b)*1$ reduces $T_*(X)$ **without remainder** to
  $$T_*(X) = -\sum_{d,e \le H} A_X(d,e), \qquad A_X(d,e) = \frac{\mu(d)\mu(e)}{de} K_*\!\left(\frac{de}{X}\right).$$
- Numerical identity residual: `2.43e-16` (`X=100`), `1.91e-16` (`X=400`), `6.42e-17` (`X=1024`), `1.06e-16` (`X=10000`).
- **Exact BV kernel bound:** $G_*(v) = W_*(v)/v$ has $\int_0^\infty G_* = \ln(B/A) - \ln(C/B) = 0$ and $\operatorname{Var}(G_*) = 2/A + 2/B = 3$, yielding $|K_*(h)| \le 3h$ (tested worst ratio `1.062121 ≤ 3.0`) and $|A_X(d,e)| \le 3/X$.
- **Short factors ($\min(d,e) \le D$) & rational directions ($q(d,e) \le Q$):** $\le 6\sqrt{C}(D+Q)/\sqrt{X}$. For $D = Q = \lfloor X^\varepsilon \rfloor$,
  $$T_*(X) = -\sum_{(d,e)\in \mathcal{C}_X} A_X(d,e) + \mathcal{R}_X, \qquad |\mathcal{R}_X| \le 12\sqrt{C}\,X^{-1/2+\varepsilon} \quad (12\sqrt{C} = 16.4316767\ldots).$$

## 3. Exact B13 B-Spline ↔ A11 Two-Box Reconstruction

Setting $a = L/4 = \frac{1}{4}\ln(5/4)$ and $I - E_a^4 = (I-E_a)(I+E_a+E_a^2+E_a^3)$:
$$T_*(e^x) = \sum_{j=0}^{6} c_j S_a(x + \ln A + ja), \qquad (c_0,\ldots,c_6) = (1,2,3,4,3,2,1)$$
(verified to `max err = 1.94e-16`), together with the exact finite second-difference telescope
$$\sum_{k=0}^K (k+1)\Delta_a^2 S_a(x+ka) = S_a(x) - (K+2)S_a(x+(K+1)a) + (K+1)S_a(x+(K+2)a)$$
(verified to `5.55e-17`). *Scope warning:* this does not transfer the cubic B13 kernel bound to the discontinuous A11 window; the direct Vaughan composition in Section 2 avoids that transfer completely.

## 4. Arithmetic Measures, Volterra `k * g = h` & Mertens Convolution

- **Locally finite causal measures:** $\mathfrak{a} * \mathfrak{m} = \delta_0 - \delta_{\ln 2}$ over Mathlib's `ArithmeticFunction.moebius`, yielding genuine `intervalIntegral` convolution $k * g = q * (\delta_0 - \delta_{\ln 2}) * w = h$ (`PTATGExactVolterraConvolution.lean`).
- **Mertens Stieltjes reconstruction:**
  $$g(t) = \int_0^L e^{u-t} M(e^{t-u})[w(u)+w'(u)]\,du, \qquad f_\sigma = v_\sigma * m_\sigma, \qquad f_\sigma^{(j)} = v_\sigma^{(j)} * m_\sigma$$
  verified numerically to `max err = 1.50e-15` (and unit-step FTC summation-by-parts formalized in `PTATGMertensConvolution.lean`).
- **Explicit local boundary bound & unconditional $\sigma = 1$ closure:**
  $$\|R_U\|_2 \le C_{\sigma,w,\chi} e^{-\sigma U}\int_0^{U+1}|M(e^s)|\,ds = C_{\sigma,w,\chi} N^{-\sigma}\int_1^{eN}\frac{|M(x)|}{x}\,dx.$$
  From $|M(x)| \le x$, $\|R_U\|_2 = O_\sigma(e^{(1-\sigma)U})$; from PNT $M(x) = o(x)$, $\lim_{U\to\infty} \|R_U\|_2 = 0$ at $\sigma = 1$ (`PTATGUnconditionalSigmaOne.lean`).

## 5. Exact Parity Compensation (`+1` Exponential Decay Gain)

Decomposing $\mathbf{1}_{\lfloor x \rfloor \text{ even}} = \frac{1}{2} + p(x)$:
- $\int_1^3 p(x)\,dx = 0$ (`parityOsc_zero_mean_period2`), periodic sawtooth antiderivative satisfies $-\frac{1}{2} \le A(x) \le 0$ (`|A(x)| ≤ 1/2`, `parityAntideriv_bounds`).
- **Constant background vanishes identically:** $\int_0^{U+1} e^{\sigma v} D_\sigma F_U(v)\,dv = [e^{\sigma v} F_U(v)]_0^{U+1} = 0$ (numerical `-1.08e-13`, formalized via FTC in `constant_background_vanishes_exact`).
- **Integration by parts gives `+1` exterior decay gain:**
  $$R_U(t) = -\int_0^{U+1} A(e^{t-v}) e^{-(\sigma+1)(t-v)} D_{\sigma+1} D_\sigma F_U(v)\,dv, \qquad |R_U(t)| \le \frac{e^{-(\sigma+1)(t-U-1)}}{2\sqrt{2(\sigma+1)}}\|D_{\sigma+1} D_\sigma F_U\|_2$$
  (numerical `max_ibp_diff = 1.02e-13`, `t=4.5: 6.33e-15`, `t=5.5: 1.87e-14`; gain factor `7.39×` at `t=5.5`).

## 6. Source Nonvanishing & Quantitative Zero Obstruction

For $\frac{1}{2} < \operatorname{Re}\rho < 1$, $\widehat{b}_\sigma(\rho-\sigma) = (1 - 2^{1-\rho})e^{-(\rho-1)L} L_W(\rho) \ne 0$ (complex proof `1 - 2^{1-\rho} ≠ 0` in `PTATGSourceNonvanishing.lean`, illustrative `|b̂_σ| = 28.888806` at hypothetical `0.70 + 14.1347i`). Combining lower and Mertens upper bounds yields $\int_1^{eN} (|M(x)|/x)\,dx \gg N^\beta$ (`PTATGQuantitativeZeroObstruction.lean`).

## 7. Exact Remaining Bottleneck (`OPEN`)

All auxiliary structures (weighted energies via B14, Sobolev regularity via Mertens convolution, boundary decay via parity compensation, and the analytic RH consumer via `A11-DIRECT`) are connected or derived as consequences. **Standalone Casu–Casu PTATG RH** rests strictly on proving the single unconditional core-pair estimate:
$$\sum_{(d,e)\in\mathcal{C}_X} \frac{\mu(d)\mu(e)}{de} K_*\!\left(\frac{de}{X}\right) \le C'_\varepsilon X^{-1/2+\varepsilon}$$
without assuming RH, Littlewood's Mertens bound, or importing `HybridAdapter18480.lean` (`55e7c15`).
