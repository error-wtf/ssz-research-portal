# PTATG XXXIV–XXXVIII — Consolidated Final Formulation (PTATG I–XXXVIII)

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** Symbolic/numerical verification (SymPy/NumPy/mpmath at 50 dps), Lean 4.35.0-rc4 formalization, `leanchecker` / `leanexport` / Dual-Nanoda replay, and portal engineering.  
**Scope:** Completes the formal mathematical formulation of **PTATG I–XXXVIII**. No PTATG XXXIX+ reformulations are introduced.

> **Scientific Honesty Status:**  
> - **Architecture (`PTATG I–XXXVIII`):** `COMPLETE_FORMULATION`  
> - **Renewal growth law (XXXIV), pair bounds (XXXV), continuous FTC & low-band contraction (XXXVI), smooth truncation commutator & exterior Cauchy–Schwarz (XXXVII):** `PROVED_AND_VERIFIED`  
> - **Quantitative boundary instability (XXXVII) & final RH reduction (XXXVIII):** `PROVED_CONDITIONAL_IMPLICATION`  
> - **Unconditional boundary producer:** **`OPEN`**  
> - **Standalone Casu–Casu PTATG RH:** **`OPEN`** (strictly distinct from the hybrid proof `55e7c15`, which relies on an external `eventually_primeError_le_rpow` bound)

---

## 1. PTATG XXXIV — Renewal Majorant Growth Law

Starting from the exact signed delay equation (PTATG XXXIII),
$$g(t) = b(t) + \sum_{n \ge 2} \frac{(-1)^n}{n}\, g(t - \ln n), \qquad b(t) = w(t) - w(t - \ln 2),$$
the unsigned majorant satisfies
$$G(t) = |b(t)| + \sum_{n \ge 2} \frac{1}{n}\, G(t - \ln n), \qquad g(t) = G(t) = 0 \text{ for } t < 0.$$

- **Exact pointwise majorization** (formalized by induction on steps of length $\ln 2$ in `PTATGRenewalAndPair.majorant_dominates_signed`): $|g(t)| \le G(t)$ for all $t \in \mathbb{R}$.
- **Laplace denominator:** $\widehat{G}(z) = \widehat{|b|}(z) / (2 - \zeta(1+z))$.
- **Unique positive renewal root** (`50 dps`, 0 fitted parameters): $\zeta(1+r) = 2$ gives
  $$r = 0.72864723899818361813510301029769146\ldots$$
  (residual `0.0` at 50 dps).
- **Non-arithmeticity** (formalized in `PTATGRenewalAndPair.ln2_div_ln3_irrational`): $\ln 2 / \ln 3 \notin \mathbb{Q}$ (via unique factorization / parity of $2^q = 3^p$).
- **Mean delay** (positivity of every summand formalized in `renewal_mean_delay_term_pos`):
  $$-\zeta'(1+r) = \sum_{n \ge 2} \frac{\ln n}{n^{1+r}} = 1.8181487430375447\ldots$$
- **Key Renewal Theorem asymptotic:** $G(t) \sim C_r e^{rt}$ with zero fitted parameters:
  $$C_r = \frac{\int_0^\infty e^{-ru}|b(u)|\,du}{-\zeta'(1+r)} = 19.44420524079198087791628\ldots$$
  At $U = 7$: $G_{\mathrm{asym}}(7) = 3190.9685411\ldots$ vs. numerical PTATG XXXIII maximum $G_{\max}(7) = 3313.27$ (`rel_diff = 3.69%`, and on the finer XXXIV grid $G_{\mathrm{finite}}(7) = 3247.9017$, ratio $1.0178$; at $U = 8$: $G_{\mathrm{finite}}(8) = 6513.0830$ vs. $6612.5657$, ratio $0.9850$).
- **Key consequence:** Removing Möbius/parity signs changes the characteristic function from $\eta(1+z)$ to $2 - \zeta(1+z)$, creating an unavoidable exponential mode $e^{rt}$. Any closure of PTATG must preserve signed cancellation.

---

## 2. PTATG XXXV — Signed Pair Operator & Tail Bounds

For weighted state $f_\sigma(t) = e^{(1-\sigma)t} g(t)$ with $\sigma = \frac{1}{2} + \varepsilon$, group consecutive terms $(2m, 2m+1)$:
$$\mathcal{P}_m f(t) = \bigl[(2m)^{-\sigma} - (2m+1)^{-\sigma}\bigr] f(t - \ln(2m)) + (2m+1)^{-\sigma}\bigl(f(t - \ln(2m)) - f(t - \ln(2m+1))\bigr).$$

All core analytical inequalities are proved unconditionally in `PTATGRenewalAndPair.lean`:
- Exact splitting (`pair_diff_split_exact`).
- Mean Value Theorem bound (`pair_weight_diff_mvt_bound`): $0 \le (2m)^{-\sigma} - (2m+1)^{-\sigma} \le \sigma (2m)^{-\sigma-1}$ for all $m \ge 1, \sigma > 0$.
- Logarithmic pair lag (`pair_delay_le_inv_two_m`): $\Delta_m = \ln\!\left(1 + \frac{1}{2m}\right) \le \frac{1}{2m}$.
- Alternating pair tail (`pair_tail_sum_bound`): $\sum_{k=0}^{K-1}\bigl[(2(M+k))^{-\sigma} - (2(M+k)+1)^{-\sigma}\bigr] \le (2M)^{-\sigma} - (2(M+K))^{-\sigma} \le (2M)^{-\sigma}$.

---

## 3. PTATG XXXVI — Continuous Even Kernel & Low-Band Contraction

Define the continuous even-parity kernel
$$K_\sigma^{\mathrm{even}}(u) = e^{-\sigma u}\,\mathbf{1}_{\lfloor e^u \rfloor \text{ even}}\,\mathbf{1}_{u \ge 0}.$$

- **Pointwise bound** (`evenKernel_bounds`): $0 \le K_\sigma^{\mathrm{even}}(u) \le e^{-\sigma u}$.
- **Exact `intervalIntegral` FTC pair identity** (`continuous_pair_ftc_exact`, verified numerically to `max_err = 1.371e-12`):
  $$\int_{\ln(2m)}^{\ln(2m+1)} e^{-\sigma u}\bigl(\sigma f(t-u) + f'(t-u)\bigr)\,du = (2m)^{-\sigma} f(t - \ln(2m)) - (2m+1)^{-\sigma} f(t - \ln(2m+1))$$
  for every $C^1$ function $f$ with continuous $f'$, all $t, \sigma \in \mathbb{R}$, and all $m \ge 1$.
- **Exact block integral** (`even_kernel_interval_integral_exact`): $\int_{\ln(2m)}^{\ln(2m+1)} e^{-\sigma u}\,du = ((2m)^{-\sigma} - (2m+1)^{-\sigma})/\sigma$.
- **Exact $L^1$ norm** (50-dps agreement $< 10^{-50}$ across $\sigma \in [0.5, 1.0]$):
  $$\|K_\sigma^{\mathrm{even}}\|_1 = \frac{1 - \eta(\sigma)}{\sigma}.$$
- **Unconditional low-band contraction** (`low_band_contraction_threshold`): on the frequency band $|\xi| \le T$, the $H^1 \to L^2$ operator factor satisfies
  $$q_\sigma(T) = (1 - \eta(\sigma))\sqrt{1 + \frac{T^2}{\sigma^2}} < 1 \qquad \forall\, 0 \le T < T_{\mathrm{crit}}(\sigma) = \sigma\sqrt{\frac{1}{(1-\eta(\sigma))^2} - 1}.$$
  Verified values (50 dps):

| $\sigma$ | $\eta(\sigma)$ | $\|K_\sigma^{\mathrm{even}}\|_1 = (1-\eta)/\sigma$ | $1 - \eta(\sigma)$ | $T_{\mathrm{crit}}(\sigma)$ |
|---:|---:|---:|---:|---:|
| `0.50` | `0.60489864` | `0.79020271` | `0.39510136` | `1.1625` |
| `0.55` | `0.61447894` | `0.70094739` | `0.38552106` | `1.3164` |
| `0.65` | `0.63313409` | `0.56440909` | `0.36686591` | `1.6482` |
| `0.75` | `0.65111568` | `0.46517909` | `0.34888432` | `2.0146` |
| `0.90` | `0.67683194` | `0.35907563` | `0.32316806` | `2.6355` |
| `1.00` | `0.69314718` | `0.30685282` | `0.30685282` | `3.1017` |

*Scope note:* $q_\sigma(T) < 1$ holds unconditionally on the low-frequency band $|\xi| < T_{\mathrm{crit}}(\sigma)$, NOT uniformly over all $\xi \in \mathbb{R}$ because $\sqrt{1 + T^2/\sigma^2}$ grows linearly with $T$.

---

## 4. PTATG XXXVII — Smooth Truncation & Quantitative Boundary Instability

For a smooth cutoff $\chi_U$ with $\chi_U(s) = 1$ for $s \le U$ and $\chi_U(s) = 0$ for $s \ge U + 1$, let $F_U = \chi_U f_\sigma$. Then
$$(I - \mathcal{P}_\sigma) F_U = \chi_U b_\sigma + R_U, \qquad R_U = [\chi_U, \mathcal{P}_\sigma] f_\sigma = \chi_U(\mathcal{P}_\sigma f_\sigma) - \mathcal{P}_\sigma(\chi_U f_\sigma).$$

- **Exact commutator identity** (`truncation_commutator_exact`): verified numerically with cubic-Hermite $\chi_U$ to `max_commutator_err = 2.238e-13`.
- **Causal support** (`causal_boundary_support_zero`): $R_U(t) = 0$ for all $t \le U$ (numerical `max_err = 7.105e-14`).
- **Exterior identity & `intervalIntegral` Cauchy–Schwarz decay** (`boundary_exterior_kernel_bound`): for $t \ge U + 1$, $R_U(t) = -\mathcal{P}_\sigma F_U(t)$ (exact `0.0` error) and
  $$\left(\int_0^{U+1} e^{-\sigma(t-v)} |h(v)|\,dv\right)^2 \le \frac{e^{-2\sigma(t-U-1)}}{2\sigma} \int_0^{U+1} h(v)^2\,dv$$
  where $h = \sigma F_U + F_U'$. At $U = 2.5, \sigma = 0.6$, `‖F_U‖₂ = 99.7533`, `‖F_U'‖₂ = 3521.5129`, and the exterior bound holds with slack `280.18×` ($t=4.0$), `44.04×` ($t=4.5$), `214.69×` ($t=5.5$).
- **Quantitative boundary instability** (`quantitative_boundary_instability_integral`, genuine `MeasureTheory.integral` over `Set.Ioi U`):
  $$\|R_U\|_2^2 \ge 2(\beta - \sigma)\,|\widehat{b}_\sigma(z_\rho)|^2\,e^{2(\beta - \sigma)U}.$$
  Illustrative formula evaluation at hypothetical $\beta = 0.70, \sigma = 0.55, U = 10$ gives $e^{2(\beta-\sigma)U} = e^3 = 20.085537$. **No off-axis zero of $\zeta$ is known or claimed.**

---

## 5. PTATG XXXVIII — Final Reduction & Honest Closure Status

- **Exclusion of off-axis zeros** (`subexp_boundary_excludes_off_axis_zero`): if a **subexponential boundary producer** holds — namely $\forall \sigma \in (\frac{1}{2}, 1),\; \forall \delta > 0:\; \|R_U\|_2 = O_{\sigma,\delta}(e^{\delta U})$ — then choosing $\delta = (\beta - \sigma)/2$ yields a contradiction against any off-axis lower bound $c\,e^{(\beta - \sigma)U}$.
- **Conditional RH reduction** (`ptatg_xxxviii_final_rh_reduction`): combining absence of zeros in $\frac{1}{2} < \operatorname{Re}\rho < 1$ with the functional-equation symmetry $\rho \mapsto 1 - \rho$ forces $\operatorname{Re}\rho = \frac{1}{2}$ for every nontrivial zero in $0 < \operatorname{Re}\rho < 1$.
- **Lean-verified honesty ledger** (`ptatg_i_xxxviii_standalone_rh_remains_open` and `ptatg_final_consolidated_honesty`):
  - `unconditional_boundary_producer = .openUnconditional`
  - `standalone_casu_casu_ptatg_rh = .openUnconditional`
  - Strictly separate from hybrid proof `55e7c15` (`eventually_primeError_le_rpow`).

## 6. Exact Single Remaining Mathematical Bottleneck

PTATG I–XXXVIII reduces the entire standalone Casu–Casu Riemann Hypothesis program to **one single unconditional estimate**:
$$\forall \sigma \in \left(\tfrac{1}{2}, 1\right),\; \forall \delta > 0:\quad \|R_U\|_2 = \bigl\|[\chi_U, \mathcal{P}_\sigma] f_\sigma\bigr\|_2 = O_{\sigma,\delta}\!\left(e^{\delta U}\right) \qquad (U \to \infty).$$
Until that estimate is proved unconditionally without invoking RH or an equivalent prime-counting bound, standalone Casu–Casu PTATG RH remains **`OPEN`**.
