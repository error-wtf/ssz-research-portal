# PTATG XI–XXXII & SSZ Relational Memory Bridge — Verified Research Analysis

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**AI Assistance:** Symbolic derivation, SymPy/NumPy/mpmath (50 dps) verification, Lean 4.35.0-rc4 formalization, and dual-Nanoda audit (strictly assistance, not authorship).  
**Date:** 2026-12-28  

> **Strict Scientific Honesty:** The unconditional low-frequency arithmetic cancellation producer (`sup_N ∫_{|t|≤T_N} |L_δ(σ+it)|² |P_N(σ+it)|² dt < ∞`), the unconditional Volterra stability producer (`sup_U J_σ(U) < ∞`), and **standalone Casu–Casu PTATG RH** remain **STRICTLY OPEN**. The separate hybrid Lean proof `55e7c15` relies on the external prime-error bound `eventually_primeError_le_rpow` and is **not** part of this standalone chain. No claim is made that prime numbers physically generate gravity.

---

## 1. PTATG XI–XVIII: Prime Translations, Sector Compensation & Localized Euler Energy

1. **Prime Translation & Finite Euler Recursion (XI.1–XI.4):**
   With `(𝒯_p f)(x) = f(x - ln p)` and `ℰ_{p,σ} = I - p^{-σ} 𝒯_p`, compact support of `W` gives exact equality `F_y(ln X) = T_W(X)` for all `y ≥ RX` (verified to `< 10⁻¹⁴` at `X = 20, 100, 500`). The weighted energy satisfies the exact balance `‖ℰ_{p,σ} f‖₂² = (1 + p^{-2σ})‖f‖₂² - 2p^{-σ} Re⟨f, 𝒯_p f⟩`.
2. **Global Euler-Product Divergence Obstruction (XI.5):**
   For any `1/2 < σ < 1`, the prime-cutoff multiplier `Q_y(s) = ∏_{p≤y}(1 - p^{-s})` satisfies `log |Q_y(s)| = -Re ∑_{p≤y} p^{-s} + O_σ(1)`. By PNT oscillation on `ξ ∈ [1, 2]`, `max log |Q_y|` grows as `y^{1-σ}/ln y`: at `σ = 0.6`, `max log |Q_y|` jumps from `+1.209` (`y=50`) to `+4.936` (`y=20000`), and `log ∫₁² |L_W|² |Q_y|² dξ` rises from `+2.17` to `+7.75` — diverging **independently of RH**. Only the **arithmetic cutoff** `∑_{n≤N} μ(n)/n^s` bounds the numerical scale.
3. **Large-Prime Sector Compensation (XII–XIII):**
   For `0 < θ < 1/2`, `n = pm` with `m ≤ X^θ` forces `p ≥ X^{1-θ} > m` and `μ(pm) = -μ(m)`. Integration by parts gives `∫₀^L B'(t)/(L₀+t) dt = ∫₀^L B(t)/(L₀+t)² dt > 0` (verified `< 10⁻⁸`). Combined with exact unconditional Möbius log moments `∫₀^∞ A(v) dv = 1` and `∫₀^∞ v A(v) dv = γ`, the exact coefficients are `C_0 = 2` and `C_1 = 6(γ - 2a) = 6γ - 3 ln(5/4) ≈ 2.79386334`. At `ℓ = 24` (`X ≈ 2.65×10¹⁰`), exact Stieltjes evaluation gives `L_st · ℓ³ = 2.138423` vs `C_0 + C_1/ℓ = 2.116411` (`rel_err = 1.03%`). Raw pointwise prime sums at `X ≤ 12000` show expected finite-sample `O(max|W|/√X)` fluctuations (`max|W| = 214.22`). Opposite-sign cancellation with `S_θ(X) = T_W(X) - L_θ(X)` holds to every fixed logarithmic order `j`, but does not yet yield a polynomial bound in `X`.
4. **Exact von Mangoldt Feedback & Scale Commutator (XIV):**
   From `μ(n) ln n = -∑_{d|n} Λ(d) μ(n/d)`, every moment `f_j(x) = ∑_n (μ(n)/n) (ln n - x)^j W(ln n - x)` obeys `x f_j(x) + f_{j+1}(x) = -∑_{d≥2} (Λ(d)/d) f_j(x - ln d)` (verified to `max err = 1.94×10⁻¹³` for `j = 0,1,2`). Operator algebra satisfies `[x, 𝒯_d] = (ln d) 𝒯_d` and `ad_x^k(𝒯_d) = (ln d)^k 𝒯_d` (formally proved in Lean for all `k : ℕ`).
5. **Localized Euler Energy & Dyadic Prime Blocks (XV):**
   With arithmetic cutoff `N`, `E(p,N) - E(y,N) = p^{-2σ} E(y,N/p) - 2p^{-σ} C(p,N)` (verified at `N=80, σ=0.65`, `‖V_σ‖₂² = 3553.09`, max step rel err `9.5×10⁻⁹`, telescope rel err `2.76×10⁻⁸`). Conditional contraction `M(y) ≤ M(1) ∏ (1 + p^{-2σ} + b_p)` holds if `∑ b_p < ∞`, which is NOT proved unconditionally.
6. **Global Moments & Off-Axis Growth (XVI–XVII):**
   Exact Taylor expansion `L_W(1+z)/ζ(1+z) = -z² + O(z³)` fixes `(∫f, ∫xf, ∫x²f) = (0, 0, -2)`. Any off-axis zero `β > 1/2` forces `limsup ln A(X)/ln X ≥ 2β - 1`.

---

## 2. PTATG XIX–XXX: Spectral Tail Closure, Infinite Euler-B-Spline & Open Gap

- **Classical input (literature):** Montgomery–Vaughan mean value theorem gives `∫_T^{2T} |P_N(σ+it)|² dt ≪_σ T + N^{2-2σ}` unconditionally for `1/2 < σ < 1`.
- **Arbitrary `r`-fold B-spline (XIX–XX):** `|L_r(σ+it)|² ≪_{σ,r} (1+|t|)^{-2(r-1)}` shrinks the open frequency cutoff to `T = N^{1/[2(r-1)]}` (fixed `r ≥ 2`).
- **Positive-coefficient obstruction (XXI):** `P_N^+(s) = ∑_{n≤N} μ(n)²/n^s = (6/π²) N^{1-s}/(1-s) + O_σ(1+|t|)` forces `E_low^+(N) ≫ N^{2-2σ}`. At `N = 6400, σ = 0.65`, `E⁺/E⁻ = 29.0×` and `E⁺/N^{0.7} = 0.3454` — proving absolute coefficients, Haar norms, and smoothing alone cannot close the producer.
- **Infinite recursive Euler-B-spline (XXIV–XXV):** `a_j = L/(j(j+1))` satisfies `∑_{j=1}^∞ a_j = L`, `B_∞ ∈ C_c^∞([0,L])`, zero-free in `1/2 < Re(s) < 1`, and explicit global bound `|L_∞(σ+it)| ≤ 2(1+|t|) e^{-c_L √|t|}` with `c_L = (ln 2)√(L/8) = 0.11576376`. At `t = 2000`, `|L_∞| = 1.620×10⁻¹⁰` vs `|L_4| = 4.528×10⁻⁵`. Cutoff shrinks unconditionally to **`T_N = A² (ln N)²`**.
- **Generalized `δ`-family & Paley–Wiener limit (XXVI):** `a_j^{(δ)} = L/(ζ(1+δ) j^{1+δ})` achieves `T_N = O_δ((ln N)^{1+δ})`; `δ = 0` is forbidden (harmonic divergence + Paley–Wiener theorem forbids pure exponential Fourier decay for nontrivial compactly supported functions).
- **Unconditional correlation subsectors (XXVII):** Short shifts `1 ≤ m-n ≤ X^ε` and large common factors `d ≥ X^{1-ε}` both decay as `O_ε(X^{-ε})` (summable over dyadic `j`).
- **Mertens / Vinogradov–Korobov exponent gap (XXVIII):** Unconditional `O(e^{-c√x})` vs RH target `O_η(e^{-(1/2-η)x})`. At `x = 40`: `e^{-√40} = 1.792×10⁻³` vs `e^{-20} = 2.061×10⁻⁹`.
- **Transfer & reverse Littlewood direction (XXIX–XXX):** Fatou, `(ln X)^k` holomorphy, pole removal `Z(s)F(s) = (s-1)L_δ(s)` with `Z(1)=1`, and Littlewood's converse prove exact equivalence.

---

## 3. PTATG XXXI–XXXII: Causal Dirichlet-Eta Volterra Equation & Quantitative Lower Bound

1. **Exact Arithmetic Convolution (31.1):** With `a(n) = (-1)^{n-1} = 1 - 2·1_{2|n}`, `(a * μ)(n) = δ_{n,1} - 2δ_{n,2}` and `(a * μ)(n)/n = δ_{n,1} - δ_{n,2}` — proved **for all `n : ℕ`** in Lean 4.35.0-rc4 using Mathlib's `ArithmeticFunction.moebius` and checked directly for `n = 1..500`.
2. **Causal Kernel & Exact Equation `k * g = h` (31.2–31.3):**
   With `k(t) = e^{-t} 1_{⌊e^t⌋ odd}` (`0 ≤ k(t) ≤ e^{-t}`), `q(t) = e^{-t} 1_{t≥0}`, `w(t) = W(L-t)`, `g(t) = ∑_{n≥1} (μ(n)/n) w(t-ln n) = T_W(e^{t-L})`, and `h(t) = (q*w)(t) - (q*w)(t - ln 2)`, piecewise Gauss–Legendre quadrature across `t ∈ [0.1, 3.2]` verifies **`max |k*g - h| = 4.041×10⁻¹⁴`**.
3. **Exact Laplace Transfer Function (31.4):**
   `K(z) = η(1+z)/(1+z) = (1-2^{-z})ζ(1+z)/(1+z)` verified to **`max |K_ana - K_dir| = 1.336×10⁻⁵¹`** at 50 dps (including `z = -0.5 + 14.134725i`), and `ĥ(z) = ((1-2^{-z})/(1+z)) e^{-zL} L_W(1+z)` verified to `rel_err = 1.086×10⁻⁹`.
4. **Non-Coercivity Obstruction (31.6):**
   By Riemann–Lebesgue (`k_α ∈ L¹ ⇒ k̂_α(ξ) = η(σ+iξ)/(σ+iξ) → 0`), general `L²` coercivity `‖g_α‖₂ ≤ C_σ ‖k_α * g_α‖₂` is **impossible**. Stability must exploit the specific arithmetic structure of `g`.
5. **Quantitative Off-Axis Energy Lower Bound (32.1–32.6):**
   Any hypothetical zero `ρ = β + iγ` with `1/2 < σ < β < 1` forces `k̂(z_ρ) = 0, ĥ(z_ρ) ≠ 0`, yielding unconditionally for **all** sufficiently large `U`:
   `J_σ(U) ≥ (β² σ / 2) |ĥ(z_ρ)|² e^{2(β-σ)U}` and `E_{ε,N} ≫_{ρ,σ} N^{2(β-σ)}` (stronger than a limsup bound). Illustrative formula evaluation at hypothetical `β = 0.70, σ = 0.55` gives exponent `0.3000` and prefactor `0.5615` (no off-axis zero is known or claimed).

---

## 4. SSZ Relational Memory & Arithmetic Response Dynamics Bridge

Transition times of `k(t)` occur at `t_n = ln n` with exact compression law:
`Δt_n = ln(n+1) - ln n = ln(1 + e^{-t_n})`, obeying the tight squeeze `1/(n+1) < Δt_n < 1/n = e^{-t_n}` (proved in Lean for all `n ≥ 1`; at `n = 10`, `Δt₁₀ = 0.0953102`, envelope `0.1000000`, ratio `0.9531018 → 1`). Contrasted with golden recursion `R_n = R_0 φ^n` (`ln φ ≈ 0.4812118` constant logarithmic spacing), these are two distinct structural laws in the same logarithmic representation space. **Scope guard:** This is a structural mathematical analogy; any physical/gravitational coupling requires an independent SSZ dynamical derivation.
