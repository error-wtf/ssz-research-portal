# Casu–Casu arithmetic energy addendum — research integration

Human research authors: Carmen Casu & Lino Philipp Casu. AI-assisted consolidation and source drafting, 2026-12-29.
Status: PAPER PROOFS AND UNCOMPILED LEAN DRAFT. No new RH proof, no new verification receipt. Preserve rh-hybrid-ptatg-v1.0; do not merge until the actual standalone toolchain and dependency audit pass. No new numbered PTATG version.

## Original target and dependency boundary

Retain the actual A11 core S_X and the exact Vaughan identity T_*(X)=-S_X+R_X, |R_X|<=6 sqrt(15/8) X^(-1/2+eps). The hybrid producer is already closed with the external dependency. The independent target is still the uniform signed bound on S_X; do not import a zero-free half-plane, RH, HybridB4, grh-compact or an RH-equivalent hypothesis as an unconditional producer. Reuse independent existing finite Abel and A11-DIRECT code.

## Formalization inventory

1. PrimeAllocation: A=6/5,B=3/2,C=15/8; H=floor(sqrt(CX)), H²<=CX<(H+1)². K(y)=sum_m W(my)/m. K_*(y/2)=K_*(y)/2 for 5/4<=y<15/8. Reindex (d,e,m) by p-exponents, i,j=0,1 and k>=0. For alpha=1_{pa<=H}, beta=1_{pb<=H}, coefficients C0=1,C1=1-alpha-beta,Ct=(1-alpha)(1-beta) for t>=2. Higher powers vanish on the window by the strict integer cutoff. Least-prime-factor grouping: +1 implies r=1, -1 implies r>p; every nonzero m=1 term of the full sum is in a zero group, not every group is zero. Keep localized core separate.
2. KernelLocalization: for P finite, Q=prod P, group d=ua,e=vb with u,v|Q, gcd(ab,Q)=1. K_{P,H}(a,b;X)=sum_{u|Q,ua<=H;v|Q,vb<=H} μ(u)μ(v)K(uvab/X)/(uv). Exact merger, weighted Euler stencil and boundary states. Coprime harmonic kernel via finite inclusion-exclusion. B13 |K_4(y)|<=129 y³/192 for unnormalized window; low-product bound (129/192)Y³(1+log Y)/X³, Y=X^(5/6). For slowly growing primes p<= (log X)^theta, theta<1, the multiplier prod(1+p²)²=X^o(1). Fixed P absolute-majorant lower bound rho_P² log²(21/20), rho_P=(6/pi²)prod p/(p+1); for p<=X^eps use distinct primes in [5H/6,7H/8] to obtain lower bound ≫log^-2 X. These are NOT bounds on signed S_X.
3. MertensTailEnergy: smooth B13 Mellin convention Wtilde(s)=∫W(v)v^(s-1)dv; justify inversion, contour and endpoints. D_H(t)=sum_{n<=H}μ(n)n^(-1-it); E_H=ζ(1+it)^(-1)-D_H, reciprocal continued at pole. Exact signed-square expression F_X=(1/2π)∫Wtilde(it)ζ(1+it)X^it D_H(t)^2 dt. Double tail vanishes because (H+1)^2>CX, so T_W−2T_W+0=-T_W; this is not a bound on T_W. Keep both cutoffs.
4. GramArithmeticEnergy: J_{H,N}=sum_{H<n,m<=N}μ(n)μ(m)/max(n,m)^2=2∫_H^∞ [sum_{H<n<=min(x,N)}μ(n)]² dx/x³. In the draft N means length; translate carefully. Fourier identity ∫ exp(itu)/(1+t²)dt/π=exp(-|u|). Justify infinite limit by unconditional quantitative PNT/Mertens estimate; do not assume step-function continuity. J_H=(1/π)∫|E_H|²/(1+t²)=2∫(M(x)-M(H))²dx/x³. B13 tail weighted energy <=C_W J_H/2; not an equivalence. Gram f_n(x)=sqrt(2)x^(-3/2)1_{x>=n}; determinant for increasing indices n_i: n_k^-2 prod_{i<k}(n_i^-2-n_{i+1}^-2). B10 finite torus Haar mean = diagonal; limit D_H=6/(π²H)+O(H^-3/2) using squarefree density. No pointwise inference at arithmetic origin. Rational direction n=ga,m=gb with (a,b)=1 gives finite 2μ(a)μ(b)/b² sum_{H/a<g<=N/b,(g,ab)=1}μ(g)²/g². Short directions b<=Q<=H have total absolute contribution <=2Q/H. Retain finite cutoff in full cross sum.
5. DyadicEnergy: J_H=J_K+2∫_H^K(M(x)-M(H))²dx/x³+2Δ sum_{n>K}μ(n)/n²+Δ²/K², Δ=M(K)-M(H). Point update J_{n-1}-J_n=μ(n)²/n²+2μ(n)sum_{m>n}μ(m)/m²; no sign guarantee. For shells I_j=(h_j,2h_j], h_j=2^j H, v_j=sum μ(n)f_n and Q_j=||v_j||²: ordered cross block factors into (sum_{I_i}μ)(sum_{I_j}μ/m²). Terminal term bounds first by 2h_i sqrt(Q_i); inner product with f_{h_j} bounds second by sqrt(Q_j)/h_j. Hence |<v_i,v_j>|<=2^(1-(j-i))sqrt(Q_i Q_j), and J_H<=5 sum Q_j, first finite then justified limit.
6. CollectiveEnergy: on (h,2h], partition into nonempty consecutive blocks of length <=L=ceil(sqrt h). c=actual block average of μ, r=μ-c. Block residual sums vanish; ||r||²<=h. Prefix identity and Cauchy-Schwarz imply Q_h(r)<=2 L²/h²<=8/h. For k blocks size <=ceil(h/k), min-max gives λ_{k+1}<=2ceil(h/k)²/h³<=8/(hk²), k<h. Distinguish Euclidean orthogonality from Gram orthogonality. Spectral tail belongs to positive max-kernel, not indefinite Vaughan matrix.
7. EnergyToA11: conditional collective budget Q_h(c)<=C_eps h^(-1+eps) gives Q_h(μ)<=2Q_h(c)+16/h. Terminal bound |M(2h)-M(h)|<=2h sqrt(Q_h(μ)) and dyadic summation (odd endpoints explicit) yield M(x)=O_eps(x^(1/2+eps)). Apply actual finite Abel and A11 consumer. No parameter-free RH declaration until the arithmetic budget is proved independently. The global J_H bound is optional for this implication.

## New endpoint-corrected collective energy comparison (paper proof)

Let h be a positive integer; block boundaries x_0=h < ... < x_k=2h, lengths l_j=x_j-x_{j-1}; S_j=M(x_j)-M(h), S_0=0. Let C(t) interpolate S_j linearly at these boundaries. At integer t it equals the prefix sum of the actual block-average vector c.

Set T=sum_{t=h+1}^{2h-1} C(t)^2+S_k²/2. For each block with endpoints U,V and integer length l, exact trapezoid identity:
T_block = l(U²+UV+V²)/3 + (V-U)²/(6l).
Proof: integral of square of affine function is first term; on each of l unit intervals trapezoid error is (V-U)²/(6 l²). Consequently l(U²+V²)/6 <= T_block <= l(U²+V²)/2 (convexity of square). Let B=sum_j l_j(S_{j-1}²+S_j²).

Since 1/t²-1/(t+1)² lies between 1/(4h³) and 2/h³ on h<t<2h, the exact Gram prefix identity gives
 B/(24 h³)+S_k²/(8 h²) <= Q_h(c) <= B/h³+S_k²/(4 h²).
The lower estimate uses Q>=T/(4h³)+S_k²(1/(4h²)-1/(8h³)); upper uses Q<=2T/h³+S_k²/(4h²). This also covers a shorter last block, and h=1.

Thus the exact scale comparison involves weighted endpoint mean-square AND the final endpoint. The audit's unweighted average alone omitted the terminal atom; do not formalize that as a general equivalence without a separate endpoint argument. A direct bound of the final shell increment suffices for the existing Mertens-to-A11 transfer; the stronger collective estimate remains interesting for energy research.

## Farey/Ramanujan arithmetic test (paper proof, not closure)

For h<=b<=2h define shell Farey discrepancy D_b(u)=sum_{h<q<=b}(sum_{1<=a<=q,(a,q)=1}1_{a/q<=u}-φ(q)u), 0<=u<=1. Since q>=2, D_b(0)=D_b(1)=0. Its first Fourier coefficient has magnitude |M(b)-M(h)|/(2π). Proof: integrate by parts against exp(2π i u); the reduced-root sum at frequency 1 is μ(q) by Möbius inversion of the sum of all qth roots of unity. Therefore |M(b)-M(h)|²<=4π²∫_0^1 |D_b|². This gives a concrete test of the Farey proposal, not a proof of the required bound.

For frequency r>=1 the Ramanujan coefficient C_b(r)=sum_{d|r,d<=b}d[M(floor(b/d))-M(floor(h/d))]. Trivial interval counting yields |C_b(r)|<=3h τ(r) since d<=2h. Standard divisor bound τ(r)<<_δ r^δ gives unconditional high-frequency sum sum_{r>h}|C_b(r)|²/r² <<_eps h^(1+eps) for every eps>0 (choose 2δ<min(eps,1)). The first frequency remains uncontrolled at square-root scale. Do not equate this Fourier tail to the original Gram tail or invoke Franel-Landau as an independent proof of RH. Investigate actual low-frequency cancellation only if it yields a genuinely new quantitative inequality, not another equivalent criterion.

## Gates

Use pinned standalone Lean/Mathlib, -DwarningAsError=true, no sorry/admit/new axioms/native_decide, leanchecker and both pinned Nanoda binaries. Audit transitive types and values, not only import names. Prove real finite/infinite identities, not scalar placeholders; report actual assumptions and source/export/checker hashes. Preserve frozen tags and release bytes. No fake receipts. Mark paper-only, uncompiled draft, conditional and OPEN separately. Merge and index portal only after verification gates; do not increment verified theorem counts for these drafts.
