# Portal QA

Base: https://error-wtf.github.io/ssz-research-portal

Checks: 27/27
Console errors: 0
Page errors: 0

## Checks
- PASS home has seven domain filters 7
- PASS home has declarations
- PASS home shows current commit 91657a9
- PASS search finds tick_unit_circle
- PASS detail source link
- PASS curated preview button visible
- PASS curated iframe visible
- PASS home source player advances Quell-Schritt 1/6 · Zeile 85 · Entfalten einer Definition · nicht kuratiert -> Quell-Schritt 2/6 · Zeile 86 · Zwischenbehauptung (have) · nicht kuratiert
- PASS tick unit circle numeric identity a=3, b=1
β=0.500000000, D=0.866025404
β²=0.250000000, D²=0.750000000
β²+D²=1.000000000000
- PASS tick parameter updates
- PASS tick proof player advances
- PASS beta composition numeric identity r₁=3/1=3.000000, r₂=1/3=0.333333, r₁r₂=1.000000
β₁=0.500000000, β₂=-0.500000000
direkt:      0.000000000000
Einstein:    -0.000000000000
Differenz:   1.480e-16
Nenner 1+β₁β₂=0.750000000
- PASS budget step numeric identity N=8, k=2, Bedingung k+1<N: true
β(k,N−k)=-0.500000000
β(k+1,N−(k+1))=-0.250000000
Differenz=0.250000000000
2/N=0.250000000000
Abweichung=0.000e+0
- PASS counterexample has three candidates
- PASS counterexample refuses every candidate 1	3	9	nein	nein
2	2	18	nein	nein
3	1	27	nein	nein
- PASS RH page marks conditional scope
- PASS RH review is linked
- PASS RH visualisation computes contradiction ρ = 0.7000 + 14.1000i
ε = min((Re ρ−1/2)/2, 1/4) = 0.100000
a = −1/2+ε = -0.400000
s₀ = ρ−1: Re(s₀) = -0.300000, Im(s₀) = 14.1000
Bedingungen: a < Re(s₀): true; Re(s₀) ≠ 0: true
Off-Axis-Widerspruch anwendbar (unter der Produktidentität).
- PASS full atlas loads declaration rows
- PASS full atlas shows current commit 91657a9
- PASS full atlas curated player advances
- PASS full atlas canvases have specific explanations 3
- PASS home mobile has no horizontal overflow {'scroll': 390, 'inner': 390}
- PASS mobile result click opens detail
- PASS mobile detail source wraps inside its panel {'codeLeft': 43, 'codeRight': 339.65625, 'codeWidth': 296.65625, 'panelLeft': 43, 'panelRight': 347, 'panelWidth': 304}
- PASS proof mobile has no horizontal overflow {'scroll': 390, 'inner': 390}
- PASS full atlas mobile has no horizontal overflow {'scroll': 390, 'inner': 390}

## Screenshots
- `.qa-output/public-f999677/general/home-desktop.png`
- `.qa-output/public-f999677/general/home-search-desktop.png`
- `.qa-output/public-f999677/general/tick-unit-circle-desktop.png`
- `.qa-output/public-f999677/general/betaofratio-mul-desktop.png`
- `.qa-output/public-f999677/general/fixed-budget-step-desktop.png`
- `.qa-output/public-f999677/general/fixed-budget-not-closed-desktop.png`
- `.qa-output/public-f999677/general/rh-elem-producer-desktop.png`
- `.qa-output/public-f999677/general/proof-atlas-desktop.png`
- `.qa-output/public-f999677/general/home-mobile.png`
- `.qa-output/public-f999677/general/home-detail-mobile.png`
- `.qa-output/public-f999677/general/tick-unit-circle-mobile.png`
- `.qa-output/public-f999677/general/proof-atlas-mobile.png`

## Overflow
- home-mobile: {'scroll': 390, 'inner': 390}
- home-detail-source-mobile: {'codeLeft': 43, 'codeRight': 339.65625, 'codeWidth': 296.65625, 'panelLeft': 43, 'panelRight': 347, 'panelWidth': 304}
- tick-mobile: {'scroll': 390, 'inner': 390}
- atlas-mobile: {'scroll': 390, 'inner': 390}
