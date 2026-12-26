# GreenV7.A11Seam.integral_KHDeriv_div_sq

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Piecewise integration by parts for `∫_a^b K_H'(u) / u² du = K_H(b)/b² - K_H(a)/a² + 2 ∫_a^b K_H(u) / u³ du`. Formalisiert als `GreenV7.A11Seam.integral_KHDeriv_div_sq` in `TruncatedMoebiusDivisorSeam.lean` (Möbius-Naht & A11-Rand; 17 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/TruncatedMoebiusDivisorSeam.lean` Zeile 452 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `081316b681e90c997c4870cc3010c13b8c0ea3cb0a4b523d358c402d6bf59ae4`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Auslöschung der Hintergrundkrümmung und Reduktion auf Randwerte/Integrale; die Producer-Schranke T_*(X) ≥ −C_ε X^{-1/2+ε} bleibt OFFEN.
