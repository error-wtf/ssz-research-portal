# GreenV7.Curvature.KHDeriv_hasDerivAt_of_non_int

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exact second derivative away from integers: `K_H''(u) = -A_H`. Formalisiert als `GreenV7.Curvature.KHDeriv_hasDerivAt_of_non_int` in `CoupledKernelCurvature.lean` (Krümmungskern K_H; 5 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/CoupledKernelCurvature.lean` Zeile 293 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `c8183cdf20dd595eb6528ac9bdcb9017d31442c83af8aebcb5750e1b25384c0d`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Unbedingt bewiesene Identitäten und einseitige Ableitungen des endlichen gekoppelten Kerns; keine RH-Annahme.
