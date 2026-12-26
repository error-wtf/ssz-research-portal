# GreenV7.Curvature.mul_kCore_eq_pos_parts

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exact positive-part identity: `d * k(u/d) = u/2 - u²/(2d) + ∑_{1 ≤ j ≤ ⌊u/d⌋} (u - jd)`. Formalisiert als `GreenV7.Curvature.mul_kCore_eq_pos_parts` in `CoupledKernelCurvature.lean` (Krümmungskern K_H; 5 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/CoupledKernelCurvature.lean` Zeile 172 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `c8183cdf20dd595eb6528ac9bdcb9017d31442c83af8aebcb5750e1b25384c0d`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Unbedingt bewiesene Identitäten und einseitige Ableitungen des endlichen gekoppelten Kerns; keine RH-Annahme.
