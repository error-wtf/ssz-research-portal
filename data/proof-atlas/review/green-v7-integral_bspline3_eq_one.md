# GreenV7.SmoothProducer.integral_bspline3_eq_one

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exact normalization `∫_{-∞}^{∞} bspline3(u) du = 1`. Formalisiert als `GreenV7.SmoothProducer.integral_bspline3_eq_one` in `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s); 11 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 116 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
