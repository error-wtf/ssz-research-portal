# GreenV7.SmoothProducer.Bw_abs_le_of_local_L2

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Exact Cauchy–Schwarz bridge from local `L²` bound on `K_H'` to `|B_w(X)|` (Section 30):** if `∫_{AX}^{CX} |K_H'(u)|² du ≤ C * X^{2 + 2ε}` and `∫_A^C w(v)² dv ≤ W₂`, then `|B_w(X)| ≤ √(W₂ * C) * X^{1/2 + ε}`. Formalisiert als `GreenV7.SmoothProducer.Bw_abs_le_of_local_L2` in `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s); 9 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 281 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
