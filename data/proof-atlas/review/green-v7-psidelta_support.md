# GreenV7.SmoothProducer.psiDelta_support

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Theorem `psiDelta_support` im Modul `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s)). Charakteristische Signatur: `GreenV7.SmoothProducer.psiDelta_support {d y`. Stützt sich auf 4 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 97 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
