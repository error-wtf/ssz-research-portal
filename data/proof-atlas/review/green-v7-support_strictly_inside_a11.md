# GreenV7.SmoothProducer.support_strictly_inside_A11

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exact strict containment `eA < eB * e^{-4δ} < eB * e^{4δ} < eC` since `4δ = ℓ/2 < ℓ = log(5/4)`. Formalisiert als `GreenV7.SmoothProducer.support_strictly_inside_A11` in `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s); 15 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 41 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
