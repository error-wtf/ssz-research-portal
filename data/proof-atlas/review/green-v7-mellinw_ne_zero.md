# GreenV7.SmoothProducer.mellinW_ne_zero

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Strict non-vanishing of the Mellin multiplier `W(s)` throughout `0 < Re s < 1`!** Since `Re(δ(s - 1)) < 0`, `sinh(δ(s - 1)) ≠ 0` everywhere in the open critical strip. Formalisiert als `GreenV7.SmoothProducer.mellinW_ne_zero` in `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s); 6 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 207 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
