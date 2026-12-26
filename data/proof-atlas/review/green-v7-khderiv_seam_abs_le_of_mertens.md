# GreenV7.SmoothProducer.KHDeriv_seam_abs_le_of_mertens

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Reverse direction (Section 31):** a Mertens bound `|M(x)| ≤ C x^{1/2 + ε}` together with `|A(x)| ≤ C' x^{-1/2 + ε}` implies the pointwise seam bound `|K_{⌊X⌋}'(u)| ≤ (1 + 5C/2 + 2C') X^{1/2 + ε}` on `[AX, CX]`, hence the local `L²` bound `∫_{AX}^{CX} |K_{⌊X⌋}'(u)|² du ≤ C'' X^{2 + 2ε}`! Formalisiert als `GreenV7.SmoothProducer.KHDeriv_seam_abs_le_of_mertens` in `SmoothTwoMomentProducer.lean` (B-Spline & Mellin W(s); 10 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/SmoothTwoMomentProducer.lean` Zeile 351 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `80f4783b107f6a47bb308520780d922eb10f4c946f0da78a2c21d4ccd50995f1`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Beweist Mellin-Nullstellenfreiheit und Cauchy–Schwarz-Brücke; B_w(X) ≥ −C_ε X^{1/2+ε} bleibt OFFEN.
