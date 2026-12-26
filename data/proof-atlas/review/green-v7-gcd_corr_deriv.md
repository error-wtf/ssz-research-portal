# GreenV7.Channels.gcd_corr_deriv

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Exact GCD correlation of sawtooth derivative `k'`:** `(1 / L) ∫_0^L k'(u/d) k'(u/e) du = gcd(d, e)² / (12 d e)` for `L = lcm(d, e)`. Formalisiert als `GreenV7.Channels.gcd_corr_deriv` in `PrimeChannelAndGcdCorrelation.lean` (Primzahl- & GCD-Kanäle; 12 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/PrimeChannelAndGcdCorrelation.lean` Zeile 360 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `55c50c73ee106bcef233a4ab1fb269af140a659762b2d9da47dcc503608e7aeb`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Nichtpositivität D_p ≤ 0 und scharfe globale Ordnung RMS(K_H′) = Θ(√H); die lokale L²-Schranke auf [AX, CX] bleibt OFFEN.
