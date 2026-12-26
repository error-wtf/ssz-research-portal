# GreenV7.Channels.gcd_gram_factorization

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Jordan-totient Gram factorization of the GCD correlation matrix:** `∑_{d, e ≤ H} μ(d) μ(e) gcd(d, e)² / (d e) = ∑_{b ≤ H} J₂(b) (∑_{d ≤ H, b | d} μ(d)/d)²`. Formalisiert als `GreenV7.Channels.gcd_gram_factorization` in `PrimeChannelAndGcdCorrelation.lean` (Primzahl- & GCD-Kanäle; 7 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/PrimeChannelAndGcdCorrelation.lean` Zeile 690 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `55c50c73ee106bcef233a4ab1fb269af140a659762b2d9da47dcc503608e7aeb`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Nichtpositivität D_p ≤ 0 und scharfe globale Ordnung RMS(K_H′) = Θ(√H); die lokale L²-Schranke auf [AX, CX] bleibt OFFEN.
