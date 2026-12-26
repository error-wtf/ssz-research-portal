# GreenV7.Channels.non_localization_lower_bound

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Non-localization countermodel (Section 22):** With `λ_d = 1` on `[9H/10, H]` and `u ∈ [6H/5, 5H/4]`, every single term satisfies `k'(u/d) ≥ 1/9`, so the local integral grows as `Ω(H³)` even though the global mean square is `O(H)`. Formalisiert als `GreenV7.Channels.non_localization_lower_bound` in `PrimeChannelAndGcdCorrelation.lean` (Primzahl- & GCD-Kanäle; 5 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/PrimeChannelAndGcdCorrelation.lean` Zeile 931 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `55c50c73ee106bcef233a4ab1fb269af140a659762b2d9da47dcc503608e7aeb`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Nichtpositivität D_p ≤ 0 und scharfe globale Ordnung RMS(K_H′) = Θ(√H); die lokale L²-Schranke auf [AX, CX] bleibt OFFEN.
