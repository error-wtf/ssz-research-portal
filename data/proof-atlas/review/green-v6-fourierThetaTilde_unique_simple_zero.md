# GreenV6.ExactTail.fourierThetaTilde_unique_simple_zero

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Wendet den formalisierten Rouché-Satz aus Revision 5 auf die exakte Tail-Differenz 2∫_R^∞ θ_{b,0}(t)e^{Bt}dt → 0 an und garantiert eine eindeutige einfache nichtreelle Nullstelle in 0 < Im z < 1/2.

- **Quelle:** `docs/rh-green-v6/ExactTailFourierStability.lean` Zeile 528 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `2e488575501058608409612fe0b7931bdd00c5e4e99e66ca123ec3660162fda3`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Überträgt rouche_unique_simple_zero aus Revision 5 auf das normierte Profil θ̃_R mit exakten θ_R-Rändern.
