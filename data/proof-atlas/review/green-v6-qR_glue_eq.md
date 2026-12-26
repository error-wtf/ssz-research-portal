# GreenV6.LogSlope.qR_glue_eq

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus LogSlopeInterpolation.lean (p_R-Interpolation): Exact formula for q_R(t) on t > R/2.

- **Quelle:** `docs/rh-green-v6/LogSlopeInterpolation.lean` Zeile 373 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `4fd0c25734a9117f222893bd86b3bba014817fed97b0d2095de5b4d201c6542a`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** C^∞-Übergang via Real.smoothTransition; explizit nicht global reell-analytisch.
