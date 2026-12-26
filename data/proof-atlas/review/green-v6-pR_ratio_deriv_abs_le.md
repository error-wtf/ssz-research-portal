# GreenV6.LogSlope.pR_ratio_deriv_abs_le

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Resultat `pR_ratio_deriv_abs_le` im Modul `LogSlopeInterpolation.lean` (p_R-Interpolation). Charakteristische Signatur: `GreenV6.LogSlope.pR_ratio_deriv_abs_le {t`. Stützt sich auf 1 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v6/LogSlopeInterpolation.lean` Zeile 226 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `4fd0c25734a9117f222893bd86b3bba014817fed97b0d2095de5b4d201c6542a`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** C^∞-Übergang via Real.smoothTransition; explizit nicht global reell-analytisch.
