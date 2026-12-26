# GreenV6.MoebiusNoGo.zeta_ne_zero_of_modulus_trapezoid

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus MoebiusRotationNoGo.lean (Rotations-No-Go): Direct modulus exclusion criterion ‖ζ(s) - Z_N(s)‖ ≤ D_N(s) ∧ D_N(s) < ‖Z_N(s)‖ ⇒ ζ(s) ≠ 0.

- **Quelle:** `docs/rh-green-v6/MoebiusRotationNoGo.lean` Zeile 73 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `56e7b3c948708fd879b79ac2bd9e2e9870ae3656b9c4c30bbe86a0c1ae651607`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Punktweise Phasenrotation überwindet niemals das Betragskriterium |Z| > D. Intervallbox-Vergleich siehe certificate_v6.json.
