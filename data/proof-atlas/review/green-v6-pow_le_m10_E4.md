# GreenV6.ThetaTail.pow_le_m10_E4

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus ExactThetaTailGluing.lean (θ_R-Faktorisierung): Helper bound: m^p * E^q ≤ m^10 * E^4 for m ≥ 2, E ≥ 1, p ≤ 10, q ≤ 4.

- **Quelle:** `docs/rh-green-v6/ExactThetaTailGluing.lean` Zeile 223 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `67bc00027657a1b6aa7fcbc8e23ebd29aadd1752b1094bfae01ed2c846230eb1`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Betrifft die vollständige unendliche Riemann-Theta-Reihe θ_R(t), nicht nur den führenden Term.
