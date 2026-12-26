# GreenV6.ThetaTail.thetaR_eq_factor

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Faktorisiert die vollständige unendliche Riemann-Theta-Reihe exakt als θ_R(t) = π·exp(9t/2 − πe^{2t})·h_Θ(t) mit h_Θ(t) ≥ 3 für alle t ≥ 0.

- **Quelle:** `docs/rh-green-v6/ExactThetaTailGluing.lean` Zeile 286 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `67bc00027657a1b6aa7fcbc8e23ebd29aadd1752b1094bfae01ed2c846230eb1`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Betrifft die vollständige unendliche Riemann-Theta-Reihe θ_R(t), nicht nur den führenden Term.
