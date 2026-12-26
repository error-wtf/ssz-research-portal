# GreenV6.CoupledTrap.moebius_mul_zeta_cancelled

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Gekoppelte Möbius–Trapez-Identität: Mit N_d = ⌊X/d⌋ wird die vollständige Möbius-Auslöschung bis H exakt als 1 + ∑_{H<n≤X} c_H(n) n^{-s} plus explizite Randterme und Restglied geschrieben.

- **Quelle:** `docs/rh-green-v6/MoebiusCoupledTrapezoid.lean` Zeile 195 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `08c3f34353ca05c0f30f5e24d53be5b5ea7fca079596a4d71d67ab217aa3878e`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Exakte algebraische Identität vor jeder Restgliedabschätzung; beweist noch keine globale RH-Schranke.
