# GreenV5.Schur.schurPoly_pos

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus CountermodelSchurPositivity.lean (Bernstein & H₊/H₋): Positivity of H(x, u) on the entire rectangle [0, 1] × [0, 1/4].

- **Quelle:** `docs/rh-green-v5/CountermodelSchurPositivity.lean` Zeile 209 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `ff4321b96648276a72599a193fee54993f172637c1e7bef4301ef9c5e0e385ab`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Beweist Positivität für die ursprüngliche Korrektur A = 10, L = 1 auf dem Gegenmodell-Bereich 0 ≤ δ ≤ 1/4.
