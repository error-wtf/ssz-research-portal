# GreenV5.Orientation.reflected_hasDerivAt

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus GreenOrientationNoGo.lean (Orientierung & Schur): Chain rule for the reflected left-half-line quadratic form m(t) = M(-t).

- **Quelle:** `docs/rh-green-v5/GreenOrientationNoGo.lean` Zeile 21 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `144eceb7d5c33e5313100aa9262188551233c5c58bd774780a5bb944722f6ce4`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Widerlegt die globale Schlussregel E₋ + E₊ = 0 > 0 der alten Green-Argumentation; lokale Positivitätsaussagen bleiben gültig.
