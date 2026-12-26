# GreenV5.Orientation.flux_limit_balance

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Der zentrale Orientierungssatz: Weil die reflektierte Koordinate t ↦ −t die Ableitung umkehrt, liefern verschwindende äußere Randflüsse und das Matching M₋(0) = M₊(0) zwingend E₋ = E₊ = −M₊(0) und damit E₋ + E₊ = 2E₊ statt 0.

- **Quelle:** `docs/rh-green-v5/GreenOrientationNoGo.lean` Zeile 47 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `144eceb7d5c33e5313100aa9262188551233c5c58bd774780a5bb944722f6ce4`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Widerlegt die globale Schlussregel E₋ + E₊ = 0 > 0 der alten Green-Argumentation; lokale Positivitätsaussagen bleiben gültig.
