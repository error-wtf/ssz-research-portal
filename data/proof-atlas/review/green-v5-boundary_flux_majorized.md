# GreenV5.Orientation.boundary_flux_majorized

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Resultat `boundary_flux_majorized` im Modul `GreenOrientationNoGo.lean` (Orientierung & Schur). Charakteristische Signatur: `GreenV5.Orientation.boundary_flux_majorized {β α_norm t θ Φ Φ' P u F`. Stützt sich auf 1 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v5/GreenOrientationNoGo.lean` Zeile 105 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `144eceb7d5c33e5313100aa9262188551233c5c58bd774780a5bb944722f6ce4`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Widerlegt die globale Schlussregel E₋ + E₊ = 0 > 0 der alten Green-Argumentation; lokale Positivitätsaussagen bleiben gültig.
