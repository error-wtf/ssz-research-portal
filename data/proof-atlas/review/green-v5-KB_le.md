# GreenV5.Perturbation.KB_le

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus FourierPerturbationStability.lean (Rouché & No-Go): Explicit upper bound K_B ≤ 4 √(π/10) exp((B + 3)² / 40) for B ≥ 0.

- **Quelle:** `docs/rh-green-v5/FourierPerturbationStability.lean` Zeile 129 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `d3a047cc343d208de03ac747558d9700dda8897bd4e362f04e039d33735efe46`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Beweist Nullstellenstabilität unter analytisch beschränkter Störung δ; keine numerische Parameteroptimierung.
