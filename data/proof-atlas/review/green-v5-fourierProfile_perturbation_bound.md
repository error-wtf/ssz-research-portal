# GreenV5.Perturbation.fourierProfile_perturbation_bound

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Resultat `fourierProfile_perturbation_bound` im Modul `FourierPerturbationStability.lean` (Rouché & No-Go). Charakteristische Signatur: `GreenV5.Perturbation.fourierProfile_perturbation_bound {b d B`. Stützt sich auf 1 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v5/FourierPerturbationStability.lean` Zeile 220 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `d3a047cc343d208de03ac747558d9700dda8897bd4e362f04e039d33735efe46`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Beweist Nullstellenstabilität unter analytisch beschränkter Störung δ; keine numerische Parameteroptimierung.
