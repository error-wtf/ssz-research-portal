# GreenV5.DoubleExp.T_fn_gt_27

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus DoubleExponentialCountermodel.lean (Doppelt exp. Profil): Unconditional discharge of T_{b,δ}(t) > 27t for ALL t > 0, b : ℝ, δ ≥ 0!

- **Quelle:** `docs/rh-green-v5/DoubleExponentialCountermodel.lean` Zeile 455 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `7639d6e274b834a8465c7d4d1bca1775b5d6f434cdc9e30b6ce9257969c996e6`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Konstruiertes Gegenmodell mit doppelt exponentiellem Abfall; kein Modell der Riemannschen Xi-Funktion.
