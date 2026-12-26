# GreenV6.GluedPos.T_glue_eq

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus GluedGreenPositivity.lean (Verklebte Green-Positivität): Exact identity T_R(t) = 2 p_R(t) - q_R(t) - q_R'(t) / q_R(t) for R ≥ 100, t ≥ R.

- **Quelle:** `docs/rh-green-v6/GluedGreenPositivity.lean` Zeile 89 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `831d828f1bb7b66ec5ce2ef2a6132001e0df369424cc8764af70dc4764db0557`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Gilt für alle R ≥ R₀_green (analytische Schranke ≈ 174.41) mit ursprünglicher Korrektur A = 10, L = 1.
