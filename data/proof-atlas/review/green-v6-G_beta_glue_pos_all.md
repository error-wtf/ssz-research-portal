# GreenV6.GluedPos.G_beta_glue_pos_all

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus GluedGreenPositivity.lean (Verklebte Green-Positivität): **Unconditional Schur positivity G_β(t) > 0 for ALL R ≥ R0_green, 0 < β ≤ 1/2, t > 0.**

- **Quelle:** `docs/rh-green-v6/GluedGreenPositivity.lean` Zeile 156 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `831d828f1bb7b66ec5ce2ef2a6132001e0df369424cc8764af70dc4764db0557`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Gilt für alle R ≥ R₀_green (analytische Schranke ≈ 174.41) mit ursprünglicher Korrektur A = 10, L = 1.
