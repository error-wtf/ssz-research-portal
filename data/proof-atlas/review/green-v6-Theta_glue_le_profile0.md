# GreenV6.ExactTail.Theta_glue_le_profile0

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus ExactTailFourierStability.lean (Exakte-Tail-Fourier): Pointwise domination 0 < Theta_glue b R t ≤ profile b 0 t for ALL t ∈ ℝ (R ≥ 100).

- **Quelle:** `docs/rh-green-v6/ExactTailFourierStability.lean` Zeile 279 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `2e488575501058608409612fe0b7931bdd00c5e4e99e66ca123ec3660162fda3`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Überträgt rouche_unique_simple_zero aus Revision 5 auf das normierte Profil θ̃_R mit exakten θ_R-Rändern.
