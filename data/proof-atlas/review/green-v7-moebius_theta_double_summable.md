# GreenV7.ThetaInversion.moebius_theta_double_summable

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Double-summability justifying exact Möbius inversion via Fubini (`tsum_comm`). Formalisiert als `GreenV7.ThetaInversion.moebius_theta_double_summable` in `DirectThetaMoebiusInversion.lean` (Theta-Möbius-Inversion; 1 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/DirectThetaMoebiusInversion.lean` Zeile 297 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `ec08f38f74883a245fe731ec52b589c5ba12950174dfd14dd74911ea6c000f4f`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Inversion im Ortsraum, nullstellenfreies ĥ(α) und linker Fernbereich unbedingt; zentrale Boundary-Layer-Auslöschung ∫_{-L_H}^{L_H} B_H e^{iαu} du = o(H^σ) bleibt OFFEN.
