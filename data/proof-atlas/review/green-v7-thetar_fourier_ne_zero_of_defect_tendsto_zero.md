# GreenV7.ThetaInversion.thetaR_fourier_ne_zero_of_defect_tendsto_zero

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Conditional zero exclusion via the central boundary layer:** if `∫_ℝ r_H(t) e^{i α t} dt → 0` as `H → ∞`, then `θ̂_R(α) ≠ 0` throughout `0 < Re(1/2 + i α) < 1`. Formalisiert als `GreenV7.ThetaInversion.thetaR_fourier_ne_zero_of_defect_tendsto_zero` in `DirectThetaMoebiusInversion.lean` (Theta-Möbius-Inversion; 7 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/DirectThetaMoebiusInversion.lean` Zeile 727 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `ec08f38f74883a245fe731ec52b589c5ba12950174dfd14dd74911ea6c000f4f`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Inversion im Ortsraum, nullstellenfreies ĥ(α) und linker Fernbereich unbedingt; zentrale Boundary-Layer-Auslöschung ∫_{-L_H}^{L_H} B_H e^{iαu} du = o(H^σ) bleibt OFFEN.
