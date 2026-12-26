# GreenV7.ThetaInversion.fourier_hGen_eq_gamma

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Explicit Gamma transform of the elementary generator `hGen`:** for `s = 1/2 + i α` with `0 < s.re`: `∫ t : ℝ, hGen(t) e^{i α t} dt = (s (s - 1) / 4) * π^{-s/2} * Γ(s / 2)`. Formalisiert als `GreenV7.ThetaInversion.fourier_hGen_eq_gamma` in `DirectThetaMoebiusInversion.lean` (Theta-Möbius-Inversion; 7 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/DirectThetaMoebiusInversion.lean` Zeile 438 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `ec08f38f74883a245fe731ec52b589c5ba12950174dfd14dd74911ea6c000f4f`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Inversion im Ortsraum, nullstellenfreies ĥ(α) und linker Fernbereich unbedingt; zentrale Boundary-Layer-Auslöschung ∫_{-L_H}^{L_H} B_H e^{iαu} du = o(H^σ) bleibt OFFEN.
