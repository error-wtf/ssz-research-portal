# GreenV5.GaussianCosh.fourierProfile_zero_simple

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus GaussianCoshCountermodel.lean (Fourier & Laguerre): **Simplicity of α₀ = 20π + i b**: deriv (fourierProfile b 0) (alpha0 b) ≠ 0 for b > 0.

- **Quelle:** `docs/rh-green-v5/GaussianCoshCountermodel.lean` Zeile 256 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `852d3f710bac0c6dad8aa37f2973dc73a8d429c45262a8d74d8cdf0a1adbade2`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Konstruierte nichtreelle Fourier-Nullstelle bei α₀ = 20π + ib; widerlegt nicht RH.
