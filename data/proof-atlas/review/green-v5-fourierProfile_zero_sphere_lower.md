# GreenV5.GaussianCosh.fourierProfile_zero_sphere_lower

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus GaussianCoshCountermodel.lean (Fourier & Laguerre): **Explicit lower bound on sphere (alpha0 b) (radius b)**: margin b ≤ ‖F_{b,0}(α)‖.

- **Quelle:** `docs/rh-green-v5/GaussianCoshCountermodel.lean` Zeile 378 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `852d3f710bac0c6dad8aa37f2973dc73a8d429c45262a8d74d8cdf0a1adbade2`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Konstruierte nichtreelle Fourier-Nullstelle bei α₀ = 20π + ib; widerlegt nicht RH.
