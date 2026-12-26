# GreenV7.A11Seam.elemT_sub_floor_abs_le

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

**Exact integer reduction:** `|T_*(X) - T_*(⌊X⌋₊)| ≤ 8 / ⌊X⌋₊` for all `X ≥ 1`. Formalisiert als `GreenV7.A11Seam.elemT_sub_floor_abs_le` in `TruncatedMoebiusDivisorSeam.lean` (Möbius-Naht & A11-Rand; 16 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/TruncatedMoebiusDivisorSeam.lean` Zeile 595 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `081316b681e90c997c4870cc3010c13b8c0ea3cb0a4b523d358c402d6bf59ae4`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Exakte Auslöschung der Hintergrundkrümmung und Reduktion auf Randwerte/Integrale; die Producer-Schranke T_*(X) ≥ −C_ε X^{-1/2+ε} bleibt OFFEN.
