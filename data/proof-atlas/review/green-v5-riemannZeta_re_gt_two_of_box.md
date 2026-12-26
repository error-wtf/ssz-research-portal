# GreenV5.Arithmetic.riemannZeta_re_gt_two_of_box

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Formale Aussage aus ArithmeticThetaSeparation.lean (Arithmetik & Dichotomie): Connection to Revision 4's Arb box certificate (Re Z_256 > 25/12, D_256 ≤ 1/12 ⇒ Re ζ > 2).

- **Quelle:** `docs/rh-green-v5/ArithmeticThetaSeparation.lean` Zeile 815 (Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`)
- **Datei-SHA-256:** `793373dcec4b7374f3cc41a0c89d1567534c190cb53a8a6ef400108fbdc98d69`
- **Prüfprotokoll:** [research-audit/logs/replay-v5.json](../../../research-audit/logs/replay-v5.json)
- **Abgrenzung:** Der klassische Primzahlsatz (PNT) ist bereits bewiesen. Offen bleiben T_*(X) ≥ −C_ε X^{-1/2+ε}, Mertens-Schranken, A11-DIRECT/elemT und RH.
