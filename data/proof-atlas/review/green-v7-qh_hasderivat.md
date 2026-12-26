# GreenV7.CenteredRem.QH_hasDerivAt

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exact derivative of `Q_H`: `Q_H'(u) = K_H(u) - (1/12) ∑_{d ≤ H} μ(d) d`. Formalisiert als `GreenV7.CenteredRem.QH_hasDerivAt` in `PeriodicBernoulliPrimitive.lean` (Stammfunktion P & Q_H; 8 direkte interne Abhängigkeiten).

- **Quelle:** `docs/rh-green-v7/PeriodicBernoulliPrimitive.lean` Zeile 134 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `406dd2709cde771afc599f42d44436f84bfc74d95b4072f7f357336f82de77b6`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Der Gewinnfaktor O(H/X) gilt modulo dem expliziten Mittelwertterm (∑ μ(d)d)/(12(s+1)X^{s+1}) und schließt für X ≍ H allein nicht RH.
