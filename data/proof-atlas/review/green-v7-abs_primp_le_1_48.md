# GreenV7.CenteredRem.abs_primP_le_1_48

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb/mpmath). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Theorem `abs_primP_le_1_48` im Modul `PeriodicBernoulliPrimitive.lean` (Stammfunktion P & Q_H). Charakteristische Signatur: `GreenV7.CenteredRem.abs_primP_le_1_48 (x`. Stützt sich auf 3 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v7/PeriodicBernoulliPrimitive.lean` Zeile 53 (Commit `059aa19c22c7f1c46940f4d70a3362d70453828e`)
- **Datei-SHA-256:** `406dd2709cde771afc599f42d44436f84bfc74d95b4072f7f357336f82de77b6`
- **Prüfprotokoll:** [research-audit/logs/replay-v7.json](../../../research-audit/logs/replay-v7.json)
- **Abgrenzung:** Der Gewinnfaktor O(H/X) gilt modulo dem expliziten Mittelwertterm (∑ μ(d)d)/(12(s+1)X^{s+1}) und schließt für X ≍ H allein nicht RH.
