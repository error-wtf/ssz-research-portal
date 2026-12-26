# GreenV6.DirectedRem.pair_rem_signed_kernel

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Vereint ein (d, 2d)-Paar nach der Substitution u = dx unter einem gemeinsamen vorzeichenbehafteten Bernoulli-2-Kern gegen u^{-s-2}.

- **Quelle:** `docs/rh-green-v6/DirectedArithmeticRemainder.lean` Zeile 316 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `a751d0ad263ba3a7229f498ef03a4c4320d7ff4e866ff4cfb938cc98a4840542`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Exakte (d, 2d)-Randauslöschung und vorzeichenbehafteter Kern; asymptotischer Gewinn gegenüber der naiven Schranke bleibt offen.
