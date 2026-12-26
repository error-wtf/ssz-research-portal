# GreenV6.DirectedRem.pair_boundary_cancel_even

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Exakte (d, 2d)-Randauslöschung: Für ungerades d mit μ(2d) = −μ(d) kürzt sich der −1/2-Trapez-Randterm vor jeder Betragsbildung exakt heraus.

- **Quelle:** `docs/rh-green-v6/DirectedArithmeticRemainder.lean` Zeile 292 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `a751d0ad263ba3a7229f498ef03a4c4320d7ff4e866ff4cfb938cc98a4840542`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Exakte (d, 2d)-Randauslöschung und vorzeichenbehafteter Kern; asymptotischer Gewinn gegenüber der naiven Schranke bleibt offen.
