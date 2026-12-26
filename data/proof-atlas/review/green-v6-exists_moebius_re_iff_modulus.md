# GreenV6.MoebiusNoGo.exists_moebius_re_iff_modulus

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Punktweises Rotations-No-Go: Es existiert genau dann ein M ≠ 0 mit Re(MZ) > |M|D, wenn bereits das rotationsinvariante Betragskriterium |Z| > D erfüllt ist.

- **Quelle:** `docs/rh-green-v6/MoebiusRotationNoGo.lean` Zeile 83 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `56e7b3c948708fd879b79ac2bd9e2e9870ae3656b9c4c30bbe86a0c1ae651607`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Punktweise Phasenrotation überwindet niemals das Betragskriterium |Z| > D. Intervallbox-Vergleich siehe certificate_v6.json.
