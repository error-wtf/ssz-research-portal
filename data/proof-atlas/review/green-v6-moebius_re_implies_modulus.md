# GreenV6.MoebiusNoGo.moebius_re_implies_modulus

Antigravity Internal Formal Verification (Lean 4.35.0-rc4 + leanchecker + Arb). Interne formale Prüfung (kein externes Journal-Review, kein lokales `nanoda`-Binary).

Geprüftes Lean-4-Resultat `moebius_re_implies_modulus` im Modul `MoebiusRotationNoGo.lean` (Rotations-No-Go). Charakteristische Signatur: `GreenV6.MoebiusNoGo.moebius_re_implies_modulus {M Z`. Stützt sich auf 1 direkte interne Baustein(e).

- **Quelle:** `docs/rh-green-v6/MoebiusRotationNoGo.lean` Zeile 46 (Commit `be9a3409689816090059a0d6efdedb5aded143e8`)
- **Datei-SHA-256:** `56e7b3c948708fd879b79ac2bd9e2e9870ae3656b9c4c30bbe86a0c1ae651607`
- **Prüfprotokoll:** [research-audit/logs/replay-v6.json](../../../research-audit/logs/replay-v6.json)
- **Abgrenzung:** Punktweise Phasenrotation überwindet niemals das Betragskriterium |Z| > D. Intervallbox-Vergleich siehe certificate_v6.json.
