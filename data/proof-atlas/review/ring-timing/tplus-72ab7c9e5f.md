# InnerSegmentation.Tplus

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Nach 10 Zeiteinheiten hat das Signal 30 Einheiten erreicht, der Empfänger 18. Die Differenz ist genau ein Umlauf.

Bei v = 0 liegt der Schnitt bei T₀. Für v → c von unten wächst die Zeit unbeschränkt. An v = c gibt es keine Begegnung nach einer Runde, obwohl die totalisierte Lean-Division dort 0 liefert.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
