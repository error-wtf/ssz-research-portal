# InnerSegmentation.sagnac_arith_mean

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Die Summe der Kehrwerte von 0,4 und 1,6 ist 3,125. Multiplikation mit 4/2 ergibt 6,25 = 4·γ².

Für β = 0 stimmen Ruhezeit, arithmetisches und geometrisches Mittel überein. Für β = 3/5 sind die normierten Mittel 25/16 und 5/4 verschieden. Ein bloßer Mittelwert ohne Angabe seiner Art wäre uneindeutig.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
