# InnerSegmentation.exp_neg_rapidity

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Der Kehrwert von 2 ist 0,5. Dies stimmt mit 1,25·0,4 überein und prüft das Minuszeichen.

Ist β negativ, ist exp(−η) größer als eins. Das Minuszeichen im Exponenten erzwingt deshalb keine Dämpfung für beide Vorzeichen von β.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
