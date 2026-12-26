# InnerSegmentation.Tplus_eq_T0_div

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Die normierte Schließrate 0,4 liefert 4/0,4 = 10. Direkt ergibt 12/(3−1,8) denselben Wert.

Bei c = 0 geht die Aussage im Allgemeinen verloren. Für L = v = 1 wäre die linke Seite −1, die rechte Seite in Lean 0. Deshalb ist die Bedingung an c wesentlich.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
