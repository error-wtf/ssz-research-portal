# InnerSegmentation.one_sub_sq_pos

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Beide Faktoren 1±β sind strikt positiv, hier 1,6 und 0,4. Schon bei β = 1 verschwindet das Produkt.

Die schwächere Voraussetzung |β| ≤ 1 reicht für strikte Positivität nicht aus. Bei β = −1 verschwindet der erste Faktor, bei β = 1 der zweite.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
