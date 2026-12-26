# InnerSegmentation.sagnac_geom_mean

Codex-Koordination, Zweitprüfung des Sagnac-Agenten innerhalb desselben Systems. Keine externe Begutachtung.

## Gegenrechnung für L = 12, c = 3 und β = 0,6

Die Wurzel aus 10·2,5 ergibt 5. Die positive Wurzel entspricht 4/√0,64, wobei das Vorzeichen von L zählt.

Das Resultat ist gerade in v. Für L < 0 könnte man √(T₀²) nicht durch T₀ ersetzen. Beispielsweise ergäbe L = −1, c = 1, v = 0 links −1 und rechts 1.

## Nachweis

Quelldatei mit SHA-256 `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` im Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Der [erneute Lean-Lauf](../../evidence/ring-timing/reproduction.json) dokumentiert Kernelabhängigkeiten und numerische Kontrollen zu den [festen Eingaben](../../evidence/ring-timing/inputs.json).
[Browserprüfung](../../evidence/ring-timing/local.json) mit Reglergrenzen und Schritten. Zahlenbeispiele prüfen die Darstellung. Die formale Aussage gilt unter ihren Lean-Voraussetzungen.
