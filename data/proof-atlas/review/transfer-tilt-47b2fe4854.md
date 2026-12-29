# PTATG.ScaleTransfer.tilt

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei s = 1/2, d = 1/4, t = 2 und x = 0 sind die Exponenten des neuen Produkts −3/2 und −1/2. Das ergibt exp(−2), genau wie beim alten Produkt mit Exponenten −1 und −1. Würde man nur den Koeffizienten ändern, bliebe hier fälschlich der Faktor exp(−1/2) stehen.

Beispiel aus der Herleitung · Setze x = t = 1, s = 0,5 und d = 0,25. Der Ausgangswert exp(−0,5) ≈ 0,606531 sinkt durch den Faktor exp(−0,25) auf exp(−0,75) ≈ 0,472367. Die beiden Berechnungen des neuen Werts liegen übereinander.

[Rechenkontrollen](../evidence/transfer/examples.json) und [Lean-Reproduktion](../evidence/transfer/reproduction.json) zu den [festen Eingaben](../evidence/transfer/inputs.json). SHA-256 der Quelle `47c278a3d2f3a5d418f1d42b74712cc1183fa9a1059e85065c06478d1f7f9ff0`.

Die Identität ist punktweise. Für d > 0 wirkt der Faktor bei x > 0 dämpfend, bei x < 0 verstärkend. Eine von der Summationsgrenze unabhängige Integralschranke erfordert zusätzliche Kontrolle über den Träger und die Energie.
