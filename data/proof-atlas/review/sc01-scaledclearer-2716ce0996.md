# GreenV11.B1.AntiCircularity.scaledClearer

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für k = 2 liefert die Diagonale bei 2 den Faktor 4, der den Skalierungsfaktor 1/4 ausgleicht. Die Wahl ist explizit. Ihre Minimalität hinsichtlich der Determinantenbewertung erfordert eine eigene Ungleichung für beliebige Matrizen C.

Beispiel aus der Herleitung · Für D = 2, p₀ = 2 und k = 1 hat C₂ Diagonaleinträge 2 und C₃ Diagonaleinträge 1. Die Nebendiagonale bleibt null.

[Rechenkontrollen](../evidence/sc01/examples.json) und [Lean-Reproduktion](../evidence/sc01/reproduction.json) zu den [festen Eingaben](../evidence/sc01/inputs.json). SHA-256 der Quelle `b10f1fe5aa5bf3a088bb7e10d32a1eaac0cad6a705b11c6e3f3a66c8fc08223e`.

Bei k = 0 wird auch C₂ zur Einheitsmatrix.
