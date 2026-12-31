# GreenV11.B1.AntiCircularity.scaledLift

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Erhöht man k um eins, halbiert sich jeder Diagonaleintrag bei 2. Die Matrix bei 3 bleibt gleich. Die Definition beschreibt nur eine gezielt skalierte Familie. Sie enthält noch keine Aussage über die Kosten der Nennerkorrektur.

Beispiel aus der Herleitung · Für D = 2, p₀ = 2 und k = 1 steht bei 2 der Wert 1/2 auf der Diagonale, bei 3 der Wert 1. Außerhalb der Diagonale steht null.

[Rechenkontrollen](../evidence/sc01/examples.json) und [Lean-Reproduktion](../evidence/sc01/reproduction.json) zu den [festen Eingaben](../evidence/sc01/inputs.json). SHA-256 der Quelle `b10f1fe5aa5bf3a088bb7e10d32a1eaac0cad6a705b11c6e3f3a66c8fc08223e`.

Für k = 0 sind die Matrizen an allen Stellen identisch.
