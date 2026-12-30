# GreenV11.B1.TensorVolume.det_gramMat_basis_change

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Die Scherung mit Zeilen (1, 1) und (0, 1) hat Determinante 1. Sie addiert die erste Spalte zur zweiten und erhält Z, obwohl sich die zweite Spaltenlänge ändern kann. Die Erhaltung der Determinante fordert keine Erhaltung jedes einzelnen Gram-Eintrags.

Beispiel aus der Herleitung · Für t = −1 und b = 2 ergibt sich det W = −1. Die Spiegelung erhält Z = 4, weil (−1)² = 1.

[Rechenkontrollen](../evidence/gram/examples.json) und [Lean-Reproduktion](../evidence/gram/reproduction.json) zu den [festen Eingaben](../evidence/gram/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Die Gleichung gilt auch für singuläre W. Bei t = 0 wird der transformierte Wert null. Ein echter Basiswechsel setzt dagegen ein invertierbares W voraus.
