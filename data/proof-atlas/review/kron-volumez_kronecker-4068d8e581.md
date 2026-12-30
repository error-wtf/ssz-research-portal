# GreenV11.B1.TensorVolume.volumeZ_kronecker

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Direkte Multiplikation ergibt A ⊗ B = diag(tb,t). Die Gram-Determinante ist (tb)² t². Die geometrische Volumengröße selbst wäre die Quadratwurzel von Z. Die Grafik stellt Z dar.

Beispiel aus der Herleitung · Für t = 2 und b = 1 ist Z(A) = 4 und Z(B) = 1. Da B zwei Spalten hat, ergibt sich 4² · 1 = 16.

[Rechenkontrollen](../evidence/kron/examples.json) und [Lean-Reproduktion](../evidence/kron/reproduction.json) zu den [festen Eingaben](../evidence/kron/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Die Determinanten dürfen verschwinden. Bei null Spalten ist die zugehörige leere Gram-Determinante eins. Auch ein Exponent null liefert den Faktor eins.
