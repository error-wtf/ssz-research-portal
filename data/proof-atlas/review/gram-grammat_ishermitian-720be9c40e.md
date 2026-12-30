# GreenV11.B1.TensorVolume.gramMat_isHermitian

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei s = t = 1 stimmen die beiden Spalten überein. G besteht nur aus Zweien und ist symmetrisch, hat aber Determinante null. Symmetrie allein garantiert keine positive Definitheit.

Beispiel aus der Herleitung · Mit t = 1 und s = 0,5 erhält man in beiden Richtungen 1,5. Die Differenz ist genau null.

[Rechenkontrollen](../evidence/gram/examples.json) und [Lean-Reproduktion](../evidence/gram/reproduction.json) zu den [festen Eingaben](../evidence/gram/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Für echt komplexe Einträge wäre der passende Gram-Ausdruck ΘᴴΘ. Die Vereinfachung auf ΘᵀΘ benutzt hier den rationalen Grundkörper.
