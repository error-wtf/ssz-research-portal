# GreenV11.B1.TensorVolume.padicValRat_volumeZ_chainKron

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Die Beispielmatrix ist 2^(k+ℓ)·I₂. Ihre Gram-Determinante ist 2^(4(k+ℓ)), also bei den Startwerten 16. Eine Bewertung null allein bestimmt den rationalen Wert nicht. So haben 1 und 3 bei p = 2 dieselbe Bewertung.

Beispiel aus der Herleitung · Bei k = 2 und ℓ = −1 sind die Beiträge 8, 0 und −4. Ihre Summe ist 4.

[Rechenkontrollen](../evidence/kron/examples.json) und [Lean-Reproduktion](../evidence/kron/reproduction.json) zu den [festen Eingaben](../evidence/kron/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Für k = −ℓ heben sich die äußeren Beiträge auf. Bei einer leeren Kette liefert bereits die leere Summe den Wert null.
