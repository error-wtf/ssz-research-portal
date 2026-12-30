# GreenV11.B1.TensorVolume.volume_ratio_eq_Z_ratio

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Ändert man bei a = 1 nur die erste Basis mit diag(2, 1) und lässt die zweite unverändert, entsteht 4/4 = 1 anstelle von 1/4. Bei einem von null verschiedenen Zähler bleibt das Verhältnis unter zwei verschiedenen invertierbaren Basiswechseln genau dann unverändert, wenn ihre quadrierten Determinanten übereinstimmen.

Beispiel aus der Herleitung · Für t = a = 1 sind die transformierten Werte 1 und 4. Erhöht man t auf 2, werden daraus 4 und 16. Der Quotient bleibt jeweils 0,25.

[Rechenkontrollen](../evidence/gram/examples.json) und [Lean-Reproduktion](../evidence/gram/reproduction.json) zu den [festen Eingaben](../evidence/gram/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Der Zähler darf null sein. Ein singuläres W würde dagegen beide transformierten Determinanten auf null setzen und das Kürzen ungültig machen.
