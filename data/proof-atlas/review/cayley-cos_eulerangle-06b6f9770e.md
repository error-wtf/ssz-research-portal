# SSZ.V26.Euler.cos_eulerAngle

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Setze t=exp(−η). Die Halbwinkelidentität liefert cos θ=(1−t²)/(1+t²). Multiplikation mit exp(η) in Zähler und Nenner gibt tanh η. Bei η=ln 2 ist der Wert 3/5. Der Kosinus alleine ist auf ganz ℝ nicht injektiv. Der Bereich 0<θ<π ermöglicht die eindeutige Rückgewinnung.

Beispiel aus der Herleitung · Bei η=ln 2 ist t=1/2. Der Bruch (1−1/4)/(1+1/4) liefert 3/5. Bei η=0 verschwindet die horizontale Koordinate.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Identität ist an die vorgegebene Winkelabbildung gebunden. Der Kosinus eines frei gewählten räumlichen Winkels liefert nicht allgemein die Rapiditätsfunktion.
