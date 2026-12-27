# SSZ.V26.Euler.hasDerivAt_rapidity_beta

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus η=(ln(1+b)−ln(1−b))/2 folgt η′=(1/(1+b)+1/(1−b))/2. Bei b=3/5 liefert das 25/16, den Kehrwert der zugehörigen Steigung von tanh. Die Zerlegung in zwei reelle Logarithmen erfordert positive Argumente. Der Satz setzt −1<b<1 voraus.

Beispiel aus der Herleitung · Bei β=3/5 ist η=ln 2 und die Steigung 25/16. Das ist der Kehrwert von 16/25.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Randpunkte sind Pole der Ableitung. Der Regler hält auch die Sekanten im Inneren.
