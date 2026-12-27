# SSZ.V26.Euler.ratioQ_pos

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Positive a und b machen a/b strikt positiv. Für a=1 und b=16 liegt die Wurzel bei 1/4 und bleibt trotz der kleinen ersten Zeit positiv. Bei a=0 und b=16 wäre q=0. Die strikte Ungleichung würde verloren gehen.

Beispiel aus der Herleitung · Bei 4 s und 1 s ist der Radikand 4 und q=2. Für 1 s und 4 s bleibt auch q=1/2 strikt positiv.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Schon bei a=0 und b>0 wäre die Wurzel null. Der offene Definitionsbereich für den logarithmischen Rückweg wäre dann verlassen.
