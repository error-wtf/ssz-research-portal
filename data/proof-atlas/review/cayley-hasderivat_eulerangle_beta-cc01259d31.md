# SSZ.V26.Euler.hasDerivAt_eulerAngle_beta

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Differenziert man cos θ=b, so folgt −sin θ·θ′=1. Auf dem gewählten Ast ist sin θ=√(1−b²). Bei b=3/5 erhält man −5/4. Der konkrete Lean-Satz differenziert arccos nach b. An b=±1 verschwindet der Nenner, dort greift die Aussage nicht.

Beispiel aus der Herleitung · Bei β=3/5 wird die Steigung −5/4. Bei β=0 beträgt sie −1.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die beiden Endpunkte ±1 sind von der Ableitung ausgenommen.
