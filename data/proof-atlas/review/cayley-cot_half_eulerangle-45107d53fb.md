# SSZ.V26.Euler.cot_half_eulerAngle

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Der Tangens des halben Winkels ist exp(−η). Sein Kehrwert ist exp η. Bei θ=π/3 erhält man cot(π/6)=√3. Die Division durch den Tangens ist hier zulässig, weil der halbe Winkel strikt zwischen 0 und π/2 liegt.

Beispiel aus der Herleitung · Bei η=ln 2 ist der Tangens des halben Winkels 1/2. Sein Kehrwert beträgt 2. Bei η=0 sind beide Werte eins.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Umkehrung benötigt den halben Winkel in Radiant. Der volle Winkel würde bei η=0 direkt zum Pol des Tangens führen.
