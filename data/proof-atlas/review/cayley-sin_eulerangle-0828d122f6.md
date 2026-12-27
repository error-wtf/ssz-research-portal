# SSZ.V26.Euler.sin_eulerAngle

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus tan(θ/2)=exp(−η) entsteht sin θ=2/(exp η+exp(−η)). Bei η=ln 2 beträgt der Wert 2/(2+1/2)=4/5. Da cosh gerade ist, haben ±η denselben Sinuswert. Aus dieser Koordinate allein erhält man das Vorzeichen der Rapidität nicht.

Beispiel aus der Herleitung · Für η=ln 2 erhält man 2/(2+1/2)=4/5. Auch bei −ln 2 ergibt sich dieselbe Höhe.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Höhe ist gerade in η. Bei einer Rekonstruktion aus der Höhe allein fehlt das Vorzeichen der Rapidität.
