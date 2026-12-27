# SSZ.V26.Euler.hasDerivAt_beta_rapidity

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Die Quotientenregel für sinh/cosh liefert (cosh²−sinh²)/cosh²=1/cosh². Bei η=ln 2 ist cosh η=5/4 und die Steigung 16/25. Differenziert wird nach η. Für ein Zeitprofil wäre zusätzlich der Faktor dη/dt nötig.

Beispiel aus der Herleitung · Bei η=ln 2 ist β=3/5 und die Steigung 16/25. Am Ursprung ist sie eins.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Der Vergleich benutzt zentrale Differenzen mit Schritt 0,001. Der Grenzwert folgt aus der Analysis.
