# SSZ.V27.RationalGroup.posRat_dense

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für positives x wähle eine rationale Zahl zwischen max(0,x−ε) und x+ε. Bei x=√2 und ε=0,01 genügt 141/100, denn 1,41²<2<1,42². Die Näherung erlaubt beliebige Nenner. Sie liefert keine einheitliche Genauigkeit bei einem vorgegebenen endlichen Budget.

Beispiel aus der Herleitung · Bei n=10 liegt √2 zwischen 1,4 und 1,5. Beide Fehler sind kleiner als 0,1.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `a508b7520ff86cf76bb51320e84e701f6b155782c5e02d3a5f4f4df1cd12f438`.

Ein fester Nenner genügt nicht für beliebig kleine Fehler. Der Satz lässt ihn frei.
