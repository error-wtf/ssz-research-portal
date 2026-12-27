# SSZ.V34.critical_flow_strict_mono

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für u₂>u₁ ist der Differenzenquotient nach dem Mittelwertsatz gleich einem positiven Produkt q r an einer Zwischenstelle. Bei r=0 lässt die Gleichung konstantes q zu.

Beispiel aus der Herleitung · Bei k=1/2 wächst q zwischen u=0 und u=0,5 von eins auf exp(1/4)≈1,2840. Die Ableitung am zweiten Punkt beträgt ungefähr 0,6420.

[Rechenkontrollen](../evidence/orbit/examples.json) und [Lean-Reproduktion](../evidence/orbit/reproduction.json) zu den [festen Eingaben](../evidence/orbit/inputs.json). SHA-256 der Quelle `80346eccdef2f47e2fa2c63baecc7b6f468c67791266c7c9bb8869b239d391a6`.

Der Satz benötigt die zweite Differentialgleichung des Feldsystems nicht. Der Beispielverlauf verdeutlicht die allgemeine Monotonie und besitzt nicht den Grenzwert des kritischen Zweigs.
