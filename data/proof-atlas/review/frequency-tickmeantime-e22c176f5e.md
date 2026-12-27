# SSZ.V26.Freq.tickMeanTime

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für (9,4) und f₀=2 sind die normierten Zeiten 9/2 und 2. Ihr arithmetisches Mittel ist 13/4. Verdopplung der Referenz halbiert es. Eine Zeitinterpretation setzt f₀>0 voraus. Der reine Lean-Ausdruck hat keine entsprechende Parameterbeschränkung.

Beispiel aus der Herleitung · Bei n=16, m=4 und f=10 Hz sind die Zeiten 1,6 s und 0,4 s, ihr Mittel 1 s. Verdoppeln der Referenzfrequenz halbiert alle Zeitwerte.

[Rechenkontrollen](../evidence/frequency/examples.json) und [Lean-Reproduktion](../evidence/frequency/reproduction.json) zu den [festen Eingaben](../evidence/frequency/inputs.json). SHA-256 der Quelle `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.

Der definierte Mittelwert benutzt eine gemeinsame Referenz. Bei f=0 gibt es keine endliche Referenzperiode. Die Grafik verwendet deshalb f>0.
