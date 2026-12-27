# SSZ.V27.Diophantine.mem_diophantineSolutions_iff

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für eine positive Lösung sind 2a−m und 2b−m positive ganze Faktoren von m². Jeder ist höchstens m². Daher liegen a,b sogar unter oder auf (m²+m)/2. Bei m=3 erreicht (2,6) diese engere obere Schranke für b. Lean verwendet die großzügigere Suchgrenze m²+m. Die Äquivalenz verlangt m>0.

Beispiel aus der Herleitung · Für m=6 liegt die obere Grenze bei 42. Das größte vorkommende a ist 12, kleiner als die schärfere Grenze 21.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `d01032a8cabf886a851f39957b8a5d2397f0a0ff091fde0417378d7273092fa6`.

Der Beweis setzt m>0 voraus. Der Plot bestimmt das größte a durch Suche.
