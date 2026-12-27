# SSZ.V27.Diophantine.exactDivisors

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Die Rückrechnung verwendet (d+m)/2 und (m²/d+m)/2. Beide sind nur bei passenden Paritäten ganzzahlig. Für m=4 bleiben von 1,2,4,8,16 genau 2,4,8 übrig. Ein gerader Teiler allein genügt bei geradem m nicht. Für d=16 und m=4 ist der Komplementärteiler 1 ungerade.

Beispiel aus der Herleitung · Bei m=6 ist d=4 gerade, aber e=9 ungerade. Der Kandidat scheidet im zweiten Test aus.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `d01032a8cabf886a851f39957b8a5d2397f0a0ff091fde0417378d7273092fa6`.

Die erste Bedingung allein kann zu viele Lösungen zählen.
