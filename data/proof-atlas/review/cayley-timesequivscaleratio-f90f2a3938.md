# SSZ.V26.Euler.timesEquivScaleRatio

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Das Paar (9,4) geht auf (T,q)=(6,3/2) und durch (Tq,T/q) zurück. Umgekehrt sind Produkt und Verhältnis dieser rekonstruierten Zeiten T² und q². Positive Wurzeln liefern die ursprünglichen Parameter. Die Bijektion bezieht sich auf zwei positive Koordinaten pro Seite. Das Weglassen von T zerstört die Eindeutigkeit.

Beispiel aus der Herleitung · Mit T=2 s und q=2 erhält man a=4 s und b=1 s. Bei festem T und q=1/2 werden die Zeiten vertauscht.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Positivität ist Teil der beiden Typen in Lean. Werden Vorzeichen zugelassen, können Wurzeln aus Quadraten die ursprünglichen Vorzeichen nicht zurückgeben.
