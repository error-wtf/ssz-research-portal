# SSZ.V26.Euler.rapidityEquivEulerAngle

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für 0<θ<π liegt θ/2 im Hauptzweig von arctan. Einsetzen von η=ln cot(θ/2) liefert daher 2 arctan(tan(θ/2))=θ. Das Paar π/3 und ln √3 bestätigt beide Richtungen. Der Lean-Typ Equiv bescheinigt die Bijektion auf das offene Intervall. Er enthält keine Aussage zur Erhaltung von Winkelabständen.

Beispiel aus der Herleitung · Bei θ=π/2 ist t=1 und η=0. Bei θ=2 arctan(1/2)≈0,9273 rad ergibt sich η=ln 2 und wieder derselbe Winkel.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Die Randwinkel null und π liegen außerhalb des Teiltyps. Ohne Beschränkung auf den gewählten Winkelbereich würde die Periodizität des Tangens die Eindeutigkeit zerstören.
