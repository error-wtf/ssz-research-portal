# GreenV11.B1.TensorVolume.volumeZ_ne_zero_of_injective

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Setze t = 1/n für positive ganze n. Alle diese Matrizen sind injektiv und haben Z = 4/n². Ihre Kehrwerte n²/4 wachsen unbegrenzt. Die Gültigkeit einer Division sagt für sich genommen nichts über die numerische Konditionierung aus.

Beispiel aus der Herleitung · Mit t = 1 erhält man det Θ = 2, Z = 4 und 1/Z = 0,25. Halbiert man t, sinkt Z auf 1 und der Kehrwert steigt auf 1.

[Rechenkontrollen](../evidence/gram/examples.json) und [Lean-Reproduktion](../evidence/gram/reproduction.json) zu den [festen Eingaben](../evidence/gram/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Die Aussage liefert keine gemeinsame positive Untergrenze für alle injektiven rationalen Matrizen. t = 0 ist ausgeschlossen, da dann die erste Spalte verschwindet.
