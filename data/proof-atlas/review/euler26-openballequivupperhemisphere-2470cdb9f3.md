# SSZ.V26.MultiEuler.openBallEquivUpperHemisphere

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Das Tripel (1/5,2/5,2/5) erhält als vierte Koordinate 4/5. Streichen dieser Koordinate gibt das ursprüngliche Tripel zurück. Umgekehrt ist für jeden Zielpunkt die ergänzte Koordinate √(p₃²)=p₃, da p₃ positiv ist. Die offene Halbsphäre schließt den Äquator aus. Bei Zulassung beider Vorzeichen wäre die Projektion mehrdeutig. Der Lean-Typ Equiv bescheinigt die Bijektion, keine Isometrie.

Beispiel aus der Herleitung · Für r=0,6 ist v=(0,36; 0,48; 0). Die ergänzte Höhe beträgt 0,8 und nach der Projektion bleiben genau die ersten drei Werte erhalten.

[Rechenkontrollen](../evidence/euler/examples.json) und [Lean-Reproduktion](../evidence/euler/reproduction.json) zu den [festen Eingaben](../evidence/euler/inputs.json). SHA-256 der Quelle `8f28e6f1116bc6380f4b82633bc73aa6031b8360515be188a5c40befd8be5dca`.

Ein negativer Höhenwert würde durch die Wurzel gespiegelt. Die Bedingung p₃>0 schließt sowohl die falsche Hälfte als auch den Äquator aus. Die Konstruktion belegt eine Bijektion, keine Längentreue.
