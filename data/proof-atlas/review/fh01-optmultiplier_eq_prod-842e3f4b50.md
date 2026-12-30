# GreenV11.B1.FamilyHeight.optMultiplier_eq_prod

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Nimmt man die 5 zusätzlich in die Rechnung auf, multipliziert man mit 5⁰ = 1. Das Ergebnis bleibt 3/4. S erfasst die Stellen mit nichtverschwindender Bewertung. Auch ein Eintrag ungleich eins kann Bewertung null haben, etwa y₂ = 3.

Beispiel aus der Herleitung · Für y₂ = 4, y₃ = 1/3 und sonst Einträge eins ist S = {2, 3}. Das endliche Produkt 2⁻²·3 = 3/4 stimmt mit H∗ überein.

[Rechenkontrollen](../evidence/fh01/examples.json) und [Lean-Reproduktion](../evidence/fh01/reproduction.json) zu den [festen Eingaben](../evidence/fh01/inputs.json). SHA-256 der Quelle `8bbd7a9fe30fa0fd85a07281c21cae49617deb28666384f3074fe897b15d9168`.

Bei y₂ = 1 hat S nur noch ein Element. Falls alle Bewertungen null sind, liefert das leere Produkt eins.
