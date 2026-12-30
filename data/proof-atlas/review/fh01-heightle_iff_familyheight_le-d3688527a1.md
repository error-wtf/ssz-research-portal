# GreenV11.B1.FamilyHeight.heightLe_iff_familyHeight_le

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für y₂ = 2^a entspricht der Test mit c = 0 der Bedingung 3/2^a ≤ 1. Bei ganzzahligem a trifft sie genau ab a = 2 zu. Die Äquivalenz verwendet beide Voraussetzungen. Für eine Nullkomponente scheitert die lokale Logarithmierung, und bei unendlichem Träger entfällt die verwendete endliche Summation.

Beispiel aus der Herleitung · Für y₂ = 4, y₃ = 1/3 und sonst Einträge eins gilt h(y) = ln(3/4) < 0. Bei c = 0 ist die Anzeige für HeightLe daher 1.

[Rechenkontrollen](../evidence/fh01/examples.json) und [Lean-Reproduktion](../evidence/fh01/reproduction.json) zu den [festen Eingaben](../evidence/fh01/inputs.json). SHA-256 der Quelle `8bbd7a9fe30fa0fd85a07281c21cae49617deb28666384f3074fe897b15d9168`.

Bei y₂ = 2 statt 4 ist h(y) = ln(3/2) > 0. Dann genügt c = 0 nicht mehr. Die Wahl c = h(y) bleibt stets zulässig.
