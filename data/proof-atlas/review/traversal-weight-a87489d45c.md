# SSZ.V26.weight

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für b=±3/5 beträgt das Gewicht 25/16. Die Richtung fällt durch das Quadrat weg. Bei b=0 erhält man den Wert eins. Die Interpretation als positives Gewicht setzt den Betrag von b unter eins voraus. Lean setzt den Kehrwert von null an den beiden Randpunkten auf null.

Beispiel aus der Herleitung · Bei b=±0,6 gilt 1−b²=0,64 und w=25/16. Für b=0 erhält man w=1.

[Rechenkontrollen](../evidence/traversal/examples.json) und [Lean-Reproduktion](../evidence/traversal/reproduction.json) zu den [festen Eingaben](../evidence/traversal/inputs.json). SHA-256 der Quelle `4305150ed382c3f4b9c51564b6c8ab9ed5d4b60451e986a7e0f165c7f58608a0`.

Gewichte nahe den beiden Grenzen wachsen unbeschränkt. An den Polstellen ergibt die totalisierte Lean-Inversion null. Dieser definierte Wert setzt den Grenzverlauf nicht fort.
