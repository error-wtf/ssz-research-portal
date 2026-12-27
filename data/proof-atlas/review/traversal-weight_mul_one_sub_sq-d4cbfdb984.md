# SSZ.V26.weight_mul_one_sub_sq

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für b=1/2 sind die Faktoren 4/3 und 3/4. Ihr Produkt ist eins, da 1−b² im angegebenen Bereich ungleich null ist. An den beiden Randpunkten würde die totalisierte Lean-Division für das Produkt null ergeben.

Beispiel aus der Herleitung · Bei b=0,6 ergibt das Produkt (25/16)(16/25)=1. Die Faktoren ändern sich, während das Produkt gleich bleibt.

[Rechenkontrollen](../evidence/traversal/examples.json) und [Lean-Reproduktion](../evidence/traversal/reproduction.json) zu den [festen Eingaben](../evidence/traversal/inputs.json). SHA-256 der Quelle `4305150ed382c3f4b9c51564b6c8ab9ed5d4b60451e986a7e0f165c7f58608a0`.

An b=±1 wäre die Kürzung durch null unzulässig. Der Satz verwendet ausdrücklich die strikte Betragsschranke.
