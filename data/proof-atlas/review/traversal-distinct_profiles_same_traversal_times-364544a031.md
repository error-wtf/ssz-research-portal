# SSZ.V26.distinct_profiles_same_traversal_times

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Bei b=1/2 und c=1 vertauscht der Profilwechsel (1/2,−1/2)↦(−1/2,1/2) die Beiträge 2 und 2/3. Beide Gesamtzeiten bleiben 8/3, während sich das erste Segment ändert. Formal wird nur b≠0 verlangt. Die physikalische Deutung benötigt zusätzlich c>0 und einen Betrag unter eins. Das Beispiel zeigt den Verlust der Reihenfolge bei gleichen Längen.

Beispiel aus der Herleitung · Bei h=0,6 und c=1 m/s ist die erste Teilzeit in A gleich 2,5 s, in B nur 0,625 s. Der ganze Umlauf dauert für beide Profile und beide Richtungen 3,125 s.

[Rechenkontrollen](../evidence/traversal/examples.json) und [Lean-Reproduktion](../evidence/traversal/reproduction.json) zu den [festen Eingaben](../evidence/traversal/inputs.json). SHA-256 der Quelle `4305150ed382c3f4b9c51564b6c8ab9ed5d4b60451e986a7e0f165c7f58608a0`.

Für den algebraischen Tausch setzt Lean nur b≠0 voraus. Der Plot verlangt zusätzlich c>0 und b<1 für physikalische Laufzeiten. Die Nicht-Eindeutigkeit betrifft die Reihenfolge der lokalen Werte.
