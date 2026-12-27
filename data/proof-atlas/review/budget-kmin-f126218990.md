# SSZ.V27.CanonicalBudget.kMin

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Die Summe S wird bei geradem S halbiert und bei ungeradem S beibehalten. Das ergibt kMin(5,3)=4 und kMin(4,3)=7. Der Ausdruck ist für alle natürlichen Paare definiert. Seine Minimalität als positiver Skalierungsfaktor setzt positive teilerfremde Eingaben voraus.

Beispiel aus der Herleitung · Für a=3 und b=2 ist g=1 und k=5. Bei b=1 genügt k=2.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `52a44d4f804f9a51934f3cd58ae7f12c23f8aed4f71c6733d77e82d1e6a77785`.

Ohne Kürzung ist Minimalität nicht gesichert. Bei a=b=2 ergibt die Definition zwei, obwohl eins genügt.
