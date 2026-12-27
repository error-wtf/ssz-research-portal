# SSZ.V27.CanonicalBudget.coprime_add_mul

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Jeder Primteiler von ab teilt a oder b. Teilt er zusätzlich a+b, so teilt er durch Subtraktion auch die andere Zahl. Bei (5,3) haben 8 und 15 daher keinen gemeinsamen Primteiler. Vorausgesetzt wird Teilerfremdheit. Für (4,2) haben Summe 6 und Produkt 8 den gemeinsamen Teiler 2.

Beispiel aus der Herleitung · Für a=3 ist ggT(8,15)=1. Bei a=5 ist bereits das Ausgangspaar nicht teilerfremd.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `52a44d4f804f9a51934f3cd58ae7f12c23f8aed4f71c6733d77e82d1e6a77785`.

Die Folgerung verlangt die angegebene Voraussetzung. Der Regler lässt absichtlich auch Vielfache von fünf zu.
