# SSZ.V27.tickBeta_dense_in_open_unit_interval

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Wähle eine rationale Zahl r=p/q mit q>0 innerhalb des offenen Zielintervalls und zwischen −1 und 1. Dann sind q+p und q−p positive ganze Zahlen mit β=2p/(2q)=r. Für x=√2/2 und ε=0,01 genügt (17,3) mit β=0,7. Die Budgets dürfen wachsen. Dichtheit liefert beliebige Genauigkeit, keine exakte Darstellung irrationaler Zielwerte bei endlichem Budget.

Beispiel aus der Herleitung · Mit y=37 und N=8 ist die nächste Stufe 1/4 mit Fehler 0,12. Bei N=16 ergibt sich 3/8 mit Fehler 0,005. Damit ist etwa ε=0,01 erreicht.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Dichtheit gilt über alle Budgets zusammen. Der Fehler muss von einer Budgetgröße zur nächsten nicht abnehmen. Ein irrationales Ziel ist durch ein einzelnes Paar nicht exakt darstellbar.
