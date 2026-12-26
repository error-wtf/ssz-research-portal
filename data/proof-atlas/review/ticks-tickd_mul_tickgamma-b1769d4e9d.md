# SSZ.V27.tickD_mul_tickGamma

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Setze G=√(ab) und A=(a+b)/2. Aus A,G>0 folgt (G/A)(A/G)=1. Für (4,1) erhält man (4/5)(5/4)=1. Bei (4,0) ist G null und die Kürzung unzulässig.

Beispiel aus der Herleitung · Für (4,1) ist (4/5)(5/4)=1. Bei (1,1) sind bereits beide Faktoren einzeln eins.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Ist eine Zählung null, versagt die Kürzung durch G. Bei totalisierter Division ergibt das Produkt dann null.
