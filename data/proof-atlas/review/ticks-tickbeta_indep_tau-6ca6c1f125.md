# SSZ.V27.tickBeta_indep_tau

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Bei (4,1) und τ=1/2 sind die Zeiten 2 und 1/2. Das Verhältnis aus Differenz und Summe ist (3/2)/(5/2)=3/5. Beide linearen Ausdrücke enthalten denselben Faktor τ. Lean verlangt τ>0 und lässt Nullzähler zu. Richtungsabhängige Zeitmaßstäbe würden sich im Allgemeinen nicht kürzen.

Beispiel aus der Herleitung · Bei a=4, b=1 und t=5 sind die Zeiten 2 und 1/2. Der Quotient (3/2)/(5/2) bleibt 3/5, auch wenn t auf 10 steigt.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Die Tickdauer muss für beide Richtungen dieselbe sein. Die Gleichheit in Lean umfasst auch Nullzähler durch totalisierte Division.
