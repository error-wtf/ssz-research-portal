# SSZ.V27.abs_tickBeta_lt_one

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Der Abstand zur Grenze ist 1−abs(β)=2 min(a,b)/(a+b). Für (1,9) bleibt der Abstand 1/5. Der Zähler ist strikt positiv. Ein Nullzähler wie bei (0,9) würde den Betrag eins zulassen.

Beispiel aus der Herleitung · Vier und ein Tick liefern β=3/5. Die beiden Abstände sind 2/5 und 8/5. Für a=b sind beide gleich eins.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Lässt man bei a>0 die zweite Zählung auf null fallen, erreicht β den Wert 1. Für beliebig große Budgets gibt es keinen einheitlichen positiven Mindestabstand.
