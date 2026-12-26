# SSZ.V27.tickD_indep_tau

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Das Produkt der Zeiten skaliert quadratisch. Aus √(τ²)=τ bei τ>0 folgt dieselbe Skalierung wie für die Summe. Für (4,1) und τ=3 erhält man 2√36/15=4/5. Bei negativem τ bliebe im Wurzelausdruck der Betrag stehen. Der Nenner würde sein Vorzeichen wechseln.

Beispiel aus der Herleitung · Bei (a,b)=(4,1) und t=5 liefert der Zähler 2, der Nenner 5/2 und D=4/5. Eine Verdopplung von t verdoppelt beide Terme.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Für negative Skalierung würde die Wurzel den Betrag liefern und der Nenner das Vorzeichen behalten. Die Voraussetzung τ>0 verhindert diesen Wechsel.
