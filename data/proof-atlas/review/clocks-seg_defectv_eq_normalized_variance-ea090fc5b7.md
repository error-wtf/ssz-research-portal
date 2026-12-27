# SSZ.V26.Dual.seg_defectV_eq_normalized_variance

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Schreibe W als Summe der Gewichte ℓᵢ/(1−βᵢ²) und μ als gewichtetes Mittel der βᵢ. Dann sind S=2W/c und D_sum²=L/W. Die gewichtete zweite Momentensumme ist W−L. Folglich ist V=1−μ²−L/W genau die normierte Varianz. Für zwei gleich lange Segmente mit β=±1/2 ergibt sich 1/4. Es gelten ein nichtleeres endliches Profil, positive Längen und c>0 sowie strikt unterschwellige Beträge der βᵢ. Die Referenzzeit ist L/c.

Beispiel aus der Herleitung · Bei u=0,6 und w=−0,6 sind beide Gewichte 25/16. Daher ist βeff=0, a=b=25/8 und V=0,36. Beide Rechenwege liefern denselben Wert.

[Rechenkontrollen](../evidence/clock-selection/examples.json) und [Lean-Reproduktion](../evidence/clock-selection/reproduction.json) zu den [festen Eingaben](../evidence/clock-selection/inputs.json). SHA-256 der Quelle `cdf761f65a9088064d1fa4975b4ee54b51f935fbe39179f44d55de6fa90add3b`.

Erst die gemeinsame Erzeugung der Zeiten und der Referenz durch das stationäre Profil begründet die Varianzformel. Für unabhängig gewählte Zeiten kann der Defekt negativ sein.
