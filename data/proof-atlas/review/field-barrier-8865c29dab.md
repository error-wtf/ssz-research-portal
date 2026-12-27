# SSZ.V33.barrier

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Wäre q(a)≥2/3, so gäbe es später q(s)>2/3. Dann ist q′≥q(s)·min(1,(3q(s)−2)/6)>0. Für q(s)=1 wäre die Schranke 1/6. Damit wird 8/3 überschritten. Ab dort gilt q′≥q, also wächst q²exp(−t) mindestens mit seiner eigenen Rate. Die Ableitung E′ bleibt somit über einer positiven Konstante, im Widerspruch zur oberen Schranke für E. Die Flussgleichung und eine global nach oben beschränkte Stammfunktion mit E′=q²exp(−t) sind Voraussetzungen. Gezeigt wird q<2/3. Weder der zentrale Grenzwert noch die Existenz einer solchen globalen Lösung folgt daraus.

Beispiel aus der Herleitung · Im Beispiel gilt G=(4/9)e^t und E=(4/9)(e^t−1). Bei t=2 übertrifft E mit etwa 2,84 bereits das Vergleichsniveau 2. Der Verlauf verletzt jede endliche obere Schranke.

[Rechenkontrollen](../evidence/field/examples.json) und [Lean-Reproduktion](../evidence/field/reproduction.json) zu den [festen Eingaben](../evidence/field/inputs.json). SHA-256 der Quelle `da9baa172e2ae3a25271ccac0c87e70eeada7ce1fe4bc0049c8bba7527b5040d`.

Das Beispiel zeigt bewusst einen Verlauf ohne beschränkte Energie. Der formale Satz setzt die Ableitungsbeziehungen und eine globale obere Schranke voraus. Er behauptet keine Existenz einer Lösung mit diesen Eigenschaften.
