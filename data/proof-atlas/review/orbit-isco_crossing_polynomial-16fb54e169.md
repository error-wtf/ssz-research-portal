# SSZ.V35.isco_crossing_polynomial

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei q=2/5 liefert die Ableitung an der Grenze 6354/53125. Der Faktor 4(q−1)/(3q−8) ist im physikalischen Intervall positiv, sodass P die Richtung festlegt. Außerhalb der Grenze S=0 gilt diese verkürzte Ableitungsformel im Allgemeinen nicht.

Beispiel aus der Herleitung · Für q=1/4 und t=1/23 gilt P=−27/64 und K=−81/464. Bei q=1/3 ergibt sich t=5/33 und K=200/1701>0.

[Rechenkontrollen](../evidence/orbit/examples.json) und [Lean-Reproduktion](../evidence/orbit/reproduction.json) zu den [festen Eingaben](../evidence/orbit/inputs.json). SHA-256 der Quelle `689e0c826a11ffde80922aaf8022c79a1b3b34705fac151a078acd47563a2f24`.

Die Grafik vergleicht zwei Rechenwege auf der Grenze. Die Anwendung als Ableitung entlang einer Lösung erfordert die Flussgleichungen. Die Identität allein entscheidet keinen möglichen tangentialen Kontakt.
