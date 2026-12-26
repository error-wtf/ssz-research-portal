# SSZ.V27.tickBeta_div_factor

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Exakte Teilbarkeit schreibt a=gu und b=gv. Dann lauten Differenz und Summe g(u−v) und g(u+v). Beispielsweise reduzieren sich (12,8) durch 4 auf (3,2) mit β=1/5. Ohne Teilbarkeit kann die natürliche Division runden. Aus (5,2) würde mit g=2 das Paar (2,1) und damit 1/3 statt 3/7.

Beispiel aus der Herleitung · Mit g=3, p=4 und m=1 ist β(12,3)=9/15=3/5=β(4,1). Bei g=1 bleibt das Paar unverändert.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Ohne Teilbarkeit kann Abrunden die Asymmetrie ändern. So würden aus (5,2) bei ganzzahliger Division durch 2 die Werte (2,1) und damit 1/3 statt 3/7.
