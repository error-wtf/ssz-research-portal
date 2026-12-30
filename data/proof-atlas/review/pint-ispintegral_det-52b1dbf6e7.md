# GreenV11.B1.ProductFormula.isPIntegral_det

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für die erste Zeile (n/3, 2/3) gilt det M = (n−2)/3. Der Nenner enthält auch nach dem Kürzen keinen Faktor 2. Die lokale Ganzheit der Determinante garantiert keine Invertierbarkeit. Dazu muss die Determinante ungleich null sein.

Beispiel aus der Herleitung · Die Matrix mit Zeilen (4/3, 2/3) und (1, 1) liefert die Produkte 4/3 und 2/3. Nach Abzug ergibt sich det M = 2/3.

[Rechenkontrollen](../evidence/pint/examples.json) und [Lean-Reproduktion](../evidence/pint/reproduction.json) zu den [festen Eingaben](../evidence/pint/inputs.json). SHA-256 der Quelle `0326ef44b2e5bdbe205ad1ad1472b620cb733188bcca75ebd52398a6fb268d66`.

Bei n = 2 stimmen die Spalten überein. Die Determinante ist null und erfüllt die erste Alternative.
