# SSZ.V36.flux

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei p = −1 und a = 0,5 folgt P = −2. Die Differenz P−p ist negativ, während −p positiv ist. Beide Formeln liefern wieder −0,5. Bei a = −1 und p = 1 liefern beide Seiten den positiven Wert 1. Das Vorzeichen der Änderung folgt daher nicht allein aus der Identität.

Beispiel aus der Herleitung · Bei p = 1 und a = 0,5 ist P = 2. Die direkte Rechnung liefert −0,5. Aus der Differenz folgt ebenfalls −1·(2−1)/2 = −0,5. Die beiden Kurven liegen übereinander.

[Rechenkontrollen](../evidence/mass/examples.json) und [Lean-Reproduktion](../evidence/mass/reproduction.json) zu den [festen Eingaben](../evidence/mass/inputs.json). SHA-256 der Quelle `3f0911feac305c52e0ffe38899f81e6cb22dabf45ed3251c2f186c429a76bd7f`.

Die Identität ist rein algebraisch. Erst die zusätzliche Gleichung P′ = −ap⁴ macht daraus eine Aussage über die Änderung des Flusses. Für a ≥ 0 ist P′ dann nichtpositiv.
