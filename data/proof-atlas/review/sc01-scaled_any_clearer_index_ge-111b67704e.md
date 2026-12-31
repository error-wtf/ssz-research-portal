# GreenV11.B1.AntiCircularity.scaled_any_clearer_index_ge

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für C = diag(2^(1+s),2) ist B = diag(2^s,1). Bei natürlichem s ist B lokal ganz und ν₂(det C) = 2+s. Die Determinantenbewertung ist eine notwendige Bedingung. Bei C = diag(1,4) ist sie 2, aber B enthält den Eintrag 1/2 und ist bei 2 nicht ganz.

Beispiel aus der Herleitung · Für p₀ = 2, D = 2 und k = 1 sei C = diag(4,2). Die Mindestbewertung ist 2. Tatsächlich hat det C = 8 die Bewertung 3, also beträgt der Abstand 1.

[Rechenkontrollen](../evidence/sc01/examples.json) und [Lean-Reproduktion](../evidence/sc01/reproduction.json) zu den [festen Eingaben](../evidence/sc01/inputs.json). SHA-256 der Quelle `b10f1fe5aa5bf3a088bb7e10d32a1eaac0cad6a705b11c6e3f3a66c8fc08223e`.

Bei C = diag(2,2) wird die Untergrenze erreicht.
