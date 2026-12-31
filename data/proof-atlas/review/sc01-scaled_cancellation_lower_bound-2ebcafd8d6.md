# GreenV11.B1.AntiCircularity.scaled_cancellation_lower_bound

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Mit C = diag(2^(1+s),2) und natürlichem s steigt die Bewertung auf 2+s. Der verbleibende Beitrag ist genau 2s ln 2. Die Aussage betrifft die Kosten an der gewählten Primstelle für die vorgegebene skalare Familie. Sie setzt die lokale Ganzheit des korrigierten Produkts voraus.

Beispiel aus der Herleitung · Bei p₀ = 2, D = 2, k = 1 und C = diag(4,2) ergeben sich 6 ln 2 und −4 ln 2. Die Summe ist 2 ln 2.

[Rechenkontrollen](../evidence/sc01/examples.json) und [Lean-Reproduktion](../evidence/sc01/reproduction.json) zu den [festen Eingaben](../evidence/sc01/inputs.json). SHA-256 der Quelle `b10f1fe5aa5bf3a088bb7e10d32a1eaac0cad6a705b11c6e3f3a66c8fc08223e`.

Für C = 2 I₂ ist die Mindestbewertung erreicht und die Summe null.
