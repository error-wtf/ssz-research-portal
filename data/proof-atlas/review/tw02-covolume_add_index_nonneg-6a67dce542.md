# GreenV11.B1.TwistedLattice.covolume_add_index_nonneg

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Der Quotient rₚ ist konstant 4, also gilt b_volume = −ln 4. Weil b_denom = 0 und δ = k ln 2, bleibt genau 2k ln 2 übrig. Der Satz berechnet den Volumenterm aus den Daten. Eine zusätzliche obere Schranke für diesen Term bleibt gesondert nachzuweisen.

Beispiel aus der Herleitung · Bei W = I₂, n′ = 1, Θ₁ = diag(2,1), Θₚ = I₂, γₚ = 1, C₂ = [2] und sonst Cₚ = [1] wähle d₂ = 1 und sonst dₚ = 0. Mit c = ln 4 und b_short = 0 ergibt sich ln 16 − ln 4 = ln 4.

[Rechenkontrollen](../evidence/tw02/examples.json) und [Lean-Reproduktion](../evidence/tw02/reproduction.json) zu den [festen Eingaben](../evidence/tw02/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Für C₂ = [2^k] und d₂ = k erreicht die Gesamtsumme bei k = 0 den Wert null.
