# GreenV11.B1.TwistedLattice.det_gram_fromCols_ratio

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für Θ₁ = diag(t,1) gilt Δ₁ = 4t². Nach Division durch Δ₂ = 4 bleibt genau Z(Θ₁)/Z(Θ₂) = t². Eine singuläre gemeinsame Basis würde beide Determinanten auf null setzen und das Kürzen verhindern.

Beispiel aus der Herleitung · Für W mit Zeilen (1,1) und (0,2), Θ₁ = diag(2,1) und Θ₂ = I₂ sind die Gram-Determinanten 16 und 4. Ihr Quotient ist 4.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei Θ₁ = diag(0,1) verschwindet der Zähler. Der Quotient bleibt definiert, weil der Nenner weiterhin 4 ist.
