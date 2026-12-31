# GreenV11.B1.TwistedLattice.det_gram_reindex_eq

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für M = diag(t,1) werden die Diagonaleinträge t² und 1 der Gram-Matrix vertauscht. Ihr Produkt bleibt t². Das private Hilfslemma setzt eine Bijektion voraus. Es erfasst weder das Weglassen noch das Verdoppeln einer Spalte.

Beispiel aus der Herleitung · Für M = diag(2,1) und G = I₂ gilt det M = 2. Beim Tausch der Spalten bleibt die Gram-Determinante vor und nach dem Tausch gleich 4.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei M = diag(0,1) sind beide Gram-Determinanten null. Die Umnummerierung benötigt keine Invertierbarkeit von M.
