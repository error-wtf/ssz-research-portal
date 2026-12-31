# GreenV11.B1.TwistedLattice.det_block_gram_eq

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Die Spalten (3,0)ᵀ und (2,4)ᵀ liefern Gram-Einträge 9, 6 und 20. Direkt ergibt sich 9·20 − 6² = 144. Die Faktorisierung gilt auch bei singulären Blöcken. Zum späteren Teilen durch einen solchen Faktor muss man sein Nichtverschwinden gesondert zeigen.

Beispiel aus der Herleitung · Für Θ = I₂, W mit Zeilen (1,1) und (0,2) sowie S = diag(3,2) gilt det(WᵀW) = 4 und (det S)² = 36. Somit ist det(BᵀB) = 144.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei γ = 0 und n′ = 1 verschwindet die zweite Spalte. Die Gram-Determinante fällt auf null.
