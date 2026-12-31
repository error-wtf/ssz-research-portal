# GreenV11.B1.TwistedLattice.blockLift_eq_mul_blockScale

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für S = diag(3,t) hat die erste Zeile von WS den Wert (3,t). Dieselbe Zeile erhält man durch getrennte Skalierung der beiden Spalten. Die Grafik vergleicht einen Eintrag. Der Beweis behandelt beide Spaltengruppen für jede Zeile und benötigt keine invertierbaren Faktoren.

Beispiel aus der Herleitung · Bei Θ = I₂, W mit Zeilen (1,1) und (0,2) sowie S = diag(3,2) ergibt sich rechts oben in B und WS jeweils 2. Die Differenz ist null.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei γ = 0 liefern beide Rechenwege rechts oben null.
