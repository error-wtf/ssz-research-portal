# GreenV11.B1.TwistedLattice.det_blockScale

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Wechselt γ von 2 zu −2, ändert sich bei n′ = 1 die Determinante von 6 auf −6. Das Vorzeichenverhalten hängt von der Blockgröße ab. Bei geradem n′ bleibt γ^n′ unter einem Vorzeichenwechsel unverändert.

Beispiel aus der Herleitung · Für C = [3], γ = 2 und n′ = 1 erhält man det S = 3·2 = 6.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei γ = 0 und n′ = 1 ist S singulär. Bei n′ = 0 gilt dagegen γ⁰ = 1 auch für γ = 0.
