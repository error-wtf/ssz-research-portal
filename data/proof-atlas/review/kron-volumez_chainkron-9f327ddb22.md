# GreenV11.B1.TensorVolume.volumeZ_chainKron

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Direkt ergibt sich K = tb·I₂. Seine Gram-Matrix ist (tb)²·I₂ und ihre Determinante beträgt (tb)⁴. Die Division in Lean erfolgt in den natürlichen Zahlen. Für dⱼ = 0 entfällt die Begründung durch exaktes Kürzen.

Beispiel aus der Herleitung · Bei t = 2 und b = 1/2 sind die Gewichte 2, 1 und 2. Die Beiträge 16, 1 und 1/16 ergeben zusammen 1.

[Rechenkontrollen](../evidence/kron/examples.json) und [Lean-Reproduktion](../evidence/kron/reproduction.json) zu den [festen Eingaben](../evidence/kron/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Auch eine verschwindende Gram-Determinante ist erlaubt. Da jedes Gewicht positiv ist, verschwindet dann das gesamte Produkt.
