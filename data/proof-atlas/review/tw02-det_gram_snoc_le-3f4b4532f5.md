# GreenV11.B1.TwistedLattice.det_gram_snoc_le

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Direkt ergibt sich die Determinante 1·(1+t²) − t² = 1. Die Differenz zur Schranke ist genau das Quadrat des parallelen Anteils t. Bei singulärem G darf man die Formel mit G⁻¹ nicht verwenden. Der separate Kernbeweis erfasst diesen Fall.

Beispiel aus der Herleitung · Für A = (1,0)ᵀ und u = (2,1)ᵀ ist die Gram-Determinante 1. Die Schranke beträgt 5, der Abstand 4.

[Rechenkontrollen](../evidence/tw02/examples.json) und [Lean-Reproduktion](../evidence/tw02/reproduction.json) zu den [festen Eingaben](../evidence/tw02/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei t = 0 steht u = (t,1)ᵀ senkrecht zu A. Die Schranke 1 wird erreicht.
