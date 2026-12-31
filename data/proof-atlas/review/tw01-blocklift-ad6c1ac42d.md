# GreenV11.B1.TwistedLattice.blockLift

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für γ = t ist die zweite Spalte (t,2t)ᵀ. Ihr unterer Eintrag ist stets doppelt so groß wie ihr oberer. B kann rechteckig sein. Die Konstruktion garantiert weder eine quadratische Form von B selbst noch unabhängige Spalten.

Beispiel aus der Herleitung · Bei Θ = I₂, Y = (1,0)ᵀ, U = (1,2)ᵀ, C = [3] und γ = 2 sind die Spalten von B gleich (3,0)ᵀ und (2,4)ᵀ.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei γ = 0 wird die gesamte zweite Spalte null. Die erste bleibt (3,0)ᵀ.
