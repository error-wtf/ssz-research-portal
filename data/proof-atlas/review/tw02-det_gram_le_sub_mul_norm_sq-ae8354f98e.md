# GreenV11.B1.TwistedLattice.det_gram_le_sub_mul_norm_sq

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Mit (t,1,0)ᵀ und (0,t,1)ᵀ ist die Gesamtmatrix obere Dreiecksmatrix mit Diagonale eins. Ihre Gram-Determinante bleibt eins, während die Schranke auf (1+t²)² wächst. Bei starken Überlappungen der Spalten kann das Produkt der Normquadrate das tatsächliche Volumenquadrat deutlich überschätzen.

Beispiel aus der Herleitung · Für Θ₁ = I₃, Y = (1,0,0)ᵀ und die beiden Spalten (2,1,0)ᵀ und (0,2,1)ᵀ ist Δ([Y ∣ U]) = 1. Beide Normquadrate sind 5, die Schranke 25 und der Abstand 24.

[Rechenkontrollen](../evidence/tw02/examples.json) und [Lean-Reproduktion](../evidence/tw02/reproduction.json) zu den [festen Eingaben](../evidence/tw02/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei t = 0 bilden die drei Spalten die Einheitsmatrix. Die Schranke und die Gram-Determinante sind dann beide eins.
