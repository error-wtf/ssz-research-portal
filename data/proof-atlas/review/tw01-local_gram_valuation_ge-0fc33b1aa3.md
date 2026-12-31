# GreenV11.B1.TwistedLattice.local_gram_valuation_ge

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Allgemein ergibt B = diag(2^k,1) die Gram-Determinante 2^(2k). Ihre Bewertung 2k erklärt exakt den Abstand zwischen 2 und der Schranke 2 − 2k. Die lokale Ganzheit allein erzwingt keine Gleichheit. Eine positive Bewertung von det(BᵀB) lässt die Schranke strikt unter dem tatsächlichen Wert liegen.

Beispiel aus der Herleitung · Bei p = 2, W = Θ₂ = I₂, Θ₁ = diag(2,1), C = [2] und γ = 1 ist die Schranke 2 − 2 = 0. Die Bewertung von Δ₁ = 4 ist 2. Der Abstand beträgt 2.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Für C = [2^k] mit k = 0 wird die Schranke 2 erreicht. Die transformierte Matrix ist dann die Einheitsmatrix.
