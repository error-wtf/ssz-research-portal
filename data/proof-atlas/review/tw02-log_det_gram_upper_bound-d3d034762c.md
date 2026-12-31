# GreenV11.B1.TwistedLattice.log_det_gram_upper_bound

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Für variables t hat W Determinante eins. Beide Zusatzspalten haben Normquadrat 1+t², sodass der Abstand 2 ln(1+t²) beträgt. Die Positivität der Determinanten ist für die Logarithmierung wesentlich. Die vorherige multiplikative Ungleichung allein garantiert sie nicht.

Beispiel aus der Herleitung · Für Θ₁ = I₃ und W mit Spalten (1,0,0)ᵀ, (2,1,0)ᵀ und (0,2,1)ᵀ gilt c = 0 und b_short = ln 5. Der tatsächliche Logarithmus ist 0, die Schranke und der Abstand betragen 2 ln 5.

[Rechenkontrollen](../evidence/tw02/examples.json) und [Lean-Reproduktion](../evidence/tw02/reproduction.json) zu den [festen Eingaben](../evidence/tw02/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Ersetzt man beide Zweien durch t = 0, so gilt b_short = 0. Die obere Schranke wird exakt erreicht.
