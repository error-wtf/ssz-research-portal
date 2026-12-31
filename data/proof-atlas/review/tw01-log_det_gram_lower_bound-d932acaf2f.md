# GreenV11.B1.TwistedLattice.log_det_gram_lower_bound

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Hier ist rₚ = 4 konstant und h(r) = −ln 4. Wegen δ = k ln 2 und h(γ⁻²) = 0 erhält man (2 − 2k) ln 2 als untere Schranke. Das Beispiel benötigt nur einen Beitrag bei 2. Für allgemeine Daten muss die gemeinsame Menge alle vier Träger abdecken, damit beim Summieren kein Beitrag verloren geht.

Beispiel aus der Herleitung · Für W = I₂, Θ₁ = diag(2,1), alle Θₚ = I₂ und γₚ = 1 wähle C₂ = [2], d₂ = 1, sonst Cₚ = [1] und dₚ = 0. Die Schranke ist null, der tatsächliche Wert ln 4 und der Abstand 2 ln 2.

[Rechenkontrollen](../evidence/tw01/examples.json) und [Lean-Reproduktion](../evidence/tw01/reproduction.json) zu den [festen Eingaben](../evidence/tw01/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Mit C₂ = [2^k] und d₂ = k erreicht die Schranke bei k = 0 den Wert ln 4. Alle übrigen Daten bleiben gleich.
