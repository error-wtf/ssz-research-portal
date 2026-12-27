# SSZ.V26.Selection.Dlam_tendsto_zero

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus cosh η≥exp(η)/2 folgt 0<Dλ(η)≤2 exp(−η) für λ≥0. Schon η>ln 200 garantiert Dλ(η)<0,01. Damit schließt die obere Schranke den Wert gegen null ein. Der Lean-Satz behandelt den Grenzübergang η→+∞. Der analoge Grenzwert bei −∞ folgt zusätzlich aus Geradheit. Bei endlicher Rapidität bleibt der Wert positiv.

Beispiel aus der Herleitung · Bei h=5 und λ=1 ist D₁ ungefähr 0,00496 und die äußere Hülle ungefähr 0,01348. Beide liegen weiterhin über null.

[Rechenkontrollen](../evidence/clock-selection/examples.json) und [Lean-Reproduktion](../evidence/clock-selection/reproduction.json) zu den [festen Eingaben](../evidence/clock-selection/inputs.json). SHA-256 der Quelle `f2ba6df949958d2196a15a6a3463b3e8fa021642d818224d50fa972668b068c5`.

Der Grenzwert bedeutet keine Nullstelle bei endlicher Rapidität. Die Grafik zeigt einen endlichen Ausschnitt, der Beweis benutzt die Schranke auf der ganzen positiven Halbachse.
