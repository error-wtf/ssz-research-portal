# SSZ.V32.areal_jet

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Mit u=w−w² ist 3u²=3w²−6w³+3w⁴. Der lineare Term −2u liefert weitere 2w². Bei w=1/2 ergeben beide Darstellungen exakt 11/16. Der Rest w³(3w−6) gilt für das eingesetzte Polynom. Ein Fehler einer vorgelagerten Näherung an die reale Metrik ist darin nicht enthalten.

Beispiel aus der Herleitung · Bei w=0,2 ist u=0,16. Das volle Polynom liefert 0,7568. Die quadratische Entwicklung ergibt 0,8 und der Rest −0,0432.

[Rechenkontrollen](../evidence/field/examples.json) und [Lean-Reproduktion](../evidence/field/reproduction.json) zu den [festen Eingaben](../evidence/field/inputs.json). SHA-256 der Quelle `63cda7233dd55f994d6a73f89678dd1a05a8a64c0a3e7fb2fe17321bad5688a1`.

Die Gleichung ist für jedes reelle w gültig. Eine Näherung entsteht erst durch Weglassen des ausgewiesenen Rests. Weitere Terme einer zugrunde liegenden Funktion werden hier nicht abgeschätzt.
