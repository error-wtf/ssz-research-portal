# GreenV11.B1.TensorVolume.chainKron

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei einer einzigen Matrix wird jeder Eintrag mit 1 multipliziert. Nur die Adressen erhalten eine zusätzliche leere Restkoordinate. Die Zahlen im Beispiel zeigen einen einzelnen Eintrag. Bei größeren Faktoren muss man für jeden Block seine Zeilen- und Spaltenadressen beachten.

Beispiel aus der Herleitung · Für t = 2 und b = 3 führt die Folge der Teilprodukte von 2 über 6 zu −6. Die Rekursion liefert übereinstimmend 2·(3·(−1·1)).

[Rechenkontrollen](../evidence/kron/examples.json) und [Lean-Reproduktion](../evidence/kron/reproduction.json) zu den [festen Eingaben](../evidence/kron/inputs.json). SHA-256 der Quelle `121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566`.

Ein ausgewählter Nulleintrag setzt das ganze Eintragsprodukt auf null. Andere Adressen können weiterhin von null verschiedene Werte liefern.
