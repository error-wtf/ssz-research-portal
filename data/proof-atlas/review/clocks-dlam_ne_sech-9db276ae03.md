# SSZ.V26.Selection.Dlam_ne_sech

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Gleichheit von Funktionen müsste an jeder Stelle gelten. Bei η=1 ist tanh⁴(1)>0 und für jedes λ>0 der Quotient Dλ(1)/sech(1) strikt kleiner als eins. Dieser einzelne Zeuge widerlegt die Gleichheit. Der Satz trennt die Familie für λ>0 von sech. Die im Modulkommentar erwähnte Glattheit und strenge Antitonie werden dort nicht als eigene Lean-Sätze bewiesen.

Beispiel aus der Herleitung · Für L=1 genügen die Werte 0,4629 und 0,6481 als Illustration. Der strikte Beweis gilt auch bei beliebig kleinem positivem L.

[Rechenkontrollen](../evidence/clock-selection/examples.json) und [Lean-Reproduktion](../evidence/clock-selection/reproduction.json) zu den [festen Eingaben](../evidence/clock-selection/inputs.json). SHA-256 der Quelle `f2ba6df949958d2196a15a6a3463b3e8fa021642d818224d50fa972668b068c5`.

Das Gegenbeispiel betrifft die hier überprüften Eigenschaften. Das Modul enthält keine eigenen Sätze zur strikten Monotonie oder Glattheit. Ein zusätzliches Auswahlprinzip könnte die Familie weiter einschränken.
