# SSZ.V26.MultiEuler.direction_singular_at_zero

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Bei β=0 führen α=0 und α=π/2 beide zum Vektor (0,0). Der verschwindende Vorfaktor löscht die Winkelinformation auch für alle anderen Richtungen. Der Satz belegt die fehlende Eindeutigkeit der Richtung im Ursprung. Die beiden Komponenten selbst sind dort wohldefiniert.

Beispiel aus der Herleitung · Bei 0° und 90° stehen die Richtungsvektoren senkrecht aufeinander. Die zugehörigen Ruhegeschwindigkeiten sind dennoch beide (0,0).

[Rechenkontrollen](../evidence/euler/examples.json) und [Lean-Reproduktion](../evidence/euler/reproduction.json) zu den [festen Eingaben](../evidence/euler/inputs.json). SHA-256 der Quelle `8f28e6f1116bc6380f4b82633bc73aa6031b8360515be188a5c40befd8be5dca`.

Die Mehrdeutigkeit betrifft die Parametrisierung. Der Geschwindigkeitsvektor selbst ist am Ursprung wohldefiniert. Die ersten beiden Kurven zeigen Richtungsanteile vor der Multiplikation mit null.
