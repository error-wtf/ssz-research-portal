# SSZ.V26.MultiEuler.sphere_invariant_3d

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Setze c=5 und v=(1,2,2). Die räumliche Quadratsumme beträgt 9. Normiert erhält man 9/25, die vierte Koordinate ergänzt mit ihrem Quadrat 16/25 genau auf eins. Die vier Komponenten liegen auf der Einheitssphäre S³ im vierdimensionalen Koordinatenraum. Vorausgesetzt sind c≠0 und ein Geschwindigkeitsquadrat strikt unter c².

Beispiel aus der Herleitung · Bei (u,v,w)=(0,3; 0,4; 0) ist q=1/4. Die vierte Koordinate ist √3/2, ihr Quadrat 3/4.

[Rechenkontrollen](../evidence/euler/examples.json) und [Lean-Reproduktion](../evidence/euler/reproduction.json) zu den [festen Eingaben](../evidence/euler/inputs.json). SHA-256 der Quelle `8f28e6f1116bc6380f4b82633bc73aa6031b8360515be188a5c40befd8be5dca`.

Die Regler sind auf Beträge bis 0,55 beschränkt, damit selbst 3·0,55²<1 bleibt. Die formale Aussage erfasst alle zulässigen Geschwindigkeiten innerhalb des Balls.
