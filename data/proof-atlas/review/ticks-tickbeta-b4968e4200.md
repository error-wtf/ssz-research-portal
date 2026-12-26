# SSZ.V27.tickBeta

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Vertauscht man die Zähler, bleibt die Summe gleich und die Differenz wechselt ihr Vorzeichen. Das Paar (1,4) ergibt −3/5. Die Umwandlung nach ℝ vor der Subtraktion verhindert eine Abrundung auf null. Bei (0,0) liefert die Lean-Division null. Diese Konvention beschreibt keine gemessene Asymmetrie.

Beispiel aus der Herleitung · Bei (4,1) erhält man 3/5. Aus (1,4) ergibt sich −3/5. Gleiche positive Zähler liefern null.

[Rechenkontrollen](../evidence/discrete-ticks/examples.json) und [Lean-Reproduktion](../evidence/discrete-ticks/reproduction.json) zu den [festen Eingaben](../evidence/discrete-ticks/inputs.json). SHA-256 der Quelle `6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60`.

Bei (0,0) gibt die totalisierte Division in Lean null zurück. Es gibt dann keine gemessene Umlaufzeit, aus der sich ein Geschwindigkeitswert gewinnen ließe.
