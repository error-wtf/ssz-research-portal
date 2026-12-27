# SSZ.V26.Euler.log_cot_half_eulerAngle

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus cot(θ/2)=exp η folgt durch den reellen Logarithmus unmittelbar η. Für θ=2π/3 ergibt sich ln(1/√3)=−ln √3. Die Formel nutzt einen positiven Kotangens. Beliebige periodische Winkel ohne festgelegten Zweig wären keine eindeutige Koordinate.

Beispiel aus der Herleitung · Bei η=−ln 2 beträgt der Kotangens 1/2. Sein Logarithmus ist wieder −ln 2. Für θ=π/2 wird η=0 rekonstruiert.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Hier ist die Zusammensetzung mit Ausgangspunkt η bewiesen. Für eine Bijektion muss zusätzlich jeder zulässige Ausgangswinkel zurückgewonnen werden.
