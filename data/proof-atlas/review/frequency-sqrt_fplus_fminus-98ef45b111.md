# SSZ.V26.Freq.sqrt_fPlus_fMinus

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus f₊f₋=f₀² folgt zunächst √(f₊f₋)=abs(f₀). Die positive Referenz wählt das richtige Vorzeichen, etwa √(9·4)=6. Ohne eine Vorzeichenbedingung wäre auch −6 eine Lösung der quadratischen Gleichung.

Beispiel aus der Herleitung · Bei f=10 Hz und u=2 entstehen 20 Hz und 5 Hz. Die Wurzel aus 100 Hz² beträgt 10 Hz. Für u=1 sind beide Einzelfrequenzen ebenfalls 10 Hz.

[Rechenkontrollen](../evidence/frequency/examples.json) und [Lean-Reproduktion](../evidence/frequency/reproduction.json) zu den [festen Eingaben](../evidence/frequency/inputs.json). SHA-256 der Quelle `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.

Die Referenz wird hier aus einem bereits als reziprok vorausgesetzten Paar gelesen. Wird sie erst durch diese Wurzel festgelegt, entsteht kein unabhängiger Test der Produktbeziehung.
