# SSZ.V26.Freq.tickProperTime_eq_meanTime_div_tickGamma

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Der Quotient aus mittlerer Zeit und Tickfaktor γ kürzt die Summe der Zähler heraus. Bei (9,4) und f₀=2 ist (13/4)/(13/12)=3. Für den Vergleich verlangt Lean positive Zähler sowie f₀>0. Die Formel ist eine algebraische Beziehung der definierten Zeiten.

Beispiel aus der Herleitung · Bei n=16, m=4 und f=10 Hz ist t̃=1 s und γₜ=1,25. Division ergibt 0,8 s, genau wie die direkte Produktwurzel.

[Rechenkontrollen](../evidence/frequency/examples.json) und [Lean-Reproduktion](../evidence/frequency/reproduction.json) zu den [festen Eingaben](../evidence/frequency/inputs.json). SHA-256 der Quelle `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.

Alle Nenner sind durch die positiven Zählungen und die positive Referenz gesichert. Eine Division durch einen verschwindenden Tickfaktor würde diese Herleitung unterbrechen.
