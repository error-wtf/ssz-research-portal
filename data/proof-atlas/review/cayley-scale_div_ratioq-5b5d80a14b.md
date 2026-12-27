# SSZ.V26.Euler.scale_div_ratioQ

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Wegen q>0 kann man den Quotienten quadrieren. Aus T²/q²=ab/(a/b)=b² folgt T/q=b. Bei (9,4) liefert 6/(3/2)=4. Für verschwindendes a wäre q=0. Der Rückweg über den Quotienten würde dann b nicht rekonstruieren.

Beispiel aus der Herleitung · Mit a=4 s und b=1 s gilt 2 s geteilt durch 2 gleich 1 s. Bei a=1 s und b=4 s erhält man 2 s geteilt durch 1/2 gleich 4 s.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Wer q und T vertauscht, erhält einen Ausdruck mit falscher Einheit. T ist eine Zeit, q ist dimensionslos.
