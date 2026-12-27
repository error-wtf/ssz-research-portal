# SSZ.V26.Euler.invCayley_cayleyZ

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für z=(q+i)/(q−i) sind z+1=2q/(q−i) und z−1=2i/(q−i). Damit liefert i(z+1)/(z−1) genau q. Selbst q=−1 ergibt über z=−i wieder −1. Bewiesen ist die Rückrichtung für jedes reelle q. Eine zweiseitige Umkehrung auf der gesamten komplexen Ebene ist ausgeschlossen.

Beispiel aus der Herleitung · Bei r=2 ist z=0,6+0,8i und der Rückweg ergibt 2. Bei r=0 ist z=−1 und der Rückweg ergibt null.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Gezeigt ist die Zusammensetzung auf der reellen Eingabeseite. Sie macht C nicht zu einer Bijektion von ℝ auf die ganze komplexe Ebene.
