# SSZ.V26.Euler.invCayley

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Auflösen von z(q−i)=q+i ergibt q(z−1)=i(z+1). Für z=i erhält man q=1 durch i(i+1)=i−1. Bei z=1 versagt die Umkehrung. Bei einem beliebigen komplexen Eingang muss der Rückgabewert weder reell noch positiv sein.

Beispiel aus der Herleitung · Bei θ=π/2 ist z=i. Die Formel liefert q=1. Bei z=0,6+0,8i erhält man 1,6/0,8=2.

[Rechenkontrollen](../evidence/cayley/examples.json) und [Lean-Reproduktion](../evidence/cayley/reproduction.json) zu den [festen Eingaben](../evidence/cayley/inputs.json). SHA-256 der Quelle `ebe158513f2ca8c4209a1f49ca0b124b396a2c0ce929e925bee3cbcfd4815c9d`.

Am Punkt z=1 gibt es keine endliche inverse Koordinate. Für allgemeine komplexe Eingaben außerhalb der Kreislinie kann der Rückgabewert komplex sein.
