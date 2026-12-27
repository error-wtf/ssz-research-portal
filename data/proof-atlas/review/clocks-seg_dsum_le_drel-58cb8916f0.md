# SSZ.V26.Dual.seg_dSum_le_dRel

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Aus V≥0 folgt D_sum²≤D_rel². Beide Faktoren sind nichtnegativ. Bei zwei Einheitssegmenten mit β=±1/2 und c=1 sind die Laufzeiten jeweils 8/3, also D_sum=√3/2 und D_rel=1. Konstante Segmentgeschwindigkeiten erlauben Gleichheit. Für ein beliebiges positives T₀ außerhalb der Profilvorgabe kann sich die Reihenfolge umkehren.

Beispiel aus der Herleitung · Für u=0,6 und w=−0,6 erhält man Drel=1 und Dsum=0,8. Setzt man u=w=0,6, betragen beide Höhen 0,8.

[Rechenkontrollen](../evidence/clock-selection/examples.json) und [Lean-Reproduktion](../evidence/clock-selection/reproduction.json) zu den [festen Eingaben](../evidence/clock-selection/inputs.json). SHA-256 der Quelle `cdf761f65a9088064d1fa4975b4ee54b51f935fbe39179f44d55de6fa90add3b`.

Die Höhendifferenz Drel−Dsum ist im Allgemeinen von V verschieden, weil V zusätzlich den Faktor Drel+Dsum enthält. Ohne die Profilannahmen ist auch die Reihenfolge der Höhen offen.
