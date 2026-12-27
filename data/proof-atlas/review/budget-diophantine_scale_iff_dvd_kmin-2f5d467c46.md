# SSZ.V27.CanonicalBudget.diophantine_scale_iff_dvd_kMin

Codex-Review und Numerik-Agent, interne mathematische und numerische Gegenprüfung. Keine externe Begutachtung.

Für k>0 muss m=2kab/(a+b) gelten. Der vollständig gekürzte Bruch 2ab/(a+b) hat bei teilerfremden a,b den Nenner kMin. Für (5,3) ist der Bruch 15/4, also gelingt die Ganzzahligkeit genau bei Vielfachen von 4. Für (2,2) wäre kMin=2, obwohl k=1 bereits m=2 ergibt. Das zeigt, warum die Teilerfremdheit wesentlich ist.

Beispiel aus der Herleitung · Bei k=5 ist 12k/5=12. Bei k=6 bleibt der Rest zwei im Zähler modulo fünf.

[Rechenkontrollen](../evidence/budget/examples.json) und [Lean-Reproduktion](../evidence/budget/reproduction.json) zu den [festen Eingaben](../evidence/budget/inputs.json). SHA-256 der Quelle `52a44d4f804f9a51934f3cd58ae7f12c23f8aed4f71c6733d77e82d1e6a77785`.

Ohne Teilerfremdheit können weitere Kürzungen möglich sein.
