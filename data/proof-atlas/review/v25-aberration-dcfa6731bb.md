# CarmenCore.V25.Timing.aberration

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

d=p(1−x)+m(1+x)>0. Direkter Boost des Nullvektors (1,x,y,z) und Division durch seine Zeitkomponente prüfen alle drei Komponenten und die Norm.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 16 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'p': 1, 'm': 4, 'direction_before_normalization': [1, 0, 0]}`, beobachtet `['1.0', '0.0', '0.0', '1.0']`, erwartet `['1.0', '0.0', '0.0', '1']`.

Auch für x=±1 bleibt d positiv. Die Rechnung überprüft die Norm der angesetzten Abbildung und setzt die Boostkinematik voraus.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
