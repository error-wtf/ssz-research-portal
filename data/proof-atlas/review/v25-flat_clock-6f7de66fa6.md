# CarmenCore.V25.Timing.flat_clock

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Auswertung der flachen Diagonalform auf (c,cβ,0,0), mit umgekehrtem Vorzeichen und Division durch c². Der Satz verlangt c≠0, physikalisch c>0.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 8 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'p': 1, 'm': 4, 'c': -3}`, beobachtet `['0.64']`, erwartet `['0.64']`.

Für eine gekrümmte Metrik ändern sich die Koeffizienten. Hier werden beide auf eins gesetzt.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
