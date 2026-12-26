# CarmenCore.V25.Timing.golden_step

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Die Vierteldrehung hat Phase i und Radius exp(log φ). Der Vergleich prüft Real- und Imaginärteil. Es gibt keine freien Parameter.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 1 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{}`, beobachtet `['7.478942287869225806344e-67', '1.618033988749894848205']`, erwartet `['0', '1.618033988749894848205']`.

Der Satz hat keine Zeitparameter. Nur die markierte Wahl Δ=π/2 ist hier Gegenstand des Beweises.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
