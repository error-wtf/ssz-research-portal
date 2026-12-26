# CarmenCore.V25.Timing.ring_speed

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Die beiden Kehrwerte haben den gemeinsamen Nenner c²−v². Die Summe ist proportional zu c, die Differenz zu v. Stationärer Ring erforderlich.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 4 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'L': 3, 'c': 7, 'v': -6}`, beobachtet `['-0.8571428571428571428571']`, erwartet `['-0.8571428571428571428571']`.

Bei zeitabhängiger Rotation sind Umlaufzeiten Integrale. Ihr Verhältnis bestimmt im Allgemeinen keine momentane Geschwindigkeit.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
