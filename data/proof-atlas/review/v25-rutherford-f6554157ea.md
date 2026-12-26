# CarmenCore.V25.Scattering.rutherford

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Das Verhältnis der Ableitungen von Streufläche πb² und Raumwinkel 2π(1−cos θ) liefert den Querschnitt. Betrag wegen fallendem Ast.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 3 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'kappa': 3, 'E': 1, 'theta': '.01'}`, beobachtet `['900015000.1375009226241']`, erwartet `['900015000.1375009226241']`.

Die Herleitung gilt für positive κ und E sowie 0<θ<π. Die Vorwärtsrichtung ist singulär. Das Gesetz allein liefert keinen SSZ-Nachweis.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `8436febf8ab2ca573f12e4b110624c2a8635417f7f66a031ebf1cef6da34d435`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
