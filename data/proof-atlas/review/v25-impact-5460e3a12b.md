# CarmenCore.V25.Scattering.impact

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Die Definition ist eine skalierte Kotangente. Rückrechnung mit atan2 auf dem physikalischen Ast (0,π) prüft den Halbwinkel und die Normierung.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 3 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'kappa': 3, 'E': 1, 'theta': '.01'}`, beobachtet `['0.01']`, erwartet `['0.01']`.

Der Grenzwert bei θ→0 ist unbeschränkt. Die Definition setzt die Coulombbahn voraus und enthält keine Messdaten.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `8436febf8ab2ca573f12e4b110624c2a8635417f7f66a031ebf1cef6da34d435`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
