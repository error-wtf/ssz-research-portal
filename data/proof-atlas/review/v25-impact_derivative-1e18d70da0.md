# CarmenCore.V25.Scattering.impact_derivative

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Ableitung der Kotangente liefert −csc², die innere Ableitung 1/2. Numerische Differentiation mit erhöhter Präzision. In Lean ist die Division durch null totalisiert, E=0 bleibt physikalisch ausgeschlossen.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 3 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'kappa': 3, 'E': 1, 'theta': '.01'}`, beobachtet `['-30000.25000125000496033']`, erwartet `['-30000.25000125000496033']`.

Die formale Ableitung fordert sin(θ/2)≠0. Für die physikalische Interpretation wird zudem E>0 benötigt.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `8436febf8ab2ca573f12e4b110624c2a8635417f7f66a031ebf1cef6da34d435`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
