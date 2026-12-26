# CarmenCore.V25.Scattering.inverse_slope

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Auf fallendem Ast ersetzt −u den Betrag. Produktregel für b². Test mit b=3+a exp(−θ), einschließlich der Nullsteigung. Der Integrationsanker bleibt unbestimmt.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 6 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'theta': '.01', 'a': 0}`, beobachtet `['0.0']`, erwartet `['0.0']`.

Ohne Anker bleibt eine additive Konstante in b² offen. Ein steigender Ast würde das Vorzeichen ändern. Eine eindeutige Metrik folgt daraus nicht.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `8436febf8ab2ca573f12e4b110624c2a8635417f7f66a031ebf1cef6da34d435`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
