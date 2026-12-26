# CarmenCore.V25.Timing.passive_cone

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Die Matrix des passiven Boosts hat negative sinh-Terme. Addition und Subtraktion ergeben Faktoren 1/q und q. Ihr Produkt erhält die Minkowski-Norm.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 4 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'p': 1, 'm': 4, 't': 3, 'x': -2}`, beobachtet `['2.0', '2.5', '5.0']`, erwartet `['2.0', '2.5', '5']`.

Ein aktiver Boost mit entgegengesetztem Vorzeichen vertauscht die Faktoren. Die Konvention ist Teil der Aussage.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
