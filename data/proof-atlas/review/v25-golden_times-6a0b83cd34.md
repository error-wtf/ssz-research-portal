# CarmenCore.V25.Timing.golden_times

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Aus φ²=φ+1 folgt (φ²−1)/(φ²+1)=φ/(φ+2)=1/√5. Nur bei vorgegebenem Verhältnis.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 2 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'m': 1, 'p': 'm*φ²'}`, beobachtet `['0.4472135954999579392818']`, erwartet `['0.4472135954999579392818']`.

Das Beispiel startet gerundet bei φ. Ein beliebiges Zeitpaar erzwingt dieses Verhältnis nicht.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
