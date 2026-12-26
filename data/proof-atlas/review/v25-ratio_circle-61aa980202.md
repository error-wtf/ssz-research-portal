# CarmenCore.V25.Timing.ratio_circle

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Einsetzen von q²=p/m und positive Wurzel. Gegenprobe über den doppelten Winkel 2 arctan(q).

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 4 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'p': 1, 'm': 4}`, beobachtet `['-0.6', '0.8']`, erwartet `['-0.6', '0.8']`.

q und 1/q spiegeln β bei unverändertem D. Die Endpunkte werden nur im Grenzwert erreicht.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
