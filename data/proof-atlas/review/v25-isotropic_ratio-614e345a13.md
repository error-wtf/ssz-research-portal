# CarmenCore.V25.Timing.isotropic_ratio

Codex Browser-Agent, interne mathematische Gegenprüfung mit mpmath. Keine externe Begutachtung.

Numerische Quadratur von I = ∫₀¹ 1/(1−β²u²) du. Für β=0 gilt I=1. Das Integral ergibt sonst atanh(β)/β.

Die [Beispielreihe](../evidence/v25-optics/examples.json) umfasst für diese Aussage 4 Kontrollen mit 65 Dezimalstellen Rechenpräzision. Erster Eingabefall `{'p': 1, 'm': 4}`, beobachtet `['0.5']`, erwartet `['0.5']`.

Die Reihe 1+β²/3+β⁴/5+… gilt für −1<β<1. Im Diagramm steht der geschlossene Wert.

[Lean-Reproduktion](../evidence/v25-optics/reproduction.json) für die [festgelegten Quellen](../evidence/v25-optics/inputs.json). SHA-256 der Datei `f8fbe986e6c5db54e3c9edf6c506921560c9cfde75568f351e8ebf16376445c0`. Die numerischen Kontrollen veranschaulichen die Aussage im Modell.
