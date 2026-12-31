# GreenV11.B1.TwistedLattice.lower_bound_from_volume_height

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Mit diesen Parametern sind T = 2 und A = 4. Daher ist A+T+V = 10−2h genau der Abstand zwischen rechter und linker Seite der Zielungleichung. Die Volumenschranke V ≤ D(b+E−h) ist eine ausdrückliche Voraussetzung. Der algebraische Schluss liefert keinen eigenständigen Beweis dafür.

Beispiel aus der Herleitung · Für D = 2, b = E = 1, n′ = 1, b_short = 2, b_denom = 0, h = 4, V = 2(2−h), c = 2 und δ = 1 erhält man 2 ≤ 4 mit Abstand 2.

[Rechenkontrollen](../evidence/tw02/examples.json) und [Lean-Reproduktion](../evidence/tw02/reproduction.json) zu den [festen Eingaben](../evidence/tw02/inputs.json). SHA-256 der Quelle `7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e`.

Bei h = 5 beträgt V = −6. Sowohl A+T+V = 0 als auch die Endgleichheit 4 = 4 sind erreicht.
