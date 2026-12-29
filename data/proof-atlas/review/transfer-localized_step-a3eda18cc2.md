# PTATG.ScaleTransfer.localized_step

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei a = 1, b = −1 und r = 1/2 wächst das Quadrat von 1 auf 9/4. Die Änderung 5/4 ist die Summe aus 1/4 und 1. Das umgekehrte Vorzeichen vor dem Kreuzterm würde dagegen einen Rückgang vorhersagen. Schon das Vorzeichen von b kann die Wirkung umkehren. Bei r = 0 verschwindet die Änderung für jedes a und b.

Beispiel aus der Herleitung · Für a = b = 1 und r = 0,5 beträgt der quadratische Beitrag 0,25. Der Kreuzterm −1 ergibt eine Änderung von −0,75. Das neue Quadrat ist damit 0,25.

[Rechenkontrollen](../evidence/transfer/examples.json) und [Lean-Reproduktion](../evidence/transfer/reproduction.json) zu den [festen Eingaben](../evidence/transfer/inputs.json). SHA-256 der Quelle `47c278a3d2f3a5d418f1d42b74712cc1183fa9a1059e85065c06478d1f7f9ff0`.

Lean prüft die reelle Polynomidentität. Die Zuordnung zu den arithmetischen Summen setzt die verkleinerte Grenze N/p voraus. Ob die integrierten Kreuzterme über viele Primzahlen ausreichend kompensieren, bleibt offen.
