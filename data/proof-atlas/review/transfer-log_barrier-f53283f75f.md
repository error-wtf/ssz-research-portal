# PTATG.ScaleTransfer.log_barrier

Codex und Numerik-Agent, interne Prüfung der Herleitung und Rechenproben. Keine externe Begutachtung.

Bei a = 1 und x = 1 beträgt der linke Exponent 0 und der rechte 1/2. Unterhalb der Schwelle kann die Ungleichung also scheitern. Bei x = 0 stimmen die Werte ausnahmsweise wieder überein. Der Sonderfall x = 0 rechtfertigt keine Erweiterung auf das ganze Intervall bis zur Schwelle. Für a = 0 und x > 0 gilt exp(−√x) < 1.

Beispiel aus der Herleitung · Für a = 1 ist die Schwelle x = 4. Beide Exponenten haben dort den Wert 2 und ihre Differenz ist null. Bei x = 9 sind sie 6 und 4,5, womit die linke Seite um den Faktor exp(1,5) größer ist.

[Rechenkontrollen](../evidence/transfer/examples.json) und [Lean-Reproduktion](../evidence/transfer/reproduction.json) zu den [festen Eingaben](../evidence/transfer/inputs.json). SHA-256 der Quelle `47c278a3d2f3a5d418f1d42b74712cc1183fa9a1059e85065c06478d1f7f9ff0`.

Der Lean-Satz beweist die quantitative Vergleichsschranke für eine Modellfunktion. Er beschreibt keine konkrete Möbius-Summe. Ob deren Struktur eine stärkere Auslöschung erzwingt, bleibt eine eigenständige Frage.
