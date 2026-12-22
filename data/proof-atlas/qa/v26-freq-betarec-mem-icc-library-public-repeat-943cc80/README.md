# Bibliotheks-Repeat für C3 `943cc80`

`report.json` erreicht erneut **207/207 PASS** und ist **byte-identisch** zum C2-Bibliotheksreport: SHA-256 `776f21bbe801602d20adfad6c71d3801de919bac29c08ac858e524668c6ca72c`. Enthalten sind 6.909/6.909 Deklarationen über 70/70 Seiten, 40 Kurationsdatensätze auf 36 HTML-Seiten, fehlende 0 und zusätzliche 0. Die neun bekannten Bestands-`samplePageErrors` bleiben unverändert sichtbar; Hauptlisten haben keine Browserfehler.

Screenshots werden nicht als byte-identisch ausgegeben:

- Desktop SHA-256 `8574a119222499ad3f2099bfb24996adde5d52bef244e29fc2a6337aeb0bfb3c`; RGB-Vergleich zum C2-Bild: 572 unterschiedliche Pixel, maximale Kanaldifferenz 46, Bounding Box inklusiv `[21,36,61,76]`.
- Mobile SHA-256 `855e6cfe3b1cba2b00bd10f3bc504f89324340c6f1b2aa7942ac038d3af34070`; RGB-Vergleich: 142 unterschiedliche Pixel, maximale Kanaldifferenz 16, Bounding Box inklusiv `[21,16,60,55]`.

Alle Pixeldifferenzen liegen in den angegebenen kleinen Logo-Regionen. Die genauen Messwerte und Hashes stehen in `data/proof-atlas/qa/v26-freq-betarec-mem-icc-repeat-comparison-c2-c3.json`; keine Pixel- oder Byte-Identität wird behauptet.
