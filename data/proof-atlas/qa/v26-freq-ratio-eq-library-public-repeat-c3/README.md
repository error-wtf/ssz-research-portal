# Bibliotheks-Repeat auf dem C3-Deployment — ratio_eq-a440f61fa6

Stand: 2026-12-22T15:43:50.264000+00:00
Base: `https://error-wtf.github.io/ssz-research-portal`

Ergebnis: **207/207 Checks PASS** (`report.json`, SHA-256 `f36aabc8a5aa55a3f869121b3a4112dccef13f90a611fec5880fb3670d5f9887`).
Der Report ist **byte-identisch** zum C2-Bibliotheksreport. Die Browser-Walk sammelt
**6909/6909 Deklarationen über 70/70 Seiten** ohne fehlende oder zusätzliche Zeilen; der
Kurationsindex enthält **39 Datensätze auf 35 HTML-Seiten**. Die öffentlich gelesene
`deployment.json` nennt Commit `7aed17ef1b715bc10030736b0d7b59ca385b7027` und
`publishedAt=2026-12-22T15:39:35Z`.

Für die Haupt-Browserlisten von `proofs.html` und Mobile gelten keine Konsolen-, Seiten- oder
Response-Fehler. Separat bleiben **9 `samplePageErrors`** auf Bestandsseiten sichtbar: acht
CSP-Hinweise auf `theory.html`/`evidence.html` und ein `metric.html`-Pageerror
(`Cannot read properties of undefined (reading 'title')`). Sie sind exakt gleich den C2-
Diagnosen und dem dRec-Report `02e0d0cfe117cb1c6ade8a96bde7d792fae9d9c8f78382938e5ec2a4c3727215`.
Das ist ein offener Bestandsbefund, keine ratio_eq-Regression und keine Aussage über ein
fehlerfreies Gesamtportal.

## Korrigierter Screenshot-Vergleich

Der Mobile-Screenshot ist byte-identisch (`e5ae715775fd73e73aa59f21aa3e0483ebd8a276f90428e3a7b1dfe7b51c3008`).
Der Desktop-Screenshot ist **weder byte- noch pixelidentisch** zum C2-Bild:
C2 `4e4c1a386ad52e67c51804c86a301a7f1b19a6f9d8315aa1b1aeda459971c2f5`, C3-Repeat `518b234ec2926f72b6c67212787a48bd729e2a69d1d6f9b699fc2fdd2878d6f6`.
Eine frühe RGBA-`getbbox`-Prüfung war methodisch nicht aussagekräftig, weil ihr Alpha-bezogener
Bounding-Box eine leere Box trotz RGB-Differenzen melden kann. Der wiederholte RGB-/NumPy-
Vergleich findet **585 veränderte Pixel**, ausschließlich im Logo-Bereich mit exklusiver
Bounding-Box `(21,36,62,77)`, maximaler Kanaldifferenz 63. Der Live-Browser meldet für
`.brand-mark` die laufende CSS-Animation `ssz-logo-breathe` mit 4,8 s; die lokalisierte
Rasterdifferenz ist damit konsistent. Alle 207 Checks und der Report bleiben byte-identisch.
Diese Abweichung wird nicht als Pixel- oder Byte-Gleichheit ausgegeben.

Details stehen in `comparison-c2-c3.json`; öffentliche und lokale Content-Hashes in
`content-hashes.json`. Der C4-Repeat wird gesondert versioniert und verglichen.
