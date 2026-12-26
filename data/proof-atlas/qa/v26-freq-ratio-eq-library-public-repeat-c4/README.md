# Finaler Bibliotheks-Repeat auf dem C4-Deployment — ratio_eq-a440f61fa6

Stand: 2026-12-22T15:48:04.340000+00:00
Base: `https://error-wtf.github.io/ssz-research-portal`

Ergebnis: **207/207 Checks PASS** (`report.json`, SHA-256 `f36aabc8a5aa55a3f869121b3a4112dccef13f90a611fec5880fb3670d5f9887`).
Der Report ist **byte-identisch** zum C3-Repeat. Die Browser-Walk sammelt erneut
**6909/6909 Deklarationen über 70/70 Seiten** ohne fehlende oder zusätzliche Zeilen;
**39 Kurationsdatensätze auf 35 HTML-Seiten** bleiben unverändert. Die öffentliche
`deployment.json` nennt Commit `feba1731b242cd52f0b6844f045d2b1ed1514e76` und `publishedAt=2026-12-22T15:45:53Z`.

Für die Haupt-Browserlisten gelten keine Konsolen-, Seiten- oder Response-Fehler. Die
separat gesammelten **9 `samplePageErrors`** bleiben exakt gleich: acht CSP-Hinweise auf
`theory.html`/`evidence.html` und ein `metric.html`-Pageerror (`Cannot read properties of
undefined (reading 'title')`). Das ist ein offener Bestandsbefund, keine ratio_eq-Regression
und keine Aussage über ein fehlerfreies Gesamtportal.

## Screenshot-Vergleich C3↔C4

Beide Screenshots sind **nicht byte- oder pixelidentisch**, aber ihre Differenzen sind
ausschließlich auf das animierte Logo begrenzt:

- Desktop: C3 `518b234ec2926f72b6c67212787a48bd729e2a69d1d6f9b699fc2fdd2878d6f6`, C4 `0b44e980c25cec14bde5c4a09910ea3f9b3b5c4f086688fbccfbc6291d0dc9c5`;
  RGB-BBox exklusiv `(21,36,62,77)`, **589 Pixel**, maximale Kanaldifferenz 92.
- Mobile: C3 `e5ae715775fd73e73aa59f21aa3e0483ebd8a276f90428e3a7b1dfe7b51c3008`, C4 `8ca0c4d11dbd5f0bc0180ab4833c25856ed612b53e843a9ae81e05c1608e5fbe`;
  RGB-BBox exklusiv `(21,16,61,56)`, **27 Pixel**, maximale Kanaldifferenz 1.

Live-Browserprüfungen in beiden Viewports melden für `.brand-mark` die CSS-Animation
`ssz-logo-breathe` mit 4,8 s; die lokalisierten Rasterdifferenzen sind damit konsistent.
Der byte-identische 207-Check-Report und alle Interaktionen bleiben unverändert. Diese
Abweichungen werden ausdrücklich nicht als Pixel- oder Byte-Gleichheit ausgegeben.
Details und sämtliche Hashes stehen in `comparison-c3-c4.json` und `content-hashes.json`.
