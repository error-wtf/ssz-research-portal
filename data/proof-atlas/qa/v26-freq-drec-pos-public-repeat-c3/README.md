# Repeat auf dem C3-Deployment — drec_pos-fca6caf990

Stand: 2026-12-22T14:34:24.275000+00:00
Base: https://error-wtf.github.io/ssz-research-portal

Deployment: Run `51083318188`, erfolgreich; `deployment.json` nennt Commit
`d130de7f72b41ae25b2e0c4e60d6a86098c2d433` und `publishedAt=2026-12-22T14:32:41Z`.

## Post-QA-Repeat

Ergebnis: **176/176 Checks PASS**, keine Konsolen-, Seiten- oder Response-Fehler.
Report `report.json`, SHA-256
`a10f64220d50fe7de62f564fb96f40a6e60043abe8055dd24343634a1506c30c`.

Der Vergleich mit dem vorherigen Post-Report `ea6234291175cda2adf2bdc7691ef3b5b90adf032d055d1e2596126d3ebe85b7`
zeigte genau eine Differenz: im Detail des Checks `public publicEvidence registered`
ist die in C3 absichtlich aktualisierte `publicEvidence`-Notiz einschließlich
`checkedAt` enthalten. Alle 176 Check-Namen und sämtliche Ergebnisse sind identisch;
Seiten-Hash sowie mathematische und Browser-Ergebnisse sind unverändert. Dieser Report wird
deshalb nicht fälschlich als byte-identisch zum Vorgänger ausgegeben.

## Bibliotheks-Repeat

Ergebnis: **207/207 Checks PASS**. `library-report.json` ist byte-identisch zum
versionierten Bibliotheksreport, beide SHA-256
`02e0d0cfe117cb1c6ade8a96bde7d792fae9d9c8f78382938e5ec2a4c3727215`.
Erneut 6.909/6.909 Deklarationen über 70/70 Seiten, 38 Datensätze auf 34 HTML-Seiten,
keine fehlenden oder doppelten Zeilen und keine Browserfehler.

C4 versioniert genau diesen Repeat, ohne die Kuration zu ändern. Der anschließende
Post-Repeat auf dem C4-Deployment muss deshalb byte-identisch zu `report.json` sein;
dies wird gesondert nachgeprüft.
