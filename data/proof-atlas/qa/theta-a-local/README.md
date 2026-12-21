# Lokale Pre-Deployment-Evidenz für `ThetaSeriesDifferentiation.A`

**Scope:** ausschließlich lokale Prüfung von `a-4ca9f74256`; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-Abschluss.

- Proof-Seite: `proofs/theta-a.html`
- Seiten-SHA-256: `60031e20fa398ad3302315ec2647c193bb3f1bd20ba3677335e6008042351435`
- Checkpoint: `2026-12-21T22:28:29.694574Z`

## Ergebnisse

- `theta-a-report.json`: **41/41** deklarationsspezifische Browser-/Mathematikchecks, einschließlich vier 80-stelliger Decimal-Referenzen, sichtbarem Tail, endlicher Differenz, Player und Mobile; keine Konsolen-, Seiten- oder Response-Fehler.
- `general-report.json`: **27/27** Gesamtportal-Checks.
- `mellin-report.json`: **16/16** Mellin-Regressionen.
- Vollständige Python-Suite: **70/70** Tests (9 opt-in Browser-Regressionen separat mit `PROOF_ATLAS_TEST_BASE` ausgeführt: **9/9**).
- Zwei unabhängige mathematische Read-only-Reviews: jeweils `passed=true`; Details in `data/proof-atlas/review/theta-a.md`.
- JavaScript-Utility-/Syntaxchecks und `validate_provenance.py`: erfolgreich; sieben Review-Evidence-Pins validiert.

## Screenshots

- `theta-a-series-desktop.png`: endliche Gauß-Reihe, aktuelle Parameter und Termbeiträge.
- `theta-a-desktop.png`: gewichtete Identität und Ableitungsplot.
- `theta-a-mobile.png`: mobile Reihe und Parameter bei 390 px.

Alle drei Aufnahmen wurden visuell geprüft. `content-hashes.json` bindet die Seite und die versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
