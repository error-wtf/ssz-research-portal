# Öffentliche QA `a4-2fa23dbcce` nach Content-Deployment `a53b805`

Content-Commit: `a53b805733786c0df27a1de5ee6bda2e62b7452b`
Pages-Run: `51014400093`, `success`
Deployment-Metadatum: `2026-12-22T08:47:29Z`

## Tatsächlicher Live-Nachweis

Vor der Evidence-Registrierung wurden von der öffentlichen HTTPS-URL geladen:

- `proofs/totderiv-a4.html`: HTTP 200, 48.028 Bytes, byte-identisch mit der
  lokalen Seite, SHA-256
  `5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87`;
- `data/proof-atlas/curation/a4-2fa23dbcce.json`: identisch mit dem C1-Datensatz,
  Schema 2, `publicEvidence=null` und `transferBasis.freshEigenLeanRun=false`;
- Schwester-Review und Goldset: jeweils byte-identisch;
- `deployment.json`: `portalCommit=a53b805…`, `publishedAt=2026-12-22T08:47:29Z`.

Erst danach wurde `publicEvidence` mit checkedAt `2026-12-22T08:48:30.069825+00:00`,
Content-Commit, Deployment-Zeitpunkt und diesem Evidence-Verzeichnis registriert.
Der echte Ingest bewertete das Item anschließend mit 14/14 und `nextActions=[]`;
`fullyComplete14of14=30` und `publicly_reachable=30` bei weiterhin 6.909
Deklarationen. Worker `active=null` und History
`completed_evidence_validated`.

## Öffentlicher Browserlauf

- Shared-Page-Suite: **179/179 Checks** (`shared/report.json`).
- Eigene Schwester-Suite: **37/37 Checks** (`report.json`).
- Frisch assertierte Byte-Identität beider Quelldateien, 6.714 Bytes,
  SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`.
- Browser: Schwester-Item und eigen/ssz-Quelllink, fünf Player-Schritte,
  `a4(3,5)=7.5`, Vorwärtsnavigation und mobile Darstellung ohne Overflow.
- Öffentlicher Datensatz: Identität, Quelle, Schema 2, Integrity Audit,
  Review und Goldset tatsächlich abrufbar.
- Null Console-, Page- und Response-Fehler in den ausgewerteten Läufen.

## Rollout-Grenze und finale Abnahme

Während dieses C1-Laufs war der Remote-Datensatz absichtlich noch
`publicEvidence=null`; die QA akzeptierte diesen Rollout-Zustand ausdrücklich.
Der lokale Datensatz enthielt nach dem oben dokumentierten Live-Nachweis bereits
die registrierte Evidence. C2 veröffentlicht genau diese Registrierung.

Nach dem C2-Deployment muss derselbe QA-Lauf byte-identisch wiederholt werden.
Zusätzlich sind dann remote `publicEvidence.contentSha256=5ac8084a…`, das
öffentliche Queue-Item `complete=true` mit leeren `nextActions` und die
Gesamtzähler 30/30 verbindlich zu assertieren. Diese abschließende Remote-Prüfung
wird nicht durch den C1-Bericht vorweggenommen.

## Wissenschaftliche Grenzen

Die historische Receipt- und Reproduktions-Evidenz bleibt der projekte-Einheit
zugeordnet und gilt hier nur über Byte-Identität. Kein eigener eigen/ssz-Lean-Lauf,
kein Gesamtdatei-Erfolg, keine allgemeine Versionsunabhängigkeit, keine
Uhrenselektion, keine empirische Vorhersage und kein unabhängiger Nanoda-Replay.
`#print` zeigt sorryAx für drei Derivationstheoreme; vier weitere Helper-Beweise
schlugen ebenfalls fehl. Offene RH-, M1/T09- und SSZ-Probleme bleiben offen.
