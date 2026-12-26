# Lokale Pre-Deployment-QA — drec_pos-fca6caf990

Stand: 2026-12-22T14:24:21.466000+00:00
Base: http://127.0.0.1:40557
Modus: `pre` nach unabhängigem Review Turn 1/2, verified-Kuration und Ingest 13/14.

Ergebnis: **174/174 Checks PASS** (`report.json`, SHA-256
`826c676804ad3267963479a67787f3fb24f61de62498fd063bd52ba573d3fd03`).
Keine Konsolen-, Seiten- oder Response-Fehler.

Geprüft wurden die finale Seite SHA-256
`c9717b81c2f07fecf332aada0aa620d9655abfe047d744c1424181e90b3d7ffc`,
alle Mathematik-, Pin-, Reproduktions-, Negativkontroll-, Historien- und HTTP-Artefakte,
die verified-Kuration mit `publicEvidence=null`, die Queue mit einzig offenem
`publicly_reachable=false` sowie sämtliche Desktop/Mobile-Interaktionen, Proof Player,
Presets und der default-off Sister-Check.

Die wissenschaftliche Integritätsprüfung meldete vorher
`SCIENTIFIC_INTEGRITY_OK schema2=10 legacy-not-assessed=28`.
Dieser lokale Pre-Lauf ist kein öffentlicher Nachweis. C1/Deployment und öffentliche
Pre-QA folgen erst nach den Commit-Scans; Post-QA und Bibliotheksintegration bleiben offen.

**Ingest-Arbeitsverzeichnis-Korrektur:** Mehrere erste Ingest-Aufrufe liefen aus dem
Elternverzeichnis statt aus dem Portalverzeichnis. Dadurch löste `../beweise-repo` falsch auf,
die Source-Step-Extraktion fand keine Dateien und schrieb leere Player-Bundles. Diese
Zwischenstände wurden verworfen und niemals committet. Der finale Ingest lief aus dem
Portalverzeichnis: `source_players=6908`, `curated_players=38`,
`full_14_of_14=37`; `players/ssz-v26-v27.json` enthält wieder 1275 Einträge, davon
`drec_pos-fca6caf990` mit kuratierter Seite, Kernel 8/153 und zwei Quellschritten.
Nur die fremden Domain-Zeitstempel wurden anschließend zurückgenommen.
