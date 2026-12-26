# Finale lokale Pre-Deployment-QA — drec_pos-fca6caf990

Stand: 2026-12-22T14:26:50.530000+00:00
Base: http://127.0.0.1:53773
Modus: `pre` auf dem endgültigen C1-Kandidaten nach korrigiertem Ingest aus dem Portalverzeichnis.

Ergebnis: **174/174 Checks PASS** (`report.json`, SHA-256
`391a2c368336a57c94cf0840e3a7a2dfa2828354a062ba141f0acd27c26f9e3a`).
Keine Konsolen-, Seiten- oder Response-Fehler.

Diese Wiederholung wurde nötig, weil der erste Ingest aus dem falschen Arbeitsverzeichnis
leere Player-Bundles erzeugt hatte. Der verworfene Zwischenstand wurde niemals committet;
die Korrektur ist in `../v26-freq-drec-pos-local-pre/README.md` dokumentiert. Der finale
Ingest meldet `source_players=6908`, `curated_players=38`, `full_14_of_14=37` und
1275 Einträge in `players/ssz-v26-v27.json`. Die Queue steht weiterhin auf 13/14 mit
allein offenem `publicly_reachable=false`; `publicEvidence=null`.

Geprüft wurden die finale Seite SHA-256
`c9717b81c2f07fecf332aada0aa620d9655abfe047d744c1424181e90b3d7ffc`, alle Mathematik-,
Pin-, Reproduktions-, Negativkontroll-, Historien- und HTTP-Artefakte sowie sämtliche
Desktop/Mobile-Interaktionen, Proof Player, Presets und der default-off Sister-Check.
Der vorherige lokale Pre-Lauf 174/174 bleibt unter `../v26-freq-drec-pos-local-pre/`
mit Report `826c676804ad3267963479a67787f3fb24f61de62498fd063bd52ba573d3fd03` erhalten.

Dieser lokale Pre-Lauf ist kein öffentlicher Nachweis. C1/Deployment und öffentliche
Pre-QA folgen nach den Commit-Scans; Post-QA und Bibliotheksintegration bleiben offen.
