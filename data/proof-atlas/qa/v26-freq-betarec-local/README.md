# Lokale QA — Einheit betarec_sq_add_drec_sq-eccf303f41

Stand: 2026-12-22T09:07:56.011753+00:00
Base: http://127.0.0.1:8877 (lokaler Server als error, nach dem Lauf gestoppt)
Skript: scripts/qa_v26_freq_betarec_page.py

Ergebnis: 100/100 Checks PASS (report.json), keine Konsolen-,
Seiten- oder Response-Fehler. Geprüft wurden unter anderem:

- unabhängige mathematische Erwartungen (Einheitskreis für u in {1, 2, 4, 1/4, 1/2, 3.7, 16},
  exakte Beispiele u=4/u=2, Gegenbeispiel f+=2/f-=-1),
- Pin-/Reproduktions-Hashes und Byte-Identität run1/run2,
- Kurationsdatensatz Schema 2 mit publicEvidence=null und Queue 13/14
  (einzig publicly_reachable offen, nextActions=['deploy_and_http_verify']),
- HTTP 200 und Byte-Identität aller verlinkten Artefakte,
- Browser: Presets mit exakten rationalen Ausgaben (u=4: f+=20, f-=5, beta=3/5, D=4/5,
  gamma=5/4; u=1: beta=0, D=1; u=1/4: beta=-3/5), Residuum ~0, Slider,
  5-Schritt-Player mit Formel-Synchronisation, Play/Pause/Reset,
- Mobile 390x844 ohne horizontalen Overflow, Screenshots desktop.png/mobile.png.

Content-Hashes aller Evidenzdateien: content-hashes.json.
Öffentliche Verifikation folgt nach C1-Deployment in data/proof-atlas/qa/public-<commit>/.
