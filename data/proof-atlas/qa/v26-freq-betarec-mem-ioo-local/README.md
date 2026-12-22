# Lokale QA — Einheit betarec_mem_ioo-04263ec48b

Stand: 2026-12-22T12:42:34.178000+00:00
Base: http://127.0.0.1:8877 (lokaler Server als error, nach dem Lauf gestoppt)
Skript: scripts/qa_v26_freq_betarec_mem_ioo_page.py (Modus pre)

Ergebnis: 136/136 Checks PASS (report.json, SHA-256
07ced22e649b6853c93cefd8b2efa5a9888047699bbb9a2dbfabc1ed388a8101),
keine Konsolen-, Seiten- oder Response-Fehler. Geprüft wurden unter anderem:

- unabhängige rationale Mathematik für β=(u−1)/(u+1), exakte Beispiele und
  Abstände, strikte Schranken, β(1/u)=−β(u), Grenzannäherung ohne Erreichen
  der offenen Endpunkte sowie f₀-Unabhängigkeit,
- echte Gegenbeispiele (2,−1)→β=3 und (−1,2)→β=−3 sowie die Degeneration
  (1,−1)→2/0=0 ohne Hypothesenunabhängigkeits-Overclaim,
- Pin-/Reproduktions-Hashes, sechs byte-identische Artefakte run1/run2,
  Olean-Hash-Vergleich, 41/41 Axiomprobe und Historien-Blockhash,
- byte-exakte Quell- und HTML-Einbettung, Kurationsdatensatz Schema 2 mit
  publicEvidence=null und Queue 13/14 (einzig publicly_reachable offen),
- HTTP 200 aller verlinkten Artefakte,
- Browser: offene Endpunktmarken, exakte Presets, beide β-Rechenwege und
  deren Differenz, u-/f₀-Slider, 3-Schritt-Player mit Formel-Sync,
  Play/Pause/Reset,
- Mobile 390x844 ohne horizontalen Overflow, Screenshots desktop.png/mobile.png.

Zusätzlich grün: 88 Unittests (9 skipped), 34 Review-Pins, Content-, Claims-,
JSON-Schema-, Scientific-Integrity- und Secret-Prüfungen.
Content-Hashes aller Evidenzdateien: content-hashes.json.
Öffentliche Verifikation folgt nach C1-Deployment in data/proof-atlas/qa/public-<commit>/.
