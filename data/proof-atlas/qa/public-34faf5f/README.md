# Öffentliche QA (Pre-Evidence) — neg_one_lt_betarec-cc139fe721

Stand: 2026-12-22T13:30:22.972000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 34faf5f0649f5c74267824efc638870c3126f7c5,
Run 51069627834 success, veröffentlichte Metadaten publishedAt 2026-12-22T13:29:05Z,
Deploy-Schritt abgeschlossen 2026-12-22T13:29:33Z (deployment.json).

Skript: scripts/qa_v26_freq_neg_one_lt_betarec_page.py (Modus pre). Ergebnis: 134/134
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json, SHA-256
8bb2d4fd14458f9402f55f18c4a1b19d78cd3a18e2f150c5907387a789fd83fd),
keine Konsolen-, Seiten- oder Response-Fehler.

Öffentlich verifiziert wurden insbesondere:

- Seite HTTP 200 und byte-identisch, SHA-256
  3340f36d09e56d79af74d0e30d4910cd4d6d61c5cdc002abd853a3edd01f650b;
- unterer offener Endpunkt −1, positiver Abstand β+1=2u/(u+1)>0,
  sieben exakte rationale Presets, beide unabhängigen Rechenwege,
  u-/f₀-Slider und f₀-Unabhängigkeit;
- untere Gegenbeispiele und totalisierte Divisionsdegeneration;
- 3-Schritt-Player entlang unfold/rw/linarith mit Formel-Sync,
  Play/Pause/Reset und Mobile 390x844 ohne horizontalen Overflow;
  Screenshots desktop.png/mobile.png;
- alle referenzierten Pin-, Reproduktions-, Historien-, Review- und
  Kurationsartefakte öffentlich HTTP 200;
- öffentlicher Pre-Evidence-Zustand: 36 Kurationsdatensätze, aber weiterhin
  fullyComplete14of14=35 und publicly_reachable=35; diese Einheit 13/14 mit
  publicEvidence=null.

Nach dieser Evidenz wird publicEvidence registriert (C2); der finale öffentliche
Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
