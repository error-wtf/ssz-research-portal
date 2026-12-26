# Öffentliche QA (Pre-Evidence) — betarec_mem_ioo-04263ec48b

Stand: 2026-12-22T12:44:27.279000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit f90cc93bbc78ad020cdbe18a2837368371b79cc9,
Run 51060412985 success, veröffentlichte Metadaten publishedAt 2026-12-22T12:43:24Z,
Deploy-Schritt abgeschlossen 2026-12-22T12:43:51Z (deployment.json).

Skript: scripts/qa_v26_freq_betarec_mem_ioo_page.py (Modus pre). Ergebnis: 136/136
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json, SHA-256
de3036e3d8a3d7c827036a0d619fbb43c8baa15b37b43985b73f2adf2a165f0f),
keine Konsolen-, Seiten- oder Response-Fehler.

Öffentlich verifiziert wurden insbesondere:

- Seite HTTP 200 und byte-identisch, SHA-256
  bf2970785bb0d99564cffb4679b8ed051d6a15bd62ab25e3573bb2a9f2869875;
- offene Intervallgrenzen, exakte rationale Presets, beide β-Rechenwege und
  deren Differenz, u-/f₀-Slider sowie die f₀-Unabhängigkeit tatsächlich im Browser;
- 3-Schritt-Player mit Formel-Sync, Play/Pause/Reset und Mobile 390x844
  ohne horizontalen Overflow; Screenshots desktop.png/mobile.png;
- alle referenzierten Pin-, Reproduktions-, Historien-, Review- und
  Kurationsartefakte öffentlich HTTP 200;
- öffentlicher Pre-Evidence-Zustand: 34 Kurationsdatensätze, aber weiterhin
  fullyComplete14of14=33 und publicly_reachable=33; diese Einheit 13/14 mit
  publicEvidence=null.

Nach dieser Evidenz wird publicEvidence registriert (C2); der finale öffentliche
Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
