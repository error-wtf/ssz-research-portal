# Öffentliche QA (Pre-Evidence) — drec_eq_inv_gammarec-055236f1fb

Stand: 2026-12-22T09:43:57.830000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 5ca956f407a03d561b512a8416ec5a4d8401fb81,
Run 51025128336 success, öffentliche Metadaten publishedAt 2026-12-22T09:42:45Z,
Deploy-Schritt abgeschlossen 2026-12-22T09:43:14Z (deployment.json).

Skript: scripts/qa_v26_freq_drecinv_page.py (Modus pre). Ergebnis: 128/128
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json, SHA-256
c264df85416f800736bbdef284af0b1b6d613bd0a60a8b096e29c2b90423ccef),
keine Konsolen-, Seiten- oder Response-Fehler.

Öffentlich verifiziert wurden insbesondere:

- Seite HTTP 200 und byte-identisch, SHA-256
  557ea3ba987668bf3fb4eacc3fe8c657f0107ad3969dbd47574307b1fd0722c7;
- Hyperbel γ·D=1, exakte Presets, Residuum, u-/f₀-Slider und die
  Unabhängigkeit von γ/D von f₀ tatsächlich im Browser;
- 4-Schritt-Player mit Formel-Sync, Play/Pause/Reset und Mobile 390x844
  ohne horizontalen Overflow; Screenshots desktop.png/mobile.png;
- alle referenzierten Pin-, Reproduktions-, Review- und Kurationsartefakte
  öffentlich HTTP 200;
- öffentlicher Pre-Evidence-Zustand: 33 Kurationsdatensätze, aber weiterhin
  fullyComplete14of14=32 und publicly_reachable=32; diese Einheit 13/14 mit
  publicEvidence=null.

Nach dieser Evidenz wird publicEvidence registriert (C2); der finale öffentliche
Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
