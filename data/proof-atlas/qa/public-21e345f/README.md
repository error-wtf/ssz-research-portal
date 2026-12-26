# Öffentliche QA (Pre-Evidence) — betarec_lt_one-02888e5f9e

Stand: 2026-12-22T13:09:59.297000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 21e345fa479a016a0a33dacac58369e56041e920,
Run 51065312739 success, veröffentlichte Metadaten publishedAt 2026-12-22T13:08:23Z,
Deploy-Schritt abgeschlossen 2026-12-22T13:08:57Z (deployment.json).

Skript: scripts/qa_v26_freq_betarec_lt_one_page.py (Modus pre). Ergebnis: 131/131
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json, SHA-256
fe1a05142eaabd1d99f72b47219def9f6203dc5e4ee59ed123bdaea91cb0d801),
keine Konsolen-, Seiten- oder Response-Fehler.

Öffentlich verifiziert wurden insbesondere:

- Seite HTTP 200 und byte-identisch, SHA-256
  8c23ac03f4c9e7c219533a6cd0cfc06574bc9fccf597106efc3442e1b16d6499;
- oberer offener Endpunkt +1, exakte rationale Presets einschließlich u<1,
  beide unabhängigen Darstellungen von 1−β, u-/f₀-Slider und f₀-Unabhängigkeit;
- 3-Schritt-Player mit Formel-Sync, Play/Pause/Reset und Mobile 390x844
  ohne horizontalen Overflow; Screenshots desktop.png/mobile.png;
- alle referenzierten Pin-, Reproduktions-, Historien-, Review- und
  Kurationsartefakte öffentlich HTTP 200;
- öffentlicher Pre-Evidence-Zustand: 35 Kurationsdatensätze, aber weiterhin
  fullyComplete14of14=34 und publicly_reachable=34; diese Einheit 13/14 mit
  publicEvidence=null.

Nach dieser Evidenz wird publicEvidence registriert (C2); der finale öffentliche
Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
