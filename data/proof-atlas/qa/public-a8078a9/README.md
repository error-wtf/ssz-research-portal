# Öffentliche QA (Pre-Evidence) — gammarec_pos-cfb1586c10

Stand: 2026-12-22T14:04:05.459000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit a8078a9d1a3137e7cd01886ebdc8a8e2b5828d05,
Run 51076664896 success, veröffentlichte Metadaten publishedAt 2026-12-22T14:02:45Z,
Deploy-Schritt abgeschlossen 2026-12-22T14:03:16Z (deployment.json).

Skript: scripts/qa_v26_freq_gammarec_pos_page.py (Modus pre). Ergebnis: 162/162
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json, SHA-256
6955917ad465605c7a5a624ac780b3ff8547858e00140b3447f3e2fce19f249f),
keine Konsolen-, Seiten- oder Response-Fehler.

Öffentlich verifiziert wurden insbesondere:

- Seite HTTP 200 und byte-identisch, SHA-256
  eccb535972aa966d061a3a1e8d7c57527a34ec994d0cebb2ac2bb87f049efae6;
- positive Summe S=f₊+f₋, positiver Nenner N=2f₀ und γ=S/N>0,
  unabhängige Formel γ(u)=(u+1)/(2√u), offener Null-Endpunkt;
- rationale und irrationale Presets, exakte Werte bis γ=257/32,
  u-/f₀-Slider und zwei unabhängige Rechenwege;
- negative Summe, totalisierte Division und die präzise negative-f₀-
  Rewrite-Unterscheidung; 13 echte Lean-Negativkontrollen und ihre Läufe;
- Historien-Snapshots und sämtliche Pin-, Reproduktions-, Review- und
  Kurationsartefakte öffentlich HTTP 200;
- 3-Schritt-Player mit gekennzeichneter Argument-Zerlegung, Play/Pause/Reset
  und Mobile 390x844 ohne horizontalen Overflow; Screenshots desktop.png/mobile.png;
- öffentlicher Pre-Evidence-Zustand: 37 Kurationsdatensätze, aber weiterhin
  fullyComplete14of14=36 und publicly_reachable=36; diese Einheit 13/14 mit
  publicEvidence=null und nextActions=['deploy_and_http_verify'].

Nach dieser Evidenz wird publicEvidence registriert (C2); der finale öffentliche
Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
