# Öffentliche QA (Pre-Evidence) — Einheit one_le_gammarec-b6b8de8aa6 + Re-Verifikation Schwester-Einheit

Stand: 2026-12-22T09:25:42.696238+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 40f6b1e8ee0fbe0cc853de908b7bf273c31343c0,
Run 51021464399 success, publishedAt 2026-12-22T09:24:02Z.

## one_le_gammarec-b6b8de8aa6 (Modus pre)
Skript: scripts/qa_v26_freq_onele_page.py. Ergebnis: 112/112
Checks PASS gegen die öffentlich ausgelieferten Bytes (report.json), keine Konsolen-,
Seiten- oder Response-Fehler. Seite öffentlich byte-identisch (SHA-256
c76c0c7accd6f1f53f72758c255abb8b63a7dabbf7875c2dce36a2695036e148, inkl. korrigiertem
Zeilenverweis gammaRec=50); AM-GM-Visualisierung, exakte rationale Preset-Ausgaben,
5-Schritt-Player und Mobile-Ansicht funktionieren öffentlich. Screenshots: desktop.png,
mobile.png.

## betarec_sq_add_drec_sq-eccf303f41 (Re-Verifikation nach Zeilenkorrektur)
Nachweis: betarec-reverification.json. Die korrigierte Schwester-Seite ist öffentlich
HTTP 200 und byte-identisch (SHA-256
df983d13eea63c5446247f4420c65fd63f1b65b7e2a110108a4aca69e4521ec9, vorher 756a39bf…);
die Korrektur '50 (γ)' ist öffentlich sichtbar; Browser-Interaktion erneut geprüft
(Preset u=4 mit exakten Brüchen, exakt β²+D²=1, Player-Navigation, Mobile ohne
Overflow, keine JS-Fehler). Hintergrund: unabhängiger Review-Befund der Schwester-Einheit
(gammaRec-Definition Zeile 50 statt 51); genau eine Textzeile geändert, eingebettete
Lean-Quelle byte-identisch.

Nach dieser Evidenz wurden beide publicEvidence-Datensätze registriert/aktualisiert (C2);
der finale öffentliche Post-Evidence-Lauf folgt in data/proof-atlas/qa/public-<c2>/.
