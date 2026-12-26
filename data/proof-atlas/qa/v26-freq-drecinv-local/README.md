# Lokale QA — Einheit drec_eq_inv_gammarec-055236f1fb

Stand: 2026-12-22T09:41:43.944000+00:00
Base: http://127.0.0.1:8877 (lokaler Server als error, nach dem Lauf gestoppt)
Skript: scripts/qa_v26_freq_drecinv_page.py (Modus pre)

Ergebnis: 128/128 Checks PASS (report.json, SHA-256
0810dbcd7b7cce3c681710024b59f75f5265df55a3a859e61c80527ccea51040),
keine Konsolen-, Seiten- oder Response-Fehler. Geprüft wurden unter anderem:

- unabhängige Reziprozitäts-Mathematik D=1/γ und γ·D=1 für
  u∈{1,2,4,1/4,1/2,3.7,16}, die Formeln γ=(u+1)/(2√u) und
  D=2√u/(u+1), Symmetrie u↔1/u sowie die Unabhängigkeit von γ und D von f₀,
- exakte Beispiele u=4 (γ=5/4,D=4/5), u=1 (γ=D=1), u=1/4 und u=2
  (γ=3√2/4,D=2√2/3) sowie die Lean-Degeneration f₊=2,f₋=−1,
- Pin-/Reproduktions-Hashes, Byte-Identität run1/run2, Zielrecord deep-JSON-gleich
  mit dem Pin und die ehrliche proofDeps-Abgrenzung,
- Kurationsdatensatz Schema 2 mit publicEvidence=null und Queue 13/14
  (einzig publicly_reachable offen),
- HTTP 200 und Byte-Identität aller verlinkten Artefakte,
- Browser: Hyperbel γ·D=1, exakte Preset-Ausgaben, Residuum γ·D−1,
  u-/f₀-Slider, 4-Schritt-Player mit Formel-Sync, Play/Pause/Reset,
- Mobile 390x844 ohne horizontalen Overflow, Screenshots desktop.png/mobile.png.

Content-Hashes aller Evidenzdateien: content-hashes.json.
Öffentliche Verifikation folgt nach C1-Deployment in data/proof-atlas/qa/public-<commit>/.
