# Lokale QA — Einheit one_le_gammarec-b6b8de8aa6

Stand: 2026-12-22T09:23:23.449842+00:00
Base: http://127.0.0.1:8877 (lokaler Server als error, nach dem Lauf gestoppt)
Skript: scripts/qa_v26_freq_onele_page.py (Modus pre)

Ergebnis: 112/112 Checks PASS (report.json), keine Konsolen-,
Seiten- oder Response-Fehler. Geprüft wurden unter anderem:

- unabhängige AM-GM-Mathematik (γ≥1 für u∈{1,2,4,1/4,1/2,3.7,16},
  γ−1=(√u−1)²/(2√u), Symmetrie γ(u)=γ(1/u), Gleichheit genau bei u=1,
  exakte Beispiele u=4/u=2, Lean-Gegenbeispiele f+=2/f-=−1 → γ=0),
- Pin-/Reproduktions-Hashes, Byte-Identität run1/run2, ehrliche proofDeps-Abgrenzung
  (hf0/hfPlus/hfMinus/gammaRec_eq_div/sqrt_fPlus_fMinus enthalten, hprod/fSum_pos nicht),
- Kurationsdatensatz Schema 2 mit publicEvidence=null und Queue 13/14
  (einzig publicly_reachable offen),
- HTTP 200 und Byte-Identität aller verlinkten Artefakte,
- Browser: Presets mit exakten rationalen Ausgaben (u=4: f+=20, f-=5, A=25/2, G=10,
  γ=5/4, A−G=5/2, Quadrat=5; u=1: γ=1 Gleichheit; u=1/4: Symmetrie), AM-GM-Balken,
  Residuum γ−1≥0, Slider, 5-Schritt-Player mit Formel-Sync, Play/Pause/Reset,
- Mobile 390x844 ohne horizontalen Overflow, Screenshots desktop.png/mobile.png.

Content-Hashes aller Evidenzdateien: content-hashes.json.
Öffentliche Verifikation folgt nach C1-Deployment in data/proof-atlas/qa/public-<commit>/.
