# Finale öffentliche QA (Post-Evidence) — neg_one_lt_betarec-cc139fe721

Stand: 2026-12-22T13:32:39.360000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 282e32ebc3e21a7000e605425ea326029723d1a8
(Run 51070079140 success, veröffentlichte Metadaten publishedAt
2026-12-22T13:31:13Z, Deploy-Schritt 13:31:41Z; deployment.json).
Skript: scripts/qa_v26_freq_neg_one_lt_betarec_page.py (Modus post).

Ergebnis: 136/136 Checks PASS gegen die öffentlich ausgelieferten Bytes
(report.json, SHA-256 af177625e8450e34d17697aeda5058f6d07523d786adad30c2d75b9f93241b36),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert: Seite byte-identisch
(SHA-256 3340f36d09e56d79af74d0e30d4910cd4d6d61c5cdc002abd853a3edd01f650b),
öffentlich ausgelieferter Kurationsdatensatz byte-identisch mit registriertem
publicEvidence, öffentliches Queue-Item complete=true mit allen 14 Flags und
nextActions=[], unterer offener Endpunkt −1, sieben exakte Presets, beide
Abstandsdarstellungen β+1=2f₊/(f₊+f₋)=2u/(u+1), Slider, 3-Schritt-Player
und Mobile ohne Overflow. Screenshots: desktop.png, mobile.png.

## Öffentliche Proof-Bibliothek und Gesamtzustand

Zusätzlicher Browser-Lauf gegen proofs.html: 19/19 Checks PASS
(proofs-library-verification.json, SHA-256
fa9de7c2bb4ceb45c19ba4ddd003d089377155c6a2a7c2d9f8c78793514a9bd5).
Die Bibliothek zeigt 766 Lean-Dateien, 6.909 Deklarationen, 5.538
Theoreme/Lemmata und 36/36 Kurationen; die Galerie unterscheidet 36 Datensätze
auf 32 HTML-Seiten. Die Pagination erreicht Seite 70/70 mit exakt den letzten
neun Einträgen 6.901–6.909; die Suche findet SSZ.V26.Freq.neg_one_lt_betaRec als
„kuratiert“, der Einzelseiten-Link öffnet das Theorem und seine untere
Visualisierung ist nach dem Klick interaktiv.

Öffentlich nachgezählt: work-queue fullyComplete14of14=36 bei total 6909,
publicly_reachable=36, derivation_verified=36, staleCount=0; curation-index 36,
36 Items mit complete=true, Worker active=null. Damit bleiben 6.873 Deklarationen
nicht vollständig individuell ausgearbeitet. RH, M1/T09 und offene SSZ-Probleme
bleiben offen.

Beide Berichte sind deterministisch (keine Zeitstempel); Wiederholungsläufe nach
dem Evidenz-Deployment müssen byte-identisch sein.
