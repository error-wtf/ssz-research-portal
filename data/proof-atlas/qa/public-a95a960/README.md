# Finale öffentliche QA (Post-Evidence) — betarec_mem_ioo-04263ec48b

Stand: 2026-12-22T12:48:06.491000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit a95a9605b9394aa82ada4bba9ee4a6c17301d352
(Run 51060999258 success, veröffentlichte Metadaten publishedAt
2026-12-22T12:46:25Z, Deploy-Schritt 12:46:55Z; deployment.json).
Skript: scripts/qa_v26_freq_betarec_mem_ioo_page.py (Modus post).

Ergebnis: 138/138 Checks PASS gegen die öffentlich ausgelieferten Bytes
(report.json, SHA-256 4ca226b6db8926de6df51ce59c9b35947c67d80559a5bccfba9e8c3a80bf60e0),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert: Seite byte-identisch
(SHA-256 bf2970785bb0d99564cffb4679b8ed051d6a15bd62ab25e3573bb2a9f2869875),
öffentlich ausgelieferter Kurationsdatensatz byte-identisch mit registriertem
publicEvidence, öffentliches Queue-Item complete=true mit allen 14 Flags und
nextActions=[], offene Intervallgrenzen, exakte Presets, beide β-Rechenwege,
Slider, 3-Schritt-Player und Mobile ohne Overflow. Screenshots: desktop.png,
mobile.png.

## Öffentliche Proof-Bibliothek und Gesamtzustand

Zusätzlicher Browser-Lauf gegen proofs.html: 19/19 Checks PASS
(proofs-library-verification.json, SHA-256
72706438747d5474b86d1804d47156016bc263d183b609ee90a62a7cd2b46613).
Die Bibliothek zeigt 766 Lean-Dateien, 6.909 Deklarationen, 5.538
Theoreme/Lemmata und 34/34 Kurationen; die Galerie unterscheidet 34 Datensätze
auf 30 HTML-Seiten. Die Pagination erreicht Seite 70/70 mit exakt den letzten
neun Einträgen 6.901–6.909; die Suche findet SSZ.V26.Freq.betaRec_mem_Ioo als
„kuratiert“, der Einzelseiten-Link öffnet das Theorem und seine Visualisierung
ist nach dem Klick interaktiv.

Öffentlich nachgezählt: work-queue fullyComplete14of14=34 bei total 6909,
publicly_reachable=34, derivation_verified=34, staleCount=0; curation-index 34,
34 Items mit complete=true, Worker active=null. Damit bleiben 6.875 Deklarationen
nicht vollständig individuell ausgearbeitet. RH, M1/T09 und offene SSZ-Probleme
bleiben offen.

Der Bericht ist deterministisch (keine Zeitstempel); ein Wiederholungslauf nach
dem Evidenz-Deployment muss byte-identisch sein.
