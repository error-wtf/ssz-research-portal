# Finale öffentliche QA (Post-Evidence) — drec_eq_inv_gammarec-055236f1fb

Stand: 2026-12-22T09:46:55.690000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 3f341255a15296888fcd9ea79a62e4f5c3336cf7
(Run 51025571913 success, veröffentlichte Metadaten publishedAt
2026-12-22T09:45:02Z, Deploy-Schritt 09:45:25Z; deployment.json).
Skript: scripts/qa_v26_freq_drecinv_page.py (Modus post).

Ergebnis: 130/130 Checks PASS gegen die öffentlich ausgelieferten Bytes
(report.json, SHA-256 9b191d4ae344782ec2f57cc5ffa188518349ecae37e3a74680245c7446426c00),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert: Seite byte-identisch
(SHA-256 557ea3ba…722c7), öffentlich ausgelieferter Kurationsdatensatz
byte-identisch mit registriertem publicEvidence, öffentliches Queue-Item
complete=true mit allen 14 Flags und nextActions=[], Hyperbel, exakte Presets,
Slider, 4-Schritt-Player und Mobile ohne Overflow. Screenshots: desktop.png,
mobile.png.

## Öffentliche Proof-Bibliothek und Gesamtzustand

Zusätzlicher Browser-Lauf gegen proofs.html: 19/19 Checks PASS
(proofs-library-verification.json). Die Bibliothek zeigt 766 Lean-Dateien,
6.909 Deklarationen, 5.538 Theoreme/Lemmata und 33/33 Kurationen; die Galerie
unterscheidet 33 Datensätze auf 29 HTML-Seiten. Die Pagination erreicht Seite
70/70 mit exakt den letzten neun Einträgen 6.901–6.909; die Suche findet
SSZ.V26.Freq.dRec_eq_inv_gammaRec als „kuratiert“, der Einzelseiten-Link öffnet
das Theorem und seine Visualisierung ist nach dem Klick interaktiv.

Öffentlich nachgezählt: work-queue fullyComplete14of14=33 bei total 6909,
publicly_reachable=33, derivation_verified=33, staleCount=0; curation-index 33,
33 Items mit complete=true, Worker active=null. Damit bleiben 6.876 Deklarationen
nicht vollständig individuell ausgearbeitet. RH, M1/T09 und offene SSZ-Probleme
bleiben offen.

Der Bericht ist deterministisch (keine Zeitstempel); ein Wiederholungslauf nach
dem Evidenz-Deployment muss byte-identisch sein.
