# Finale öffentliche QA (Post-Evidence) — betarec_lt_one-02888e5f9e

Stand: 2026-12-22T13:12:15.972000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit a8e257a3b8df6457893d0178c7c8bd314c33dbc4
(Run 51065854796 success, veröffentlichte Metadaten publishedAt
2026-12-22T13:10:48Z, Deploy-Schritt 13:11:18Z; deployment.json).
Skript: scripts/qa_v26_freq_betarec_lt_one_page.py (Modus post).

Ergebnis: 133/133 Checks PASS gegen die öffentlich ausgelieferten Bytes
(report.json, SHA-256 c87e12471e1374bccaa857bb7e8f39461d963e9257caa881892f45735beda19f),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert: Seite byte-identisch
(SHA-256 8c23ac03f4c9e7c219533a6cd0cfc06574bc9fccf597106efc3442e1b16d6499),
öffentlich ausgelieferter Kurationsdatensatz byte-identisch mit registriertem
publicEvidence, öffentliches Queue-Item complete=true mit allen 14 Flags und
nextActions=[], oberer offener Endpunkt, exakte Presets einschließlich u<1,
beide Abstandsdarstellungen, Slider, 3-Schritt-Player und Mobile ohne Overflow.
Screenshots: desktop.png, mobile.png.

## Öffentliche Proof-Bibliothek und Gesamtzustand

Zusätzlicher Browser-Lauf gegen proofs.html: 19/19 Checks PASS
(proofs-library-verification.json, SHA-256
e5d4aa8fcaaece0b2f92ada55cd92150fdcf7a085b587360767672ade56772ba).
Die Bibliothek zeigt 766 Lean-Dateien, 6.909 Deklarationen, 5.538
Theoreme/Lemmata und 35/35 Kurationen; die Galerie unterscheidet 35 Datensätze
auf 31 HTML-Seiten. Die Pagination erreicht Seite 70/70 mit exakt den letzten
neun Einträgen 6.901–6.909; die Suche findet SSZ.V26.Freq.betaRec_lt_one als
„kuratiert“, der Einzelseiten-Link öffnet das Theorem und seine Visualisierung
ist nach dem Klick interaktiv.

Öffentlich nachgezählt: work-queue fullyComplete14of14=35 bei total 6909,
publicly_reachable=35, derivation_verified=35, staleCount=0; curation-index 35,
35 Items mit complete=true, Worker active=null. Damit bleiben 6.874 Deklarationen
nicht vollständig individuell ausgearbeitet. RH, M1/T09 und offene SSZ-Probleme
bleiben offen.

Der Bericht ist deterministisch (keine Zeitstempel); ein Wiederholungslauf nach
dem Evidenz-Deployment muss byte-identisch sein.
