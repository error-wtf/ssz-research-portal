# Finale öffentliche QA (Post-Evidence) — gammarec_pos-cfb1586c10

Stand: 2026-12-22T14:06:48.655000+00:00
Base: https://error-wtf.github.io/ssz-research-portal
Deployment: portalCommit 9d2ef4e2d7b6b5554379107cf6e67a30f84e990c,
Run 51077180575 success, veröffentlichte Metadaten publishedAt 2026-12-22T14:05:02Z,
Run abgeschlossen 2026-12-22T14:05:45Z (deployment.json).
Skript: scripts/qa_v26_freq_gammarec_pos_page.py (Modus post).

Ergebnis: 164/164 Checks PASS gegen die öffentlich ausgelieferten Bytes
(report.json, SHA-256 0343059a6200cf38f9248f54a20dd9cd93611138b8275ffb4690b0ef723359a7),
keine Konsolen-, Seiten- oder Response-Fehler. Verifiziert: Seite byte-identisch
(SHA-256 eccb535972aa966d061a3a1e8d7c57527a34ec994d0cebb2ac2bb87f049efae6),
öffentlich ausgelieferter Kurationsdatensatz byte-identisch mit registriertem
publicEvidence, öffentliches Queue-Item complete=true mit allen 14 Flags und
nextActions=[], positive Summe und Nenner, offener Null-Endpunkt, rationale und
irrationale Presets, beide Rechenwege, Slider, 3-Schritt-Player und Mobile ohne
Overflow. Screenshots: desktop.png, mobile.png.

## Öffentliche Proof-Bibliothek und Gesamtzustand

Zusätzlicher Browser-Lauf gegen proofs.html: 19/19 Checks PASS
(proofs-library-verification.json, SHA-256
ff79641635afd016486fb35a9691bb5f0712eaf6e83e5c1cc0f195893fdebcf0).
Die Bibliothek zeigt 766 Lean-Dateien, 6.909 Deklarationen, 5.538
Theoreme/Lemmata und 37/37 Kurationen; die Galerie unterscheidet 37 Datensätze
auf 33 HTML-Seiten. Die Pagination erreicht Seite 70/70 mit exakt den letzten
neun Einträgen 6.901–6.909; die Suche findet SSZ.V26.Freq.gammaRec_pos als
„kuratiert“, der Einzelseiten-Link öffnet das Theorem und seine Positivitäts-
visualisierung ist nach dem Klick interaktiv.

Öffentlich nachgezählt: work-queue fullyComplete14of14=37 bei total 6909,
publicly_reachable=37, derivation_verified=37, staleCount=0; curation-index 37,
37 Items mit complete=true, Worker active=null. Damit bleiben 6.872 Deklarationen
nicht vollständig individuell ausgearbeitet. RH, M1/T09 und offene SSZ-Probleme
bleiben offen.

Beide Berichte sind deterministisch (keine Zeitstempel); Wiederholungsläufe nach
dem Evidenz-Deployment müssen byte-identisch sein. Die Jobs-Detailabfrage lief
nach dem erfolgreichen Run in ein öffentliches API-Rate-Limit; Runstatus und
publishedAt wurden daher über die öffentliche Actions-API beziehungsweise die
ausgelieferte deployment.json bestätigt, nicht über eine weitere Job-Detailabfrage.
