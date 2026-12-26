# Unabhängiges Pre-Commit-Review R2 und Fix-Nachweis

**Datum:** 2026-12-21
**Reviewer:** `portal-precommit-r2`, unabhängiger Read-only-Subagent
**Fix-Durchgang:** `portal-fix-r2`, separater Subagent
**Koordinator-Nachprüfung:** anschließend erneut ausgeführt

## Ausgangsbefund

Das zweite Review bestätigte die XSS-, URL-, Full-Hash-, Pfad- und Metadaten-Fixes aus R1, meldete aber drei weitere Logikblocker:

1. Ein unbekanntes Fragment wie `#main` oder eine nicht existierende Deklarations-ID ließ den Atlas-Explorer leer, weil kein Default-Rendering nach der erfolglosen Deep-Link-Suche erfolgte.
2. Der Worker-Lock serialisierte zunächst nur `worker-state.json`; Queue-, Player- und Curation-Index-Dateien konnten weiterhin nichtatomar geschrieben und von einem parallelen Claim gelesen werden.
3. Der Listen-Payload-Fix aus R1 war im Queue-Builder, aber noch nicht im Ingest-Worker angekommen.

Weitere berechtigte Hinweise betrafen das Übergangs-Queue-Schema der Startseite, die Bindung des kuratierten Players an Live-Domain-Daten, die Review-Badge-Logik, eine unsichere Short-Name-Kernelzuordnung, prototype-pollution-anfällige Caches und den bislang vakuos wahren `revision_current`-Status ohne Kurationsdatensatz.

## Ausgeführte Korrekturen

- Unbekannte und Nicht-Deklarations-Fragmente fallen jetzt auf die normale Default-Domain zurück; kanonische `#id=`- und Legacy-Deklarationslinks funktionieren weiterhin.
- Sämtliche Ingest-Ausgaben verwenden eindeutige Temporärdateien und `os.replace`. Der gesamte Ingest-Lauf und die Claim-Aktualisierung teilen denselben Interprozess-Lock; verschachtelte Locks wurden durch eine gesperrte interne Refresh-Variante vermieden.
- Queue-Builder und Ingest verwenden gemeinsame Dict-/Listen-Payload-Verarbeitung.
- Die Startseite akzeptiert beide Queue-Schemata mit sicheren Defaultwerten.
- Kurationsplayer werden gegen die tatsächlich geladene Deklaration und deren Prefix-/Full-Hashes geprüft. Das Review-Badge verlangt zusätzlich das worker-ausgewertete Flag, Reviewer und Status sowie eine sichere, ladbare Review-Evidenz.
- Die Kernelzuordnung verwendet nur noch exakte vollqualifizierte Deklarationsnamen; Short-Name- und Dateistem-Fallbacks wurden entfernt.
- ID-/Domain-/Player-Caches verwenden `Map` beziehungsweise prototype-sichere Konversion.
- `revision_current` ist nur noch bei einem vorhandenen aktuellen Kurationsdatensatz wahr. Der ehrliche Zähler ist jetzt **5**, nicht mehr 6.771.

## Koordinierende Gegenproben

- **62/62 Tests** einschließlich 53 Python- und neun opt-in Playwright-Regressionen bestanden.
- Deep-Link-Tests für `#main`, unbekannte kanonische und Legacy-Fragmente sowie gültige kanonische und Legacy-Deklarationslinks bestanden.
- Atomicity-, Lock-Exclusion-/Deadlock-, Listen-Payload-, Kernel-Kollisions-, Live-Hash-, Review-Badge- und `__proto__`-Regressionen bestanden.
- JavaScript-Syntax, Guide-, Erklärungs-, Synthese-, Physik-, JIF- und Qubit-Tests bestanden.
- Content-, Link-, Secret-, Claims-, JSON-Schema- und Provenance-Validatoren bestanden.
- **26/26 Portal-QA-Checks**, keine Konsolen-/Seitenfehler und keine horizontale Überbreite bei 390 px.
- Erneuter Route-Poisoning-Test: **0 XSS-Ausführungen und 0 injizierte Elemente** auf Atlas und Startseite.

Aktueller generierter Stand: **6.771 Deklarationen, 1.403 Kernel-Zuordnungen, 6.770 Quell-Stepper, fünf aktuelle Kurationsdatensätze, `revision_current=5`, `kernel_receipt=1.866`, öffentlich verifiziert weiterhin 0 und vollständige 14/14-Datensätze weiterhin 0**.

## Wissenschaftliche Grenze

Diese Arbeiten verbessern ausschließlich technische Korrektheit, Sicherheit und ehrliche Evidenzanzeige. Sie beweisen keine offene matematice oder physikalische Verpflichtung. RH bleibt ohne unbedingten arithmetischen Producer offen; M1/T09, Poisson–Fourier und die offenen SSZ-Punkte bleiben ebenfalls offen.
