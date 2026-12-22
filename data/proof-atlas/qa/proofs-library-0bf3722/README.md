# Proof Library: Source Coverage und vollständige Pagination

Quellstand: beweise `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Ausgangscommit: `6ed25c7229a01b480556a7ebed047a3753289c55`.

## Festgelegte Abnahmekriterien

Vor der Implementierung wurden die Sollwerte aus den versionierten JSON-Dateien
gelesen, nicht aus der Darstellung abgeleitet:

- 766 eigene Lean-Dateien und 6.909 Deklarationen im regenerierten Quellenbestand;
- 123 zuvor fehlende Deklarations-IDs, davon 89 Theoreme/Lemmata, aus fünf neuen
  Lean-Dateien; keine entfernte oder inhaltlich veränderte Bestands-ID;
- jede Tabellenzeile auf jeder Seite positionsgenau gegen die sieben Domain-Bundles;
- vollständiges Modulregister mit 766 Dateien einschließlich 105 Dateien ohne
  Deklarationen;
- Trennung von 29 Kurationsdatensätzen und 26 verschiedenen HTML-Seiten;
- keine horizontale Dokumentbreite über 390 px hinaus auf Mobilgeräten;
- keine Console-, Page- oder Response-Fehler.

## Rot vor der Korrektur

`before-fix/report.json` dokumentiert 206 Checks mit sieben offenen Befunden:
drei fehlende Registerlinks, fehlende Zähltransparenz für geteilte Seiten, zwei
Modulregister-Lücken und mobiler Overflow. Der gleiche Lauf hatte bereits alle
70 Seiten und 6.909 Zeilen vollständig und positionsgenau bestehen lassen.

Der separate Report `../source-coverage-pre-0bf3722/report.json` war vor dem
Sync absichtlich mit Exit 1 rot: 761 → 766 Lean-Dateien und 6.786 → 6.909
Deklarationen. Er listet jede der 123 fehlenden IDs einzeln.

## Grün nach Sync und Korrektur

`local/report.json` dokumentiert 207/207 bestandene Checks gegen den lokalen
HTTP-Server. Enthalten sind:

- 70/70 Seiten, 6.909/6.909 eindeutige Zeilen, null fehlend, null doppelt;
- exakte Treffer- und Kurationslinks nach Ablauf des Such-Debounce;
- das neue Modul `DynamicReciprocalFrequencyReconstruction.lean` mit allen
  59 Deklarationen;
- 767 Moduloptionen (766 Dateien plus „Alle Module“) und 105 sichtbar
  gekennzeichnete deklarationslose Dateien;
- 29 Kurationsdatensätze auf 26 HTML-Seiten, ausdrücklich als geteilte Seiten
  erläutert;
- 500-Einträge-Seitengröße mit exaktem Rest auf der letzten Seite;
- mobile Breite 390 px ohne Dokument-Overflow;
- null Console-, Page- und Response-Fehler.

`../source-coverage.json` ist nach dem produktiven Sync `CURRENT`: 766 → 766
Dateien, 6.909 → 6.909 Deklarationen, null hinzugefügt, null entfernt, null
verändert.

## Weitere Regressionen

- 88 Python-Tests: 79 ausgeführt und bestanden, 9 browserabhängige Tests separat;
- dieselben 9 Atlas-Browser-Tests anschließend separat: 9/9 bestanden;
- sieben Node-Testskripte einschließlich Reading Guides, Explanation Coverage und
  Foundational Synthesis bestanden; fünf JavaScript-Syntaxchecks bestanden;
- `check_scientific_integrity.py`: Schema 2 für einen Datensatz bestanden,
  28 Legacy-Datensätze ausdrücklich nicht als integritätsgeprüft ausgewiesen;
- `check_source_coverage.py --check`: erneut `CURRENT`, ohne Report-Schreibzugriff.

Die zunächst roten Node-Befunde für die fehlende Proofs-Reading-Guide und den
fehlenden Foundational Chapter wurden durch eine individuelle Guide mit vier
Foundational-Ebenen geschlossen und anschließend vollständig wiederholt.

## Reproduktion

Von der Portalwurzel:

```bash
python3 scripts/test_source_coverage.py
python3 scripts/check_source_coverage.py --check
python3 scripts/qa_proofs_library_page.py BASE_URL OUTPUT_DIRECTORY
```

Für einen neuen versionierten Coverage-Report `--check` weglassen und `--output`
setzen. Der Browserlauf benötigt Playwright und Chromium. `BASE_URL` ist die
jeweils zu prüfende Portal-Basis; `OUTPUT_DIRECTORY` ein frisches Ausgabeverzeichnis.

## Integrität und Grenzen

Zero Fitting: Keine Parameter an Beobachtungsergebnisse angepasst. Die Sollwerte
stammen aus Quell-JSON und unabhängiger Regeneration. Anti-Circularity: Der
Browserbefund wird nicht durch dieselbe Darstellung als Alleinbeweis verwendet,
sondern zeilenweise gegen die Domain-Daten geprüft. Fixed-Input Validation:
Quellcommit, JSON-Bestände und Akzeptanzkriterien waren vor dem Lauf festgelegt.
Predictive Validation ist für diese reine Index-/UI-Prüfung nicht anwendbar; es
wird keine empirische Modellvorhersage behauptet. No Post-hoc Adjustment: Der
rote Befund bleibt versioniert. Independent Verification: frische temporäre
Atlas-Regeneration und separater Browserprozess. Falsification First: Der rote
Vorher-Stand ist Absichtsbestandteil des Nachweises.

Diese Einheit ändert keine mathematische Kuration und keine Lean-Datei. Die 123
neu indexierten Deklarationen sind dadurch nicht individuell kuratiert; 29/14-of-14
bleibt unverändert und wird nicht als Vollabdeckung ausgegeben. Die öffentliche
Live-Wiederholung nach dem Deployment ist gesondert nachzuweisen und wird hier
noch nicht vorweggenommen.
