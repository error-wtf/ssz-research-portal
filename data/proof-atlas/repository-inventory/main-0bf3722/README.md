# Vollständige Repository-Inventur — main `0bf3722`

Revisiongebundener Arbeitsbestand für `error-wtf/beweise` bei Commit
`0bf3722a4e9bb07344f3b615fa00cf148182b36c`. Die Inventur ist **keine**
Behauptung eines vollständig elaborierten oder urheberschaftlich geprüften
Eigenbestands und keine abgeschlossene Portalabdeckung.

## Abgegrenzte Befunde

| Größe | Ergebnis |
|---|---:|
| Tracked Lean-Dateien im vollständigen Git-Dateibaum | 2.463 |
| `eigen` / `forschung` / `projekte` / `quellen` / `third-party` | 299 / 430 / 37 / 96 / 1.601 |
| Verschiedene SHA-256 über alle Dateien | 2.344 |
| Research-Kandidaten, noch nicht automatisch „eigene Beweise“ | 862 Dateien / 746 Hashes |
| Dokumentierte externe Referenz | 1.601 Dateien / 1.598 Hashes |
| Legacy-indexierte Research-Dateien | 766 / 683 Hashes |
| Nicht legacy-indexierte Research-Dateien | 96 = 33 identische Kopien + 63 neue Hashes |
| Lexikalische Deklarationsvorkommen in Research-Kandidaten | 8.639 |
| Lexikalische Deklarationen auf verschiedenen Inhalts-Hashes | 7.404 |
| Additional lexical matches in bereits indexierten Dateien | 159 |
| Lexikalische Deklarationen in den 63 neuen Inhalts-Hashes | 908 |
| Dateien mit ausstehender individueller Provenienzprüfung | 467 |
| Elaborierte Gesamtzahl / verifizierte eigene Gesamtzahl | `null` / `null` |

Die 6.909 legacy Regex-Deklarationen bilden weder den vollständigen
Repository-Bestand noch eine Obergrenze ab. Die verbesserte Lexik maskiert
Kommentare und Strings und erkennt zusätzliche Deklarationsformen; auch sie
bleibt eine explizit gekennzeichnete Untergrenze. Macros, generierte
Deklarationen und vollständige Lean-Environment-Werte sind nicht global als
erfasst ausgegeben.

`files.json` enthält jeden Tracked-Pfad mit Hash, Klasse, Legacy-Status,
Lexikzahlen und Replay-Status. Replay-Evidenz wird nur bei exakt gleichem Pfad
**und** Quell-Hash akzeptiert. `research-content.json` gruppiert byte-identische
Inhalte, ohne ihre verschiedenen Pfade zu verlieren. `missing-content.json`
und `duplicate-missing-files.json` trennen neue Inhalte von identischen Kopien.

## Branches und Zusatzrepository

`branches.json` erfasst alle acht lokalen/remoten Refs als Inventur, ohne sie zu
mergen oder als verifiziert auszugeben. Nur
`refs/remotes/origin/research/prime-inversion-traversal` enthält zwei in `main`
fehlende Blob-IDs:

- `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1Nichtverschwunden.lean`
- `forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean`

`additional-repositories.json` erfasst die öffentlich benannte
`Riemann-Zeta-Zero-Finding-Suite`: `main` und Audit-Ref haben keine Lean-Dateien;
`origin/docs/alpoge-comparison-timeline` hat neun, alle byte-identisch mit
vorhandenem `main`-Inhalt. Neuer Content: **0**. Das Zusatzrepository wurde
manuell mit WARNING geprüft; kein Projektcode wurde ausgeführt. Der heuristische
`Poly.eval`-Fund ist eine SymPy-Methode und kein Builtin-`eval`. Shell-, PS1-,
BAT- und DEB-Dateien wurden nicht ausgeführt; große JSON-Dateien wurden nur als
Daten behandelt.

## Lean-Environment-Pilot und Revisionskette

Der Pilot kompiliert feste historische Module frisch und extrahiert sämtliche
von `ConstantInfo` sichtbaren Konstantenarten einschließlich Definitionen,
Theoremen, induktiven Typen, Konstruktoren und Rekursoren. Er ist kein
unabhängiger Kernel-Replay, kein Nanoda-Lauf, keine InfoTree-/goals-Extraktion
und keine mathematische Kuration.

| Revision | Kompiliert | Zielkonstanten | `ok` | Strikte Gesamtverifikation |
|---|---:|---:|---|---|
| 1 | 2/5 | 16 | false | false |
| 2 | 5/6 | 58 | false | false |
| 3 | 6/7 | 70 | false | false |
| 4 | 7/7 | 199 | true | false |

Revision 4 enthält 94 `def`, 93 Theoreme, vier induktive Strukturen, vier
Konstruktoren und vier Rekursoren. Die Ziel-Axiomunion bleibt auf `propext`,
`Classical.choice` und `Quot.sound` beschränkt. Die separaten Negativkontrollen
weisen `sorry` unter Warning-as-Error zurück und machen ein eigens deklariertes
Kontroll-Axiom sichtbar. Diese Kontrolldateien sind ausdrücklich **keine**
Forschungsresultate.

`original/revision-*` bewahrt die ursprünglichen Summaries, Deklarationsdaten
und die von späteren Input-Revisionen gepinnten Fehlerlogs.
`frozen-replay/revision-*` enthält vollständige sanitisierte Fresh-Replays mit
Extractor-SHA-256
`f9d54a29648929cb42311870273518b035641ea4056d1c698ee0a6c0fbacb4ec`.
Die `supersedes`-Summary-Pins in den Input-Dateien beziehen sich weiterhin auf
die ursprünglichen Läufe; sie wurden nicht auf die neuen Replay-Hashes
umgeschrieben. `validation.json` dokumentiert beide Hashketten. Die sortierten mathematischen Konstanten-
signaturen aus Name, Art, Typ, Wert, Axiomen, Levelparametern und Flags stimmen
zwischen Original und Fresh-Replay in allen vier Revisionen überein.

Revision 1 bewahrt drei strikte Fehlschläge. Revision 2 bewahrt den fehlenden
`SSZVariationalLogic`-Prefix. Revision 3 bewahrt die echten
`unknown identifier i`-Fehler der V12-Datei. Revision 4 untersucht stattdessen
die separat versionierte ZCode-Korrekturroute; der V12-Fehlstand bleibt offen
und wird nicht nachträglich als erfolgreich umetikettiert. Historische Module
ohne Warning-as-Error verhindern weiterhin `strictVerificationOk=true`.

## Prüfung und Grenzen

`validation.json` enthält 39 erfolgreich wiederholbare Checks: vollständige
Pfadmenge, alle 2.463 Quell-Hashes, Inhaltsgruppen, acht Refs, Zusatzrepository,
Original-Pins, Fresh-Replay-Identität, Konstanten-Signaturen, Negativkontrollen,
Axiom-Whitelist und Private-Path-Scan. Build-Produkte (`.olean`) wurden nach der
Extraktion entfernt.

Wiederholung aus dem Portalrepository:

```bash
python3 -B scripts/test_repository_inventory.py
python3 -B scripts/validate_inventory_evidence.py
```

Offen bleiben insbesondere die Provenienzprüfung der 467 Dateien, die
vollständige elaborierte Environment-Inventur, die Integration der 63 neuen
Inhalts-Hashes und 159 zusätzlich lexikalisch erkannten Deklarationen sowie
individuelle Dokumentation, Visualisierung, Review und öffentliche funktionale
Prüfung. Durch diese Inventur wird keine Deklaration als kuratiert oder
abgeschlossen gezählt.

Korrektur gegenüber dem ersten lokalen Arbeitsstand: Die attributaware Lexik
zählte mehrzeilige `@[…]`-Deklarationen zunächst auf Attribut- und Keyword-Zeile
doppelt. Der Maskierungsstatus weist außerdem genau eine Datei mit nicht
geschlossenem Blockkommentar aus: `RadialCoverCertificate.lean` bleibt mit null
lexikalischen Deklarationen und ausdrücklicher Warnung im Bestand, statt durch
einen leeren Scan zu verschwinden. Die Deduplikation verwendet jetzt übereinstimmend die Keyword-Position.
Dadurch reduzieren sich die Research-Vorkommen um genau eins auf 8.639, die
verschiedenen Inhaltsdeklarationen auf 7.404 und die zusätzlichen Treffer in
bereits indexierten Dateien auf 159. Der Regressionstest umfasst sowohl ein
minimales mehrzeiliges Attribut als auch den realen Fall `zetaJ_zero` in
`ZetaPoleFactor.lean`.
