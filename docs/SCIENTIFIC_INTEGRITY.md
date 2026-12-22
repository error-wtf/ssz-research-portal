# Wissenschaftliche Integrität: verbindliche Forschungs- und Review-Prinzipien

Stand: 2026-12-22. Diese Regeln gelten für Beweise, Modelle, numerische Experimente,
empirische Untersuchungen, Kurationsdatensätze, Visualisierungen und Veröffentlichungen.
„Fitness“ bedeutet ausschließlich mathematische und methodische Tragfähigkeit, niemals
Parameter-Fitting.

Leitsatz: **Wir leiten her, wir prognostizieren, wir überprüfen – wir fitten nicht.**

## 1. Die acht verbindlichen Prinzipien

### Zero Fitting
Es findet keine nachträgliche Parameteroptimierung anhand der zu erklärenden oder zu
validierenden Beobachtungsdaten statt. Interaktive Slider und Parameter-Sweeps dienen der
Veranschaulichung oder vorab deklarierten Sensitivitätsanalyse; sie sind kein Fitting.
Zielgrößen, Validierungsdaten und Auswahlkriterien dürfen nicht zur nachträglichen Verbesserung
der Übereinstimmung verwendet werden.

### Anti-Circularity
Die zu beweisende Aussage darf weder direkt noch indirekt in ihren eigenen Voraussetzungen
enthalten sein. Bedingte Consumer, Modellidentitäten und physikalische Interpretationen
werden getrennt ausgewiesen. Eine unter einer Annahme hergeleitete algebraische Beziehung
ist kein unabhängiger Nachweis ihrer physikalischen Prämissen.

### Independent Derivation
Parameter und mathematische Beziehungen werden aus deklarierten Definitionen hergeleitet
oder durch unabhängige Messungen bestimmt. Herkunft, Annahmen und Ableitungsschritte werden
dokumentiert. Aus Zielwerten rückwärts konstruierte Konstanten gelten nicht als unabhängig
hergeleitet.

### Fixed-Input Validation
Vor der Validierung werden Quellenrevision und Hashes, Toolchain, Paketrevisionen,
Modellparameter, Datenauswahl, Metriken, Negativkontrollen und Akzeptanzkriterien eingefroren.
Jede spätere Änderung erzeugt eine neue, begründete Version; sie ersetzt nicht stillschweigend
den ursprünglichen Prüfstand.

### Predictive Validation
Ein empirisches Modell muss vor dem Vergleich mit den Validierungsdaten konkrete, aus seiner
Struktur folgende Ergebnisse vorhersagen. Nachträgliche Reproduktion bekannter Werte ist keine
prädiktive Validierung. Reine Definitionen, algebraische Identitäten und formale Beweise können
dieses Kriterium als nicht anwendbar ausweisen; sie dürfen dann keine empirische Vorhersage
behaupten. Numerische Stichproben sind weder eine universelle Vorhersage noch ein Beweis.

### No Post-hoc Adjustment
Konstanten, Randbedingungen, Gewichtungen, Ausschlusskriterien und Auswahlregeln werden nach
Kenntnis der Ergebnisse nicht zur Verbesserung der Übereinstimmung verändert. Korrekturen
mathematischer Fehler sind erlaubt, müssen aber als neue Revision mit Ursache, Auswirkung und
unverändertem ursprünglichen Zieltyp dokumentiert werden.

### Independent Verification
Beweise, Hash-Pins, Regeneration und numerische Ergebnisse müssen aus versionierten Eingaben in
einem frischen Prozess reproduzierbar sein. Prüfprotokolle benennen Runner, Zeitpunkt,
Toolchain, Eingaben, Ausgaben und Hashes. Koordinatoren-Reproduktion, Read-only-Subagenten und
externe Drittprüfungen werden unterschieden; keine dieser Ebenen wird als eine andere ausgegeben.
Fehlende Artefakte oder nicht versionierte Skripte bleiben als Lücke sichtbar.

### Falsification First
Abweichungen, Gegenbeispiele, Negativkontrollen und fehlgeschlagene Compiles werden als
wissenschaftliche Ergebnisse dokumentiert. Reviews suchen aktiv nach Möglichkeiten, die Aussage
zu widerlegen. Abweichungen werden nicht durch nachträgliche Modellanpassung beseitigt.

## 2. Verbindlicher Review-Nachweis

Jede neue oder inhaltlich geänderte kuratierte Beweiseinheit erhält vor `verified` eine
achtzeilige Integritätsprüfung im Review-Dokument und im maschinenlesbaren Goldset. Pro Zeile:

Das unausgefüllte [Review-Template](SCIENTIFIC_INTEGRITY_REVIEW_TEMPLATE.md)
ist zu kopieren und mit tatsächlichen Primärbelegen zu ersetzen.

- stabile Prinzip-ID `P01` bis `P08`;
- Claim und Geltungsbereich;
- Status `PASS`, `PARTIAL`, `MISSING`, `ERROR` oder `JUDGMENT`;
- Severity `P0`, `P1` oder `P2`;
- Evidenzstufe `L0`, `L1` oder `L2` sowie konkrete Datei-/Zeilen- oder Artefakt-Fundstelle;
- erforderliche Maßnahme und deren erledigter oder offener Status.

`JUDGMENT` wird für begründete Nichtanwendbarkeit oder eine nicht allein durch eine Quelle
entscheidbare fachliche Einordnung verwendet. Nichtanwendbarkeit wird begründet und niemals als
empirischer Erfolg verkauft. `L2` allein genügt nicht für `PASS`. Ein offener `P0`- oder `P1`-Befund
blockiert `verified` und jede Vollständigkeitsaussage. Automatische Prüfungen kontrollieren
Format, Hashes und Vollständigkeit der Nachweise; sie ersetzen kein mathematisches Urteil.

## 3. Status- und Veröffentlichungsdisziplin

Es wird ausdrücklich unterschieden: unbedingt bewiesen, bedingt bewiesen, formalisiert,
unabhängig formal geprüft, numerisch untersucht, empirisch untersucht, physikalisches Postulat,
offene Hypothese, offene Verpflichtung, widerlegt, korrigiert und historisch. Ein grüner Build,
ein Indexeintrag, ein Quellcode-Stepper oder eine Visualisierung ist kein Ersatz für die
jeweils erforderlichen mathematischen und empirischen Nachweise.

Veröffentlichungen enthalten Quellenrevision, Prüfzeitpunkt, tatsächliche Reichweite und offene
Grenzen. Fehler und Widerlegungen bleiben versioniert sichtbar. Es werden keine Zugangsdaten,
privaten lokalen Pfade oder unveröffentlichten personenbezogenen Daten in Belege aufgenommen.

## 4. Mindestprüfung vor jedem Commit und Deployment

1. Die acht Prinzipien wurden anhand der Primärquellen geprüft, nicht aus früheren Reviews
   übernommen.
2. Alle Eingaben und erwarteten Ergebnisse waren vor dem Validierungslauf fixiert.
3. Die Regeneration lief in einem frischen Ausgabeverzeichnis; Hashes und Logs sind versioniert.
4. Negativkontrollen und bekannte Fehler bleiben dokumentiert.
5. Öffentliche Texte wurden nach Übertreibungen, Zirkularität und fehlender Unabhängigkeit
   durchsucht; gefundene Abweichungen wurden korrigiert oder als offen markiert.
6. Die tatsächlich veröffentlichte Seite und ihre Interaktionen wurden nach dem Deployment
   erneut geprüft.
