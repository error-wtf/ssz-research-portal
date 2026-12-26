# Unabhängiger Review für `a4-d8afd8733f` / `E067B2A3Radial.a4`

**Status: VALID — vollständige Konstruktion, unabhängig geprüft ausschließlich im Scope LOCAL_L0. Keine offenen P0/P1-Befunde.**
**Reviewer:** `radial-a4-independent-review` (Explore, strikt read-only, ein unabhängiger Turn).
**Gegenstand:** genau eine `noncomputable def`, kein Theorem und keine Theorem-Herleitung.

## Geprüfter Finalkandidat

- Quelle: `eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean:14` im Repository `beweise`, Commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
- Quell-SHA-256: `5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7`; Zielzeile 14: `ef2d954dcca6f1273cf1b107240fab5ec31f394b85d51675f2703fdaa8ed5292`.
- Definition: `a4 f h φ r = F φ r * q f h r / 2`, mit `F φ r = 2 - φ r` und `q f h r = Real.sqrt (f r * h r)`.
- Seite: `proofs/e067b2a3radial-a4.html`, 37.636 Bytes, SHA-256 `0ac9d53642526ad82d0f55346aae26c967e5b13160a43dae9fe98b3b924024be`.
- Builder: `scripts/build_e067b2a3radial_a4_page.py`, SHA-256 `dbf665f27a532bae0fc2c7b46ef0034eeaa3b3b715558fafa60f56828d4d825b`.
- QA-Skript: `scripts/qa_e067b2a3radial_a4_page.py`, SHA-256 `c6c9035d8cc912083030929a5d9727f3995335764926cbaa428ed5c5ba998e10`.
- QA-Report: `data/proof-atlas/qa/e067b2a3radial-a4-local-draft5/report.json`, SHA-256 `213f9a1f95127448922fc2396438756e34fd95409fc7c5f66d7c9acfd3598d99`; 323/323 Checks, keine Konsolen-, Seiten- oder Response-Fehler.

## Unabhängiges Ergebnis

Der Reviewer recomputierte die genannten Datei-Hashes mit einer eigenen, gegen FIPS-180-4-Testvektoren validierten SHA-256-Implementierung und prüfte Bytezahlen gegen die Dateigrößen. Er verifizierte:

1. **Identität und Typ:** exakte Zielzeile, Kind `def`, öffentlicher/nicht interner Record, elaborierter Typ `(Real → Real) → (Real → Real) → (Real → Real) → Real → Real`, genau 1 typeDep und 14 proofDeps. `F`, `q`, `HDiv.hDiv`, `HMul.hMul` und `F._proof_1` sind vorhanden; Self-, spätere Derivativ-, `TotDeriv.a4`-, RH- und `sorryAx`-Abhängigkeiten fehlen.
2. **Formale Evidenz:** genau `propext`, `Classical.choice`, `Quot.sound`; alle 11 Modulkonstanten in der target-first Axiomprobe; sechs Artefaktpaare der beiden offiziellen Läufe byte-identisch. Der strikte Ganzdatei-Compile ist warnungsfrei; die Probe ohne `warningAsError` erhält sichtbar die `auxLemma`-Warnung für `F._proof_1`.
3. **Kontrollen:** fünf Checks gegen das tatsächlich importierte Ziel-`olean`; sie sind Konstruktionschecks, keine Gegenbeispiele zur Definition. Die veränderte Formel ohne `/2` ist korrekt unterschieden (`1/2 ≠ 1`). Injiziertes Axiom, `sorry` und Selbstreferenz scheitern fail-closed.
4. **Historie/Consumer:** beide Snapshots sind byte-identisch mit der Live-Quelle. `a3` und `a3_eq_closed` sind interne Consumer; `CheckRadial.lean` importiert/öffnet nur das Modul und enthält kein `a4`; drei Sister-Exporte bleiben Vergleichsevidenz.
5. **Seite und Interaktivität:** lineare Profile, `F`, `q`, `a4`, verändertes `Fq`, Lean-Totalisierung für `x≤0`, 81 Graphpunkte, ungültige/nicht endliche Eingaben und fünf synchronisierte Konstruktionsschritte sind mathematisch korrekt. Alle Fixtures wurden unabhängig nachgerechnet: Default `q=6,a4=3`, Einheit `1/2` gegen verändert `1`, negatives `F=-1/2`, Nullprodukt und negativer Radikand `0`, zweiter Satz `-√21/2`.
6. **Dokumentation und Grenzen:** deutsche Abschnitte und vollständige englische Fassung sind vorhanden. Keine Ableitung, Regularität, Clock-Auswahl, P5-Numerik, empirische Vorhersage, RH-/M1/T09-/SSZ-Abschluss, Nanoda-, externe Drittprüfung, InfoTree- oder andere Kopien-ID-Vollständigkeit wird behauptet. Numerische Samples werden nicht als allgemeine Beweise ausgegeben.
7. **Wissenschaftliche Prinzipien:** Zero Fitting, Antizirkularität, unabhängige Konstruktion, Fixed-Input-Validierung, No Post-hoc Adjustment und Falsification First sind im LOCAL_L0-Scope erfüllt. Predictive Validation ist begründet nicht anwendbar, weil kein empirisches Modell validiert wird.

## Nicht blockierende Beobachtungen und Coordinator-Disposition

1. **Legacy-Dateiname:** `negative-controls/Counterexamples.lean` heißt weiter so, obwohl die fünf Deklarationen Konstruktionschecks sind. JSON, Seite und QA bezeichnen sie korrekt; keine inhaltliche Fehlbehauptung. Der Dateiname bleibt aus Revisions-/Hash-Gründen unverändert und ist hier ausdrücklich als legacy bekannt.
2. **Anzeigestrings für √21:** Der Builder enthält die korrekten Displaystrings `√21 ≈ 4.582575695` und `−√21/2 ≈ −2.291287847`, statt sie zu formatieren. Der Reviewer recomputierte die Werte; die Browser-QA vergleicht unabhängig mit `math.sqrt(21)` bis `1e-12`. Keine mathematische Änderung am reviewed Kandidaten.
3. **Exporter-Reihenfolge:** Im rohen Kernel-Export steht `a4` an neunter Stelle; „target-first“ bezieht sich ausdrücklich auf die Axiomprobe, deren erste Zeile `a4` ist. Keine Irreführung gefunden.

## Reviewer-Grenzen — keine Hochstufung der Evidenz

- Die Subagenten-Toolpolicy verwehrte Shell-/Git-Ausführung. Die Aussage „genau ein einführender Commit / eine getrackte Datei“ konnte der Reviewer daher nicht unabhängig über `git log --all` neu ableiten; er prüfte Reflog-Konsistenz und beide Snapshot-Hashes. Die vollständige Git-Inventur bleibt **Coordinator-Evidenz**.
- Die `olean`-Binärdateien liegen nicht im Portal. Der Ziel-`olean`-Hash `0341da55877016a5044ac012d3b27eb9ef5dc992347efa0e8d7c1bf1ccbe9372` wurde als konsistente Angabe in byte-identischen Reports geprüft, nicht gegen unabhängig gelesene `olean`-Bytes. Lean-Kompilate und Proben wurden aus Logs geprüft, nicht vom Reviewer neu ausgeführt.
- Der Reviewer führte kein Lean, Chromium und kein Netzwerk aus und veränderte keine Datei. Offizielle Lean-Läufe, Browser-QA, Shell-/Builder-Läufe und öffentliche Prüfungen sind getrennte **Coordinator-Evidenz**, keine nachträgliche Zuschreibung an den Reviewer.

## Scope

**VERIFIED_LOCAL_L0 nur für `a4-d8afd8733f` / `E067B2A3Radial.a4` und den oben hash-gepinnten Kandidaten.** Die Konstruktion ist vollständig und unabhängig geprüft. Es gibt keine Theorem-Herleitung, keinen neuen Nanoda-Replay, keinen Gesamt-Repository-Build, keine externe Drittprüfung und keine öffentliche Erreichbarkeit allein aufgrund dieses Reviews. RH, M1/T09, SSZ-Physik, `TotDeriv.a4` und alle anderen Deklarationen bleiben unverändert und offen, soweit sie nicht eigene Nachweise besitzen.
