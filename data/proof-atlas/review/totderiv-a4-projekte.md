# Review-Dokument — Einheit a4-2ec5c2e4eb (geteilte Seite mit a4-2fa23dbcce)

> **Nachtrag vom 22.12.2026:** Abschnitt 5 enthält das verbindliche Acht-Prinzipien-Audit und hat bei abweichenden Formulierungen Vorrang vor den historischen Abschnitten 1–4. Insbesondere werden „allgemeine Record-Versionunabhängigkeit“, „empirisch bewiesen“ und eine Wertterm-Attribution an den Kernel-Record dort präzisiert beziehungsweise korrigiert. Das originale Receipt bleibt als historisches Artefakt unverändert; `integrity-addendum.json` ergänzt seine Interpretation.

**Gegenstand:** TotDeriv.a4, 3195a7bc-Fassung `projekte/mathverify/Mathverify/E067B2A3Derivative.lean` (SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, 197 Zeilen, Zeile 100; eigen/ssz-Datei byte-identisch), Queue-Pin beweise@b5b44c4. Geteilte Seite für die Queue-Items `a4-2ec5c2e4eb` (projekte) und `a4-2fa23dbcce` (eigen/ssz) nach Muster 2g/2h.
**Seite:** `proofs/totderiv-a4.html` — SHA-256 `fbbfa62d69f3db0caa3bcf8cc0da7e8e3f76659d42cbca826c0561de4311f4c8` (nach Einarbeitung aller Review-Hinweise; Stand vor den Reviews: `e4b920dd1fc341ddc89fac2e4e59eddb7a128b2e36c25092b1b35910270f76ea`).
**Evidenz:** `data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4/` (Receipt-SHA-256 `09d2e6cee65b349fcda59d194471066f7ef3f51a941851f4c1e183d683a944e3`), Kernel-Pin `data/proof-atlas/kernel-exports/totderiv_a4.jsonl` (SHA-256 `be871493d6784e86a6928d3881e3fd3a3bf0bc6ef24f4d97b025bd54e677a729`).

## 1. Unabhängige Reviews (Read-only-Subagenten, keine Hash-Nachrechnung — policy-blockiert)

### 1.1 a4-projekte-math-review — Urteil: PASS (3 Hinweise, keine Blocker)
Programmatisch verifiziert (Textabgleich): eingebettete Vollquelle byte-identisch, Slot-Excerpt gleich, Player-Schritt-1-PRE == Zeile 100, Schritt-2-PRE == Zeilen 98–101, Schritt-3-PRE == Zeilen 105–107; alle mandatorischen Zeilennummern (98/99/100/101/102/105–107) exakt; Explorer-Mathematik korrekt (a4=F·q/2, Niveaulinien a4=±1 ⟺ F·q=±2, Quadranten, Bilinearität, Schritt-3-Identität, Beispieltabelle, Dyadik-/float64-Exaktheit); Ehrlichkeits-Attribuierung durchgehend konsistent, keine Übertreibung; Record-Versionunabhängigkeit korrekt als evidenzgestützter Beweis aus dem Minimal-Excerpt gerahmt. Hinweise: (6) JS-Laufzeitstring `renderPrule` zitiert „deriv_scale_q2 Z. 120-127" und „deriv_a3_prule Z. 131-155" ohne Korrekturfassungs-Attribuierung, während er zugleich „in DIESER 3195a7bc-Fassung" sagt — Leser könnten die Nummern auf den danebenstehenden 3195a7bc-Quelltext mappen (dort liegen deriv_scale_q2 auf 122–131, deriv_a3_prule auf 135–153); (7) Terminus „sorryAx-admittiert" streng genommen ungenau (scheiternder Compile liefert kein Olean) — intendierte Bedeutung aber durchgehend mit korrekter Erklärung gepaart; (8) Player-Intro „die angezeigten Lean-Zeilen sind Originalquelltext" deckt streng genommen auch die autorierten Kommentar-Annotationen in Schritt 4–5 ab.

### 1.2 a4-projekte-fitness-review — Urteil: PASS (9 Hinweise H1–H9, keine Blocker)
Konsistent verifiziert: Exit 1 mit exakt 9 Fehlerzeilen 78/80/88/116/128/131/151/168/186 (keine auf Slot-Defs) deckungsgleich Receipt ↔ Log ↔ Seite; Excerpt Exit 0; recordEqualsPin=true (21 Records, feldidentisch mit Pin); Probe nur Standardaxiome, byte-identisch mit Korrektur-Probe-Log; 2g-Querscheck inhaltlich bestätigt; Head-Bewegung transparent; geteiltes Seiten-Muster korrekt (beide Items/Pfade ab Init); kein Compile-Erfolg der Gesamtdatei behauptet; Versionunabhängigkeit korrekt als neu bewiesen gerahmt (2j hatte sie offengelassen). Hinweise: H1 Review-Dokument fehlte noch (planmäßig, Builder-Assert als Gate); H2 sorryAx-Pauschalformulierung überbroad — Log-#print-axioms zeigt sorryAx nur bei deriv_a3_prule, deriv_a3closed_explicit, deriv_forms_consistent, deriv_a3_eq_closed trägt nur Standardaxiome; H3 „(analog in deriv_scale_q2 bewiesen)" unscoped (deriv_scale_q2 hat in dieser Fassung eigene Compile-Fehler Z. 128/131); H4 Builder assertiert errorsOnSlotDefLines nicht explizit; H5 oleanSha256 ohne prüfbares Artefakt im Evidence-Baum; H6 Builder assertiert 2g-Inhalt/Probe-Byte-Identität/Deklarationszeilen-SHA nicht; H7 queuePinCommit ungeprüft, sourceCommit-Semantik divergent (Receipt: Evidenz-HEAD, Record: Queue-Pin); H8 „trustLevel 0" im a4-Receipt/Rohlog nicht dokumentiert; H9 Domain-Eintrag policy-blockiert einsehbar (Builder assertiert zur Laufzeit).

## 2. Abarbeitung aller Hinweise (Koordinator, deterministisch verifiziert)

| # | Hinweis | Maßnahme | Verifikation |
|---|---------|----------|--------------|
| M6 | JS-String mit falscher Zeilen-Attribution | `renderPrule`-String korrigiert: deriv_scale_q2 jetzt „3195a7bc: Z. 122-131, dort fehlerhaft; bewiesen in der Korrekturfassung Z. 120-128"; deriv_a3_prule „3195a7bc: Z. 135-153 … Korrekturfassung (dort Z. 131-155)" | Koordinator-Gegenprobe am Quelltext: projekte deriv_scale_q2 Z. 122–131 (Fehler Z. 128/131), deriv_a3_prule Z. 135–153 (Fehler Z. 151); korrektur deriv_scale_q2 Z. 120–128, deriv_a3_prule Z. 131–155 (jeweils per grep/awk am Repo verifiziert) |
| M7 + H2 | sorryAx-Pauschalformulierung | Alle Pauschalstellen auf der Seite und im Record präzise gefasst: sorryAx tragen genau deriv_a3_prule (Z. 135–153), deriv_a3closed_explicit (ab Z. 163), deriv_forms_consistent (ab Z. 177); a3_eq_closed (Z. 105–107) und deriv_a3_eq_closed (ab Z. 157) zeigen nur Standardaxiome — jeweils mit Quellenangabe „Fehlerrecovery-#print-axioms-Ausgabe am Ende des Ganzdatei-Compile-Logs" | Koordinator hat das Ganzdatei-Log zeilenweise gelesen: Log-Z. 44 a3_eq_closed nur Standardaxiome, Z. 46 deriv_a3_prule sorryAx, Z. 47 deriv_a3_eq_closed nur Standardaxiome, Z. 48 deriv_a3closed_explicit sorryAx, Z. 49 deriv_forms_consistent sorryAx. Schwester-Konvention (a3closed-1122fca9d3 sorryAxNote) übernommen |
| M8 | Player-Intro überbroad | Intro präzisiert: Schritt 1–3 wörtlicher Originalquelltext, Schritt 4–5 autorierte Kommentar-Annotationen (-- präfixiert) | Generator-Lauf, STRUCTURE_OK |
| H1 | Review-Dokument fehlte | Dieses Dokument angelegt (vor Builder-Lauf) | Builder-Assert `(ROOT / REVIEW_REL).is_file()` |
| H3 | deriv_scale_q2 unscoped | Alle „analog in deriv_scale_q2 bewiesen"-Stellen gescopt: in dieser Fassung Z. 122–131 selbst fehlerhaft (Fehler Z. 128/131), bewiesen erst in der Korrekturfassung Z. 120–128; zudem falsche Korrektur-Angabe „120–127" auf „120–128" korrigiert | Koordinator-Gegenprobe am Korrektur-Quelltext (theorem Z. 120, Beweisende field_simp Z. 128) |
| H4 | errorsOnSlotDefLines nicht assertiert | Builder assertiert jetzt `fca["errorsOnSlotDefLines"] == []` (eigene Evidenz und 2g-Schwester) | Builder-Lauf |
| H5 | oleanSha256 ohne Artefakt im Baum | Seite und Record-Notiz präzisiert: Hash vom Koordinator frisch gegen das verwahrte Excerpt-Build-Artefakt verifiziert, Artefakt nicht im Evidence-Baum (binarer Olean würde Source-Pfade einbetten — Privacy); Nachweis hier | Koordinator: sha256 des verwahrten Excerpt-Oleans = `2203e30469bbe40eed40ed65247b291524facb741b98c64e3f0b30790bd3fbd3` == Receipt-Feld (frisch nachgerechnet) |
| H6 | Builder-Asserts lückig | Builder assertiert jetzt zusätzlich: 2g-Receipt-Inhalt (identische errorLineNumbers + errorsOnSlotDefLines == []), Probe-Log byte-identisch mit dem Korrektur-Probe-Log (SHA-Vergleich), Deklarationszeilen-SHA frisch nachgerechnet (projekte Z. 100 und korrektur Z. 99, Konvention: SHA ohne Newline) | Builder-Lauf; Koordinator-Vorabprobe: beide Probe-Logs SHA `a88df1dcbff8435f809184b7a221583c7a2931111088fb23211ace8b411bff2a` (identisch); Deklarationszeilen-SHA `86539368…` frisch bestätigt |
| H7 | queuePinCommit/sourceCommit-Semantik | Builder assertiert `receipt["queuePinCommit"] == SOURCE_COMMIT`; Record enthält neues Feld `sourceCommitSemantics` (Record: Queue-Pin b5b44c4; Receipt: Evidenz-HEAD) und `repoHeadAtCurationTime` | Builder-Lauf |
| H8 | trustLevel 0 unevidenziert | Seite und Record-Notiz zitieren jetzt die Quelle: trustLevel 0 gemäß Exporter `scripts/export_kernel_deps.lean` Z. 117 (`importModules … (trustLevel := 0)`) | Koordinator-Gegenprobe im Exporter-Quelltext (Z. 6 Dokstring, Z. 117 Code) |
| H9 | Domain-Eintrag policy-blockiert | Builder assertiert die Deklaration zur Laufzeit (find_decl, file/line/fullName/kind/sha256/commit/signature) | Builder-Lauf |
| — | Head-Bewegung 0fd9dfb → bda643b (nach Review-Eingang, fremde RH_A11-Session) | Generator und Builder verifizieren jetzt per `git diff --quiet <Evidenz-HEAD> <aktueller HEAD> -- <datei>` die Byte-Identität aller drei gepinnten Dateien zwischen den HEADs; Seiten-/Record-Texte unterscheiden Evidenz-HEAD und aktuellen HEAD (`@@CURRENT_HEAD@@` / `repoHeadAtCurationTime`) | Koordinator: `git diff 0fd9dfb..bda643b` über die drei Dateien leer; Content-Hashes frisch am aktuellen HEAD (Generator-Asserts) |

## 3. Deterministische Koordinator-Checks

- Quell-Pins: SHA-256 `3195a7bc…`, 197 Zeilen, Signatur Zeile 100, Nachbarzeilen a1=99/a3=101/a3closed=102, eigen/ssz byte-identisch — in Evidenz-Skript, Generator und Record-Builder assertiert.
- Ganzdatei-Status: Exit 1, exakt 9 Fehlerzeilen 78/80/88/116/128/131/151/168/186, keine auf Slot-Defs 98–102; Log-SHA `aebde72e…`; Querscheck mit 2g-Evidenz (byte-identische eigen/ssz-Datei bei b5b44c4): identische Fehlerzeilen — jetzt auch inhaltlich im Builder assertiert.
- Minimal-Excerpt (Zeilen 1, 21–28, 98–100, 189): Exit 0 mit `-DwarningAsError=true`; Empty-Digest-Log `e3b0c442…` = stummer Erfolg; Olean-SHA `2203e304…` vom Koordinator frisch gegen das verwahrte Artefakt verifiziert.
- Kernel-Export auf dem Excerpt: 21 Records, Ziel-Record `TotDeriv.a4` deep-JSON-gleich mit dem Pin `totderiv_a4.jsonl` (SHA `be871493…`) — Record-Versionunabhängigkeit für a4 über alle drei Fassungen damit bewiesen (in 2j noch ausdrücklich offen); trustLevel 0 gemäß Exporter-Quelltext Z. 117.
- Axiom-Probe auf dem Excerpt (nur TotDeriv.a4, Ziel voran): nur propext/Classical.choice/Quot.sound, kein sorryAx; Log byte-identisch mit dem Korrektur-Probe-Log (beide SHA `a88df1dc…`, vom Koordinator frisch nachgerechnet).
- Fehlerrecovery-#print-axioms im Ganzdatei-Log (Koordinator zeilenweise gelesen): sorryAx genau bei deriv_a3_prule / deriv_a3closed_explicit / deriv_forms_consistent; a3_eq_closed und deriv_a3_eq_closed nur Standardaxiome. a3_eq_closed ist zusätzlich durch die Schwester-Evidenz `a3_eq_closed_projekte_3195a7bc_91657a9` (Einheit a3_eq_closed-23777376cc) deklarationsbezogen verifiziert (intakter Beweis, Minimal-Excerpt Exit 0).
- Zeilenlagen (Koordinator per grep/awk am Repo verifiziert): projekte — a3_eq_closed Z. 105–107, deriv_scale_q2 Z. 122–131, deriv_a3_prule Z. 135–153, deriv_a3_eq_closed ab Z. 157, deriv_a3closed_explicit ab Z. 163, deriv_forms_consistent ab Z. 177; korrektur — a4 Z. 99, deriv_scale_q2 Z. 120–128, deriv_a3_prule Z. 131–155.
- Head-Bewegung: Evidenz-HEAD `0fd9dfb…`, aktueller HEAD `bda643b…` (fremde RH_A11-Session); `git diff` über alle drei gepinnten Dateien leer; Content-Hashes frisch am aktuellen HEAD assertiert (Generator + Builder).
- Generator-Checks nach Hinweis-Einarbeitung: NODE_CHECK_OK, PRIVACY_SCAN_OK, LATEX_CHECK_OK, STRUCTURE_OK steps=5 source_byte_exact=True; neue Seiten-SHA `fbbfa62d…` (44912 Bytes).

## 4. Ergebnis

Beide Reviews PASS; alle Hinweise (3 math, 9 fitness) abgearbeitet und deterministisch verifiziert, zusätzlich die zwischenzeitliche Head-Bewegung abgesichert. Keine offenen Befunde; keine Übertreibung auf der Seite (kein Compile-Erfolg der Gesamtdatei, sorryAx-Status präzise auf die drei betroffenen Theoreme gescopt, Labor als Veranschaulichung deklariert, keine physikalischen Aussagen, kein RH-Bezug der Mathematik).

**Status: verified** (Reviewer: a4-projekte-math-review + a4-projekte-fitness-review, Read-only-Subagenten; deterministische Abschlussprüfungen durch den Koordinator, siehe Abschnitt 3).

## 5. Nachtrag: verbindliches Audit gegen die acht wissenschaftlichen Grundprinzipien

**Auditdatum:** 2026-12-22, 08:12 UTC
**Geprüfter Stand:** ursprünglich veröffentlichter C1 `2abb1631f069a119bd9e3d507cd4f75ecc65c3fc` und öffentliche Evidenz C2 `c11d68d`; dieser Nachtrag korrigiert in einer neuen Revision, ohne Git-History umzuschreiben.
**Korrigierte lokale Seite:** `proofs/totderiv-a4.html`, SHA-256 `5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87`.
**Maschinenlesbares Regression-Goldset:** `data/proof-atlas/review/totderiv-a4-projekte-principles.csv`, acht Zeilen, SHA-256 `ab54e3ef1c9fc8e41c9ea92812514da3a9bc3ef7cf2e327dd55d1a9406bd5458`.

### 5.1 Methode und Evidenzstufen

Ein frischer Read-only-Subagent (`c1-principles-auditor`) prüfte die Claims unabhängig gegen Quelle, Receipt, Logs, Pin, Kuration, Generator und QA. Er rechnete zehn Artefakt-Hashes sowie die Deep-JSON-Gleichheit selbst nach. Lean-Ausführung war ihm in seiner Read-only-Umgebung nicht erlaubt; sein Bericht wird deshalb nicht als Lean-Replay ausgegeben. Ergänzend führte der Koordinator einen tatsächlichen frischen Clean-room-Lauf mit Lean `4.35.0-rc4` aus. Alle für ein PASS verwendeten Nachweise sind **L0-Primärartefakte** aus Quelle, Logs, versionierten Skripten und frisch erzeugten Reports. L2 wurde für kein PASS verwendet.

„Fitness“ bedeutet in diesem Review ausschließlich mathematische und methodische Tragfähigkeit, **nicht Parameter-Fitting**.

### 5.2 Einzelurteilung der acht Prinzipien

| ID | Prinzip | Ausgangsbefund | Finaler Status | Severity | L0-Hauptbeleg und erforderliche Maßnahme |
|---|---|---|---|---|---|
| P01 | Zero Fitting | PASS | **PASS** | P2 | Quellzeile 100 und feste dyadische QA-Eingaben mit unabhängiger `Fraction`-Referenz; keine Beobachtungsdaten, keine Parameteroptimierung. Slider bleiben Veranschaulichung. |
| P02 | Anti-Circularity | **PARTIAL, P1** | **PASS nach Korrektur** | P2 | Der Claim „Versionunabhängigkeit über alle drei Fassungen/empirisch bewiesen“ war weiter als der konkrete Vergleich. Seite, Kuration, Generator und Addendum wurden auf genau den `TotDeriv.a4`-Recordabgleich begrenzt; die Definition selbst stammt aus der gepinnten Quelle. |
| P03 | Independent Derivation | PASS mit P2-Hinweis | **PASS** | P2 | Definition und Ring-Identität aus `E067B2A3Derivative.lean` Zeilen 98–107. Der Record enthält kein Wertterm-Feld; der Rumpf `fun F q => F * q / 2` wird jetzt ausdrücklich aus der byte-identischen Quellzeile attribuiert. |
| P04 | Fixed-Input Validation | PASS | **PASS** | P2 | `reproduction-inputs.json` fixiert vor dem Lauf Quellen-, Excerpt-, Probe-, Exporter- und Pin-Hashes, Lean-Version, neun Paketrevisionen und erwartete Ergebnis-Hashes. Das Skript bricht bei jeder Abweichung ab. |
| P05 | Predictive Validation | nicht anwendbar | **JUDGMENT / not-applicable** | P2 | Reine Definition ohne empirisches Modell, Beobachtungsdaten oder Uhrenselektion. „Empirisch bewiesen“ wurde entfernt. Es wird keine prädiktive Validierung behauptet. |
| P06 | No Post-hoc Adjustment | PASS | **PASS** | P2 | Die Revision engt Claims ein und korrigiert Attributionen; keine Konstante, Gewichtung, Randbedingung oder Auswahlregel wurde an ein Wunschergebnis angepasst. Fehler und sorryAx-Status bleiben dokumentiert. |
| P07 | Independent Verification | **PARTIAL, P1** | **PASS nach Korrektur, begrenzt auf den deklarierten Scope** | P2 | Zunächst fehlten versionierte Excerpt-Quelle, Build-Skript und Toolchain-Pins. Jetzt sind sie versioniert; ein frischer Lauf belegt Exit-Codes und identische Hashes. Der Read-only-Audit rechnete Hashes und Record-Gleichheit unabhängig nach. Keine externe Drittprüfung wird behauptet. |
| P08 | Falsification First | PASS | **PASS** | P2 | Gesamtdatei-Exit 1 mit genau neun Fehlerzeilen `78/80/88/116/128/131/151/168/186`; sorryAx präzise auf drei Theoreme begrenzt. Der Negativstatus bleibt prominent und wird nicht wegadjustiert. |

### 5.3 Zusätzliche Befunde und ihre Erledigung

- **F3 / Wertterm (P2):** Der Kernel-Record besitzt die Felder `axioms`, `elaboratedType`, `isInternal`, `isPrivate`, `kind`, `module`, `name`, `proofDeps` und `typeDeps`, aber kein Wertterm-Feld. Die öffentliche Seite, Kuration und der versionierte Generator trennen jetzt Record-Felder und Definitionsrumpf aus der Quellzeile.
- **F4 / HEAD-Semantik (P2):** `0fd9dfb` bezeichnet den Evidenz-HEAD, `bda643b` einen zwischenzeitlichen Review-Stand, `78491b6` die ursprüngliche Kuration und `2dc7467` den Integritätsaudit-Stand. Das sind verschiedene Zeitpunkte, keine widersprüchlichen Content-Pins. Für die Currentness bleiben die Content-Hashes maßgeblich; die drei gepinnten Dateien wurden am Audit-HEAD erneut byte- und hashgleich geprüft.
- **F5 / Herleitungsscope (P2):** Das Produktregel-Labor ist in dieser Fassung kein verifiziertes Theorem. Es wurde aus der kuratierten `derivation`-Liste entfernt. `derivationVerifiedScope` lautet jetzt: „Verifiziert sind die Definition a4, ihre Slot-Einbettung, die intakte Ring-Identität a3_eq_closed, die deklarationsbezogenen Kernel-/Axiom-Fakten und die ausdrücklich gekennzeichneten Statusgrenzen. Das Produktregel-Labor und die sorryAx-tragenden Ableitungstheoreme dieser Fassung sind nicht Gegenstand des Verifikationsflags.“ Der fünfschrittige Player bleibt als didaktische Darstellung erhalten, kennzeichnet Schritt 4 aber weiterhin als nicht verifizierten Kontext.

### 5.4 Reproduktions- und Korrekturartefakte

| Artefakt | SHA-256 / Ergebnis |
|---|---|
| `scripts/reproduce_a4_projekte_excerpt.py` | `fadebeda5882de5a10a9b3e6c10c83cb11a0689d0d838c79e2224a566a5464c9` |
| `scripts/build_totderiv_a4_projekte_page.py` | `30d930634a11ff2f501172a8fcefd75fc9ca1e525e197be60fe6cdcd0692a9bf` |
| `reproduction-inputs.json` | `797ce686c04af84613f32becc8c4664e564c997e1e4abed3d62729b15f4ee51f` |
| versionierte Excerpt-Quelle | `3be697dc6976ebcc9b4d17086f2958a6df63d7523136111a030c5e952c610a45` |
| `integrity-addendum.json` | `e442d9c5d48e302f8085f37531c385775eb215985dfb06bcc9aca0c386f71bec` |
| `reproduction/reproduction.json` | `7e7f4ec5ac0134442a5b208122fdd120f497f17876bd0a0a315e11cb61c6f7d6` |
| frischer Clean-room-Lauf | Compile/Export/Axiom-Probe jeweils Exit 0; 21 Records; Zielrecord deep-JSON-gleich; Olean `2203e304…`; Export-Log `2e5077a4…`; Probe-Log `a88df1dc…`; nur Standardaxiome |

Das leere ursprüngliche Compile-Log wird nicht mehr allein als positiver Exit-Nachweis verwendet. Der frische Report enthält die tatsächlich vom Runner beobachteten Exit-Codes. Das binäre Olean wird weiterhin nicht veröffentlicht; sein Hash wurde im frischen Lauf unabhängig neu erzeugt und verglichen.

### 5.5 Zusammenfassung, Regression und öffentliche Prüfung

- Final: **7 × PASS, 1 × JUDGMENT (begründet nicht anwendbar), 0 × PARTIAL, 0 × MISSING, 0 × ERROR**.
- Ausgangsbefunde: **2 × P1** (P02 und P07), beide mit konkreter Korrektur und frischer Prüfung geschlossen. **Kein P0** und kein erfundener Beleg festgestellt.
- Das CSV-Goldset enthält dieselben acht IDs und Urteile wie diese Tabelle und dient künftigen Regression-Läufen. Früher bestandene Claims dürfen nicht stillschweigend kippen.
- Die alte öffentliche Seite mit Hash `fbbfa62d…` ist durch die korrigierte Revision ersetzt. Bis zur neuen Live-Prüfung wird `publicEvidence` auf `null` gesetzt; der frühere Nachweis bleibt als `previousPublicEvidence` historisiert. Ein alter HTTP-200-Nachweis wird nicht auf den neuen Seitenhash übertragen.
- **Lokale Browser-QA bereits bestanden:** `data/proof-atlas/qa/local-integrity-a4/report.json` meldet **179/179 Checks**, `ok=true`, keine Console-, Page- oder Response-Fehler; Desktop, Mobile, Slider, Proof Player, Links, Reproduktionsartefakte und Schema-2-Audit wurden tatsächlich ausgeführt.
- **Offener Veröffentlichungsschritt zum Zeitpunkt dieses Eintrags:** Deployment der korrigierten Seite, anschließend HTTP-Content-Hash, Desktop-/Mobile-Browserinteraktionen und Links gegen die tatsächlich ausgelieferte URL prüfen. Das Ergebnis wird in Abschnitt 6 ergänzt.

### 5.6 Integritätsentscheidung und Grenzen

Für den ausdrücklich begrenzten mathematischen Scope ist das Acht-Prinzipien-Audit nach den dokumentierten Korrekturen **PASS**. `verified` bezieht sich auf die in `derivationVerifiedScope` genannten Inhalte und Statusgrenzen, nicht auf die sorryAx-tragenden Produktregeltheoreme dieser Fassung. Es werden weiterhin **keine** allgemeine Versionunabhängigkeit, kein Gesamtdatei-Compile-Erfolg, kein unabhängiger Nanoda-Replay dieser Gesamtdatei, keine externe Drittprüfung, keine physikalische Uhrenselektion und keine empirische Vorhersage behauptet.

## 6. Öffentliche Live-Verifikation der korrigierten Revision

**Deployment:** Workflow `51009726986` für Portal-Commit `1021e633ffe850fce08bca2d960070415a6bf0c3` erfolgreich; Build und Deploy jeweils grün, einschließlich `Verify scientific integrity and evidence rules`. Die öffentlich gelesene `data/proof-atlas/deployment.json` nennt `publishedAt = 2026-12-22T08:22:23Z` und denselben Portal-Commit.

**Tatsächlich ausgelieferte Inhalte:** `GET https://error-wtf.github.io/ssz-research-portal/proofs/totderiv-a4.html` lieferte HTTP 200 mit 48.028 Bytes und SHA-256 `5ac8084a386289e18e8559b94eacafe4849674d186fd7e6ae02feb89a107fa87`, byte-identisch zur lokalen korrigierten Seite. Das neue Badge `A4-RECORDABGLEICH NACHGEWIESEN` ist vorhanden, das alte Versionunabhängigkeits-Badge nicht. Der öffentliche Reproduktionsreport hat ebenfalls den erwarteten SHA-256 `7e7f4ec5ac0134442a5b208122fdd120f497f17876bd0a0a315e11cb61c6f7d6`.

**Öffentliche Browser-QA:** `scripts/qa_totderiv_a4_projekte_page.py` wurde gegen die öffentliche Base-URL ausgeführt. `data/proof-atlas/qa/public-1021e63/report.json` meldet **179/179 Checks**, `ok=true` sowie null Console-, Page- und Response-Fehler; Report-SHA-256 `e912d5e9a8ac7a5c7bded97978e0da2b3e57f0c7c68748fe6a45e1aad9456304`. Desktop und Mobile, Slider und Neuberechnung, Proof Player vor/zurück/reset, Links, Formeln, Reproduktionsnachweise und Schema-2-Audit wurden gegen die Live-Seite geprüft. Screenshots: `desktop.png` SHA-256 `07eabad8dd70a9f30cb9a1f5799a1d17bb7fda8f243200047f4db36208404103`, `mobile.png` SHA-256 `0d8df6a97e9c212f45b9f94c386b8f9b36aedd34f5e55e57f4d9884e6ff8bb06`.

**Cross-platform-Vergleich und Regression:** Lokale und öffentliche Fassung sind bei Seite, Record-Scope, Wertterm-Attribution, Reproduktionsreport und Interaktionen konsistent. Der frühere öffentliche Nachweis `fbbfa62d…` bleibt nur als `previousPublicEvidence` historisiert und wurde nicht auf die neue Revision übertragen. Das achtzeilige CSV-Goldset bleibt unverändert; keine zuvor bestandene Claim wurde stillschweigend abgeschwächt.

**Finaler Status für diese Einheit:** `publicly_reachable` und `public_content_verified` sind für Portal-Commit `1021e63…` und Seiten-Hash `5ac8084a…` belegt; die 14/14-Zählung kann deshalb wieder auf 29 gesetzt werden. Das ist kein Pauschalnachweis für andere Seiten, kein Gesamtdatei-Compile, keine externe Drittprüfung und kein Abschluss offener RH-, M1/T09- oder SSZ-Probleme.
