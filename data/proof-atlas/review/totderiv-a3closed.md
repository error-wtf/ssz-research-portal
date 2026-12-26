# Review-Dokument: `a3closed-1122fca9d3` / `TotDeriv.a3closed` (eigen/ssz-Fassung 3195a7bc…)

Zugehörige Artefakte (Finalstand nach Befund-Einarbeitung):

- Seite: `proofs/totderiv-a3closed.html`, SHA-256 `2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b`
- Datensatz: `data/proof-atlas/curation/a3closed-1122fca9d3.json`, SHA-256 `3116e10144b0c02ee080f2e8417a429ec8c41d533d839770e06b23594cb05356`
- Evidenz-Receipt: `data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json`, SHA-256 `caa2614e0cc3854f4a49a82fcb49e4aaf6a6a410a64127606162fbafb1dec029`
- Gepinnter Kernel-Record: `data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl`, SHA-256 `c4a3f9691b63972b8c66fc62da06b6f9ef14e674ab735764fe68e37ffd47c0af`
- Quelle: `eigen/ssz/Mathverify/E067B2A3Derivative.lean` (beweise@`b5b44c4…`), SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`

## 1. Unabhängige Reviews

Zwei unabhängige Read-only-Subagenten (`explore`-Konfiguration) dieser Einheit:

### 1a. Mathematik-Review (`a3closed-math-review`)

**Verdict: `derivationVerified: true` — abschließendes Urteil „tragfähig", keine blockierenden Beanstandungen.**

Nachgerechnet und bestätigt vom Reviewer:

- Definition = Quellzeile 102 exakt; symbolische Ring-Normalform beider Seiten identisch (Polynomvergleich über ℚ in 4 Variablen: `¼·r²pq − ½·rFq`).
- Alle 5 Beispiel-Tabellenzeilen exakt rational korrekt inkl. `a3 = a3closed`.
- Grenzfälle q=0, r=0, p=F=0 symbolisch bewiesen; Totalität auf ℝ⁴ korrekt.
- Zeilennummern 99–102, 105–107, 189, 21–28 sowie alle 9 Fehlerzeilen (78/80/88/116/128/131/151/168/186) per Offset-Reads gegen Quelle und Log verifiziert — alle Fehler in Theorem-Beweisskripten; Log bestätigt sorryAx exakt für die drei genannten Ableitungs-Theoreme, `a3_eq_closed` sauber.
- Scope-Aussagen decken sich mit dem Receipt; float64-Exaktheitsargument korrekt (max. Nenner 1024, Beträge klein; empirisch 502.401 Gitterproben plus Kurvenlabor: Residuum in allen Fällen exakt 0).
- Regeneration nachverifiziert: neuer LaTeX-Block mathematisch korrekt, neue Datensatz-Einträge rein additiv; alle Befunde betreffen unveränderte Inhalte.

**Befunde und Behandlung:**

- **B1 (kosmetisch):** Die `._proof_1`-Note formulierte „Literal 2 in `r·F/2`" — missverständlich, da Literal 2 zuerst im Rumpf von `a1` selbst (`-r^2*q/2`) benötigt wird. **Eingearbeitet:** Seite und Datensatz präzisieren jetzt „Literal 2; zuerst benötigt im Rumpf von `a1` selbst, modulweit geteilt und nach dieser ersten nutzenden Definition benannt — keine fachliche Abhängigkeit von a1". Regeneration auf den oben genannten Finalstand; Reviewer-Follow-up zur Bestätigung angefordert (Abschnitt 3).
- **B2 (wichtig, Prüftiefe):** Der Reviewer konnte SHA-256-Pins und Byte-Identitäten nicht unabhängig nachrechnen (Shell durch Policy gesperrt) und die `#print/pp.all`-Lemma-Typen nicht selbst verifizieren. **Behandlung:** Die Hash-Konsistenz wurde deterministisch vom Koordinator nachgerechnet (Abschnitt 2); die `#print/pp.all`-Verifikation wurde vom Koordinator am Excerpt-olean selbst ausgeführt (Abschnitt 2, Punkt 4) und ist damit belegt, nicht nur behauptet.
- **B3 (kosmetisch):** „Elaboriert fehlerfrei" ruht auf Minimal-Auszug plus Fehlerfreiheit der Zeilen 99–102 im Recovery-Modus; die Seite legt das transparent offen. Kein unbelegter Erfolgsanspruch gefunden — keine Änderung nötig.

### 1b. Fitness-/Ehrlichkeits-Review (`a3closed-fitness-review`)

**Verdict: `derivationVerified: true` (Fitness-Sicht) — inhaltlich „tragfähig"**, mit prozessualer Beanstandung: Drei Pflichtprüfungen waren dem Reviewer durch die Policy gesperrt (Bash denied) und mussten deterministisch nachgeholt werden.

Vom Reviewer verifiziert: Anker (`theorem-detail`, `proof-player`, `visualization`) wörtlich vorhanden; JS-Formeln algebraisch identisch mit den Lean-Definitionen; alle 5 Beispielzeilen von Hand nachgerechnet korrekt; Seiten-Zitate (Zeilen 98–107) byte-inhaltlich quellengetreu; keine erfundenen InfoTree-Zwischenziele; Schema gegen `evaluate_item` vollständig und typkorrekt; konsequente Ehrlichkeit (kein Compile-Erfolg der Gesamtdatei behauptet, 9 Fehler und sorryAx-Theoreme ausdrücklich dokumentiert); Privacy-Sichtprüfung ohne Befund.

**Befunde und Behandlung:**

- **B1 (wichtig):** Hash-Konsistenz ungeprüft (Policy). **Geschlossen deterministisch** (Abschnitt 2, Punkt 1): 28/28 Checks grün.
- **B2 (wichtig):** `proof-page.js` nicht gelesen. **Geschlossen:** Koordinator hat die geteilte Datei vollständig gelesen (dispatcht `proofstep` mit `detail.index`, verdrahtet `.step`-Artikel, bindet alle Control-IDs `prev/next/play/reset/fullscreen/speed/step-slider/step-count`); die Seite hat den `proofstep`-Listener mit `ev.detail.index`; zusätzlich empirischer Browser-Smoke-Test (Chromium, `--no-sandbox`): Player vor/zurück/Slider/Tastatur/Play-Pause funktionieren, Explorer rechnet korrekt, keine Konsolen-/Seitenfehler.
- **B3 (wichtig):** Link-Existenz nicht prüfbar. **Geschlossen deterministisch** (Abschnitt 2, Punkt 3): alle `../`-href-Ziele der Seite existieren auf Disk; einziger fehlender Ziel war das presente Review-Dokument (erwartet, B4).
- **B4 (kosmetisch, erwartet):** Review-Dokument fehlte noch (`derivation_verified` würde false setzen), `publicEvidence` fehlt bis C2. **Behandlung:** Dieses Dokument closes B4 für `derivation_verified`; `publicEvidence` folgt in C2 nach öffentlicher HTTP-Verifikation.

## 2. Deterministische Gegenprüfung durch den Koordinator (schließt die Prüftiefen-Lücken)

Programmatisch ausgeführt, 28/28 Checks grün:

1. **Hash-Konsistenz:** `kernelEvidence.sha256`, `replayEvidence.sha256` und alle 10 per-Datei-Evidenz-Einträge (`compileAttemptLog`, `minimalExcerptCompileLog`, `excerptKernelExportLog`, `excerptAxiomProbeLog`, `korrekturCompileLog`, `korrekturKernelExportLog`, `korrekturAxiomProbeLog`, `strictReplayExcerpt`, `statementComparisonEntry`, `statementComparisonCheckLog`) stimmen mit den Dateien überein; Receipt-Zielrecord == gepinnter Record; `excerptRecordEqualsKorrekturRecord: true`.
2. **Receipt-Konsistenz:** 9 erwartete Fehlerzeilen, Excerpt-Exit 0, Korrektur-Gegencompile Exit 0, kein selbstreferenzieller Selbst-Hash.
3. **Link-Existenz:** alle `../`-href-Ziele der Seite auf Disk vorhanden (einzige Ausnahme war das presente Review-Dokument, jetzt angelegt).
4. **`#print/pp.all`-Verifikation am Excerpt-olean (Koordinator, Lean v4.35.0-rc4):** `TotDeriv.a1._proof_1 : (1+1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1`; `TotDeriv.a3closed._proof_1 : (3+1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3`; im voll elaborierten Wertterm von `TotDeriv.a3closed` erscheinen `@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast TotDeriv.a3closed._proof_1` (Literal 4 in `… / 4`) und `@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast TotDeriv.a1._proof_1` (Literal 2, geteilt). Der Wertterm ist wörtlich `fun r p F q => q * (p * r ^ 2 / 4 - r * F / 2)`.
5. **Ingest-Dry-Run** gegen die echte `evaluate_item`-Logik: 12/14 Felder true; fehlend genau `derivation_verified` (Review-Dokument) und `publicly_reachable` (C2) — erwarteter Zwischenstand, Datensatz schema-valide.
6. **Browser-Smoke-Test** (Chromium): 6 Schritte, Explorer-Werte exakt wie die unabhängige Fraction-Referenz (Default: a1=−8, a4=2, a3=8, term1=3, term2=1, Klammer=2, a3closed=8; Vorzeichenmix: Klammer=−2, a3closed=8, Residuum exakt 0), 4 Term-Balken, 2 Kurven-Pfade, Player-Synchronisation, keine Konsolen-/Seitenfehler.

## 3. Follow-up-Bestätigungen auf dem Finalstand

Nach der B1-Einarbeitung (Regeneration auf Seite `2ca2f098…` / Datensatz `3116e101…`) wurden beide Reviewer um kurze Bestätigung gebeten; beide haben den Finalstand erneut gelesen und bestätigt:

- **Mathematik-Review (`a3closed-math-review`):** „Verdict `derivationVerified: true` und ‚tragfähig‘ gelten auf diesem Finalstand unverändert weiter." Die `._proof_1`-Note steht in Seite und Datensatz exakt in der präzisierten Form; alle übrigen Inhalte identisch mit dem geprüften Stand. „B1 ist erledigt." B2/B3 bleiben als nicht-blockierende Prüftiefen-Anmerkungen bestehen; die Koordinator-`#print`-Ausgabe ist konsistent mit dem gepinnten Record und nun evidenzdokumentiert.
- **Fitness-Review (`a3closed-fitness-review`):** „Verdict `derivationVerified=true` und ‚tragfähig‘ […] gelten weiter" und „B1–B3 erledigt" durch die deterministische Koordinator-Verifikation (28/28 Hash-Checks, proof-page.js-Verdrahtung plus Browser-Smoke-Test, alle href-Ziele vorhanden). Protokollvorbehalt des Reviewers: Die Hashes wurden von ihm selbst nicht nachgerechnet (Zugriff verweigert), die Bestätigung ruht auf der deterministischen Koordinator-Prüfung — diese ist in Abschnitt 2 dokumentiert und wird zusätzlich vom QA-Skript unabhängig geprüft. Finalurteil: „tragfähig".

Beide Review-Verdicts (`derivationVerified: true`) gelten damit bestätigt auf dem finalen Stand dieses Dokuments.

## 4. Ehrlichkeitserklärung

- Es wird **kein** Compile-, Replay- oder Nanoda-Erfolg der Gesamtdatei dieser Fassung (3195a7bc…) behauptet; die 9 Taktik-Fehler und die drei sorryAx-admittierten Ableitungs-Theoreme sind auf der Seite ausdrücklich dokumentiert.
- Die Kernel-Felder ruhen auf dem versionsunabhängigen Deklarations-Record (byte-identische Deklarationszeile in allen drei Fassungen; deep-JSON-Gleichheit zwischen Excerpt-Export dieser Fassung und frischem Export aus der STRENG_NANODA-Korrekturfassung 7d005c89… assertiert), nicht auf einem Compile der Gesamtdatei.
- `a3_eq_closed` (Zeilen 105–107) ist in dieser Fassung intakt (kein Compile-Fehler, `#print axioms` im Fehler-Log nur Standardaxiome) — diese Unterscheidung wird auf der Seite ausdrücklich gemacht.
- Keine physikalische Uhrenselektion oder Metrik-Aussage; Gegenstand ist eine mathematische Definition samt bewiesener Ring-Identität.
