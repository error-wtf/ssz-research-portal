# Review-Dokument: `a3closed-48a02cfd15` / `TotDeriv.a3closed` (projekte-Anhängung an die geteilte Seite)

Zugehörige Artefakte (Finalstand):

- Geteilte Seite (UNVERÄNDERT): `proofs/totderiv-a3closed.html`, SHA-256 `2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b`
- Datensatz dieser Einheit: `data/proof-atlas/curation/a3closed-48a02cfd15.json`, SHA-256 `ecbc847628f61890d00d44d50b4f8b349c5a37672866b3297b5f2da53bf13e52` (C1-Stand, `publicEvidence` null; Registration in C2 mit `sharedWith: a3closed-1122fca9d3`)
- Schwester-Datensatz (unverändert): `data/proof-atlas/curation/a3closed-1122fca9d3.json`, SHA-256 `a49cdefd0da47a34dddec38c87c02a51170b1c835c0a010eb928098b907cd29e`, dessen `publicEvidence.contentSha256` weiterhin exakt dem Seiten-Hash entspricht (frisch assertiert)
- Geteilte Evidenz: Receipt `data/proof-atlas/evidence/a3closed_eigenssz_3195a7bc_b5b44c4/receipt.json` (SHA-256 `caa2614e…`) und Kernel-Export `data/proof-atlas/kernel-exports/totderiv_a3closed.jsonl` (SHA-256 `c4a3f969…`)
- Quelle: `projekte/mathverify/Mathverify/E067B2A3Derivative.lean` (beweise@`b5b44c4…`), SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, per cmp byte-identisch mit `eigen/ssz/Mathverify/E067B2A3Derivative.lean` (frisch verifiziert)
- Reproduzierbarer Builder: `scripts/build_a3closed_projekte_record.py` (parametrisiert, ruff-sauber, alle Frisch-Verifikationen assertiert)

## 1. Anhängungs-Begründung (Muster Handover Abschnitt 2e)

Die projekte-Quelldatei ist per cmp **byte-identisch** mit der eigen/ssz-Datei der Schwester-Einheit `a3closed-1122fca9d3` (beide SHA-256 `3195a7bc…060a`, 6714 Bytes; frisch verifiziert bei main `b5b44c4`). Die individuelle Seite `proofs/totderiv-a3closed.html` dokumentiert beide Pfade und beide Queue-Items bereits ausdrücklich (Header: „Byte-identische Kopie derselben Dateifassung: `projekte/mathverify/…` (Queue-Item `a3closed-48a02cfd15`") sowie der Namenskollision-Absatz mit allen drei Items). Deshalb wurde **keine zweite Seite erzeugt und die Seite nicht verändert** — der `publicEvidence`-Hash der Schwester-Einheit (`2ca2f098…`) bleibt gülig (frisch assertiert). Geteilte Evidenz (Receipt, Kernel-Export, per-Datei-Einträge) ist durch die cmp-Byte-Identität begründet und im Datensatz transparent dokumentiert (`sharedPageNote`, adaptierte `note`-Texte).

## 2. Unabhängige Reviews

Zwei unabhängige Read-only-Subagenten (`explore`-Konfiguration) dieser Einheit, jeweils mit eng begrentztem Lese-Umfang:

### 2a. Mathematik-Review (`a3closed-projekte-math-review`)

**Verdict: `derivationVerified: true` — „tragfähig".**

Verifiziert: Zeilen 98–107 in beiden Quelldateien identisch (Tabellenvergleich inkl. Zeile 102 `noncomputable def a3closed … := q * (p * r ^ 2 / 4 - r * F / 2)` und Theorem `a3_eq_closed` 105–107; beide Dateien 6714 Bytes); Ring-Identität symbolisch nachgerechnet (beide Seiten = `p·r²q/4 − r·F·q/2`); `sharedPageNote` deckt sich vollständig mit dem Seiten-Header (projekte-Pfad, Queue-Item, Namenskollision mit allen drei Items); alle Zeilennummern exakt.

**Befund B1 (Info, keine Beanstandung):** derivation Schritt 1 zitierte „Zeilen 98-100" für a1/a4 — präziser ist 99-100 (Zeile 98 ist nur der Dokumentationskommentar). **Eingearbeitet:** der Builder wurde korrigiert, der Datensatz auf den oben genannten Finalstand regeneriert (einzige Änderung: „:99-100; Zeile 98 ist der Dokumentationskommentar"); Follow-up-Bestätigung angefordert (Abschnitt 4). Alle anderen Zeilenangaben waren exakt.

### 2b. Fitness-/Ehrlichkeits-Review (`a3closed-projekte-fitness-review`)

**Verdict: `derivationVerified: true` (Fitness-Sicht) — „tragfähig"**, nur Info-Anmerkungen.

Verifiziert: alle von `evaluate_item`/`curation_is_current` gelesenen Felder typkorrekt (sourceHash 16-hex, fullSourceSha256 64-hex mit konsistentem Präfix, detailPage/proofPlayer/visualization mit path+anchor, explanation, derivation 6 nichtleere Strings, derivationVerified, review.status/reviewer/evidence, sharedPageNote); Anker `id="theorem-detail"`, `id="proof-player"`, `id="visualization"` wörtlich in der Seite; Header dokumentiert beide Queue-Items inkl. `a3closed-48a02cfd15`; Hash-Textvergleich (`c4a3f969…`, `caa2614e…`, `3195a7bc…060a`, `aebde72e…`) stimmt exakt mit der Schwesterseite überein; Privacy-Sichtprüfung ohne Befund (keine absoluten Pfade, kein Kyrillisch/CJK); kein Compile-Erfolgsanspruch der Gesamtdatei, 9 Fehler + sorryAx ausdrücklich dokumentiert.

**Info-Anmerkungen und deterministische Schließung durch den Koordinator (Abschnitt 3):**

- **B1:** Seiten-Hash `2ca2f098…` aus dem HTML allein nicht verifizierbar → Koordinator-Nachrechnung (Abschnitt 3).
- **B2:** Existenz von `review.evidence` im 3-Dateien-Limit nicht prüfbar; HTML verlinkt abweichend das Schwester-Review-Doc (erwartet: Seite unverändert) → Koordinator-Check (Abschnitt 3); eigener Review-Doc wird mit diesem Dokument angelegt.
- **B3:** `minimalExcerptCompileLog.sha256` = `e3b0c442…` (Empty-Digest) → verifiziert: die Log-Datei ist 0 Bytes (stummer Lean-Erfolg bei Exit 0), ihr SHA-256 ist exakt der Empty-Digest, deckungsgleich mit dem im Receipt dokumentierten Wert.
- **B4:** `publicEvidence` fehlt → `publicly_reachable` false (erwartet bis C2).

## 3. Deterministische Gegenprüfung durch den Koordinator (21/21 Checks grün)

1. **B3-Aufklärung:** Excerpt-Compile-Log 0 Bytes; SHA-256 == Empty-Digest `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`; Receipt dokumentiert denselben Wert.
2. **Hash-Konsistenz des Datensatzes:** `kernelEvidence.sha256`, `replayEvidence.sha256` und alle 10 per-Datei-Evidenz-Einträge stimmen mit den Dateien überein; Datensatz-SHA `ecbc8476…` bestätigt; B1-Fix (99-100) im Datensatz enthalten.
3. **B1/B2:** Seiten-Hash per Nachrechnung == `2ca2f098…`; alle `../`-href-Ziele der Seite existieren auf Disk; Schwester-Review-Doc existiert (Seiten-Link); Schwester-`publicEvidence.contentSha256` == aktueller Seiten-Hash (Seite unverändert, Schwester-Nachweis bleibt gültig).
4. **Ingest-Dry-Run** gegen die echte `evaluate_item`-Logik: 12/14 Felder true; fehlend genau `derivation_verified` (dieses Review-Dokument) und `publicly_reachable` (C2) — erwarteter Zwischenstand, Datensatz schema-valide; `detailSha256` == geteilter Seiten-Hash.

## 4. Follow-up-Bestätigungen auf dem Finalstand

Nach der B1-Einarbeitung (Regeneration auf Datensatz `ecbc8476…`, Seite unverändert `2ca2f098…`) wurden beide Reviewer um kurze Bestätigung gebeten; beide haben den Finalstand gegengelesen und bestätigt:

- **Mathematik-Review (`a3closed-projekte-math-review`):** derivation Schritt 1 steht jetzt exakt in der präzisierten Form („…:99-100; Zeile 98 ist der Dokumentationskommentar"), matches Zeilen 99/100 in beiden Quelldateien — „B1 erledigt"; alle übrigen Inhalte unverändert und weiterhin korrekt, Ring-Identität weiterhin symbolisch verifiziert; „`derivationVerified: true` gilt weiter, keine neuen Befunde", Finalurteil „tragfähig".
- **Fitness-Review (`a3closed-projekte-fitness-review`):** Finalstand gegengelesen (einzige Änderung die präzise Zeilenangabe); „`derivationVerified: true`", Schema-Felder typkorrekt, „keine neuen Befunde — B1–B4 durch Koordinator deterministisch geschlossen", Ehrlichkeit unverändert dokumentiert; Finalurteil „tragfähig".

Beide Review-Verdicts (`derivationVerified: true`) gelten damit bestätigt auf dem finalen Stand dieses Dokuments. Das QA-Skript `scripts/qa_totderiv_a3closed_projekte_page.py` prüft die volle Kette (statisch inkl. aller Hash-Pins, cmp-Frischverifikation, Schwester-Gültigkeit, Link-Existenz + Browser gegen die geteilte Seite) unabhängig nochmals, lokal und öffentlich.

## 5. Ehrlichkeitserklärung

- Es wird **kein** Compile-, Replay- oder Nanoda-Erfolg der Gesamtdatei dieser Fassung (3195a7bc…) behauptet; die 9 Taktik-Fehler und die drei sorryAx-admittierten Ableitungs-Theoreme sind auf der geteilten Seite ausdrücklich dokumentiert; `a3_eq_closed` (Zeilen 105–107) ist intakt.
- Die Kernel-Felder ruhen auf dem geteilten versionsunabhängigen Deklarations-Record (byte-identische Deklarationszeile in allen drei Fassungen; deep-JSON-Gleichheit zwischen Excerpt-Export und frischem STRENG_NANODA-Korrektur-Export assertiert), nicht auf einem Compile der Gesamtdatei.
- Die Teilung von Seite und Evidenz ist ausschließlich durch die frisch verifizierte cmp-Byte-Identität der Quelldateien begründet und im Datensatz transparent dokumentiert; es wurde keine zweite Seite mit identischem Inhalt erzeugt.
- Keine physikalische Uhrenselektion oder Metrik-Aussage; Gegenstand ist eine mathematische Definition samt bewiesener Ring-Identität.
