# Review-Dokument — Einheit a3closed-fada94f6f5

**Gegenstand:** TotDeriv.a3closed, Korrekturfassung `forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean` (SHA-256 `7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca`, 203 Zeilen, Zeile 101), beweise@b5b44c4.
**Seite:** `proofs/totderiv-a3closed-korrektur.html` (SHA-256 `304df33cb5b89fb8fda491e98e6b3d4a527d3af43f88d41b1ecf7818df71859b`).
**Evidenz:** `data/proof-atlas/evidence/a3closed_korrektur_7d005c89_b5b44c4/` (Receipt-SHA-256 `303e304e6a893599c8aa01756105135061b8c047aa8fba10c6884439e1dcc35d`).

## 1. Unabhängige Reviews (Read-only-Subagenten, keine Hash-Nachrechnung — policy-blockiert)

### 1.1 a3closed-korrektur-math-review — Urteil: PASS (5 Hinweise)
Geprüft: Seite gegen Originalquelle (Zeilen 97–191). Ergebnis: Ziel-Deklaration wörtlich identisch; Kern-Zeilennummern (98–101, 104–106) exakt; Ableitungs-Labor (Weg A/Weg B) termweise konsistent mit `deriv_a3_prule`/`deriv_a3closed_explicit` und algebraisch in Einklang mit `deriv_forms_consistent` (6/6 Terme); Beispielrechnung fehlerfrei; **keine Übertreibung** (kein RH-Bezug, physikalische Uhrenselektion explizit nicht behauptet, Ableitungs-Labor als Veranschaulichung deklariert). Hinweise: (1) `<title>`-Copy-Paste-Rest der Schwesterseite; (2) Zeilenbereich `deriv_a3_prule` „131–157" statt 131–155; (3) `deriv_forms_consistent` „183–191" statt 183–193; (4) „Theorem"-Großschreibung in drei `<pre>`-Blöcken trotz Originalquelltext-Anspruch; (5) Zähldifferenz 20 (Probe) vs. 21 (Aussagen-Abgleich) Deklarationen.

### 1.2 a3closed-korrektur-fitness-review — Urteil: FAIL (2 Blocker, 4 Hinweise), nach Korrektur aller Befunde erledigt
Geprüft: Seite, Record-Builder, Receipt auf Konsistenz/Ehrlichkeit. Alle Receipt-Fakten vs. Seitentexte konsistent (Exit 0, olean `cb7d7390…`, Log-SHA `7c9542bd…`, 7 eigene #print-Ausgaben, 20 Probe-Deklarationen, deep-JSON-Gleichheit, Pin-SHA `c4a3f969…`, 72 Records/trustLevel 0, STRENG_NANODA/55 Theoreme/Quittung `6c34e772…`, STATEMENT_COMPARE_OK 21 Deklarationen/0 Abweichungen/Korrekturart „Beweis"); Schwester-Verweise und Namenskollision korrekt; eigene-Seite-Entscheidung nachvollziehbar begründet; keine generischen Platzhalter; Beispielrechnung stichprobenartig korrekt. Blocker: (1) `<title>` widersprach dem Seiteninhalt (3195a7bc-Status statt 7d005c89); (2) Seite zitierte ein Review-Dokument, das noch nicht existierte, und der Builder schrieb `review.status: "verified"` ohne Existenz-Assertion. Hinweise: (3) fehlende Receipt-Assertions im Builder (STRENG_NANODA, ownPrintAxiomsOutputs, statementComparison, recordCount, Probe-exitCode, REVIEW_REL); (4) Zeilenbereichs-Fehler (wie Math-Review); (5) zwei olean-SHA-256 (Frisch-Compile `cb7d7390…` vs. Quittungs-Replay-Umgebung `ebd41005…`) im Receipt unerklärt; (6) Pin-Provenienz: Seite behauptete deep-JSON-Gleichheit des Pins mit dem 3195a7bc-Excerpt-Record, belegt ist das im **Schwester**-Receipt.

## 2. Abarbeitung aller Befunde (Koordinator, deterministisch verifiziert)

| # | Befund | Maßnahme | Verifikation |
|---|--------|----------|--------------|
| M1/F1 | `<title>` Copy-Paste-Rest | Titel auf „Korrekturfassung 7d005c89… (Ganzdatei kompiliert, Exit 0, STRENG_NANODA)" geändert | Generator-Lauf, Seite SHA `304df33c…` |
| M2/M3/F4 | Zeilenbereiche | `deriv_a3_prule` 131–155 (Beweis 135–155), `deriv_a3_eq_closed` 159–162, `deriv_a3closed_explicit` 165–180 (Beweis 169–180), `deriv_forms_consistent` 183–193; Header „97–106, 131–193" | Deterministische Gegenprobe am Quelltext (awk/grep): theorem 131, `ring` 155; 159/162; 165/180; 183/193 (`rw [← h1]` 192, `exact h3` 193) |
| M4 | „Theorem"-Großschreibung | Alle vier `<pre>`-Blöcke auf kleingeschriebenes `theorem` (Quelltext-Form) umgestellt | Generator-Lauf + Sichtprüfung |
| M5 | 20-vs-21-Zähldifferenz | Seite präzisiert: Probe = 20 def/theorem/lemma-Deklarationen (structure TotDeriv nicht Gegenstand der #print-Probe; ein `sorry` irgendwo wäre bei `-DwarningAsError=true` als Fehler aufgefallen, Exit 0); Aussagen-Abgleich = 21 Deklarationen inkl. structure | Receipt-Felder + Quelltext-grep (21 Deklarationen inkl. structure) |
| F2 | Review-Dokument fehlte / Builder-Status ohne Beleg | Dieses Dokument erstellt; Builder assertiert jetzt `(ROOT / REVIEW_REL).is_file()` | Builder-Lauf |
| F3 | Fehlende Receipt-Assertions | Builder assertiert zusätzlich: 7 ownPrintAxiomsOutputs (alle nur Standardaxiome), moduleWideAxiomProbe.exitCode==0, kernelExport.recordCount==72, statementComparison.freshCheckExitCode==0 + storedEntry (deklarationen==21, abweichungen==[], korrekturarten==["Beweis"]), strictReplayReference.korrekturEntry (status STRENG_NANODA, exit 0), Schwester-Receipt excerptRecordEqualsKorrekturRecord | Builder-Lauf (alle Asserts gegen Receipt-Felder verifiziert) |
| F5 | olean-Doppelung | Seite dokumentiert beide Werte getrennt: Frisch-Compile `cb7d7390…` (diese Einheit) vs. Quittungs-Replay-Umgebung `ebd41005…` | Receipt-Felder freshWholeFileCompile.oleanSha256 vs. strictReplayReference.korrekturEntry.olean_sha256 |
| F6 | Pin-Provenienz | Seite attributiert die deep-JSON-Gleichheit Pin↔3195a7bc-Excerpt-Record jetzt korrekt an das Schwester-Receipt (Einheit a3closed-1122fca9d3, Feld `korrekturCrossCheck.excerptRecordEqualsKorrekturRecord`); Builder assertiert dieses Schwester-Feld | Builder-Lauf |

## 3. Deterministische Koordinator-Checks (Hashes/Links/cmp — policy-konform vom Koordinator)

- Quell-Pins: SHA-256 `7d005c89…`, 203 Zeilen, Signatur in Zeile 101, Nachbarzeilen a1=98/a4=99/a3=100/a3_eq_closed=104 — im Generator und Record-Builder assertiert.
- Seiten-SHA-256 `304df33cb5b89fb8fda491e98e6b3d4a527d3af43f88d41b1ecf7818df71859b` (48275 Bytes); Generator-Checks: NODE_CHECK_OK, PRIVACY_SCAN_OK, LATEX_CHECK_OK, STRUCTURE_OK steps=7 source_byte_exact=True.
- Ableitungs-Labor-Referenzmath: Node-Gegenrechnung (Skript nicht publiziert) — Weg A == Weg B exakt 0 in 4 dyadischen Fällen; algebraisch termweise gegen die Theoremaussagen verifiziert (auch vom Math-Review bestätigt). Float64-Exaktheit begründet: alle Slider-Werte dyadisch (Vielfache 1/4), Nenner ≤ 2^12, Beträge ≪ 2^53.
- Kernel-Record: gepinnter Einzelrecord == Receipt-Zielrecord (deep-JSON-gleich, im Builder assertiert); Axiome transitiv nur propext/Classical.choice/Quot.sound.
- Ganzdatei-Compile: `lean -j1 -DwarningAsError=true`, Exit 0 (Receipt); 7 eigene #print-axioms-Ausgaben nur Standardaxiome; modulweite Probe 20/20 ohne sorryAx.
- Schwester-publicEvidence unverändert gültig (beide Schwester-Records auf `proofs/totderiv-a3closed.html`, im Builder assertiert).

## 4. Ergebnis

Beide Reviews sind nach Abarbeitung aller Befunde erledigt: Math-Review PASS (Hinweise behoben), Fitness-Review FAIL→behoben (beide Blocker und alle Hinweise adressiert, deterministisch verifiziert). Die substantiven mathsichen und evidenzbezogenen Aussagen der Seite sind von beiden Reviews bestätigt worden; keine offenen Befunde.

**Status: verified** (Reviewer: a3closed-korrektur-math-review + a3closed-korrektur-fitness-review, Read-only-Subagenten; deterministische Abschlussprüfungen durch den Koordinator, siehe Abschnitt 3).
