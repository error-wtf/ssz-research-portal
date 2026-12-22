# Delta-Review — native Portal-Shell und vollständige Bestandsinventur

**Stand:** 2026-12-22T20:02:10Z (Shell-Batch öffentlich verifiziert; Fixed-Input-Revision `r5`, Code-/Asset-Inputs identisch mit dem reviewten `r4`)

**Portal-Ausgangscommit:** `c801427480b65ec05735fb4ec17d56f6f02b418d`

**Mathematische Quellenrevision:** `0bf3722a4e9bb07344f3b615fa00cf148182b36c`

**Shell:** `20261222.4`
**Scope:** technischer und evidenzbezogener Delta-Stand für 41 Kurationsdatensätze auf 37 bestehenden HTML-Seiten sowie separate Inventur-/Kandidatenartefakte. Keine neue mathematische Behauptung und keine öffentliche Vollständigkeitsbehauptung.

## 1. Ausgangsbefund und korrigierte Fehler

Die 37 individuellen Seiten verwenden jetzt dieselbe native Navigation, dasselbe Theme-System, dieselben Assets und denselben Footer wie das bestehende Portal. Die mathematischen `<main>`-Payloads und Inline-Rechner bleiben erhalten; 13 fehlende `</main>`-Abschlüsse werden ausschließlich vor dem expliziten `</body>` ergänzt. Die Baseline ist unter `data/proof-atlas/qa/portal-shell-migration/pre-migration/` hash-gepinnt; Manifest-SHA-256 `9b66e89f88ab93150cc10053842f1f968d4bad371b884ecef0a35b8197b11af2`.

Behoben wurden außerdem die im ersten Read-only-Review gefundenen Cascade-Regressionen (`.node`/`.edge`, `.formula`, `.controls`, Breadcrumb-Kontrast und statische Tabellenköpfe), die scriptpfadbasierte Basis für tiefe Pfade sowie die vollständigen Proof-Atlas-/Euler-Navigationslinks. `_structural_html` maskiert Kommentare und Raw-Text-Elemente offsettreu, damit ein JavaScript-String wie `"</main>"` nicht mehr als Dokumentstruktur interpretiert wird.

Die volle Git-Inventur bleibt von der Produktions-Legacy getrennt: 2.463 Lean-Dateien, 862 Research-Kandidaten und 1.601 externe Referenzen; der separate Kandidat enthält 8.639 Research-Deklarationsvorkommen und 34.760 externe Vorkommen. Elaborierte/eigene Gesamtzahlen bleiben dort ausdrücklich `null`; 467 Provenienzprüfungen bleiben offen. Die Produktionsquelle bleibt bis zu einer gesonderten Abnahme bei 6.909 Legacy-Deklarationen und `SOURCE_COVERAGE CURRENT`.

## 2. Einzige inhaltliche Provenienzänderung an einem Payload

Bei `proofs/totderiv-a4.html` änderten sich sechs angezeigte Head-Referenzen von `2dc7467` zu `0bf3722`. Für alle drei gepinnten Lean-Dateien wurden die Git-Blobs am Evidenz-HEAD `0fd9dfb…`, am vorher angezeigten HEAD und am aktuellen HEAD `0bf3722…` als identisch bestätigt. Aussage, Quelle, Beweis, Receipt und kuratierte Herleitung ändern sich nicht. Der Übergang ist in `data/proof-atlas/qa/portal-shell-builders/totderiv-head-revalidation.json` festgehalten; der anschließende Unterschied zum finalen Stand ist ausschließlich die byte-transform-verifizierte Shell-Version `20261222.2` → `20261222.4`.

## 3. Tatsächlich ausgeführte Prüfungen

| Prüfung | Ergebnis | Versionierter Nachweis |
|---|---:|---|
| Baseline-Regeneration | 37/37, 13 Main-Normalisierungen | `data/proof-atlas/qa/portal-shell-migration/report.json` |
| Idempotenz | 37/37 | `data/proof-atlas/qa/portal-shell-migration/idempotence.json` |
| Builder mit mathematischen Assertions | 12/12 byte-identisch | `data/proof-atlas/qa/portal-shell-builders/report.json` |
| Shell-Unit-/Artifact-Tests | 11/11 | `scripts/test_portal_shell.py` |
| Vollständige Unit-Discovery inkl. opt-in Atlas-Browser | 123/123 | Kommando in README; Coordinator-Log |
| Lokaler Chromium-Lauf | 37/37 Seiten, 1.029 Checks, 402/402 Links | `data/proof-atlas/qa/portal-shell-browser/report.json`, SHA-256 `80f5de43f313865b11df8659a83afa079aa80ef44ab1d9e3395795215127d709` |
| Endpoint-Zusatz inklusive aller 40 MathJax-SVGs in beiden Themes | 31 Checks, 62/62 Links | `data/proof-atlas/qa/portal-shell-browser-endpoint/report.json` |
| Fixed-Budget-Zusatz | 28 Checks, 44/44 Links | `data/proof-atlas/qa/portal-shell-browser-fixed/report.json` |
| Proofs-Bibliothek inklusive vollständiger Pagination und getrennter Public-Claims | 210/210 Checks | `data/proof-atlas/qa/portal-shell-proofs-library/report.json` |
| Finale Fixed-Input-Bestätigung `r5` | grün; 15 Inputs byte-identisch mit dem reviewten `r4` | `data/proof-atlas/qa/portal-shell-migration/final-confirmation-r5.json` |
| Inventur-Evidenz | 39/39 | `data/proof-atlas/repository-inventory/main-0bf3722/validation.json` |
| Kandidatenvalidierung | 7/7 Gruppen | `scripts/validate_proof_atlas_candidate.py` |
| Content/Integrity/Links/Secrets | grün; 822 interne Links, 1.141 publishable Textdateien | versionierte Validatoren |
| JavaScript-/Physik-/Guide-/Coverage-Tests | grün | versionierte Node-Skripte |

Der Browserlauf prüft jetzt auch tatsächlich berechnete Styles für Formeln, Controls, SVG-Knoten und -Kanten, Tabellenköpfe, assistive MathML, Dark-Breadcrumbs und section-lokalen mobilen Tabellenscroll. Das ist eine technische Funktionsprüfung, keine neue mathematische Gegenprüfung jeder Deklaration.

## 4. Fehlgeschlagene Prüfungen und Korrekturen

- Der TotDeriv-Builder lief zunächst mit Exit 0, erzeugte aber andere Bytes. Die Diff-Analyse isolierte sechs Head-Anzeigen; erst die unabhängige Git-Blob-Prüfung berechtigte zur Provenienzaktualisierung. Danach regenerierten 12/12 Builder byte-identisch.
- Der erste erweiterte Chromium-Lauf meldete 36/37 Seiten. Die zwei Befunde waren falsche Testerwartungen `1.5`/`2` statt der von Chromium gelieferten computed values `1.5px`/`2px`; Fill und Stroke waren bereits korrekt. Die Erwartungen wurden präzisiert, nicht die Mathematik oder CSS abgeschwächt; der finale Lauf ist 37/37.
- Der Secret-Scan fand einen lokalen Pfad im neuen TotDeriv-Revalidierungsreport. Er wurde durch `error-wtf/beweise` ersetzt und der Scan wiederholt.
- Das unabhängige CSS-Audit fand im Light-Theme unlesbare MathJax-SVGs auf dem dunklen Graph-Panel. Die neue regelspezifische Ausnahme setzt Textfarbe, transparenten Hintergrund sowie null Rahmen/Radius nur für MathJax; alle 40 Formeln bestehen den Light-/Dark-Kontrasttest, und die aktualisierten Screenshots sind visuell lesbar.
- Das finale Shell-Review fand einen missverständlichen 14/14-Public-Claim in `proofs.html`. Vollständigkeit und öffentliche Verifikation werden jetzt getrennt aus der Queue gerendert; die 210 Bibliothekschecks bestätigen `0/41` vollständig und `0/41` öffentlich ohne alten Labeltext.
- Alle 41 alten Public-Nachweise tragen jetzt `evidenceStatus=superseded`, ihren historischen `appliesToContentSha256` und den neuen lokalen Hash unter `supersededBy`. Browserreports pinnen Testzeit, Shell-Version und Asset-Hashes; die Public-Registration weist veraltete Pins zurück.
- Ein neuer Negativtest mit `"</main>"` in einem Inline-Skript und in einem Kommentar sichert die strukturelle Maskierung ab. Ein intervenierendes externes Skript zwischen `<body>` und `<main>` wird fail-loud abgelehnt statt gelöscht.
- Die Public-Registration wurde negativ getestet: Ein lokaler Browserreport wird trotz formal grüner Checks abgelehnt, weil er nicht von der kanonischen öffentlichen URL stammt; es entstanden keine Ausgabedateien. Ein zweiter Test mit manipuliertem öffentlichem Base und veraltetem CSS-Hash deckte einen Path/Bytes-Fehler im neuen Check auf; nach der Korrektur wird genau der Stale-Asset-Befund ohne Schreibzugriff abgelehnt.

## 5. Public-Evidence-Disziplin und zweiphasige Veröffentlichung

Alle 41 bisherigen `publicEvidence`-Objekte beziehen sich auf alte HTML-Bytes. Sie werden **nicht** auf die migrierten Dateien übertragen. Vor dem ersten Deployment wurde die Queue neu gebaut; `data/proof-atlas/work-queue.json` weist für diesen Stand ehrlich `publicly_reachable=0` aus. Die übrigen lokalen Kurationsflags bleiben getrennt ausgewiesen; `fullyComplete14of14=0`.

Phase 1 veröffentlicht den lokal geprüften Shell-Stand mit öffentlichem Status false. Erst danach prüft `scripts/qa_portal_shell.py` die kanonische öffentliche URL. `scripts/record_portal_shell_public_evidence.py` verlangt diesen grünen öffentlichen Report, lädt alle 41 Seiten-URLs erneut, vergleicht die öffentlichen Bytes mit den lokalen Bytes und übernimmt Commit/Zeit aus der tatsächlichen `data/proof-atlas/deployment.json`. Jeder alte `publicEvidence`-Datensatz wird vor der neuen Registration vollständig in `publicEvidenceHistory` preserviert. Erst dann wird die Queue in Phase 2 neu gebaut und erneut veröffentlicht und geprüft.

## 6. Acht Prinzipien für diesen Delta-Scope

| ID | Prinzip | Status | Severity | Evidenz und Fundstelle | Maßnahme / Resolution |
|---|---|---|---|---|---|
| P01 | Zero Fitting | PASS | P2 | L0: keine Beobachtungsdaten, Modellparameter oder Fit-Zielgrößen geändert; feste Builder-Assertions und hash-gepinnte Baseline. | Keine Parameteranpassung; `closed`. |
| P02 | Anti-Circularity | PASS | P2 | L0: keine Lean-Aussage, Voraussetzung oder Abhängigkeit geändert; externe Vorkommen bleiben im Kandidaten separat. | Kein Zielresultat importiert; `closed`. |
| P03 | Independent Derivation | JUDGMENT | P2 | L0: keine neue mathematische Herleitung; bestehende Payloads und Inline-Rechner bleiben bis auf die dokumentierte Provenienzanzeige erhalten. | Für Shell-Delta nicht anwendbar; keine neue Ableitung behauptet; `not-applicable`. |
| P04 | Fixed-Input Validation | PASS | P2 | L0: Portal-Baseline, Quellencommit, Datei-Hashes, Shell-Version und Abnahmekriterien sind versioniert. | Finaler Bestätigungslauf gegen denselben Stand; `closed`. |
| P05 | Predictive Validation | JUDGMENT | P2 | L0: kein empirisches Modell und keine Beobachtungsvalidierung in diesem Delta. | Nicht anwendbar; keine empirische Vorhersage behauptet; `not-applicable`. |
| P06 | No Post-hoc Adjustment | PASS | P2 | L0: Builder-Diff, Browser-Fehllauf und Secret-Befund sind oben dokumentiert; alte Public-Hashes werden invalidiert statt übertragen. | Änderungen als neue Revision sichtbar; `closed`. |
| P07 | Independent Verification | PASS | P2 | L0/L1: frische Coordinator-Prozesse, Read-only-GO für Phase 1 und Phase 2 sowie öffentliche Byte-/Interaktionsprüfungen in Phase 1–3; 41 Records und 37 Seiten abschließend öffentlich verifiziert. | Für den native Shell-Batch `closed`; offene Gesamtforschung und metric/CSP-Folgetickets bleiben separat sichtbar. |
| P08 | Falsification First | PASS | P2 | L0: echte Diff-, Browser- und Secret-Fehlbefunde sowie neue Main-Literal- und Public-Report-Negativkontrollen bleiben dokumentiert. | Ursachen korrigiert und Prüfungen wiederholt; `closed`. |

## 7. Verbleibende Grenzen

- Der native Shell-Batch ist in Phase 1–3 öffentlich byte- und interaktiv geprüft. Die vollständige mathematische Aufarbeitung des übrigen Bestands und die separat dokumentierten metric/CSP-Folgetickets bleiben offen; kein Gesamtvollständigkeitsclaim.
- 41 kuratierte Datensätze auf 37 Seiten bleiben ein kleiner Bestand gegenüber 6.909 Produktions-Legacy-Deklarationen; der separate 8.639-Vorkommen-Kandidat ist noch keine freigegebene Produktionsablösung.
- Elaborierte Gesamtinventur, 467 Provenienzprüfungen und nicht kompilierbare historische Fassungen bleiben offen beziehungsweise ausdrücklich historisch gekennzeichnet.
- Dieses Delta enthält keinen neuen Lean-Kernel-Replay und keinen neuen mathematischen Satz. RH, der unbedingte arithmetische Producer, Poisson–Fourier, M1/T09 und offene SSZ-Verpflichtungen bleiben offen.
- Vorhandene deklarationsbezogene Reviews werden nicht als externe Drittprüfung und nicht als Review der neuen öffentlichen Bytes ausgegeben.

## 8. Finales unabhängiges Delta-Review

- `shell-review` (Read-only, r2): **keine P0/P1 mehr**. Der proofs.html-P1, die Superseded-Marker und die Maskierungsbefunde sind geschlossen. Der Reviewer korrigierte ausdrücklich seine frühere Fehlinterpretation: Die Endpoint-Seite hat 40 MathJax-Container, und der Assistive-MathML-Check wird tatsächlich ausgeführt. Sein Hinweis auf fehlende Report-Pins wurde in r3/r4 durch Testzeit, Shell-Version, Asset-/Input-Hashes und `checkCount` adressiert.
- `css-class-audit` (Read-only): Die Black-Pill-Regression ist **geschlossen**; alle 40 MathJax-SVGs sind in beiden Themes kontrastgeprüft und die Screenshots visuell lesbar. Neue Regressionen durch die Korrektur wurden keine gefunden. Die nicht rekonstruierbare alte `proof-page.css` und nicht getestete andere Browser-Engines bleiben als Grenzen benannt, nicht als bestätigte Fehler.
- Die Reviewer führten keine Skripte aus; alle Build-, Unit- und Browserausführungen bleiben ausdrücklich Coordinator-Evidenz. Das anschließende `shell-review` prüfte den Public-RegistrationCheck Ende-zu-Ende und erteilte für `r4` ausdrücklich **GO für Phase 1**, ohne P0/P1. `r5` korrigiert nur einen veralteten Scope-Text im Manifest; alle 15 Code-/Asset-Hashes sind mit `r4` identisch, sodass dieses Go unverändert gilt.

## 9. Öffentliche Phase 1/2

**Phase 1 committed und gepusht:** `250b99059d0c3f2ef176d4635f7875790f84b793`; Pages-Workflow `51151773772` (https://github.com/error-wtf/ssz-research-portal/actions/runs/51151773772). Der Commit enthält den fail-closed Stand `publicly_reachable=0` und ausdrücklich superseded alte Public-Nachweise.

- **Öffentliche Phase-1-QA:** 37/37 Seiten, 1.029 Checks und 402/402 Links ohne fehlgeschlagene Links; Report `data/proof-atlas/qa/portal-shell-public-250b990/report.json`, SHA-256 `8e63cf4704d4fb02f26f308604038eb31ab0070cc3107e9bf651fc24559af5f2`. Die öffentliche `deployment.json` nennt Commit `250b990…` und `publishedAt=2026-12-22T19:40:38Z`.
- **Öffentliche Proofs-Bibliothek:** 210/210 Checks, 70/70 Paginierungsseiten und 6.909/6.909 Zeilen; Report `data/proof-atlas/qa/portal-shell-public-proofs-250b990/report.json`, SHA-256 `77a0265dba007b07b157056e2afa33fdda38c8e4e1a343e395c3c7c6e172dbd1`. Hauptliste ohne Konsolen-/Seiten-/Responsefehler; neun separate `samplePageErrors` auf Bestandsseiten bleiben als offener Altbefund sichtbar.
- **Hash-Registration aus öffentlichen Bytes:** 41 Datensätze auf 37 Seiten, checkedAt `2026-12-22T19:46:02.906793+00:00`; `data/proof-atlas/qa/portal-shell-public-250b990/content-hashes.json`, SHA-256 `2431d3b54d33b4930282e9de3633de2d7a4ba6fadc49a965d6b47dedc319e159`. Alle 41 alten Nachweise sind je einmal in `publicEvidenceHistory` preserviert; kein alter Content-Hash wurde auf neue Bytes übertragen.
- **Neu gebaute Queue:** `publicly_reachable=41` und im vorhandenen 14-Felder-Modell `fullyComplete14of14=41`; `data/proof-atlas/work-queue.json`, SHA-256 `3ec9a41abe7cf3f8ad6c443fa2aa0d58c857fb7338a01025a66128aed66d6032`. Das ist keine Aussage über die übrigen Legacy-Deklarationen, den Kandidatenbestand oder offene RH/M1/SSZ-Probleme.

- **Unabhängiges Phase-2-Review:** `shell-review` erteilte **GO ohne P0/P1**. Ein veralteter current `scopeNote` wurde korrigiert; bei sechs Records mit zeitbezogenen Public-Texten wurde ein datierter `publicStatusNote` ergänzt, ohne historische Reviewer-Texte oder Public-Evidence-Objekte zu verändern. Nachweis: `data/proof-atlas/qa/portal-shell-public-250b990/scope-note-reconciliation.json`.
- **Offenes Folge-Ticket außerhalb dieses Shell-Batches:** Der öffentliche `metric.html`-Pageerror ist mit unguarded `ruleForFormula`/`decorateFormula` in `assets/js/site.js` lokalisiert; acht CSP-Hinweise betreffen `theory.html`/`evidence.html`. Diese Befunde werden nicht mehr ohne Prä-Migrations-Browsernachweis als bewiesener „Altbefund“ etikettiert. Sie sind nicht durch die 37 migrierten Seiten oder `proofs.html` verursacht und bleiben ausdrücklich offen. Der Check `no page errors` im Bibliotheksreport ist main-page-scoped; die separaten `samplePageErrors` bleiben ungated sichtbar.
- **Zeitlicher Scope:** Abschnitte 4 und 6 beschreiben den lokalen Phase-1-Zustand; Abschnitt 9 ist der aktuelle öffentliche Stand. Der öffentliche Bibliotheksreport von Phase 1 pinnt noch die Queue mit `public=0`; die 41/41-Darstellung ist derzeit lokal im Phase-2-Report gepinnt und muss nach dem Push öffentlich wiederholt werden.

- **Phase 2 deployed und erneut öffentlich geprüft:** Commit `12e35be22aedb17d8ede13a3803c4d8aa0a4a51f`, Workflow `51154327825` (Build und Deploy erfolgreich), öffentliche `publishedAt=2026-12-22T19:52:55Z`. Shell-Report `data/proof-atlas/qa/portal-shell-public-12e35be/report.json` mit 37/37 Seiten, 1.029 Checks und 402/402 Links, SHA-256 `f0709f4268461e1e704ade5c2e132993346d480df68ba3e1ae994ce3f597b5bd`; Bibliotheksreport `data/proof-atlas/qa/portal-shell-public-proofs-12e35be/report.json` mit 210 Checks und 6.909 Zeilen, SHA-256 `8874c2dea837554b7e545d7ff2f3fb5a714c9baabf27b0402afdf5072aa26ce2`.
- **Phase-2-Re-Verifikation registriert:** `data/proof-atlas/qa/portal-shell-public-12e35be/content-hashes.json`, checkedAt `2026-12-22T19:57:12.002650+00:00`, SHA-256 `13c15bbf148e2d914ea8bc6ff038a4fb8f65c6d2f139f58b044e804e78274062`. Die Seitenbytes sind erwartungsgemäß unverändert; aktive Commit-/Report-Pins avancierten. Alle 41 Records besitzen jetzt zwei History-Generationen (82 preservierte Objekte). Die sechs Statusnotizen wurden mit `scope-note-reverification.json` ergänzt.
- **Aktuelle Queue nach Reingest:** `publicly_reachable=41`, `fullyComplete14of14=41`, generatedAt `2026-12-22T19:57:23.828707+00:00`, SHA-256 `7d6dab468d7337dbb24d47b34b208562912b62a6835b6ca2cff88f1464e7337b`.

- **Phase 3 abgeschlossen:** Commit `985568d0be8d78fa3fd4ef32bb7ff54c799424a6`, Workflow `51155667385` erfolgreich, öffentliche `publishedAt=2026-12-22T19:59:21Z`. Die abschließende Coordinator-Prüfung lud alle 41 Record- und 37 Seiten-URLs erneut: sämtliche Bytes und aktiven Content-Hashes stimmen; Queue `data/proof-atlas/work-queue.json` ist byte-identisch mit SHA-256 `7d6dab468d7337dbb24d47b34b208562912b62a6835b6ca2cff88f1464e7337b`, Curation-Index mit `6e9cc4f8028b361f5788906292160d3cc487c725eabf82583fb25a41bdb856f5`. Da Phase 3 nur Evidenzmetadaten änderte, bleibt die aktive Inhaltevidenz nachvollziehbar an Inhaltscommit `12e35be…` gebunden; es wurde keine neue Hash-Generation erzeugt.
- **Finale öffentliche Interaktionen:** Endpoint 31/31 Checks und 62/62 Links mit 40 MathJax-Containern und zwei getesteten Parameterslidern; Proofs-Bibliothek 210/210 Checks und 6.909/6.909 Zeilen gegen den aktuellen Queue-Hash `7d6dab…`, mit sichtbarer Anzeige `41/41` im vorhandenen Queue-Modell und `41/41` öffentlich. Hauptfehler weiterhin 0; die neun separat gescopten `samplePageErrors` und das metric/CSP-Folgeticket bleiben offen.

**Ergebnis: Der native Shell-Batch ist öffentlich abgeschlossen. Die vollständige mathematische Bestandaufarbeitung ist davon ausdrücklich nicht abgeleitet.**
