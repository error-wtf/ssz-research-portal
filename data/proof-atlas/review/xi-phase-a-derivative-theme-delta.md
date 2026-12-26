# Technischer Theme-Delta-Review — VALID

Unit-Kontext: `a_derivative-6a41c19cdd` / `RHPhaseParity.A_derivative`  
Reviewer: `theme-delta-review` (Explore, strikt read-only, ein Turn)  
Dieses Dokument ist eine coordinator-authored Kondensation des unabhängigen Berichts und seiner nachträglichen Coordinator-Nachzüge. Es ist keine externe Drittprüfung und nicht die wörtliche Reviewer-Ausgabe.

## Verdict

**Verdict: VALID** für den technischen Light/Dark-Theme-Delta-Review.

Der Reviewer rekonstruierte mit eigener SHA-256-Implementierung für alle elf geänderten Proof-Seiten: Working-Tree-Bytes minus ausschließlich der deklarierten statischen/dynamischen SVG-Hintergründe und `on-bar`-Klasse ergeben die jeweiligen `beforeSha256` byte-exakt. Damit sind an diesen Seiten keine Theoremaussagen, Beweisschritte, Formeln, Zahlen oder Forschungsclaims geändert. Der Reviewer führte keine Browser-, Lean- oder Git-Objekt-Läufe aus; die unten genannten Browser- und Unittest-Ergebnisse sind Coordinator-Evidenz.

## Revisionsgebundene Evidenz

- Theme-Manifest Revision 3: `data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/theme-delta/manifest.json`, SHA-256 **`ab14fc3f4b95fa58b2b8acd9ceb431032fd97726071c1ae700b6a7e0589caada`**; 18 itemisierte Artefakte und elf hash-gepinnte Before-Kopien.
- Portalweiter Theme-Report: `data/proof-atlas/qa/theme-portal-full-03/report.json`, SHA-256 **`8d8e48a38b7cc58582352fc666dda758dd5cbe85d36895489fa93e567c7b3319`**: **72/72 Seiten, 970/970 Checks, 0 failedChecks, 0 failedContrasts, 0 Response Errors**. Toggle, Reload-Persistenz, Mobile, Overflow und SVG-Theme-Responsivität sind geprüft.
- A_derivative-Haupt-QA: `data/proof-atlas/qa/xi-phase-a-derivative-local-final/report.json`, 72/72; finaler Hash im Coordinator-Binding.
- Native Shell: `data/proof-atlas/qa/portal-shell-local-a-derivative-final/report.json`, 42/42 Seiten, 1.175 Checks, 444 Links, 0 failedLinks; finaler Hash im Binding.
- Proofs-Bibliothek: `data/proof-atlas/qa/proofs-library-local-a-derivative-final/report.json`, 210/210, 46 Datensätze/42 Seiten, 6.909/6.909 Zeilen auf 70/70 Paginierungsseiten; finale `testedInputs` und Hash im Binding.
- Atlas-Deep-Link: `data/proof-atlas/qa/xi-phase-a-derivative-local-atlas-final/report.json`, 10/10; finaler Hash im Binding.
- Builder: `data/proof-atlas/qa/portal-shell-builders/report.json`, 17 Builder, 16 byte-identisch plus ein dokumentierter a4-Breadcrumb-Override mit Restoration; finaler Hash im Binding.
- Unittests: `data/proof-atlas/qa/portal-unittests-local-a-derivative-final.json`, 124 Tests, 9 skipped, 0 Failures/Errors. Darin 12 Shell-Tests einschließlich Vollfile-Reversibilität für alle elf Theme-Seiten; finaler Hash im Binding.
- Preservation-Test: `scripts/test_portal_shell.py`, **`e353ced01003e1134c6d3b9d3ed939cb762746f84be1d00a1ea3d76c5979ab3b`**.
- Theme-abhängige Shell-Prüfung: `scripts/qa_portal_shell.py`, **`c14487385d3ce96bd196f0235a250da2ad7df122b0ea8663c75964ec005960cd`**.

## Befunde und Disposition

- **F1 CLOSED:** Die zunächst veralteten Artefakt-Hashes und das fehlende `qa_portal_shell.py` sind in Manifest Revision 3 aktualisiert beziehungsweise itemisiert aufgenommen.
- **F2 CLOSED:** Die Prüflücke für `e067b2a3radial-a4.html` und `rh-weighted-split.html` ist geschlossen. Elf versionierte Before-Kopien und `test_declared_theme_delta_is_full_file_reversible` verankern jetzt alle elf Seiten per Vollfile-Gleichheit nach Entfernung nur der deklarierten Delta-Bestandteile.
- **F3 RESIDUAL, nicht als behoben ausgegeben:** Der Theme-Report listet weiterhin 90 Console-Diagnosen (CSP `style-src 'self'` für Inline-Styles auf zehn Root-Seiten) und zwei `atlas.html`-Page-Errors (`reading 'length'`). `ok=true` bezieht sich auf die definierten Theme-Checks/Kontraste/Zeilenfehler, nicht auf eine behauptete Fehlerfreiheit des gesamten Portals. Die Theme-Toggles auf den betroffenen Seiten bestehen; die Diagnosen bleiben separater Wartungsbedarf.
- **F4 CLOSED:** Der zusätzliche Vollfile-Test ist stärker als der historische `endswith`-Payload-Vergleich und gilt für Baseline- wie Additions-Seiten.
- **F5/F6 CLOSED:** `euler-controller.html`, `rh-proof-candidate.css` und alle weiteren Artefakte besitzen jetzt explizite Change-Types im Manifest.
- **F7 DOKUMENTIERT:** Der frühere `metric.html`-Title-Fehler ist in den Finalreports nicht mehr vorhanden. Die Fallback-Korrektur in `site.js`, der fokussierte saubere Metric-Report und der Wechsel von neun auf acht Bibliotheks-samplePageErrors stützen die Kausa-Attribution; der Reviewer selbst führte keinen Browser-Lauf aus.

## Mathematische Kuration und Theme-Trennung

`proofs/xi-phase-a-derivative.html` bleibt byte-identisch bei SHA-256 **`258dd0d04ec489ff6f0cd921582391440f12c3aa7e238f0d120eca6c30976c3d`**. Die Seite ist nicht Teil des Theme-Manifests. Das vorhandene mathematische **DELTA VALID / LOCAL_L0** bleibt daher unverändert gebunden; der technische Theme-Review erweitert ihn nicht zu einer externen oder öffentlichen mathematischen Verifikation.

Die Bibliothek weist jetzt **acht** separate Bestands-samplePageErrors aus (CSP auf `theory.html` und `evidence.html`). Der neunte frühere `metric.html`-Title-Fehler ist durch die nachweisbare Korrektur entfallen. Die verbleibenden acht und die zwei Atlas-Diagnosen im Theme-Report werden nicht als grün umetikettiert.

## Verbindliche öffentliche Nachbindung

Die elf geänderten Bestandsseiten werden von **13 bereits vollständigen Kurationsdatensätzen** referenziert. Deren bisherige `publicEvidence.contentSha256` bindet die in `theme-delta/manifest.json` als `beforeSha256` pinned alten Bytes, nicht die neuen Theme-Bytes. Vor einer öffentlichen Vollständigkeitsbehauptung für den Theme-Stand müssen deshalb:

1. die tatsächlich öffentlichen C1-Bytes aller elf Seiten mit den lokalen `afterSha256` verglichen werden;
2. die bisherigen Public-Evidence-Einträge revisionsgebunden in `publicEvidenceHistory` erhalten und die neuen öffentlichen Hashes/Theme-Reports registriert werden;
3. öffentliche Post-/Repeat-Theme-, Shell-, Bibliotheks- und Atlas-Prüfungen grün sein;
4. erst danach der Theme-Delta-Status auf öffentlich verifiziert gesetzt werden.

Bis dahin bleibt diese Nachbindung **PUBLIC_PENDING**. Der verified Ingest zählt deshalb fail-closed **32 vollständig + 13 Legacy-Theme-Public-Pending + 1 neue Einheit Public-Pending** bei 46 Kurationsdatensätzen und `staleCount=0`. Sie ist kein stillschweigender Verlust der früheren öffentlichen Nachweise und keine Behauptung, dass alte Hashes die neuen Seitenbytes bestätigen.

## Grenzen

Kein neuer Lean-Lauf, Nanoda-Replay, Gesamt-Repository-Build, externe Drittreview oder RH-/M1/T09-/SSZ-Abschluss folgt aus diesem technischen Review. Zero Fitting und Antizirkularität der mathematischen Einheit bleiben durch den unveränderten Pin und die unveränderte Seite gebunden.
