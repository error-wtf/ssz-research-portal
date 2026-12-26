# Favicon-Head-Move-Delta — Follow-up VALID, PUBLIC_PENDING

Kontext: technisches Delta nach C1 `b37207a3d8d3955614c66daebb5c6f8441dcb72f`  
Reviewer: `theme-delta-review`, Turn 2, strikt read-only  
Dieses Dokument kondensiert den unabhängigen Follow-up-Bericht und die Coordinator-Nachweise; es ist keine externe Drittprüfung.

## Verdict

**Follow-up-Verdict: VALID** für den lokalen/Working-Tree-Fix. **Öffentlich behoben wird erst nach C1b-Deployment und einem grünen öffentlichen Re-Crawl behauptet.** Der Status bleibt deshalb **PUBLIC_PENDING**.

## Auslöser und Mechanismus

Der erste öffentliche C1-Theme-Report enthielt 91 Console-Meldungen: die bekannten 90 CSP-Diagnosen plus einen 404 auf `mathematics.html`. Die Browser-Location war `https://error-wtf.github.io/favicon.ico`. Der vorhandene Favicon-Link stand nach `</head>`; lokal maskierte die vorhandene Root-Datei den Fehler, während der Origin-Root auf GitHub Pages nicht existiert. Die Registration wurde nicht ausgeführt.

Auf sieben Seiten wurde genau ein bereits vorhandener Link `<link rel="icon" href="favicon.ico">` in den `<head>` verschoben:

- `mathematics.html`
- `observations.html`
- `qubits.html` (zuvor nach `</html>`)
- `recursive-closure.html`
- `schrodinger.html`
- `weak-field.html`
- `workbench.html`

Nur `mathematics.html` hatte die beobachtete öffentliche 404. Die sechs weiteren Moves sind präventive Korrekturen derselben strukturellen Fehlerklasse.

## Exakte Delta- und Review-Evidenz

- Favicon-Manifest: `data/proof-atlas/evidence/a_derivative_6a41c19cdd_0bf3722/favicon-delta/manifest.json`, SHA-256 **`68ff49d68c09987a675db1290c93039525dce51c39187d500b43aa540183c79f`**. Es pinnt sieben C1-Before-Kopien und die After-Hashes.
- Lokaler Post-Fix-Report: `data/proof-atlas/qa/theme-portal-full-04/report.json`, SHA-256 **`9279544ecd8219e6a3d0867c5efc853574a929ee9efa625643de9794244c981a`**: 72/72 Seiten, 970/970 Checks, 0 failedChecks/failedContrasts/responseErrors, 90 CSP- und zwei Atlas-Diagnosen.
- Preservation-Test: `scripts/test_portal_shell.py`, SHA-256 **`d4c8f6245eeaf564eb872cb4e6ad2d215575796fe06e2bc1b061f499790b8227`**.
- Unittests: `data/proof-atlas/qa/portal-unittests-favicon-delta-final.json`, SHA-256 **`d1b0a846a44bedbe83d98c0ff3c0668d5396ff35be66e0ad1436b4ffe1704e37`**: 125 Tests, 9 skipped, 0 Failures/Errors, davon 13 Shell-Tests.
- Der öffentliche 404-Report ist als `favicon-delta/public-c1-pre-404-report.json` preserved; er wird nicht durch einen späteren grünen Report überschrieben.

Der neue Test rekonstruiert für jede der sieben Dateien aus der gepinnten C1-Before-Kopie exakt die aktuellen Bytes durch ausschließlich die deklarierte Move-Operation einschließlich der dokumentierten Newline-Variante. Zusätzlich verlangt er auf allen 72 HTML-Seiten genau einen korrekt relativen Favicon-Link im `<head>` und keinen weiteren Icon-Link außerhalb.

## Follow-up-Befunde und Disposition

- **F1 PUBLIC_PENDING:** Vor Commit/Deploy und öffentlichem Re-Crawl darf kein öffentlicher Fix behauptet werden. Genau das ist der aktuelle Status.
- **F2 CLOSED durch Coordinator-Nachweis:** Sieben Before-Kopien und die exakte Move-Rekonstruktion schließen die zuvor nur toolbedingte Diff-Exclusivity-Lücke. Der Reviewer selbst konnte keine Git-Objekte lesen; diese byte-exakte Prüfung ist Coordinator-/Unittest-Evidenz.
- **F3 THROUGH COORDINATOR RECOMPUTATION DISPROVEN:** Der vermutete stale `full-03`-Pin matcht tatsächlich exakt: Manifest und aktuelle Datei haben beide SHA-256 `8d8e48a38b7cc58582352fc666dda758dd5cbe85d36895489fa93e567c7b3319`. Der Test wiederholt diesen Abgleich. Das Überschreiben früherer Reports bleibt als Prozessrisikodokumentiert; der aktuelle Pin ist nicht stale.
- **F4 DOKUMENTIERT:** Nur `mathematics.html` hatte die öffentlichen 404-Evidenz; die anderen sechs Moves sind präventiv und werden nicht als beobachtete öffentliche Fehler ausgegeben.
- **F5 ACCEPTED:** Die Position nach `</title>`, aber vor dem Stylesheet, ist funktional äquivalent zur anderen Head-Position. Der Strukturtest verlangt Head-Zugehörigkeit, eindeutigen Link und korrekten relativen Pfad, nicht eine kosmetisch identische Position.

## Grenzen

Weiter offen sind die 90 CSP-Inline-Style-Diagnosen und zwei `atlas.html`-Page-Errors (`reading 'length'`). Sie werden nicht als behoben ausgegeben. Keine Theoremaussage, Formel, Beweisführung, Zahl oder Forschungsclaim wurde geändert. Die mathematische A_derivative-Seite und ihr LOCAL_L0-Review bleiben unverändert.
