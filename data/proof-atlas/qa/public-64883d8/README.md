# Öffentliche Verifikation des Proof-Library-Deployments `64883d8`

Content-Commit: `64883d8827aaef7c96cc3fde965fe79829d5e78d`
Pages-Workflow: `51012716165`, abgeschlossen mit `success`
Öffentlich gemeldetes Deployment: `2026-12-22T08:38:25Z`
Geprüfte URL: <https://error-wtf.github.io/ssz-research-portal/proofs.html>

## Tatsächlich ausgelieferte Bytes

Vor dem Browserlauf wurden die öffentlichen Antworten byte-weise mit den
versionierten lokalen Dateien verglichen. Alle sechs Content-Dateien waren
identisch; `deployment.json` meldete den Content-Commit `64883d8…`.

| Artefakt | Bytes | SHA-256 |
|---|---:|---|
| `proofs.html` | 40.733 | `b6d622f35bdad69735bb5d248a00ed51071450e803859065d118bddd2078407b` |
| `assets/js/site.js` | 204.879 | `b485700a48b0cea6eb6d9f2e1e9a65cb078745644af9d52d4019123761f04d40` |
| `manifest.json` | 3.578 | `c9c90133fb02a69ed6d508f983c2fb6845f166389a1ea79751c46f93c2cfeed3` |
| `work-queue.json` | 10.974 | `84b9acf22501887ebf48a1e330fa8dd215e280505af818de76a38b72fb4d9259` |
| `modules.json` | 394.038 | `ac1ca8ebc7907a8dd8aaa662e2e5fb5f7badcd2f07f47697abdf5b774e82212d` |
| `source-coverage.json` | 5.808 | `208072a3fa8d020d5c85a9ae3a7fcfab9e6084b8694c973d0df1806be7585c7f` |

Die tatsächlich geladenen Antworten liegen zusätzlich unter `deployed/`.
`content-hashes.json` bindet Bericht, Screenshots und diese Bytes zusammen.

## Öffentlicher Browserlauf

`report.json` dokumentiert **207/207 bestandene Checks** gegen die öffentliche
HTTPS-URL, nicht gegen den lokalen Server:

- 70/70 Ergebnisseiten und 6.909/6.909 eindeutige Deklarationszeilen;
- positionsgenauer Abgleich mit allen sieben öffentlichen Domain-Bundles;
- null fehlende, null doppelte oder unbekannte Zeilen;
- Such-Debounce korrekt abgewartet; jeder kuratierte Treffer mit exaktem
  individuellem Seitenlink;
- das neue DynamicReciprocalFrequencyReconstruction-Modul mit allen 59 Zeilen;
- 767 Moduloptionen für 766 Lean-Dateien plus „Alle Module“ und 105 sichtbar
  gekennzeichnete Dateien ohne Deklarationen;
- 29 Kurationsdatensätze auf 26 HTML-Seiten, geteilte Seiten ausdrücklich
  erläutert;
- 500-Einträge-Seitengröße mit exaktem Rest; direkte Seitennavigation;
- mobile Breite 390 px ohne horizontalen Dokument-Overflow;
- null Console-, Page- und Response-Fehler.

## Wissenschaftliche Grenze

Der öffentliche Index ist damit vollständig browsebar, aber nicht vollständig
individuell kuratiert. Die Queue meldet weiterhin 29 vollständig erfüllte
14/14-Datensätze und 6.880 nicht vollständig ausgearbeitete Deklarationen.
Die 123 neu synchronisierten IDs sind indexiert und formal den vorhandenen
Compile-Logs zugeordnet, aber nicht dadurch individuell erklärt oder
visualisiert. Offene RH-, M1/T09- und SSZ-Probleme bleiben offen.

Dieser Nachweis betrifft den Content-Deployment `64883d8`. Ein nachfolgender
reiner Evidence-Commit verändert die mathematischen Inhalte nicht; nach dessen
Deployment werden Seitenhash und öffentlicher Bericht erneut auf
Byte-Identität geprüft.
