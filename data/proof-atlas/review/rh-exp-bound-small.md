# Review `exp_bound_small-0fd7029226` — verifizierter öffentlicher Stand

Stand: 2026-12-22T20:32:52.430Z

Reviewer: `exp-bound-small-review` (Explore, strikt read-only), drei Review-Turns, plus Coordinator-Nachprüfungen.

Gegenstand: genau eine Deklaration, `exp_bound_small` in `eigen/riemann/lean-bridge/EndpointBounds.lean:34–50`, beweise-HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.

## 1. Unabhängiges mathematisches Ergebnis

Der Reviewer leitete die Aussage unabhängig her:

\(C,\beta,\varepsilon>0\), \(R\ge\log(C/\varepsilon)/(2\beta)\) und \(|M|\le C e^{-2\beta R}\) implizieren über \(2\beta R\ge\log(C/\varepsilon)\), \(e^{2\beta R}\ge C/\varepsilon\), \(e^{-2\beta R}\le\varepsilon/C\) und Multiplikation mit \(C\ge0\) die Konklusion \(|M|\le\varepsilon\).

Die Lean-Kette wurde Schritt für Schritt geprüft: `div_le_iff₀` mit `2β>0` für `hkey`; `Real.exp_log` und `Real.exp_le_exp.mpr` für `h2`; `Real.exp_neg`, `one_div`, `one_div_le_one_div` und `field_simp` für `h3`; `mul_le_mul_of_nonneg_left h3 hC.le` sowie die abschließende `calc`-Kette. In allen drei Turns bestanden keine P0/P1- oder P2-Mathematikbefunde.

## 2. Geprüfte Primärartefakte

- Quelldatei: 2.413 Bytes, SHA-256 `132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430`.
- Theoremblock Zeilen 34–50: 872 Bytes, SHA-256 `1ceb5b7e8a2af7dda8fe56bea66366f4b7f4b99c84c1f6c5fbdbfd3ea5c7f007`.
- Separater Pin: `data/proof-atlas/kernel-exports/exp_bound_small.jsonl`, SHA-256 `4fde57ea4a1c2be6cc7c9b3d47cb4c21393732a5e552e6a2d72bda9cee38beac`.
- Record: `exp_bound_small`, Modul `EndpointBounds`, 28 typeDeps/236 proofDeps, genau `Classical.choice`, `Quot.sound`, `propext`; kein `sorryAx`.
- Beide vorhandenen Raw-Logs enthalten deep-gleiche Zielrecords. `exp_bound_small` und `endpoint_C_positive` sind keine proofDeps des Zielrecords. Die Originalreports bleiben ausdrücklich auf `targetRecord=endpoint_C_positive` bezogen; ihr `recordEqualsPin` wird nicht auf den neuen Pin übertragen.
- Die Evidenz ist eine Extraktion aus vorhandenen Modul-Läufen, **kein neuer Kernel-Replay**. Byte-Identität belegt wiederholbare Artefakte, nicht nachweisbar prozessual unabhängige Ausführungen.
- Drei vorhandene Historien-Snapshots sind inhaltlich byte-identisch; die Commit-zu-Pfad-Zuordnung bleibt Coordinator-Evidenz und wurde vom Read-only-Reviewer nicht über Git unabhängig bestätigt.

## 3. Reviewbefunde und Coordinator-Reaktionen

| ID | Befund | Reaktion / Status |
|---|---|---|
| P2-1 | Die Seite verlinkte zunächst einen noch nicht registrierten Atlas-Anker und eine permanente URL. | Draft-Curation und Ingest registrierten die ID; `proofs.html` und die Atlas-Auflösung wurden geprüft. Kein Complete-Claim vor den übrigen Nachweisen. |
| P3-1 | „Eigenständige Läufe“ konnte prozessuale Unabhängigkeit suggerieren. | Wortlaut präzisiert: wiederholbare, byte-identische Artefakte; keine nachweisbar unabhängige Ausführung. |
| P3-2 | `@@EVIDENCE_SHA@@` wurde berechnet, aber nicht angezeigt. | Hash wird im formalen Evidence-Abschnitt ausgegeben und von QA gegen die Datei geprüft. |
| P3-3 | Der R-Slider konnte außerhalb [−2,6] oder bei NaN vom Zahlenfeld abweichen. | Dynamischer Bereich für endliche Werte, Deaktivierung bei nicht endlichem R; Browser-QA mit R=10. |
| P3-4 | Die Draft-Curation band zunächst den QA-Report der Vor-Registrierungsseite. | `localQaEvidence` und Review §5 binden jetzt den Report der aktuellen registrierten Bytes; der frühere Report bleibt separat erhalten. |
| P3-5 | Nach einer Review-Wortlautkorrektur war der Review-Hash im Curation-Index noch alt. | Finaler Ingest nach allen Review-/Goldset-Änderungen aktualisiert `reviewEvidence.sha256` atomar aus der tatsächlichen Datei. |
| P3-6 | Findings-Tabelle und Zeitstempel waren nicht auf dem letzten Dokumentationsstand. | P3-4 bis P3-6 sind hier ausdrücklich dokumentiert und der Zeitstempel wurde in dieser Finalisierungsrevision erneuert. |

Die QA-Fehlversuche (192/195, 193/195, 194/195) bleiben in getrennten `data/proof-atlas/qa/rh-exp-bound-small-local*`-Verzeichnissen erhalten. Sie betrafen Testpräzision, dynamisches Achsenskalierungs-Verständnis und den korrigierten Punkt-Radius; sie werden nicht als mathematische Gegenbeispiele ausgegeben. Ein späterer Builder-Lauf scheiterte zunächst an `root`-Dateirechten und wurde nach ausschließlicher Ownership-Korrektur der Builder-Ausgaben als `error` mit 13/13 byte-identischen Buildern wiederholt.

## 4. Acht Prinzipien — finaler lokaler Scope

Das maschinenlesbare Goldset liegt in `data/proof-atlas/review/rh-exp-bound-small-principles.csv`.

| ID | Prinzip | Urteil | Begründung |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Feste, vorab deklarierte numerische Fixtures; freie Regler sind Veranschaulichung, keine Parameteroptimierung an Beobachtungsdaten. |
| P02 | Anti-Circularity | PASS | Kein Self-/Sister-Dependency im Pin; `hbound` bleibt ausdrücklich eine nicht hergeleitete Voraussetzung. |
| P03 | Independent Derivation | PASS | Reviewer leitete die Kette unabhängig aus den Voraussetzungen her. |
| P04 | Fixed-Input Validation | PASS | Quelle, Block, Pin, Toolchain, Records, Historien und numerische Akzeptanzwerte sind hash-gebunden. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine Mathematik ohne empirisches Modell; keine Vorhersage oder Empirie behauptet. |
| P06 | No Post-hoc Adjustment | PASS | Korrekturen betreffen Dokumentation, Testassertionen und Interaktion; Zieltheorem und Quellbytes blieben unverändert. |
| P07 | Independent Verification | PASS im lokalen L0-Scope | Read-only-Review der Mathematik und Artefakte plus Coordinator-QA; vorhandener Record statt neuem Replay bleibt ausdrücklich begrenzt. |
| P08 | Falsification First | PASS | Below-threshold und β=0 sind als nicht anwendbar gekennzeichnet, nicht als Gegenbeispiele zum Theorem. |

## 5. Coordinator-QA und Grenzen

Die Seite wurde mit `scripts/qa_rh_exp_bound_small_page.py` lokal geprüft: **198/198 Checks**, einschließlich unabhängiger Zahlenfixtures, 60-dps-Grenzfall, Hash-/Byte-Vergleichen, Same-origin-Links, Desktop-/Mobile-Chromium, Presets, ungültiger Hypothesen, SVG-, Slider-, Proof-Player-, Tastatur- und Fullscreen-Interaktionen. Der frühere Report `data/proof-atlas/qa/rh-exp-bound-small-local-final-verified/report.json` bleibt als Vor-Registrierungslauf erhalten. Maßgeblich für die aktuellen registrierten Bytes ist `data/proof-atlas/qa/rh-exp-bound-small-registered-draft/report.json` mit ebenfalls **198/198 Checks** und dem aktuellen Seiten-Hash `bcb0b6f63b7518fed0b52b9151046e6fc08500d27baec4eacdbfb00f1e3ce545`.

Die erweiterten Shell-Tests bestehen 11/11; `scripts/qa_portal_builders.py` bestätigt 13/13 Builder byte-identisch, davon die unveränderte 12-Builder-Baseline plus genau `build_rh_exp_bound_small_page.py`.

Der Reviewer führte kein Lean, Lake, Git oder Chromium aus. Die Coordinator-QA ersetzte diesen Review nicht. Die Turns 1–3 prüften Mathematik und Artefakte read-only; die letzten rein metadatenhaften Hash-Korrekturen wurden durch den finalen Ingest und die Coordinator-Validatoren geschlossen und werden nicht als eine weitere unabhängige Review-Ausführung ausgegeben. Keine RH-, M1/T09- oder SSZ-Probleme werden als gelöst ausgegeben; keine Herleitung von `hbound`, keine physikalische Auswahl, keine empirische Bestätigung, kein Nanoda-Replay und kein Gesamt-Repository-Build werden behauptet.

## 6. Öffentliche Coordinator-Nachprüfung

Die öffentliche C1-Bereitstellung `b885703718908acc8c67f74c60d9d7ed1e656331` (Pages-Lauf `51161089291`, `publishedAt=2026-12-22T20:24:39Z`) wurde vor der Registration byte-weise und mit **198/198 öffentlichen Pre-QA-Checks** verifiziert. Die erste `publicEvidence`-Registration erfolgte anschließend fail-closed aus den tatsächlichen öffentlichen Bytes.

Die öffentliche C2-Bereitstellung `b015c61a8a985d88f984257c3e41b474402cd088` (Pages-Lauf `51161648443`, `publishedAt=2026-12-22T20:27:23Z`) wurde erneut geprüft: Seite, Curation, `work-queue.json` und `queue-items.json` sind byte-identisch; die deklarationsspezifische Post-QA ist **198/198**, die vollständige öffentliche Shell **38/38 Seiten mit 1.058 Checks und 407 Links**, die öffentliche Proofs-Bibliothek **210/210 Checks mit 42 Datensätzen auf 38 Seiten und 6.909/6.909 Zeilen**, und der öffentliche Proofs→Atlas→Einzelseiten-Deep-Link **9/9**. Die Berichte liegen unter `data/proof-atlas/qa/rh-exp-bound-small-public-c2-post/`, `portal-shell-public-c2-exp/`, `proofs-library-public-c2-exp/` und `rh-exp-bound-small-public-c2-atlas/`.

Diese öffentlichen Läufe sind Coordinator-Evidenz und werden nicht als weitere unabhängige Review-Ausführung ausgegeben. Die lokale `deployment.json` bleibt absichtlich ein null-Platzhalter; maßgeblich ist die tatsächlich abgerufene öffentliche Deployment-Datei.

## 7. Finaler Status

**VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL.** Für genau diesen Datensatz sind lokale Mathematik-/Integritätsnachweise und tatsächliche öffentliche Bytes sowie Interaktionen nachgewiesen. Die Zahl 42 bezeichnet ausschließlich das vorhandene 14-Felder-Modell, nicht die Vollabdeckung der 6.909 Deklarationen. Es bleibt kein RH-Fortschritt, keine hbound-Herleitung, kein Nanoda-Replay, kein Gesamt-Repository-Build und kein Abschluss der anderen `exp_bound_small`-Kopien-IDs. RH, M1/T09 und offene SSZ-Probleme bleiben offen.
