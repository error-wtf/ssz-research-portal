# Unabhängiger Review — drec_pos-fca6caf990

**Status: VERIFIED für die lokale mathematische Herleitung und Artefaktintegrität nach Turn-1- und Turn-2-Freigabe. Öffentliche Pre-/Post-QA und öffentliche Erreichbarkeit sind weiterhin nicht erfolgt.**
Stand: 2026-12-22T14:23:34.291Z. Reviewer: `v26-drec-pos-reviewer` (Explore, read-only L0), zwei unabhängige Review-Turns.

## 1. Final geprüfte Revision

- Ziel: `SSZ.V26.Freq.dRec_pos`, `0 < dRec R`, Quelle Zeilen 93–95 bei beweise HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
- Seite `proofs/ssz-v26-freq-drec-pos.html`: 53.159 Bytes, SHA-256 `c9717b81c2f07fecf332aada0aa620d9655abfe047d744c1424181e90b3d7ffc`.
- Builder: `0bc99654c079d5c036f7a89d38bac9619d302aa95658079cf3c82ffeca83e61a`.
- QA: `c4be5bef9608f74816df14e1150b3f169fa4ba9b8eb10a3d8f1a5d8a641f4d7e`.
- Finaler lokaler pending-Report: `data/proof-atlas/qa/v26-freq-drec-pos-local-pending-final/report.json`, SHA-256 `5c01b969b693fe733032a8e0c103c21cbffbb6aed6cf984e13adf3736f0aa47e`, **174/174 PASS**, keine Konsolen-, Seiten- oder Response-Fehler.
- Ziel-Pin: `603e1703907ebd2beae755c0ba4fb6172f8ffc836201be5be8f040fe5706ee17`, 8 typeDeps/153 proofDeps.
- Ziel-Report run1/run2: `e379d7a51532f47f9e1dd6d3cd16dff818523585f9db576605a37f723bc0d6ca`.
- Negative Controls: Quelle `b39fb0a69c1defe657898d988387013b43e6fcd1d2f71cc67d4236c2ddd8482d`, Report `cab3819254e22c334eaf6f0182e8795f4eceaf9241f2b53fe9f3158e514f686c`, Inputs Revision 3 `589200cd8000e105e11e5a864b3beee97649ba1e757eb9ed3d2c9faee78b371c`.

Turn 2 bestätigte die Freigabe ausdrücklich für genau diese Bytes. Die ältere, ebenfalls vollständig geprüfte Seite `98a1aea31727f65ed2e746374b570e0adfae03a32da099142bec2bc874421241` und ihr Report `217871faccdabd663505fcd7cc5f51f3dea378997d7b9858a90cc448e33b4917` bleiben als Prozessstand versioniert.

## 2. Methode und Grenzen des Reviewers

Der Reviewer arbeitete strikt lesend und berechnete SHA-256 in reinem TypeScript selbst. Er rekonstruierte die alten und neuen Hashes und rechnete die Mathematik mit exakter rationaler Arithmetik nach. Er führte **keinen** eigenen Lean-Compile, **keinen** Browser-/Server-Lauf und keine Git-Objektausführung aus. Compile-, Probe- und Browser-Ergebnisse prüfte er als hash-gepinnte Artefakte und konsistente Logs. Die Git-Herkunft der Historien-Snapshots bleibt Coordinator-Evidenz; Dateiinhalte und Block-Hashes hat der Reviewer unabhängig nachgerechnet. Eine externe Drittprüfung liegt nicht vor.

## 3. Turn 1 — Mathematik und Evidenz

**Urteil: FREIGABE/APPROVE, keine Blocker, keine P0/P1.** Der Reviewer bestätigte:

- `dRec_eq_div` in Zeilen 85–87 und die Argumentreihenfolge von `div_pos`: zuerst Zähler `0 < 2f₀` via `linarith [R.hf0]`, dann Nenner `0 < f₊+f₋` via `fSum_pos R`.
- `D=N/S=2√u/(u+1)` und alle acht Tabellenzeilen: u=1 → 1; u=2 → 2√2/3; u=4 und 1/4 → 4/5; u=16 und 1/16 → 8/17; u=256 und 1/256 → 32/257.
- D→0 für u→0⁺ oder u→∞, aber strikte Positivität für jedes endliche positive u.
- Negativer Nenner D=−1, totalisierte Nullfälle D=0 und die negative-f₀-Unterscheidung originale Definition D=1 versus vereinfachte Formel D=−1. Letztere ist kein Gegenbeispiel zur ursprünglichen Positivität.
- `gammaRec_pos`, `dRec_eq_inv_gammaRec` und `one_le_gammaRec` sind keine direkten proofDeps und keine Player-Prämissen.
- 8 typeDeps/153 proofDeps, nur `Classical.choice`/`Quot.sound`/`propext`, 41/41 target-first ohne `sorryAx`, zwei byte-identische Ziel-Läufe und 16/16 Negative Controls in zwei byte-identischen Läufen.
- Historie Zeilen 93–95, 108 Bytes, Block-SHA `2a0e00055afb938be5d04f54f7329b16c42fb485d3bd7436005aa751224869fc`.

Nichtblockierende Hinweise H1–H6 betreffen die ausgeführte Review-Methode, nur report-seitig erhaltene Olean-Hashes, die Git-Herkunft der Snapshots, das Repo-Goldset-Schema, die Lesepaginierung der großen Queue-Datei und den damals noch offenen Prozessstatus. Sie sind keine mathematischen Befunde.

## 4. QA-Fehllauf und Korrektur

Der erste lokale Lauf blieb bei **173/174** und ist unter `data/proof-atlas/qa/v26-freq-drec-pos-local-pending-failed-source-order/` erhalten, Report-SHA `3d098afcb83f232fdb2bfc53c3ace27ff8641480b9707fd1ae8481c214011b66`. Einzige Ursache war die noch aus der Gamma-Vorlage stammende Argumentreihenfolge in QA-Zeile 217. Korrigiert wurde ausschließlich die QA-Erwartung auf die tatsächliche Quelle `exact div_pos (by linarith [R.hf0]) (fSum_pos R)`.

Der Wiederholungslauf bestand **174/174**, Report `217871faccdabd663505fcd7cc5f51f3dea378997d7b9858a90cc448e33b4917`. Turn 1 rekonstruierte nachweislich, dass die QA-Korrektur nur diese eine Zeile betraf.

## 5. Turn 2 — Sister-Textrevision und finale Freigabe

Nach Turn 1 präzisierte der Coordinator eine eigene Formulierungsungenauigkeit: Der optionale Sister-Check berechnet γ numerisch aus der u-Formel und führt **keine Lean-Schwester-Theoreme aus**. Die frühere JS-Zeile konnte das missverständlich ausdrücken. Mathematik, Player, Beispiele, Pin und Evidenz blieben unverändert.

Turn 2 rekonstruierte unabhängig:

- alte Seite durch zwei Rückwärts-Ersetzungen exakt zu `98a1aea31727f65ed2e746374b570e0adfae03a32da099142bec2bc874421241`,
- alten Builder exakt zu `94757023e1c3da5343bd8890f3754336e5f81bb39223dec4bd4f0feaca2ea7bd`,
- altes QA-Skript exakt zu `1247c70160309d3e3b76c0337fdf1f2e1074165f6b94636f11308a0fb28deb03`.

Damit ist der Diff auf Seite, Builder und QA beweisbar auf die angekündigte Klarstellung und ihre verschärfte Prüfung beschränkt. Der finale Lauf auf Seite `c9717b81…` bestand erneut **174/174**, Report `5c01b969b693fe733032a8e0c103c21cbffbb6aed6cf984e13adf3736f0aa47e`.

**Turn-2-Urteil: FREIGABE/APPROVE BESTÄTIGT für genau diese Revision; nichts blockiert.** T2-H1 ist ein kosmetischer Hinweis auf das Suffix `: true` in der Sister-Ausgabe; Sinn und Mathematik sind eindeutig, keine blockierende Änderung. T2-H2 bis T2-H4 betrafen genau dieses noch zu versionierende Review-Dokument, die Reviewer-Methode und den bis hierhin korrekten pending-Status.

## 6. Acht Repo-Prinzipien und ergänzende Scope-Prüfung

Das maschinenlesbare Goldset `v26-freq-drec-pos-principles.csv` verwendet verbindlich das Repo-Schema P01–P08 mit zehn Spalten gemäß `AGENTS.md` und `docs/SCIENTIFIC_INTEGRITY.md`: Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input Validation, Predictive Validation, No Post-hoc Adjustment, Independent Verification und Falsification First. Die vom Reviewer zusätzlich vorgeschlagenen Titel werden nicht als Ersatz-CSV eingeführt.

Ergänzend im Review-Dokument abgedeckt:

- **Scope and Limits — PASS:** reine formale Positivität unter `RecipDoppler`; keine Uhrenselektion, Messanordnung, empirische Bestätigung, Nanoda-Replay, externe Drittprüfung oder Gesamt-Repository-Build. Die Produktidentität bleibt Strukturhypothese; 0<D allein begründet keine Physik.
- **Public Reproducibility — OFFEN bis Deployment:** Alle Artefakte sind lokal versioniert und hash-gepinnt; `publicEvidence=null` und `publicly_reachable=false` bleiben bis zur tatsächlichen öffentlichen Pre-/Post-QA bestehen. Lokale Pending-Evidenz wird nicht als öffentliche Erreichbarkeit ausgegeben.

## 7. Abschluss von F2 und verbleibende Schritte

Mit diesem Dokument, dem finalen achtzeiligen Goldset, der Schema-2-Kuration und zwei vollständigen lokalen Läufen 174/174 ist **F2-full-local-QA geschlossen**. `derivationVerified=true` bezieht sich nur auf den unten in der Kuration präzisierten lokalen Scope. Ingest auf 13/14, Integritätsvalidator und lokale Pre-QA folgen; erst danach C1/Deployment und öffentliche Pre-QA. Öffentliche Post-QA, Bibliotheksintegration und `publicEvidence` werden nicht vorweggenommen.
