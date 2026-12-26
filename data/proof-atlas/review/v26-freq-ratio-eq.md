# Unabhängiger Review — ratio_eq-a440f61fa6

**Status: VERIFIED für die lokale mathematische Herleitung und Artefaktintegrität nach Turn-1- und Turn-2-Freigabe. Öffentliche Pre-/Post-QA, öffentliche Byte-Auslieferung und Bibliotheksintegration sind weiterhin nicht erfolgt und werden nicht vorweggenommen.**

Stand: 2026-12-22T15:30Z. Reviewer: `ratio-eq-reviewer-b` (Explore, read-only L0), zwei unabhängige Review-Turns. Der erste Reviewer `ratio-eq-reviewer` scheiterte an einem externen API-404 ohne mathematischen Befund.

## 1. Final geprüfte Revision

- Ziel: `SSZ.V26.Freq.ratio_eq`, `(1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus`, Quelle Zeilen 129–140 bei beweise HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
- Seite `proofs/ssz-v26-freq-ratio-eq.html`: 56.460 Bytes, SHA-256 `f175fafe02aea687370957a8b0476f9a04b23f618fd12cf9d1240f6cfdc66660`.
- Builder: `a612b3c4366544d7ea3dc9b88963d9184b0897c2742035ffb6d0a9ec2a68471a`.
- QA-Skript: `1e90a22930d21a6240ef4cb6cdd2b6f01f0fa7d716f635af3a7d19abd982207a`.
- Finale lokale pending-QA: `data/proof-atlas/qa/v26-freq-ratio-eq-local-pending-final/report.json`, SHA-256 `f273298371cc8603d4ff805789a89a8aaf235cf460892ed6f6677628b51ca8f7`, **165/165 PASS**, keine Konsolen-, Seiten- oder Response-Fehler.
- Ziel-Pin: `f7d1f51f9ca91431a8356af6cf3c7e8871c191a326c3c68dc6797695ad49e2ad`, 19 typeDeps/199 proofDeps, nur `Classical.choice`/`Quot.sound`/`propext`.
- Ziel-Report run1/run2: `905dddb3a9f62f3ec25d42e7e593e0dfa50874782c9a3721b196ce2178c840a3`; sechs Artefakte byte-identisch, Exit 0/0/0, Ziel-voran-Probe 41/41 ohne `sorryAx`.
- Receipt: `d9fefceae6a8f19d423cbb1b614dcbed3b45252a56ad41a4cdeaf729354d0d18`; Historie: `e345c7198809cee9e988c20221c3275bd552dc2af0e776325b49ad3b2d3b3024`.
- Negative Controls: 17 echte Lean-Theoreme, Quelle `2a1d7e77e0ff19545383fc869e14a435a50ad49dc7f9df1ab58aeb0eb3be91f4`, Report `f6d87273b8578638bf279dbcd303b4f0168d2350c712f9ed8e33484c366c709a`, Inputs Revision 2 `8359369fa26f5c444bc73a1383b532d0389646080d3fe4f4f90543bd48164a5a`.

Turn 2 bestätigte diese Bytes ausdrücklich mit 18/18 nachgerechneten Hash-Treffern und erteilte **APPROVE ohne neue P0/P1/P2-Befunde**. Der vom Reviewer geprüfte Turn-2-Eingangsstand ist unverändert archiviert als `data/proof-atlas/review/v26-freq-ratio-eq-turn2-input.md` (SHA-256 `3f486efeaf856ae929128af3ea3c8197deb8055b09c46623bbf9bda93e4477d5`) und `v26-freq-ratio-eq-turn2-input-principles.csv` (SHA-256 `a04f8a0292e69966223babdcce5832e7a818ac0e3b0db81cef8ff9ce28efac9b`). Dieses finale Dokument ändert danach nur den Coordinator-Status und die Scope-Formulierung; Seite, Builder, QA, Pin und Reproduktionsartefakte bleiben byte-identisch.

## 2. Methode und Grenzen der unabhängigen Prüfung

Beide Reviewer-Turns arbeiteten strikt lesend. Der Reviewer implementierte SHA-256 in reinem TypeScript und rechnete die Mathematik mit exakter rationaler Arithmetik nach. Er führte **keinen** eigenen Lean-Compile, **keinen** Browser-/Server-Lauf und keine Git-Objektausführung aus. Compile-, Probe- und Browser-Ergebnisse sind Coordinator-Evidenz, deren Artefakte der Reviewer hash-verifiziert und auf interne Konsistenz geprüft hat. Die Git-Herkunft der Historien-Snapshots bleibt Coordinator-Evidenz; Dateiinhalte und Block-Hashes hat der Reviewer unabhängig nachgerechnet. Eine externe Drittprüfung liegt nicht vor.

Turn 1 und Turn 2 bestätigten gemeinsam:

- `betaRec=(fPlus-fMinus)/(fPlus+fMinus)`, `1+β=2fPlus/S`, `1−β=2fMinus/S` und `(2fPlus/S)/(2fMinus/S)=fPlus/fMinus` für `S≠0` und `fMinus≠0`.
- `β=(u−1)/(u+1)` und `(1+β)/(1−β)=u` für `u=fPlus/fMinus>0`, alle acht exakten Tabellenzeilen sowie die Skaleninvarianz.
- Die Nullfall-Unterscheidung: `fPlus=1, fMinus=−1` (Nullsumme) und `fPlus=fMinus=0` sind echte Gegenbeispiele; `fPlus=2, fMinus=0` kann durch Lean-Totalisierung auf beiden Seiten 0 ergeben, validiert aber den `field_simp`-Beweis ohne `hfMinus` nicht.
- Pin 19/199 und keine direkte Selbstreferenz sowie keine direkten `gammaRec`/`dRec`/`hf0`/`hfPlus`/`hprod`/Wurzel-/separaten β-Schranken-/`artanh`-Abhängigkeiten.
- Historie Zeilen 129–140 in e033990/2dc7467/HEAD, jeweils 459 Bytes, Block-SHA `e1ed2d95bf6d5fbd513f5667f4cbf4bfb764eba8346ba97b7276501a68bcddd3`.

## 3. Befunde und nachweisliche Schließung

- **F1/P2 geschlossen:** Der falsche QA-Hash `2dc22a14…` wurde durch den tatsächlichen QA-Skript-Hash `1e90a22930d21a6240ef4cb6cdd2b6f01f0fa7d716f635af3a7d19abd982207a` ersetzt; Turn 2 rechnete ihn bestätigt nach.
- **F2/P2 geschlossen:** Der nach Review-Textedit stale Index wurde neu ingestiert. Turn 2 bestätigte übereinstimmende Review-/Goldset-Pins in Kurationsdatensatz und Index, Reviewer `ratio-eq-reviewer-b`, `reviewStatus=pending`, `derivationVerified=false` und `publicEvidence=null` im damals geprüften pending-Zustand.
- **F3/P3 geschlossen:** `noncomputable def betaRec` steht in Quellenzeile **47**; Zeile 46 ist der Doc-Kommentar. Builder und Seite wurden an beiden Stellen korrigiert. Turn 2 bestätigte „Zeile 47“ 2× und „Zeile 46“ 0× in der aktuellen Seite sowie den unveränderten Zielblock 129–140.
- **P06 dokumentiert:** Der erste lokale Lauf blieb bei 163/165. Ursachen waren eine zu strenge Float-Toleranz bei `u=10⁶` (relative Abweichung etwa `6·10⁻¹¹`) und ein falscher QA-Dateiname `0bf3722…` statt `HEAD…`. Korrigiert wurden nur QA-Toleranz `1e-9` und Dateipfad; Zielquelle, Fixed Inputs, Mathematik und Evidenz blieben unverändert. Fehllauf `f634b961e743dc27995af2e68f8fc5c3f46f31de1734a5973602d3aae6b47981`, früherer bestandener Lauf `58c97c791b194b9c0d52aaf64b27071b313377b2a9d7e8de8c3a548c52593ca1` und finaler Lauf `f2732983…` bleiben versioniert.
- **Superseded Bytes archiviert:** Die alten Seiten-/Builder-Bytes wurden unter `data/proof-atlas/evidence/v26_freq_ratio_eq_b64ceaa0_0bf3722/superseded-page/` als hash-verifizierte Rekonstruktion abgelegt. Die Umkehrung ausschließlich der beiden Zeilenkorrekturen reproduziert exakt die alten SHA-256-Werte `050f49e5…` und `0e57d5aa…`; diese Archivierung ist Coordinator-Evidenz und keine nachträgliche Änderung der freigegebenen Nachfolger.

## 4. Acht verbindliche Prinzipien

Das maschinenlesbare Goldset `v26-freq-ratio-eq-principles.csv` enthält dieselben acht Zeilen mit Status, Severity, Evidenzstufe, Fundstelle, Maßnahme und Resolution.

| ID | Prinzip | Finaler lokaler Status | Begründung und verbleibende Maßnahme |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Reine Algebra ohne Beobachtungsdaten; Slider veranschaulichen nur. Keine empirische Anpassung ableiten. |
| P02 | Anti-Circularity | PASS | Pin ohne Selbstreferenz und ohne die ausgeschlossenen Gamma/DRec-/Wurzel-/β-Schranken-Abhängigkeiten. |
| P03 | Independent Derivation | PASS | Reviewer rechnete hnum/hden, β(u), ratio=u, Tabelle, Skaleninvarianz und Nullfälle in Turn 1 und Turn 2 unabhängig exakt nach. |
| P04 | Fixed-Input Validation | PASS | Inputs `0217d081…` und Control-Inputs Rev. 2 `8359369f…` pinnen HEAD, Toolchain, Pakete, Typ, Dependenzen und Akzeptanzkriterien fail-closed. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine Mathematik; keine empirische Vorhersage oder physikalische Bestätigung behauptet. |
| P06 | No Post-hoc Adjustment | PASS | Pin-Vorlauf, Nat-Fehlversuch, QA-Toleranz-/Pfadkorrektur und Zeilenkorrektur sind mit Ursache, Auswirkung, alten/neuen Hashes und unverändertem Zieltyp dokumentiert. |
| P07 | Independent Verification | PASS für den lokalen L0-Scope | Turn 1/2 verifizierten unabhängig Hashes, Artefakte und Mathematik; Coordinator-Lean-/Browser-Läufe sind getrennt ausgewiesen. Öffentliche Pre/Post-QA bleibt als separater Veröffentlichungsschritt offen und ist nicht Gegenstand dieser lokalen Freigabe. |
| P08 | Falsification First | PASS | 17 echte Negativkontrollen, echte Gegenbeispiele, totalisierte Maskierung und preserved Fehlversuche sind sichtbar. |

## 5. Verifizierter Scope und offene Veröffentlichungsschritte

- `derivationVerified=true` bezieht sich ausschließlich auf die lokale algebraische Herleitung aus `hsum`/`hnum`/`hden`/`rw`/`field_simp`, die genannte Seite `f175fafe…`, die acht Beispiele, Skaleninvarianz, Grenzfälle, Nullfall-Unterscheidung und die gepinnten Artefakte. Ausgeschlossen bleiben Uhrenselektion, Messanordnung, empirische Bestätigung, allgemeine Hypothesenunabhängigkeit, Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build und allgemeine Versionsunabhängigkeit.
- Die nächsten Schritte sind Ingest auf 13/14, Integritäts-/Schema-/Provenance-Validatoren und lokale Pre-QA. Erst danach folgen C1, öffentlicher Pre-QA-Lauf und die Registrierung von `publicEvidence`.
- Bis zum tatsächlichen öffentlichen Nachweis bleiben `publicEvidence=null` und `publicly_reachable=false`. Öffentliche Post-QA und Proofs-Bibliotheksprüfung werden nach C2 durchgeführt; kein HTTP-200 allein gilt als Interaktionsnachweis.
- Nichtblockierende Reviewer-Hinweise bleiben sichtbar: Die große einzeilige `queue-items.json` war für den Read-only-Reviewer nur paginiert lesbar; Queue-Aussagen stützen sich auf den hash-verifizierten QA-Report und Coordinator-Ingest. Die superseded Bytes sind jetzt zusätzlich archiviert.
