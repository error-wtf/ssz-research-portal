# Unabhängiger Review — ratio_eq-a440f61fa6

**Status: PENDING Turn 2. Turn 1 erteilte eine bedingte APPROVE-Freigabe ohne P0/P1; die dokumentarischen Auflagen und die Zeilenkorrektur sind jetzt eingearbeitet. Die abschließende Read-only-Nachbestätigung für die neuen Bytes steht noch aus. Keine verified-Kuration und keine öffentliche Erreichbarkeit wird vorweggenommen.**

Stand: 2026-12-22T15:24:16.853Z. Reviewer Turn 1: `ratio-eq-reviewer-b` (Explore, read-only L0). Der erste Reviewer `ratio-eq-reviewer` scheiterte an einem externen API-404 ohne mathematischen Befund.

## 1. Geprüfter Gegenstand und aktuelle Bytes

- Ziel: `SSZ.V26.Freq.ratio_eq`, `(1 + betaRec R) / (1 - betaRec R) = R.fPlus / R.fMinus`, Quelle Zeilen 129–140 bei beweise HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
- Aktuelle Seite `proofs/ssz-v26-freq-ratio-eq.html`: 56.460 Bytes, SHA-256 `f175fafe02aea687370957a8b0476f9a04b23f618fd12cf9d1240f6cfdc66660`.
- Aktueller Builder: `a612b3c4366544d7ea3dc9b88963d9184b0897c2742035ffb6d0a9ec2a68471a`.
- QA-Skript: `1e90a22930d21a6240ef4cb6cdd2b6f01f0fa7d716f635af3a7d19abd982207a`.
- Finale lokale pending-QA: `data/proof-atlas/qa/v26-freq-ratio-eq-local-pending-final/report.json`, SHA-256 `f273298371cc8603d4ff805789a89a8aaf235cf460892ed6f6677628b51ca8f7`, **165/165 PASS**, keine Konsolen-, Seiten- oder Response-Fehler.
- Ziel-Pin: `f7d1f51f9ca91431a8356af6cf3c7e8871c191a326c3c68dc6797695ad49e2ad`, 19 typeDeps/199 proofDeps.
- Ziel-Report run1/run2: `905dddb3a9f62f3ec25d42e7e593e0dfa50874782c9a3721b196ce2178c840a3`.
- Receipt: `d9fefceae6a8f19d423cbb1b614dcbed3b45252a56ad41a4cdeaf729354d0d18`; Historie: `e345c7198809cee9e988c20221c3275bd552dc2af0e776325b49ad3b2d3b3024`.
- Negative Controls: Quelle `2a1d7e77e0ff19545383fc869e14a435a50ad49dc7f9df1ab58aeb0eb3be91f4`, Report `f6d87273b8578638bf279dbcd303b4f0168d2350c712f9ed8e33484c366c709a`, Inputs Revision 2 `8359369fa26f5c444bc73a1383b532d0389646080d3fe4f4f90543bd48164a5a`.

Die vorherige Seite `050f49e5a9268b49f592fd9e3bc8b101fd2657e4a5e103a369c2914c227b6a7e`, Builder `0e57d5aa73717ed335512317880cbb0d620560854e186be3a20aec34f5949fd1` und lokaler Report `58c97c791b194b9c0d52aaf64b27071b313377b2a9d7e8de8c3a548c52593ca1` bleiben als Prozessstand versioniert. Die einzige inhaltliche Seitenänderung nach Turn 1 ist die Korrektur der Quellenzeile für `betaRec` von 46 auf 47; Mathematik, Player, Beispiele, Pin und Evidenz blieben unverändert.

## 2. Turn 1 — Methode, Mathematik und Artefakte

Der Reviewer arbeitete strikt lesend, implementierte SHA-256 in reinem TypeScript und rechnete die Mathematik mit exakter rationaler Arithmetik nach. Er führte **keinen** eigenen Lean-Compile, **keinen** Browser-/Server-Lauf und keine Git-Objektausführung aus. Compile-, Probe- und Browser-Ergebnisse sind Coordinator-Evidenz, deren Artefakte er hash-verifiziert und auf interne Konsistenz geprüft hat. Die Git-Herkunft der Historien-Snapshots bleibt Coordinator-Evidenz; Dateiinhalte und Block-Hashes hat der Reviewer unabhängig nachgerechnet. Eine externe Drittprüfung liegt nicht vor.

Turn 1 bestätigte:

- `betaRec=(fPlus-fMinus)/(fPlus+fMinus)`, `1+β=2fPlus/S`, `1−β=2fMinus/S` und `(2fPlus/S)/(2fMinus/S)=fPlus/fMinus` für `S≠0` und `fMinus≠0`.
- `β=(u−1)/(u+1)` und `(1+β)/(1−β)=u` für `u=fPlus/fMinus>0`, alle acht exakten Tabellenzeilen sowie die Skaleninvarianz.
- Die Nullfall-Unterscheidung: `fPlus=1, fMinus=−1` (Nullsumme) und `fPlus=fMinus=0` sind echte Gegenbeispiele; `fPlus=2, fMinus=0` kann durch Lean-Totalisierung auf beiden Seiten 0 ergeben, validiert aber den `field_simp`-Beweis ohne `hfMinus` nicht.
- Pin 19/199, nur `Classical.choice`/`Quot.sound`/`propext`; keine direkte Selbstreferenz und keine direkten `gammaRec`/`dRec`/`hf0`/`hfPlus`/`hprod`/Wurzel-/separaten β-Schranken-/`artanh`-Abhängigkeiten.
- Zwei byte-identische Ziel-Läufe, zwei byte-identische Control-Läufe mit 17 echten Lean-Negativkontrollen, Exit 0/0/0, Ziel-voran-Probe 41/41 ohne `sorryAx`; der Nat-Inferenz-Fehlversuch bleibt versioniert.
- Historie Zeilen 129–140 in e033990/2dc7467/HEAD, jeweils 459 Bytes, Block-SHA `e1ed2d95bf6d5fbd513f5667f4cbf4bfb764eba8346ba97b7276501a68bcddd3`.

**Turn-1-Urteil:** APPROVE auf L0 für mathematischen Inhalt und Artefaktintegrität, keine P0/P1 und keine mathematischen Fehler. Bedingung vor `verified`: F1 und F2 korrigieren. F3 war ein nichtblockierender kosmetischer Quellenzeilenhinweis.

## 3. Befunde und Korrekturen nach Turn 1

- **F1/P2 geschlossen:** Das bisherige Review-Dokument nannte den falschen QA-Hash `2dc22a14…`. Tatsächlich und jetzt hier gepinnt ist `1e90a22930d21a6240ef4cb6cdd2b6f01f0fa7d716f635af3a7d19abd982207a`.
- **F2/P2 geschlossen:** Der Index enthielt nach dem Review-Textedit einen veralteten Review-Hash und Reviewer-Namen. Die Kuration wurde mit den aktuellen Review-/Goldset-Hashes erneut ingestiert; der neu erzeugte Index pinnt die aktuelle Review-Datei und Reviewer `ratio-eq-reviewer-b` und ist Gegenstand von Turn 2. Der verbindliche Review-Hash steht ausschließlich im Kurationsdatensatz und im Index, nicht als selbstreferenzieller Eigenhash in dieser Datei.
- **F3/P3 geschlossen:** `noncomputable def betaRec` steht in Quellenzeile **47**; Zeile 46 ist der Doc-Kommentar. Builder und Seite wurden an beiden Stellen von 46 auf 47 korrigiert und neu gebaut. Die neue Seite und der neue Builder sind oben gepinnt; die frische lokale QA bestätigt 165/165 auf genau dieser Seite.
- **P06-Präzisierung:** Der erste lokale Lauf blieb bei 163/165. Ursachen waren eine zu strenge Float-Toleranz bei `u=10⁶` (relative Abweichung etwa `6·10⁻¹¹`, float64-Rauschen) und ein falscher QA-Dateiname `0bf3722…` statt des tatsächlichen `HEAD…`-Snapshots. Korrigiert wurden nur QA-Toleranz `1e-9` und Dateipfad; Zielquelle, Fixed Inputs, Mathematik und Evidenz blieben unverändert. Fehllauf `f634b961e743dc27995af2e68f8fc5c3f46f31de1734a5973602d3aae6b47981` und bestandener früherer Lauf `58c97c79…` bleiben neben dem finalen Lauf `f2732983…` sichtbar.

## 4. Acht verbindliche Prinzipien

Das maschinenlesbare Goldset `v26-freq-ratio-eq-principles.csv` enthält dieselben acht Zeilen mit Status, Severity, Evidenzstufe, Fundstelle, Maßnahme und Resolution.

| ID | Prinzip | Turn-1-/aktueller Status | Begründung und verbleibende Maßnahme |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Reine Algebra ohne Beobachtungsdaten; Slider veranschaulichen nur. Keine empirische Anpassung ableiten. |
| P02 | Anti-Circularity | PASS | Pin ohne Selbstreferenz und ohne die ausgeschlossenen Gamma/DRec-/Wurzel-/β-Schranken-Abhängigkeiten. |
| P03 | Independent Derivation | PASS | Reviewer rechnete hnum/hden, β(u), ratio=u, Tabelle, Skaleninvarianz und Nullfälle unabhängig exakt nach. |
| P04 | Fixed-Input Validation | PASS | Inputs `0217d081…` und Control-Inputs Rev. 2 `8359369f…` pinnen HEAD, Toolchain, Pakete, Typ, Dependenzen und acceptance fail-closed. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine Mathematik; keine empirische Vorhersage oder physikalische Bestätigung behauptet. |
| P06 | No Post-hoc Adjustment | PASS mit dokumentierter Revision | Pin-Vorlauf, Nat-Fehlversuch, QA-Toleranz-/Pfadkorrektur und Zeilenkorrektur sind mit alten/neuen Hashes und unverändertem Zieltyp dokumentiert. |
| P07 | Independent Verification | PARTIAL bis Turn 2 und öffentlicher QA | Reviewer prüfte Hashes/Artefakte und Mathematik unabhängig, führte aber kein Lean/Browser/Git aus. Turn 2 sowie öffentliche Pre/Post-QA bleiben nachzureichen; lokale Coordinator-QA ist 165/165. |
| P08 | Falsification First | PASS | 17 echte Negativkontrollen, echte Gegenbeispiele, totalisierte Maskierung und preserved Fehlversuche sind sichtbar. |

## 5. Scope, Nicht-Behauptungen und nächster Schritt

- Verifiziert werden sollen nur die lokale algebraische Herleitung, die genannte Seite und die gepinnten Artefakte. Ausgeschlossen bleiben Uhrenselektion, Messanordnung, empirische Bestätigung, allgemeine Hypothesenunabhängigkeit, Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build und allgemeine Versionsunabhängigkeit.
- Öffentliche Pre-/Post-QA, öffentliche Bytes und Bibliotheksintegration sind noch nicht erfolgt. `publicEvidence=null`, `derivationVerified=false` und pending-Status bleiben bis zur Turn-2-Freigabe bestehen.
- Turn 2 soll ausschließlich lesend die aktuellen Seiten-/Builder-/QA-/Review-/Goldset-Hashes, den neu ingestierten Index sowie die Schließung von F1–F3 und die P06-Dokumentation bestätigen. Erst danach werden Review/Audit/derivationVerified auf verified gesetzt und der 13/14-Ingest sowie die Pre-QA gestartet.
