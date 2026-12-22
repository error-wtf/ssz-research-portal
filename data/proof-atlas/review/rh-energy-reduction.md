# Review `energy_reduction-1aed8cb6e3` — verifizierter lokaler Stand

Stand: 2026-12-22T20:58:12.751Z

Reviewer: `energy-math-review` (Explore, strikt read-only), drei Review-Turns, plus Coordinator-Nachprüfungen.

Gegenstand: genau eine Deklaration, `energy_reduction` in `eigen/riemann/lean-bridge/EnergyReduction.lean:22–29`, beweise-HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.

## 1. Unabhängiges mathematisches Ergebnis

Der Reviewer leitete die Aussage in Turn 1 unabhängig aus den beiden Voraussetzungen her:

\[
\begin{aligned}
dAP-2AP\varphi'
&=(Eh'+2\varphi'H)-2AP\varphi' &&\text{mit hdAP}\\
&=Eh'+2\varphi'H-2H\varphi' &&\text{mit }AP=H\\
&=Eh' &&\text{mit }\varphi'H=H\varphi'.\end{aligned}
\]

Die Lean-Kette wurde Schritt für Schritt geprüft: `rw [hdAP]` ersetzt genau `dAP`; `linear_combination -(2 * φ') * hprod` verwendet die Nullgleichung \(-2\varphi'(AP-H)=0\); `ring` schließt die verbleibende kommutative Ringidentität. Die Aussage gilt in jedem kommutativen Ring, insbesondere über \(\mathbb R\). Es gibt keine Division, Ordnung oder Positivitätsvoraussetzung und kein Gegenbeispiel unter beiden ursprünglichen Hypothesen.

Turn 2 berechnete unabhängig alle sieben exakten Fixtures, die drei Gegenbeispielzeugen und die browserseitigen Erwartungswerte nach. Turn 3 bestätigte die drei dokumentarischen Korrekturen und fand keine mathematische oder Scope-Regression. Abschlussurteil aller drei Turns: **VALID**, keine P0/P1- und keine verbleibenden P2-Befunde.

## 2. Geprüfte Primärartefakte und formale Evidenz

- Quelldatei: 1.816 Bytes, SHA-256 `eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333`.
- Theoremblock Zeilen 22–29: 364 Bytes, SHA-256 `916950655fa389cb546810da5241246ec12dd9f70cecd8c17474232e0751598a`.
- Separater Pin: `data/proof-atlas/kernel-exports/energy_reduction.jsonl`, SHA-256 `3f7dabd4937a2927579fdfde43d44f65673b32dad6c8429be7e684bd708d95f7`.
- Record: `energy_reduction`, Modul `EnergyReduction`, 18 typeDeps/127 proofDeps, genau `Classical.choice`, `Quot.sound`, `propext`; kein `sorryAx` und keine Self-/Sibling-/RH-/Exp-/Log-/Deriv-proofDep.
- Fixed Inputs: vor run1/run2 auf `FROZEN_BEFORE_OFFICIAL_RUN1_RUN2` eingefroren. Der Preliminary-Lauf diente nur der Pin-Erstellung; sein `recordEqualsPin:false` und `versionedKernelPin:null` werden nicht als offizielle Evidenz ausgegeben.
- Zwei offizielle frische Coordinator-Prozesse: Compile, Kernel-Export `trustLevel 0` und target-first Axiomprobe jeweils Exit 0. Sechs Textartefakte und Ziel-`olean` sind byte-identisch; beide Records sind deep-gleich mit dem Pin. Report SHA-256 jeweils `2bc90926dd4cfe9e1501842c4876ed367249c79a6892c5952699321a05ecbcb8`, gemeinsamer `olean`-Hash `28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2`.
- Zwei offizielle Negativkontrollläufe: drei kompilierte Gegenbeispiele zu abgeschwächten/veränderten Aussagen, sichtbares und abgelehntes injiziertes Axiom, striktes Ablehnen von `sorry` und einer hdAP-Mutation. Report SHA-256 jeweils `416f5d0a4b4e8fa01cb5cc5b448172b7908f962dd0f828e60ed7448da5475a1f`.
- Evidence-Summary: `source-record.json`, SHA-256 `bebc3d0c08f7be1e08952894b176d5840540fb1707f36fad89bf162d78ae661c`; Historiennachweis `history-verification.json`, SHA-256 `384ba5c816f0bc9063f46f1c90f88abd0104dd6b5a9f65ab59ef204922dc44b9` mit drei byte-identischen Snapshots.
- Der HEAD-Scan fand keinen formalen Import oder Theorem-Consumer außerhalb der `EnergyReduction.lean`-Dateien. Vier `LyapunovEntries.lean`-Fassungen erwähnen die Datei nur kommentarisch. Diese Suche ist auf getrackte Lean-Dateien bei HEAD begrenzt.

**Keine Nanoda-Prüfung, kein Gesamt-Repository-Build, keine externe Drittprüfung und kein Lean-InfoTree-Export werden behauptet.** Die beiden frischen Läufe sind Coordinator-Evidenz; der read-only Reviewer führte kein Lean, Git, Chromium oder Netzwerk aus.

### Bestehendes globales Ingest-Matching

Der vorhandene Ingest ordnet öffentliche Kernelrecords global über den qualifizierten Namen zu. Dadurch setzt er bei drei aktuell byte-identischen `EnergyReduction.lean`-Kopien nur die formalen Felder `type_verified`, `deps_checked`, `axioms_checked` und `kernel_receipt`. Das ist kein neuer separater Replay pro Kopie. Erklärung, Herleitung, Proof Player, Visualisierung, Detailseite, öffentliche Erreichbarkeit und `complete` werden nicht übertragen. Diese Einheit kuratiert und beansprucht ausschließlich `energy_reduction-1aed8cb6e3`; `energy_reduction-912600423c` und `energy_reduction-9fc5c866ba` bleiben separate offene Kurationsverpflichtungen.

## 3. Reviewbefunde und Coordinator-Reaktionen

| ID | Befund | Reaktion / Status |
|---|---|---|
| P2-1 | Turn 1: Die Modul-Doku könnte Analysis und Kettenregel stärker erscheinen lassen als der formale Satz. | Seite trennt in §1/§3/§6/§8 durchgehend formale Algebra und nicht hergeleitete hprod/hdAP sowie \(\Phi''\ne0\). Closed. |
| P2-2 | Turn 2: Die QA-Skriptrevision war nicht hash-gepinnt; draft-02→03 änderte eine Testassertion auf identischen Seitenbytes. | `data/proof-atlas/qa/rh-energy-reduction-revisions.json` pinnt aktuelle QA-/Builder-Hashes und alle Report-/Seitenübergänge. Frühere Zwischen-Skriptbytes werden nicht rückwirkend mit erfundenen Hashes versehen. Closed für die aktuelle Revision. |
| P3-1 | Rationale Tabelleneingaben waren durch `/` mehrdeutig. | Semikolon-Trennung und fail-closed QA-Gegenprobe auf die alte mehrdeutige Form. Closed. |
| P3-2 | Preliminary-Pinstatus konnte ohne Erklärung missverstanden werden. | Seite und QA machen `false`/`null` nur für die Pin-Erstellung und `true` in beiden offiziellen Läufen ausdrücklich sichtbar. Closed. |
| P3-3 | Read-only Reviewer konnte neue Artefakt-Hashes nicht selbst ausführen. | Coordinator-QA recomputierte Quelle, Block, Pin, Evidence, Reports, Seite, Builder und QA-Skript in 302/302 Checks. Kein externer Review-Claim. Closed im lokalen L0-Scope. |
| P3-4 | Technischer Summary-Erstlauf scheiterte an portaler Pfadnormalisierung. | `finalize-attempt-01.json` bleibt versioniert und ist von QA verlangt; Official Runs unverändert. Closed. |
| P3-5 | QA draft 286/298 deckte einen echten JS-Namensfehler `hdAPResidual`/`hdapResidual` auf. | Builder korrigiert, Seite neu erzeugt; alter Report mit `ok:false` bleibt erhalten. Closed. |
| P3-6 | QA draft-02 297/298 verlangte fälschlich andere rohe SVG-Pfadbytes trotz dynamischer Achsennormalisierung. | Test prüft jetzt die mathematisch korrekten Achsen-/Residuum-Readouts; Reviewer rechnete \(R(x)=132-24x\) und \(R(11)=-132\) unabhängig nach. Closed, kein Fitting. |

Die fehlgeschlagenen Berichte `rh-energy-reduction-local-draft` (286/298) und `rh-energy-reduction-local-draft-02` (297/298) bleiben ebenso erhalten wie der erfolgreiche draft-03 (298/298) und die aktuelle draft-04-Regression (302/302).

## 4. Acht Prinzipien — finaler lokaler Scope

Das maschinenlesbare Goldset liegt in `data/proof-atlas/review/rh-energy-reduction-principles.csv`.

| ID | Prinzip | Urteil | Begründung |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Exakte, vorab assertierte `Fraction`-Fixtures; freie Regler sind Veranschaulichung, keine Optimierung an Beobachtungsdaten. |
| P02 | Anti-Circularity | PASS | Pin ohne Self-/Sibling-/RH-/Exp-/Log-/Deriv-Abhängigkeit; hprod/hdAP bleiben ausdrückliche, nicht hergeleitete Voraussetzungen. |
| P03 | Independent Derivation | PASS | Read-only Reviewer leitete die Ringkette unabhängig her und berechnete Fixtures, Zeugen und QA-Erwartungen neu. |
| P04 | Fixed-Input Validation | PASS | Quelle, Block, Pin, Toolchain, Pakete, Records, Kontrollen, Historien und numerische Akzeptanzwerte sind hash-gebunden; Coordinator-QA recomputierte die aktuellen Artefakte. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine kommutative Ringidentität ohne empirisches Modell; keine Vorhersage oder Empirie behauptet. |
| P06 | No Post-hoc Adjustment | PASS | Fehlgeschlagene Läufe und Testkorrekturen bleiben versioniert; Zielquelle und Theoremtyp unverändert; aktuelle QA-Revision ist gepinnt. |
| P07 | Independent Verification | PASS im lokalen L0-Scope | Drei read-only Review-Turns plus zwei frische, byte-identische Coordinator-Läufe und 302/302 QA. Keine Nanoda-/externe Drittprüfung und keine reviewer-eigene Lean-/Browser-Ausführung behauptet. |
| P08 | Falsification First | PASS | Drei echte Lean-Gegenbeispiele nur zu veränderten Aussagen; Axiom-, `sorry`- und Mutationskontrollen schlugen wie vorgeschrieben an beziehungsweise fehl. |

## 5. Coordinator-QA und Grenzen

Aktuelle deklarationsspezifische Regression: `data/proof-atlas/qa/rh-energy-reduction-local-draft-04/report.json`, **302/302 Checks**, Seiten-SHA-256 `dc563c86e51970aefcd3d8a8bd7c6074c277363e2f355f3b88804a146675cd3f`, Report-SHA-256 `4145eb55e63c5c68d4c0021746ca8ace9e97dfb8f9ea1fcf3e773759f38ef084`. QA-Skript `d7dc6522e131c0a0123c0c2ad4a5c96ff246fb378ee87071ae497a28603afeb0`, Builder `1634e8bc5044027a6b5615dba7ddd47c904db6c935e55f81dd0a06a2c82da9cd`; Revisionsrecord `9c0bdc6de1edd888be472b90a7b8291a19db2b9aed04ab38dbcaaaad6a789578`.

Nach der ersten vollständigen lokalen Ingest-Registrierung wurde dieselbe Seite erneut in `data/proof-atlas/qa/rh-energy-reduction-registered-local/report.json` geprüft: **302/302**, byte-identischer Report mit SHA-256 `4145eb55e63c5c68d4c0021746ca8ace9e97dfb8f9ea1fcf3e773759f38ef084` und unverändertem Seiten-Hash. Damit bindet die finale lokale Kuration nicht nur einen Vor-Registrierungslauf.

Weitere lokale Coordinator-Prüfungen: **14/14 Builder** byte-identisch; **11/11** Portal-Shell-Unittests; **123 Tests, 9 skipped**; **39/39 Seiten** mit **1.087 Checks und 420 Links** in der vollständigen Shell-QA; Proofs-Bibliothek **210/210 Checks**, 43 Kurationsdatensätze auf 39 HTML-Seiten und 6.909/6.909 Zeilen. Die 43 Datensätze enthalten zu diesem Zeitpunkt den noch nicht vollständigen Energie-Datensatz; nur 42 Datensätze waren vor dieser Einheit vollständig.

Der Reviewer führte keine dieser Coordinator-Läufe aus. Diese Prüfungen ersetzen weder Nanoda noch eine externe Drittprüfung. Keine Herleitung von hprod/hdAP, keine Analysis-, RH-, M1/T09- oder SSZ-Aussage, keine öffentliche Erreichbarkeit und kein Abschluss anderer Kopien-IDs folgt daraus.

## 6. Lokaler Reviewstatus und offene Veröffentlichung

**VERIFIED_LOCAL_L0_FINAL_CANDIDATE.** Mathematik, direkte formale Abhängigkeiten, Axiombasis, Negativkontrollen, individuelle Erklärung/Herleitung/Visualisierung/Proof Player und native Portal-Shell sind für genau diese ID geprüft. Die öffentliche Bereitstellung und ihre funktionale Nachprüfung sind separate Coordinator-Schritte und werden nicht als reviewer-eigene Ausführung ausgegeben.

## 7. Öffentliche C1-/C2-Nachprüfung und registrierter Stand

Die öffentliche C1-Bereitstellung `4106437a575b7262c6875c026c074d06872941b9` (Pages-Lauf `51168657568`, `publishedAt=2026-12-22T21:01:05Z`) wurde vor der Registration byte-weise und mit **302/302 öffentlichen Pre-QA-Checks** verifiziert. Bericht: `data/proof-atlas/qa/rh-energy-reduction-public-c1-pre/report.json`, SHA-256 `946dcd7ada377a199a3a64e6bb9a05cf2d39d6d0936b9602a9a5f97fab5efb91`. Die fail-closed Erstregistration liegt in `registration.json` (SHA-256 `7755211de3ab09859e52188574be649b0f5c311e405bebb4cff9c19a07a96280`), die Deployment-Metadaten in `deployment.json` (SHA-256 `da1abeda734ebb2b5df76a2812a7041b49cd0d4da521e06f6d25b5e716f9d263`).

Die öffentliche C2-Bereitstellung `0763c14a0b623bf67e23d42cb6dbd6c2dc1c27ea` (Pages-Lauf `51169227813`, `publishedAt=2026-12-22T21:03:43Z`) wurde danach mit zwei unabhängigen deklarationsspezifischen Läufen jeweils **302/302** geprüft: `rh-energy-reduction-public-c2-post/report.json` und `rh-energy-reduction-public-c2-repeat/report.json`, beide SHA-256 `a670c971bcc8a141893918ee42dbf159fc290cbf51eaee803aabd9e7fddaa176`. Die vollständige öffentliche Shell besteht **39/39 Seiten mit 1.087 Checks und 420 Links** (`portal-shell-public-c2-energy/report.json`, SHA-256 `21cbd82227e3222efb071a54cd7afd96298d5ad78d895db9d428d66aff3f6b45`). Die öffentliche Bibliothek besteht **210/210 Checks** mit 43 Datensätzen auf 39 Seiten und 6.909/6.909 Zeilen (`proofs-library-public-c2-energy/report.json`, SHA-256 `2f95dafd01c93a193432862ebafa79913d8cdbba951cfe009bb21a0897a10f90`). Die Haupt-Proofs-Seite hat keine Konsolen-, Seiten- oder Response-Fehler. Der optionale Sample-Schritt enthält dieselben neun bereits in der Referenz-Baseline vorhandenen CSP-/Metric-Meldungen auf `theory.html`, `metric.html` und `evidence.html`; die Liste wird explizit gegen `proofs-library-public-c2-exp/report.json` verglichen und nicht versteckt. Ein erster Finalization-Lauf stoppte an einer zu strikten Assertion zu diesen Baseline-Meldungen, bevor Kuration oder Registration geschrieben wurden; `finalize-attempt-01.json` bleibt erhalten.

Der erste Atlas-Test war 8/9, weil er die volle ID zusätzlich im Body-Text verlangte; der Atlas führt sie stattdessen exakt im URL-Fragment und verlinkt die richtige Deklaration. Dieser Fehllauf bleibt unter `rh-energy-reduction-public-c2-atlas/report.json` (SHA-256 `aa7ceaacadc0d521c28abc66f04010948af5d8184bad9fb4e5b22bd824fcd1a7`) erhalten. Die korrigierte Fragment-/Namens-/Link-Assertion besteht **9/9** einschließlich Landung und Interaktion unter `rh-energy-reduction-public-c2-atlas-02/report.json` (SHA-256 `426819b7a2931cd217f77da0cc1f807d381f4f526037d1a05569939b055ed306`).

Vor den finalen Metadaten wurden öffentliche Seite, Kuration, Review, `queue-items.json` und `work-queue.json` byte-weise mit den lokalen C2-Bytes verglichen; alle fünf sind identisch (`rh-energy-reduction-public-c2-final/public-byte-verification.json`, SHA-256 `709f117882721056f2579a066a9cef66a5f070bc24c3378b01b86f2f8337dfca`). Die mathematische Seite bleibt durchgehend SHA-256 `dc563c86e51970aefcd3d8a8bd7c6074c277363e2f355f3b88804a146675cd3f`.

**VERIFIED_PUBLIC_14_OF_14_EXISTING_QUEUE_MODEL.** `publicEvidence` bindet weiterhin die tatsächlich geprüfte C1-Content-Revision; die C2-Post-/Repeat-, Shell-, Bibliotheks- und Atlas-Nachweise sind separate Metadaten und ändern keine Seitenbytes. Weitere Repeat-Evidenz wird in eigenen QA-Verzeichnissen versioniert, ohne diesen mathematischen Reviewstand rückwirkend umzudatieren. Keine Nanoda-Prüfung, externe Drittprüfung, hprod/hdAP-Herleitung, RH-/M1/T09-/SSZ-Lösung oder Vollabdeckung der 6.909 Deklarationen wird behauptet.
