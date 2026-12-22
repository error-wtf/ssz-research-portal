# Review — betarec_mem_icc-372d6da640

**Status: VERIFIED für den lokalen mathematischen L0-Scope und die Artefaktintegrität nach den unabhängigen Read-only-Turns 1–3. Turn 3 bestätigte die korrigierten Bytes mit 235/235 lokalen QA-Checks und keine offenen P0/P1/P2. Öffentliche Pre-/Post-QA, öffentliche Byte-Auslieferung, `publicEvidence` und 14/14 sind weiterhin nicht erfolgt und werden nicht vorweggenommen.**

Stand: 2026-12-22, nach Review Turn 3 und dem angekündigten finalen Status-/Scope-/Hash-Update. Compile-, Browser- und Git-Ausführung bleiben Coordinator-Evidenz; der Reviewer `betarec-icc-review` arbeitete strikt lesend und führte kein Lean, keinen Browser und keine Git-Objektausführung aus.

## 1. Formaler und mathematischer Prüfungsstand

- Ziel: `SSZ.V26.Freq.betaRec_mem_Icc`, `betaRec R ∈ Set.Icc (-1 : ℝ) 1`, Quelle `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean` Zeilen 76–77 bei beweise HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`, Quell-SHA `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
- Beweis: genau `Set.Ioo_subset_Icc_self (betaRec_mem_Ioo R)`. Turn 1 und Turn 2 bestätigten Ioo/Icc, die einzeilige Inklusion, keine Endpunkterreichung, die Totaldivision-Abgrenzung und das Fehlen physikalischer oder empirischer Aussagen.
- Pin SHA `49d0a1ccfdb5590a4787d7ae7a09ef8000509fb0aabbb4a65522c00555f4ac1f`: exakter Typ, 13 typeDeps/11 proofDeps, nur `Classical.choice`/`Quot.sound`/`propext`; direkt `Set.Ioo_subset_Icc_self`, `betaRec_mem_Ioo` und `betaRec`, keine Selbstreferenz oder direkte `ratio_eq`/`artanh_betaRec`-Abhängigkeit.
- Fixed Inputs `75ef252c4e945e723ce036d9eba6b09cbd18e35d424aee3137a7fd4c2fdac8a5`; zwei Ziel-Reports `0715c1f6f32ab2e79fc45b6460a2d1d7892b1e7300eb1996fef54f4e71be9cca`; 22 Negativkontrollen, Report `4cfaaffc0bfb20c202497389a67972dbbc48a0fd2105123506c48a1a817d7e9a`.
- Zielblock in e033990/2dc7467/HEAD: 110 Bytes, SHA `c8adc845ea9f5e26b7b4db196619478f4ae6ead8b93d08e62ef29a78f30489e2`. Nur dieser Block ist über alle drei Fassungen byte-identisch; die Gesamtdatei e033990 ist anders.

## 2. Raw-Log-Befund F1: Turn-1-Fehlalarm und Turn-2-Rücknahme

Turn 1 meldete zunächst einen P1-Hash-Mismatch. Turn 2 identifizierte die Ursache eindeutig: Ein einziger ungepager `read_file`-Aufruf lieferte nur ein Präfix von 58.417 Bytes mit 43 Records und ohne END-Marker; der Reviewer hatte diese gekappte Ausgabe gehasht und `was_truncated` nicht beachtet. Das war ein Lesefehler, kein Artefaktdefekt.

In Turn 2 rekonstruierte der Reviewer beide Logs und die ratio_eq-Basisdatei verlustfrei aus 17 Zeilen-Chunks. Für jede Datei bestätigte er unabhängig:

- 248.140 Bytes, 164 Zeilen, 162 JSON-Records;
- `KERNEL_EXPORT_BEGIN` und `KERNEL_EXPORT_END 162`;
- SHA-256 `dc8583ef28a3e417b3b8137acfe87df977832c6ed99fcbdd07e80f52d5457729`;
- genau ein Zielrecord, deep-JSON-gleich dem Pin;
- run1, run2 und Fixed-Input-Basis byte-identisch.

Damit stimmen Raw-Logs, beide Reports (`artifactSha256.kernelExportLog` und `recordCount`), Receipt und `fixedExpectationBasis` überein. **F1 ist zurückgezogen; es gibt keine offenen P0/P1.** Der Coordinator bestätigte dieselben Bytes zusätzlich direkt mit `sha256sum`, `wc` und JSON-Parsing.

## 3. Korrekturen nach Turn 2 und aktuelle Pins

### F2/P2 — direkte Raw-Log-QA

Das QA-Skript vergleicht jetzt zusätzlich die vollständigen versionierten Logs mit beiden Reports, dem Receipt und der Fixed-Input-Basis: Framing, 162 Records, tatsächlicher SHA-256, Recordcount/END-Marker und direkter Zielrecord-Vergleich mit dem Pin. QA-Skript-SHA `8bb339e35003ccc9af6f8b4370a74a68b68c561efeff99b518d0d7a2e68684e0`. Der neue tatsächliche lokale Lauf erreichte **235/235 PASS**, Report `data/proof-atlas/qa/v26-freq-betarec-mem-icc-local-pending-delta/report.json`, SHA `88c58f4851f8df4799edb40ee00a3db171d0be9c3475815fa6f7a51903c34499`, Seiten-Hash `5aa9e47c…`, keine Konsolen-, Seiten- oder Response-Fehler. Turn 3 verifizierte die fünf neuen Raw-Log-Checks und den Report unabhängig. Der alte Lauf mit 229/229, Report `0fcc7440f01469e6a4bf5a467655e6a47d5bbb2605a6bbf7d44e65e95a23ba6a`, bleibt erhalten und wird nicht als Prüfung der neuen Bytes ausgegeben.

### F4/P2 — Historie eindeutig gescoped

`history-verification.json` trennt jetzt `targetBlockByteIdenticalToE033990`/`allTargetBlocksByteIdentical` von `sourceFileByteIdenticalToE033990`/`allSourceFilesByteIdentical`. Letzterer ist ausdrücklich `false`; die Pro-Revisionswerte sind `[true, false, false]`.

Dadurch ergibt sich eine dokumentierte Pin-Kaskade:

- Historie alt `41dc7daa5bd9f7a8a7f765aea05b9659635f2294db2ed513fd77cba2630bb938` → neu `4678deb2a20e71eb0354da39f97fdba923e829530ab1e84705a50f123b4bc2fe`.
- Receipt alt `bb1956b345d849aa621137b476c9ae0de0a4a44a58055744014c8399e4855a9d` → neu `2b696e912330546af5cc720ebf64646ca5da24b454bf620357e67343e47463f6`.
- Builder alt `3de49ea4d4d946f79356fb6c559526361ca43bc51b02c4355ee51ed0d093dcbc` → neu `bb516439530a495a3c7a7772db079b5ac12f3bc7dbe89894d777605f17e0a17a`.
- Seite alt `66e77506c7ad0794d3c39bf73ad3321ca458eecc9653233f803d2c8da88ce12e` → neu `5aa9e47cbbb588e12b8e8d129b1dcacf1b5b126f03e9f4a0fec78ea62248da77`, weiterhin 48.567 Bytes. Ein Diff gegen die archivierte Seite zeigt ausschließlich die eine Zeile mit den zwei aktualisierten Hashes; Mathematik, Quelle und Interaktionen sind unverändert.

Die alten Review-, Kurations-, Seiten-, Builder-, QA-, Historien- und Receipt-Bytes sind unter `data/proof-atlas/evidence/v26_freq_betarec_mem_icc_b64ceaa0_0bf3722/superseded-pre-review/` mit Manifest SHA `8c07efab0f7c041eea7c947a5f097de930c1657f18645c2571ae4ee1046ae9fc` aufbewahrt.

### F3/P2, F5 und F6/P3

- F3: Mit diesem finalen Status-Update geschlossen. `review` und `integrityAudit` sind auf `verified` gesetzt, `openFindings=[]`; `derivationVerified=true` gilt nur für den unten begrenzten lokalen L0-Scope. `publicEvidence=null`, öffentliche QA und 14/14 bleiben offen.
- F5: Der falsche Quellenpfad lag nur im ersten Coordinator-Reviewauftrag. Maßgeblich und in allen Artefakten konsistent ist `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean`.
- F6: Auf der Seite ist `u=fPlus/fMinus`, also `β=(u−1)/(u+1)`. Der Parameter von `ofRatio` ist eine andere Konvention (`fPlus=f0*u`, daher Verhältnis `u²`); er wird nicht mit dem Seiten-u gleichgesetzt.

## 4. Turn-3-Delta-Freigabe

Turn 3 bewertete den eingefrorenen Pending-Eingangsstand mit **verified**, 0× P0, 0× P1 und 0× offene P2. Er rechnete den Delta-Report `88c58f48…` mit 235/235, die neuen Raw-Log-Checks, Historie `4678deb2…`, Receipt `2b696e91…`, Pending-Kuration `26817824…`, Review `78087e12…` und Goldset `e69bd08e…` unabhängig nach. Der Seiten-Diff gegen das Archiv besteht aus genau einer Zeile mit den zwei aktualisierten Hashes; Mathematik und Interaktionen änderten sich nicht.

Der exakte Review-Eingangsstand ist unter `data/proof-atlas/evidence/v26_freq_betarec_mem_icc_b64ceaa0_0bf3722/delta-review-input/` archiviert, Manifest SHA `a0cdb369aca69fc0ef7598fe3103e420059c6d490cc6010304cc8cae35267701`. Das folgende finale Dokument ändert nur den angekündigten Status, Scope und abhängige Review-/Goldset-/Kurations-Hashes. Seite `5aa9e47c…`, Builder `bb516439…`, QA `8bb339e3…`, Historie, Receipt und sämtliche formalen Laufevidenzen bleiben byte-identisch. Screenshot-PNGs bleiben wie Olean-Hashes, Git-Herkunft und Queue-Volltext Coordinator-Evidenz.

## 5. Acht Prinzipien im finalen lokalen Stand

| ID | Prinzip | Status | Begründung und verbleibende Maßnahme |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Reine Mengen-/Intervallmathematik ohne Beobachtungsdaten; Slider und manuelle Tests veranschaulichen nur. |
| P02 | Anti-Circularity | PASS | Reviewer bestätigte Pin und direkte Abhängigkeiten ohne Selbstreferenz. |
| P03 | Independent Derivation | PASS | Reviewer rechnete Inklusion, β-Formel, acht Presets, Endpunkte, Gegenbeispiele und Totaldivision unabhängig nach; u-Konvention ist explizit getrennt. |
| P04 | Fixed-Input Validation | PASS | Fixed Inputs blieben unverändert; Turn 2 verifizierte die vollständige Basisdatei und Raw-Log-Kette nach chunkweiser Rekonstruktion. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine Mathematik; keine empirische Vorhersage oder physikalische Bestätigung. |
| P06 | No Post-hoc Adjustment | PASS | F1-Fehlalarm, F2/F4-Korrekturen, alte/neue Hashes und superseded Bytes sind dokumentiert; Zielquelle, Fixed Inputs, Pin und offizielle Läufe blieben unverändert. |
| P07 | Independent Verification | PASS für den lokalen L0-Scope | Turn 1–3 bestätigten Mathematik, vollständige Raw-Log-Kette und Artefakte; Turn 3 verifizierte die korrigierten Pins und den tatsächlichen lokalen Lauf 235/235 ohne offene P0/P1/P2. Öffentliche QA bleibt ein separater Veröffentlichungsschritt. |
| P08 | Falsification First | PASS | 22 echte Negativkontrollen und der dokumentiert zurückgenommene Lese-Fehlalarm bleiben sichtbar; keine Abweichung wird versteckt. |

Das maschinenlesbare Goldset enthält dieselben acht Zeilen mit P07 jetzt PASS und P05 begründet not-applicable. Die lokale Freigabe stützt sich auf den tatsächlichen Report `88c58f48…` und die Turn-3-Rückmeldung; die finalen Review-/Goldset-/Kurations-Hashes sind nach diesem Status-Update neu berechnet. Als nächste Schritte folgen Ingest auf 13/14, Validatoren und lokale Pre-QA. `publicEvidence=null` bleibt bis zum tatsächlichen öffentlichen Hash- und Interaktionsnachweis bestehen.

## 6. Grenzen

Der Scope bleibt auf die deklarationsbezogene Inklusion in Zeilen 76–77 am genannten HEAD, die Seite, ihre Beispiele und die gepinnten Artefakte beschränkt. Ausgeschlossen sind Uhrenselektion, Messanordnung, Empirie, allgemeine Hypothesenunabhängigkeit, Endpunkterreichung, Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build und allgemeine Versionsunabhängigkeit. Olean-Hashes, Git-Objekt-Herkunft, `workingTreeClean` und der vollständige Queue-Inhalt bleiben Coordinator-Evidenz. Öffentliche Pre-/Post-QA, `publicEvidence` und 14/14 sind weiterhin offen.
