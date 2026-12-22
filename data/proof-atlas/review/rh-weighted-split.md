# Review `weighted_split-59b5a4963b` — lokaler L0-Endkandidat

Stand: 2026-12-22, vor öffentlicher Bereitstellung.

Reviewer: `weighted-split-math-review` (Explore, strikt read-only), drei mathematische/artefaktbezogene Turns plus Coordinator-Nachprüfungen. Der Reviewer führte kein Lean, Git, Chromium oder Netzwerk aus; offizielle Läufe und Browser-QA sind Coordinator-Evidenz und keine externe Drittprüfung.

Gegenstand: genau eine Deklaration, `weighted_split` in `eigen/riemann/lean-bridge/EnergyReduction.lean:34–38`, beweise-HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.

## 1. Unabhängiges mathematisches Ergebnis

Turn 1 leitete die Aussage unabhängig her. Mit \(A=S_\Phi(w')^2\) und \(B=2w^2\) folgt aus \(S_\Phi\ge0\) und \((w')^2\ge0\) zunächst \(A\ge0\); aus \(2>0\) und \(w^2\ge0\) folgt \(B\ge0\). Aus \(A+B=0\) ergeben sich \(A=-B\le0\) und \(B=-A\le0\), zusammen mit den Nichtnegativitäten also \(A=0\) und \(B=0\). Eine zusätzliche rationale Gitterprüfung fand in zwölf anwendbaren Fällen keine Verletzung.

Die Zuordnung zum Formalbeweis ist exakt: `h1` und `h2` verwenden `positivity`; `refine ⟨?_, ?_⟩` spaltet die Konjunktion; `linarith` schließt beide Teilziele. Die vier Schritte auf der Seite sind didaktische Erklärungen dieser tatsächlichen Zeilen, keine erfundenen InfoTree-Zwischenziele.

Turn 2 bestätigte die Korrektur nicht endlicher/leerer Eingaben und alle sechs exakten Fixtures erneut. Turn 3 bestätigte die finale Anfangsbelegung \(S_\Phi=2,w'=w=0\), die unveränderte Mathematik und die aktuellen QA-Hashes. Abschlussurteil Turn 3: **VALID**, keine P0/P1-Befunde; zwei nicht blockierende P2-Beobachtungen wurden anschließend wie in §3 dokumentiert bearbeitet.

## 2. Geprüfte Primärartefakte und formale Evidenz

- Quelldatei: 1.816 Bytes, SHA-256 `eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333`.
- Theoremblock Zeilen 34–38: 271 Bytes, SHA-256 `bc38d49f6a7062789d1951bd2136e02465aff973d4b1fb6764e634c9f5cd11bc`.
- Separater Pin: `data/proof-atlas/kernel-exports/weighted_split.jsonl`, SHA-256 `2a00d65cb3c2d9090e53eeafec8ad67c4e77aa76a964bafc5f0efd2c35466f81`.
- Record: `weighted_split`, Modul `EnergyReduction`, 25 typeDeps/150 proofDeps, genau `Classical.choice`, `Quot.sound`, `propext`; kein `sorryAx` und keine Self-/Sibling-/RH-/Exp-/Log-/Deriv-proofDep.
- Fixed Inputs `c46a5d10fb032cd07140ccb73e8278a2f78aede55286ed03fcf262ab9bb49682` vor den offiziellen Läufen eingefroren. Der Preliminary-Lauf diente nur der Erwartungsbildung/Pin-Erstellung und ist keine offizielle Evidenz.
- Zwei offizielle frische Coordinator-Prozesse: Compile, Kernel-Export `trustLevel 0` und target-first Axiomprobe jeweils Exit 0. Sechs Textartefakte und Ziel-`olean` sind byte-identisch; beide Records sind deep-gleich mit dem Pin. Report jeweils `c6f9a402a556996243a276e962c4af298e5319a148dc0091677e7a94cb238478`, gemeinsamer `olean`-Hash `28e23428465b9cb83eec6838008745a370a9e4bd7d9e10001058d6eae4a55ec2`.
- Zwei offizielle Negativkontrollläufe der Revision 2: drei kompilierte Gegenbeispiele zu ausdrücklich veränderten Aussagen, sichtbares und abgelehntes injiziertes Axiom, striktes Ablehnen von `sorry` und des Originalbeweises bei umgekehrter `hS`-Richtung. Report jeweils `3ab976cd71340efbef34146187d473eff49b78327052c4d33f0c5e8ecebe4331`; Kontroll-Inputs `1a10dd4f580eddbe41e9cfef6b44732d2607bd02e81a3d5d9e767b67b97b7cf2`.
- Evidence-Summary `7578105540ffc81dd79be0a5cdacaa200ef971ce5325dde81f4619e08676e23c`; Historiennachweis `461b9dff523ca41261991c6608e5b728ea51b41b3e18599c99f95105887c5961` mit drei byte-identischen Snapshots und Theoremblöcken.
- Der HEAD-Scan fand keinen formalen Import oder Theorem-Consumer außerhalb der `EnergyReduction.lean`-Dateien. Vier `LyapunovEntries.lean`-Fassungen erwähnen die Datei nur kommentarisch. Die Suche ist auf getrackte Lean-Dateien bei HEAD begrenzt.

**Keine Nanoda-Prüfung, kein Gesamt-Repository-Build, keine externe Drittprüfung und kein Lean-InfoTree-Export werden behauptet.** Diese Ebenen bleiben in den maschinenlesbaren Nachweisen ausdrücklich `NOT_RUN` beziehungsweise nicht beansprucht.

### Bestehendes globales Ingest-Matching

Der vorhandene Ingest ordnet Kernelrecords global über den Namen zu. Bei drei byte-identischen `EnergyReduction.lean`-Kopien setzt er deshalb nur die formalen Felder `type_verified`, `deps_checked`, `axioms_checked` und `kernel_receipt`. Das ist kein neuer separater Replay pro Kopie. Erklärung, Herleitung, Player, Visualisierung, Detailseite, Public Evidence und `complete` werden nicht übertragen. Diese Einheit beansprucht ausschließlich `weighted_split-59b5a4963b`; `weighted_split-4b551a5d14` und `weighted_split-6376931dc0` bleiben separate offene Kurationsverpflichtungen.

## 3. Reviewbefunde, Fehlversuche und Reaktionen

| ID | Befund | Reaktion / Status |
|---|---|---|
| P2-1 | Turn 3: Die Formulierung, jeder Slider habe am Anfangszustand sichtbare Wirkung, wäre zu weit gefasst. In jedem anwendbaren Zustand erzwingen die Hypothesen \(w=0\) und \(S_\Phi=0\) oder \(w'=0\); daher können nicht alle drei Regler gleichzeitig Immediate-First-Order-Effekte haben. | Revisionsdatensatz auf die tatsächlich von der generischen Shell getesteten ersten beiden Parameter-Slider präzisiert; die inhärente Grenze ist dort ausdrücklich dokumentiert. Keine Seitenmathematik geändert. Closed als Dokumentationspräzisierung. |
| P2-2 | Turn 3: Der globale Builder-Report enthielt noch den Hash der vorherigen Präsentationsrevision. | `qa_portal_builders.py` nach der Anfangszustandsänderung erneut ausgeführt: 15/15 byte-identisch, Report `4d5ed2f9f8b492250c6eac66b54018b5539a472648be14bd318bc7a9fb1c6622`, gewichteter Seiten-Eintrag aktuell `8943c11f16b8791d09f066da808c0ed5df0a22a3227bc40ca6abaad68b57a52f`. Closed. |
| P3-1 | Erster Preliminary-Lauf scheiterte an einer zu groben Suchzeichenkette für den elaborierten Typ. | Fehllauf unter `preliminary-pin-creation` erhalten; erfolgreiche Erwartungsbildung erst danach, offizielle Läufe unverändert separat. Closed. |
| P3-2 | Ein vermeintlicher offizieller Lauf startete vor abgeschlossenem Freeze; die erwartete proofDep-Zahl wurde von 149 auf die beobachteten 150 korrigiert. | Verzeichnis `failed-run1-input-not-frozen` erhalten und ausdrücklich nicht als offizielle Evidenz gezählt. Erst danach Freeze und zwei offizielle Läufe. Closed. |
| P3-3 | Die Kontrollmutation `2→3` nur in `hcoef` kompilierte weiterhin und ist mathematisch weiterhin beweisbar. | Verworfener Kontrolllauf erhalten; Revision 2 ersetzt nur diese Kontrolle durch umgekehrte `hS`-Richtung. Zielquelle, Pin und offizielle Ziel-Läufe blieben unverändert. Closed. |
| P3-4 | Der erste Evidence-Summary-Lauf scheiterte am fehlenden `history/`-Verzeichnis. | `finalize-attempt-01.json` erhalten; explizites Anlegen des Verzeichnisses, danach fail-closed Summary. Closed. |
| P3-5 | Leere Zahleneingaben konnten durch `Number("")=0` fälschlich als erfüllte Hypothesen erscheinen. | Parsing auf leere Eingabe `NaN` korrigiert; Turn 2 und 230/230-QA inklusive leerer/nicht endlicher Eingaben und fehlender Balken bestätigen die Korrektur. Closed. |
| P3-6 | Globale Shell-QA zunächst 39/40: Bei initial `SΦ=0` änderte der `w'`-Slider mathematisch korrekt keine Ausgabe. | Anfangszustand auf `SΦ=2,w'=w=0` geändert; Nullfall bleibt Preset. Erneute Shell-QA 40/40. Alter Report `02c9be35186313191bc64d1d0c85c3d3ed7173ba78682f09f1703d9d6453c283` bleibt erhalten. Closed. |

Die Upstream-Dokumentationsbeobachtung zu `2β·|w|²` im Kommentar gegenüber dem formalen Koeffizienten 2 bleibt als Beobachtung am unveränderten Quellstand sichtbar. In dieser begrenzten Einheit wurde keine Quellkorrektur vorgenommen und keine stille Angleichung behauptet.

## 4. Acht Prinzipien — finaler lokaler L0-Scope

Das maschinenlesbare Goldset liegt in `data/proof-atlas/review/rh-weighted-split-principles.csv`.

| ID | Prinzip | Urteil | Begründung |
|---|---|---|---|
| P01 | Zero Fitting | PASS | Exakte, vorab assertierte `Fraction`-Fixtures; freie Regler sind Veranschaulichung, keine Optimierung an Beobachtungsdaten. |
| P02 | Anti-Circularity | PASS | Pin ohne Self-/Sibling-/RH-/Exp-/Log-/Deriv-Abhängigkeit; `hS`/`hcoef` bleiben ausdrückliche, nicht hergeleitete Voraussetzungen. |
| P03 | Independent Derivation | PASS | Read-only Reviewer leitete die Ordnungsargumentation unabhängig her und berechnete Fixtures, Zeugen und Hashes neu. |
| P04 | Fixed-Input Validation | PASS | Quelle, Block, Pin, Toolchain, Pakete, Records, Kontrollen, Historien und numerische Akzeptanzwerte sind hash-gebunden; Präsentationsrevisionen sind separat gepinnt. |
| P05 | Predictive Validation | JUDGMENT / not-applicable | Reine formale Ordnungsaussage ohne empirisches Modell; keine Vorhersage oder Empirie behauptet. |
| P06 | No Post-hoc Adjustment | PASS | Fehlgeschlagene Preliminary-/Freeze-/Kontroll-/QA-Läufe bleiben versioniert; Zielquelle und Theoremtyp unverändert; jede Präsentationsrevision hat neue Hashes. |
| P07 | Independent Verification | PASS ausschließlich LOCAL_L0 | Zwei frische byte-identische Coordinator-Läufe, unabhängige read-only Review-Turns und Coordinator-QA sind getrennt bezeichnet. Nanoda, externe Drittprüfung und Gesamt-Repository-Build sind `NOT_RUN`; ein Upgrade über L0 erfordert neue Evidenz. |
| P08 | Falsification First | PASS | Drei echte Lean-Gegenbeispiele nur zu veränderten Aussagen; Axiom-, `sorry`- und Beweisablehnungskontrollen; verworfene Kontrollen und QA-Fehlversuche bleiben sichtbar. |

Turn 3 prüfte P07 ausdrücklich gegen `docs/SCIENTIFIC_INTEGRITY.md` §2 und `scripts/proof_queue_evidence.py`: Offene P0/P1 blockieren; L2 allein genügt nicht; Nanoda/externe Prüfung wird für einen ausdrücklich begrenzten lokalen L0-Status nicht verlangt. Das hier beanspruchte `verified` bedeutet daher ausschließlich **VERIFIED_LOCAL_L0**, niemals externe Zertifizierung.

## 5. Coordinator-QA und Grenzen

Aktuelle Seite `proofs/rh-weighted-split.html`: 37.812 Bytes, SHA-256 `8943c11f16b8791d09f066da808c0ed5df0a22a3227bc40ca6abaad68b57a52f`; Builder `00e2847603d5c8ee75693491f8556fd15aa95f9f07786731a8ffb38e3a17cd0d`; QA-Skript `6a425d50289c9432942e8d7afb7e843ab072065280d6d0bfc176aff8605d1e2b`.

- Deklarations-QA vor und nach vorläufigem Ingest jeweils **230/230**, byte-identischer Report `cc98ceb749b831e8a5e674100ef23351eb4702ac614b913db856fed6c8149745`: `rh-weighted-split-local-draft-02/report.json` und `rh-weighted-split-registered-local/report.json`.
- Native Shell **40/40 Seiten, 1.116 Checks, 426 Links, 0 failedLinks**, Report `11b2c1ef7445894efae7fa6fc12fc6479dc280684d7be8b0bc649f3720d3a4e7`.
- Builder **15/15 byte-identisch**, Report `4d5ed2f9f8b492250c6eac66b54018b5539a472648be14bd318bc7a9fb1c6622`; die 37-Seiten-/12-Builder-Baseline bleibt durch eine dritte explizite Addition ergänzt.
- Unittests **123, 9 skipped, OK**.
- Lokaler Atlas-Deep-Link **9/9**, Report `25c13597cc9a8a220bde261fd2aca616f836fceec29b0488efd33334891ed682`.
- Lokale Proofs-Bibliothek **210/210**, 44 Datensätze auf 40 HTML-Seiten, 70/70 Paginierungsseiten und 6.909/6.909 Zeilen, Report `9fc66475d96bcbd5ece261d72a08e57529e156b0b5a56652abafc86665fa7651`.
- Revisionsrecord `175acc82188c310520dfdb5ed4d887325548ad844440ae4393f2494ce5c7e8e5` mit aktuellen und überholten Hashes sowie den P2-Reaktionen.

Die neun Bestands-`samplePageErrors` auf `theory.html`/`metric.html`/`evidence.html` sind byte-identisch mit der preserved Referenz-Baseline und bleiben **offener Wartungsbedarf**. Sie werden nicht versteckt und nicht als behoben ausgegeben.

Der Reviewer führte keine dieser Coordinator-Läufe aus. Keine Herleitung von `hS`/`hcoef`, keine Analysis-, RH-, M1/T09- oder SSZ-Aussage, keine öffentliche Erreichbarkeit und kein Abschluss anderer Kopien-IDs folgt daraus. Das Theorem konkludiert nur \(A=0\land B=0\), nicht direkt \(w=0\).

## 6. Lokaler Reviewstatus und offene Veröffentlichung

**VALID / VERIFIED_LOCAL_L0_FINAL_CANDIDATE**, vorbehaltlich der finalen maschinenlesbaren Hashbindung und Validatoren. Mathematik, direkte formale Abhängigkeiten, Axiombasis, Negativkontrollen, individuelle Erklärung/Herleitung/Visualisierung/Proof Player und native Portal-Shell sind für genau diese ID im genannten L0-Scope geprüft. Öffentliche Bereitstellung und funktionale Nachprüfung sind separate Coordinator-Schritte; `publicEvidence` bleibt bis dahin `null`.
