# Review `neg_one_lt_betarec-cc139fe721` — `SSZ.V26.Freq.neg_one_lt_betaRec`

Stand: 2026-12-22T13:24:40.807304+00:00. Quellen-HEAD `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.

## 1. Gegenstand und unabhängige Herleitung

```lean
theorem neg_one_lt_betaRec : -1 < betaRec R := by
  unfold betaRec
  rw [lt_div_iff₀ (fSum_pos R)]
  linarith [R.hfPlus]
```

Quelle `DynamicReciprocalFrequencyReconstruction.lean:68–71`, SHA-256
`b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
Mit a=f₊, b=f₋ und s=a+b>0 formt `lt_div_iff₀ (fSum_pos R)` das Ziel
`-1 < (a-b)/s` in `-s < a-b` um. Das ist äquivalent zu `0 < 2a` und wird von
`linarith [R.hfPlus]` geschlossen. Für u=a/b>0 gilt unabhängig nachgerechnet
`β=(u-1)/(u+1)` und `β+1=2a/(a+b)=2u/(u+1)>0`.

Exakt bestätigt: u=4 → 3/5, 8/5; u=2 → 1/3, 4/3; u=1 → 0, 1; u=1/4 → −3/5, 2/5;
u=16 → 15/17, 32/17; u=256 → 255/257, 512/257; u=1/256 → −255/257, 2/257.
Für u→0⁺ nähert β sich −1 von oben, ohne die offene Grenze zu erreichen.
(-1,2) und (1,-2) ergeben β=-3 außerhalb der Struktur; (1,-1) ist wegen Leans
totalisierter Division nur eine Degeneration und kein Hypothesenunabhängigkeitsbeweis.

Der Pin hat 10 typeDeps/162 proofDeps. Enthalten sind `betaRec`, `lt_div_iff₀`,
`fSum_pos` und `RecipDoppler.hfPlus`; nicht direkt `hfMinus`, `hf0`, `hprod`,
`betaRec_lt_one` und `betaRec_mem_Ioo`. hfMinus wirkt transitiv über `fSum_pos`;
keine Zirkularität.

## 2. Formale Evidenz

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit Warning-as-Error,
  Exit 0 und `ENDE 0`; kein Gesamt-Repository-Build.
- Pin `ssz_v26_freq_neg_one_lt_betarec.jsonl`, SHA-256
  `adb7e4b977643f5a998f94053d56644eab91203a18166c66e7aaa0e973522654`:
  genau ein Record, Typ `∀ (R : SSZ.V26.Freq.RecipDoppler), Real.instLT.lt (-1)
  (SSZ.V26.Freq.betaRec R)`, 10/162 Deps, genau Classical.choice/Quot.sound/propext.
- Fixed Inputs SHA-256 `8618ee8d03d56a8dcbe42c28cc768f8521fe7eee2132b670ebc2f8dc52bac2f3`;
  kompletter Vier-Zeilen-Block, Toolchain/Pakete, Exporter, Whitelist und counts 10/162
  sind fail-closed fixiert.
- Zwei offizielle Läufe: sechs Artefakte byte-identisch, ok/recordEqualsPin/noSorryAx=true,
  Exit 0/0/0, Olean-Hashes laut Reports identisch, Probe 41/41 target-first ohne sorryAx.
  Reproduktion SHA-256 `ef199e53206d341f6c564b9b8dbb159e4c58aa7dcbffe866a2d65d2657cf3581`.
  Pin aus preliminärem --allow-missing-pin-Lauf außerhalb des Evidence-Baums (keine Evidenz).
- Receipt SHA-256 `4d23cb829d64f1e7333097e6d3ef32c050bfcaf01e2613c17c6844a2ea77e751`.
- Historie per Coordinator-git-show: Zeilen 68–71 in e033990/2dc7467/HEAD byte-identisch,
  123 Bytes, Block `63f24cac675981d666450fbc51ae10c1e3c3838ffc31f7b1c6a54849573bb714`;
  Evidence SHA-256 `ce98a447ce1308ad97348f55c5f526e9ec31bf1965d41bfe2a13877d1d0c7340`.
  Keine allgemeine Versionsunabhängigkeit.

## 3. Seite und QA-Design

Seite `proofs/ssz-v26-freq-neg-one-lt-betarec.html`, SHA-256
`3340f36d09e56d79af74d0e30d4910cd4d6d61c5cdc002abd853a3edd01f650b`;
Builder `5671a54a74704618ad0ec075c1c7c6a0ec9141f5d87d990fbc4d0dfab1d6b8a5`;
QA-Skript `d2f97d554d49822653466c2774318477207cf8873703e23293033fa8c06490e6`.
Eigene untere Abstandsvisualisierung β+1, offener Endpunkt −1, u/f₀-Slider,
sieben exakte Beispiele, untere Gegenbeispiele, 3-Schritt-Player entlang
unfold/rw/linarith, byte-exakte Quelle, vollständige Deps, Historie und English version.
Node-Syntaxcheck und Chromium-Smoke für u=4, 1/4 und 1/256 sowie beide Abstandsformeln
und Player sind grün. Das QA-Skript prüft unabhängig Fraction-Mathematik, Pin/Reproduktion,
Historie, pre/post-Curation, HTTP-Bytes und echte Browser-Interaktion.

## 4. Unabhängiger Read-only-Review — Ist-Befund und Auflagen

Reviewer `v26-neg-one-lt-betarec-reviewer` (Explore, read-only, eigene pure-TS-SHA-256
gegen Testvektor "abc", kein Lean-Replay/Git/externe Drittprüfung).

**Turn 1:** R1 Mathematik PASS, R2 formale Evidenz PASS, R3 Seite PASS, R4 Integrität PASS,
R5 QA-Design PASS aber Lauf fehlt, R6 Historie PASS mit Evidenzgrenze.
**Keine P0/P1; Empfehlung FREIGABE mit drei Prozessauflagen.** Der Reviewer bestätigte
alle sieben Beispiele, JS exactBeta einschließlich u<1, Pin/Deps, sechs Run-Artefakte,
Probe, eingebettete Quelle und aktuelle HTML-/Builder-/QA-Hashes selbst. Lean-Prozess-Exit-Codes,
Olean-Hashes, Alt-Revisionen und Queue-Direktblick bleiben Coordinator-Evidenz.

| Auflage | Status in dieser Version | Schließung |
|---|---|---|
| P2-1: Review-Links zunächst tot | **durch diese Datei und das Goldset geschlossen** | Review-MD und CSV sind vorhanden; HTTP-Prüfung folgt im QA-Lauf. |
| P2-2: Curation fehlt | **lokal geschlossen** | Curation+Ingest bestätigt 13/14 mit ausschließlich `publicly_reachable=false`. |
| P2-3: QA-Lauf fehlt | **lokal geschlossen; öffentliche Wiederholung ausstehend** | Versionierte lokale pre-QA **134/134 PASS**, Report `data/proof-atlas/qa/v26-freq-neg-one-lt-betarec-local/report.json`, SHA-256 `e3b396d6bfd6219f28b89e68160d29f172fd0282c610ee00758227a8c99c89b3`. |

Der Turn-1-Ist-Befund bleibt historisch dokumentiert. **Coordinator-Nachtrag:** Nach
Curation+Ingest lief die End-to-end-QA auf dem systemzugewiesenen Port 42643 mit 134/134
Checks grün, einschließlich HTTP-Bytes, Review-Links, Browser-Interaktion und Mobile;
der Server wurde danach gestoppt. Damit sind P2-2 und P2-3 lokal geschlossen und R5 lokal
PASS. Keine Veröffentlichung erfolgt vor den öffentlichen pre/post-Browser-Nachweisen.

**Unabhängiger Follow-up (Turn 2):** Der Reviewer bestätigte P2-1 sowie P2-2/P2-3 lokal
als geschlossen und keine neuen P0/P1. Er fand zusätzlich P2-4: Das aus der Vorlage
übernommene Feld `historyEvidence.sha256` enthielt noch den Vorgänger-Hash `ee6bae8c…`.
Das Feld wurde vor C1 auf den eigenständig bestätigten Wert
`ce98a447ce1308ad97348f55c5f526e9ec31bf1965d41bfe2a13877d1d0c7340` korrigiert;
`reviewArtifacts.historyVerification.sha256`, Review-MD und content-hashes waren bereits
korrekt. Die History-Datei und ihr Block-Hash blieben unverändert. Damit ist auch P2-4
geschlossen; die öffentliche QA bleibt ausstehend.

## 5. Schema-2-Integritätsaudit und Scope

Goldset `data/proof-atlas/review/v26-freq-neg-one-lt-betarec-principles.csv`,
SHA-256 `fde8080f4393dc13b6bfab10a7f63104a00222962c918d655ffece79a6378a78`: P01–P08, sieben PASS und P05 JUDGMENT/not-applicable für reine
Mathematik. Keine P0/P1. Verifiziert sind genau -1 < betaRec R und seine Herleitung,
Beispiele/Gegenbeispiele, deklarationsbezogene Kernel-/Axiom-Fakten am HEAD 0bf3722,
Zwei-Lauf-Reproduktion und die drei koordinator-seitig geprüften Historienfassungen.
Nicht behauptet: Uhrenselektion, Messanordnung, Empirie, allgemeine Hypothesenunabhängigkeit,
obere Schranke als Mitbeweis, Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build
oder allgemeine Versionsunabhängigkeit.
