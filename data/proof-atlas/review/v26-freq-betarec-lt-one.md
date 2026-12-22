# Review `betarec_lt_one-02888e5f9e` — `SSZ.V26.Freq.betaRec_lt_one`

Stand: 2026-12-22. Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Einheit: genau ein Theorem, keine Schwester-Übertragung, kein Evidenztransfer.

## 1. Individueller Gegenstand und Herleitung

```lean
theorem betaRec_lt_one : betaRec R < 1 := by
  unfold betaRec
  exact (div_lt_one (fSum_pos R)).mpr (by linarith [R.hfMinus])
```

Quelle: `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean:64–66`,
SHA-256 `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
`RecipDoppler` steht in Zeilen 35–42, `betaRec` in Zeile 47 und `fSum_pos` in Zeile 58.
Die direkte Importabhängigkeit `DiscreteSagnacTicks.lean` hat SHA-256
`6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60` und importiert nur Mathlib.

Sei `a=f₊`, `b=f₋` und `s=a+b`. Aus der Struktur folgt `s>0`.

1. `unfold betaRec` erzeugt das Ziel `(a-b)/s < 1`.
2. `div_lt_one (fSum_pos R)` formt dies in `a-b < s = a+b` um.
3. Diese Ungleichung ist äquivalent zu `0 < 2b`; `linarith [R.hfMinus]` schließt sie.

Für `u=a/b>0` gilt unabhängig nachgerechnet
`β=(u-1)/(u+1)` und `1−β=2b/(a+b)=2/(u+1)>0`. Die Visualisierung wählt
`a=f₀√u`, `b=f₀/√u`, sodass `a·b=f₀²`; sie rechnet β und den Abstand sowohl aus
den Frequenzen als auch aus `u` nach. Für endliches `u>0` bleibt die obere Schranke
strikt; für `u→∞` gilt `β→1` von unten und `1−β→0⁺`, ohne +1 zu erreichen.

Exakte Gegenproben (Builder und QA mit Python `Fraction`):

- u=4: β=3/5, 1−β=2/5; u=2: 1/3, 2/3; u=1: 0, 1.
- u=1/4: −3/5, 8/5; u=16: 15/17, 2/17; u=256: 255/257, 2/257.
- (a,b)=(2,−1) und (−2,1): jeweils β=3, also obere Schranke falsch außerhalb der Struktur.
- (1,−1): Nenner 0; Leans totalisierte Division ergibt degenerativ β=0. Das beweist
  keine allgemeine Hypothesenunabhängigkeit.

**Abhängigkeits-Abgrenzung:** Der Pin enthält 8 typeDeps und 157 proofDeps. Enthalten sind
`betaRec`, `div_lt_one`, `fSum_pos` und `RecipDoppler.hfMinus`. Nicht direkt enthalten sind
`hfPlus`, `hf0`, `hprod`, `neg_one_lt_betaRec`, `betaRec_mem_Ioo` und `betaRec_mem_Icc`.
`hfPlus` wirkt transitiv über `fSum_pos`; untere Schranke und Intervalltheorem werden nicht
vorausgesetzt. Damit ist der Beweis nicht zirkulär.

## 2. Frisch erzeugte formale Evidenz

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit `-DwarningAsError=true`:
  Exit 0, `compile.log` endet `ENDE 0`; kein Gesamt-Repository-Build.
- trustLevel-0-Export: 162 Records; der Pin
  `data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_lt_one.jsonl` enthält genau einen
  Zielrecord mit elaboriertem Typ
  `∀ (R : SSZ.V26.Freq.RecipDoppler), Real.instLT.lt (SSZ.V26.Freq.betaRec R) 1`,
  8 typeDeps/157 proofDeps und genau `Classical.choice`, `Quot.sound`, `propext`.
  Pin-SHA-256 `e82664ff7b3917d91c9e70c358a2b9480fcfc037e819ef02677d626feb6083c5`.
- Fixed Inputs SHA-256 `108e49a5d203f2328e9ba131a9a1e1f5b9fb804e9397c6c6268db9d7ddc06476`:
  Quellrevision/Hashes, Zeilen 64–66, Toolchain, neun Paketrevisionen, Exporter, Whitelist,
  Typ-Substrings, erforderliche proofDeps und expected counts 8/157 sind fail-closed fixiert.
- Zwei offizielle Läufe: `AxiomProbe.lean`, `compile.log`, `kernel-export.raw.log`,
  `axiom-probe.log`, `target.jsonl`, `reproduction.json` jeweils byte-identisch;
  `ok=recordEqualsPin=noSorryAx=true`, Exit 0/0/0; Olean-Hashes laut Reports identisch.
  Reproduktionsbericht SHA-256
  `9b9255cf76eb3b61c4950f34f68e662390a8fe3dde4c49ea7c432f59ca968ba5`.
  Ziel-voran-Probe 41/41 ohne `sorryAx`; Probe-Log SHA-256
  `b02f73cca81166000f5bf403e52e1494e537c10c0d728a6fb5f927f382a2aec9`.
- Prozess-Offenlegung: Der Pin stammt aus einem preliminären `--allow-missing-pin`-Lauf
  außerhalb des Evidence-Baums (`recordEqualsPin=false`, keine Evidenz). Die offiziellen
  Läufe prüfen danach deep-JSON-Gleichheit; Fixed Inputs blieben unverändert.
- Receipt SHA-256 `b9ef9737fa82e67873f3b029b5674c6fe6679ea206b631c09bd536171bfaf6b1`;
  neun eingebettete Pfad-/Hash-Claims wurden vom Koordinator nachgerechnet.
- Historie: Koordinator-`git show` bestätigt Zeilen 64–66 in `e033990`, `2dc7467` und HEAD
  byte-identisch (126 Bytes, Block-SHA-256
  `83c843e6481ccdc1765a82296924ad0279cbc4e15debb56e3beb4bcfeff62ca1`).
  Evidence SHA-256 `ee6bae8c0e41ae665bf849fcb7da14b99e6186d2c1a7f8bfd1a38259f6d93607`.
  Keine allgemeine Versionsunabhängigkeit darüber hinaus.

## 3. Seite, Builder und QA-Design

- Seite `proofs/ssz-v26-freq-betarec-lt-one.html`, SHA-256
  `8c23ac03f4c9e7c219533a6cd0cfc06574bc9fccf597106efc3442e1b16d6499`.
- Builder SHA-256 `b4ef575a38bb4698eb78aa0fcf81d0eebfb1e8e9267f681ae190f751cb611f32`;
  QA-Skript SHA-256 `ca134fd5e8731f75bcdcd37a0c5056aea7e4ef86a38a879d750ee182572e56e3`.
- Die Seite enthält eigene Erklärung, exakte Aussage/Voraussetzungen/Definitionen,
  Herleitung, interaktiven Abstandsbalken mit u/f₀-Parametern, 3-Schritt-Player entlang
  der echten Beweiszeilen, sechs exakte Beispiele, Grenzfälle/Gegenbeispiele, byte-exakte
  Gesamtquelle, vollständige Deps, Axiome/Belege, Historie, Scope und English version.
- Node-Syntaxcheck und direkter Chromium-Smoke sind grün: Presets u=4, 1/4 und 256,
  beide Abstandsformeln und Player-Schritte 1–3 ohne Konsolen-/Seitenfehler.
- Vor diesem Smoke wurde eine redundant angehängte exakte Nenner-Kurzform für u<1 als
  falsch erkannt und vor jeder offiziellen QA/Veröffentlichung entfernt. Zieltyp, Lean-Quelle,
  Fixed Inputs, Pin und offizielle Reproduktionsläufe blieben unverändert; Seite und Builder
  wurden neu gebaut und die neuen Hashes oben Versionstand. Das ist als Korrektur unter P06
  dokumentiert, nicht als nachträgliches Fitting.

## 4. Unabhängiges Read-only-Review — Ist-Befund und Auflagen

Reviewer: `v26-betarec-lt-one-reviewer` (Explore, read-only, kein Lean-Replay, kein Git,
keine externe Drittprüfung). Er las die Primärdateien und berechnete SHA-256 mit einer
eigenen TypeScript-Implementierung gegen den Testvektor `"abc"` nach.

**Turn 1:** R1 Mathematik PASS, R2 formale Evidenz PASS, R3 Seite PASS mit P2-1,
R4 Integrität PASS, **R5 QA FAIL im Ist-Zustand** mit P2-2, R6 Historie/Scope PASS mit
Evidenzvorbehalt. **Keine P0-/P1-Befunde.** Gesamtempfehlung: FREIGABE mit zwei
verbindlichen Auflagen vor Veröffentlichung.

Vom Reviewer selbst bestätigt wurden unter anderem Quell-/Dependency-Hashes, die Herleitung,
ale Beispiel- und Gegenbeispielwerte, Pin-Typ und 8/157-Deps, direkte/nicht direkte
proofDeps, Pin-/Artefakt-/Receipt-Hashes, sechs byte-identische Run-Artefakte, 41/41-Probe,
HEAD-Block-Hash, eingebettete Gesamtquelle und vollständige HTML-Dep-Listen. Lean-Läufe,
Olean-Hashes, Alt-Revisionen und Git-Facts bleiben ausdrücklich Coordinator-Evidenz;
der Reviewer replayte sie nicht.

| Befund | Status in dieser Dokumentversion | Schließung |
|---|---|---|
| P2-1: Review-Claim und zwei Review-Links in HTML Zeile 40 waren zunächst unbelegt/tot. | **durch diese Datei und das Goldset geschlossen** | `v26-freq-betarec-lt-one.md` und `v26-freq-betarec-lt-one-principles.csv` sind jetzt vorhanden; die öffentliche HTTP-Prüfung folgt im Pflicht-QA-Lauf. |
| P2-2: Curation/Queue und End-to-end-QA fehlten im Ist-Zustand; R5 daher FAIL. | **lokal geschlossen; öffentliche Wiederholung ausstehend** | Curation+Ingest bestätigt 13/14 mit nur `publicly_reachable=false`. Die versionierte lokale QA lief anschließend **131/131 PASS** (`data/proof-atlas/qa/v26-freq-betarec-lt-one-local/report.json`, SHA-256 `3fbd2f1553eefa10d63db9e2388abb8d599eea90288f949172c5671f31e7db78`). Damit ist R5 lokal PASS; öffentliche pre/post-QA bleibt zusätzlich verbindlich. |

Der Turn-1-FAIL bleibt als historischer Ist-Befund dokumentiert und wird nicht rückwirkend
umformuliert. **Coordinator-Nachtrag:** Nach Curation+Ingest lief die End-to-end-QA auf einem
vom System zugewiesenen freien Port (33157) mit 131/131 Checks grün, einschließlich HTTP-Bytes,
Review-Links, Browser-Interaktion und Mobile; der Server wurde danach gestoppt. Zwei vorherige
Startversuche auf den bereits von fremden Prozessen belegten Ports 8000 und 8765 sind ausdrücklich
keine Beweisläufe; es wurden keine fremden Prozesse beendet. Damit ist P2-2 lokal geschlossen.
Keine Veröffentlichung erfolgt vor den öffentlichen Browser-Nachweisen.

**Unabhängiger Follow-up (Turn 2):** Der Reviewer bestätigte P2-1 und P2-2 lokal als
geschlossen und meldete keine neuen P0/P1. Er wiederholt R3 auf den aktuellen Seitenbytes
`8c23ac03…` ausdrücklich mit PASS, einschließlich des korrigierten u<1-Zweigs, und bestätigt
Review-, Goldset-, Seiten-, Builder-, QA- und Report-Hashes. Der Direktblick auf die große
`queue-items.json` sowie öffentliche pre/post-QA bleiben Evidenzgrenzen. Seine redaktionellen
Hinweise sind umgesetzt: P07 unterscheidet jetzt den HTML-Hash-Nachweis im Follow-up von den
Turn-1-Hashes, und die Kuration nennt die bestätigten R1/R2/R3/R4/R6 vollständig.

## 5. Schema-2-Integritätsaudit

Goldset: `data/proof-atlas/review/v26-freq-betarec-lt-one-principles.csv`, SHA-256
`61d80d9dac16043c7d96f97adf429a02978540516071311f3e9ac627540c547a`.
Acht Zeilen P01–P08: sieben PASS (L0), P05 Predictive Validation als JUDGMENT und
begründet `not-applicable` für reine Mathematik ohne empirisches Modell. Keine P0/P1.
Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input Validation,
No Post-hoc Adjustment, Independent Verification und Falsification First sind einzeln
mit Primärfundstellen belegt. Die maschinelle Integritätsprüfung und die öffentliche
QA werden vor der Freigabe erneut ausgeführt.

## 6. Scope-Grenzen

Verifiziert sind genau `betaRec R < 1` und seine Herleitung, die exakten Beispiele und
Gegenbeispiele, die deklarationsbezogenen Kernel-/Axiom-Fakten am HEAD `0bf3722`, die
Zwei-Lauf-Reproduktion mit Pin-Gleichheit und die Byte-Identität der Zeilen 64–66 in
den drei koordinator-seitig per `git show` geprüften Fassungen. Nicht verifiziert und
nicht behauptet: physikalische Uhrenselektion, Messanordnung, empirische Vorhersage oder
Bestätigung, allgemeine Hypothesenunabhängigkeit, untere Schranke/Intervallmitgliedschaft
als Mitbeweis dieser Einheit, Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build,
RH/M1/SSZ-Aussagen oder Versionsunabhängigkeit über die drei geprüften Fassungen hinaus.
