# Review `betarec_sq_add_drec_sq-eccf303f41` — `SSZ.V26.Freq.betaRec_sq_add_dRec_sq`

Stand: 2026-12-22. Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Einheit: genau ein Theorem, keine Schwester-Übertragung, kein Evidenztransfer.

## 1. Individueller Gegenstand

```lean
theorem betaRec_sq_add_dRec_sq : betaRec R ^ 2 + dRec R ^ 2 = 1 := by
  unfold betaRec dRec
  rw [div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt (le_of_lt (mul_pos R.hfPlus R.hfMinus))]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt (fSum_pos R)))]
  ring
```

Quelle: `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean:103–109`,
SHA-256 `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
Direkte Importabhängigkeit: `DiscreteSagnacTicks.lean`, SHA-256
`6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60` (importiert nur Mathlib).

Die Struktur `RecipDoppler` (Zeilen 35–42) verlangt `0 < fPlus`, `0 < fMinus`, `0 < f0`
und `fPlus * fMinus = f0 ^ 2`. Für **dieses** Theorem werden nur `hfPlus`, `hfMinus`
und `fSum_pos` (Zeile 58) verwendet; `hf0` und `hprod` tragen Schwester-Sätze
(`sqrt_fPlus_fMinus`, `dRec_eq_div`, `gammaRec_eq_div`), nicht dieses Beweisziel.
Die Seite und der Datensatz sagen das ausdrücklich; die Doppler-Produktidentität
bleibt eine angenommene Strukturhypothese.

## 2. Mathematische Gegenprüfung der Herleitung (Koordinator, unabhängig nachgerechnet)

1. `unfold betaRec dRec`: Ziel `((f₊−f₋)/(f₊+f₋))² + (2√(f₊f₋)/(f₊+f₋))² = 1`.
2. `div_pow` zweimal + `← add_div`: gemeinsamer Nenner `(f₊+f₋)²`, Zähler
   `(f₊−f₋)² + (2√(f₊f₋))²`.
3. `mul_pow` + `Real.sq_sqrt (le_of_lt (mul_pos R.hfPlus R.hfMinus))`:
   `(2√(f₊f₋))² = 4·(√(f₊f₋))² = 4·f₊f₋`; die Positivität ist hier tragend.
4. `div_eq_one_iff_eq (pow_ne_zero 2 (ne_of_gt (fSum_pos R)))`: Nenner ungleich null,
   Ziel `(f₊−f₋)² + 4f₊f₋ = (f₊+f₋)²`.
5. `ring`: beide Seiten `= f₊² + 2f₊f₋ + f₋²`. ∎

Schritte 2 und 3 stehen im Original in einer `rw`-Kette; die Seite zieht sie nur
didaktisch auseinander, ohne die Reihenfolge zu ändern. Es werden keine formalen
Zwischenziele erfunden.

Exakte Gegenproben (unabhängig mit Python nachgerechnet, nicht aus der Seite übernommen):

- `u = f₊/f₋ = 4`, `f₀ = 10`: `f₊ = 20`, `f₋ = 5`, `β = 3/5`, `D = 4/5`, `γ = 5/4`,
  `β²+D² = 9/25 + 16/25 = 1`.
- `u = 1/4`: `β = −3/5`, `D = 4/5`, `γ = 5/4`.
- `u = 2`, `f₀ = 10`: `f₊ = 10√2`, `f₋ = 5√2`, `β = 1/3`, `D = 2√2/3`,
  `γ = 3√2/4`, `β²+D² = 1/9 + 8/9 = 1`.
- `u = 1`: `(β,D) = (0,1)`, `γ = 1`.
- Allgemein mit `f₊ = f₀√u`, `f₋ = f₀/√u`: `β = (u−1)/(u+1)`, `D = 2√u/(u+1)`,
  `γ = (u+1)/(2√u)`; `β²+D² = ((u−1)² + 4u)/(u+1)² = 1` für alle `u > 0`.

Gegenbeispiele bei verletzten Voraussetzungen (zeigen, dass die Hypothesen tragend sind):

- `f₊ = 2`, `f₋ = −1`: Nenner `1`, aber Lean setzt `Real.sqrt(−2) = 0`;
  `β = 3`, `D = 0`, `β²+D² = 9 ≠ 1`.
- `f₊ = 1`, `f₋ = −1`: Nenner `0`, Lean-Division durch null `= 0`; Summe `0 ≠ 1`.

Grenzfälle: `u → ∞` bzw. `u → 0⁺` nähern `(β,D)` den Punkten `(±1,0)` nur asymptotisch;
endliche positive Frequenzen erreichen sie nicht. `D > 0` folgt aus den Hypothesen
(Schwester-Theorem `dRec_pos`).

## 3. Formale Evidenz (frisch in dieser Einheit erzeugt)

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit
  `-DwarningAsError=true` in einem frischen temporären Verzeichnis: Exit 0,
  `compile.log` endet `ENDE 0`. Kein Gesamt-Repository-Build.
- Kernel-Export mit `trustLevel 0` (`scripts/export_kernel_deps.lean`, SHA-256 gepinnt
  in `reproduction-inputs.json`): 162 Records des gesamten Modul-Exports; der versionierte
  Pin enthält genau den einen Zielrecord. Zielrecord `kind=theorem`,
  `module=DynamicReciprocalFrequencyReconstruction`, öffentlich/nicht intern,
  elaborierter Typ `∀ (R : SSZ.V26.Freq.RecipDoppler), betaRec R ^ 2 + dRec R ^ 2 = 1`
  (in Kernel-Normalform), `typeDeps` 18 Einträge, `proofDeps` 174 Einträge,
  Axiome genau `Classical.choice`, `Quot.sound`, `propext`.
- Versionierter Pin: `data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_sq_add_drec_sq.jsonl`
  (ein Record); frischer Zielrecord deep-JSON-gleich mit dem Pin (`recordEqualsPin=true`).
- Ziel-voran-Axiomprobe über alle 41 Theoreme/Lemmata des Moduls: 41/41 abgedeckt,
  kein `sorryAx`, Zielaxiome genau die drei Standardaxiome.
- Reproduktion: `scripts/reproduce_v26_freq_beta_unit.py` mit fixierten
  `reproduction-inputs.json` (Quell-HEAD, Quell-/Abhängigkeits-Hashes, Zielsignatur
  Zeile 103, Lean 4.35.0-rc4, neun Paketrevisionen, Exporter-SHA-256, Whitelist,
  Abnahmekriterien). Zwei unabhängige Invocationen (`run1`, `run2`): `compile.log`,
  `kernel-export.raw.log`, `axiom-probe.log`, `target.jsonl`, `reproduction.json`
  jeweils byte-identisch; beide Olean-Hashes identisch; Exit-Codes
  `compile=0, kernelExport=0, axiomProbe=0`.
- Prozess-Offenlegung (P06): Nach einem ersten Laufpaar wurde der Reproduzierer um die
  Integritätsfelder (`recordEqualsPin`, `noSorryAx`, `exitCodes`-Schema) ergänzt; das
  erste Laufpaar wurde verworfen und beide finalen Läufe vollständig frisch wiederholt.
  Fixed Inputs, Whitelist und Akzeptanz blieben unverändert.
- Nicht behauptet: unabhängiger Nanoda-Replay, externe Drittprüfung,
  Gesamt-Repository-Build, allgemeine Versionsunabhängigkeit.

Vollständige Hashes und Pfade: `data/proof-atlas/evidence/v26_freq_betarec_b64ceaa0_0bf3722/receipt.json`.

## 4. Unabhängiges Read-only-Review

Reviewer: `v26-freq-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung).

Reviewer: `v26-freq-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung). Der Reviewer
rechnete unabhängig nach und lieferte den Abschlussbericht mit **allen Prüfungen PASS**,
**keinen P0/P1-Befunden** und **keinen offenen Prüfungen**:

- **R1 Quelle: PASS.** Quell-SHA-256 `b64ceaa0…d82` (21.582 Bytes), HEAD `0bf3722…`,
  Theorem in Zeile 103 mit Beweis 104–108 exakt wie zitiert; `RecipDoppler` 35–42,
  `betaRec` 47, `dRec` 53, `fSum_pos` 58; Abhängigkeit `DiscreteSagnacTicks.lean`
  SHA-256 `6148e6e1…de60` mit einziger Importzeile `import Mathlib`.
- **R2 Kernel-Pin: PASS.** Pin SHA-256 `07c307a8…eba` (5.226 Bytes), genau ein Record,
  `kind=theorem`, öffentlich/nicht intern, Axiome exakt die drei Standardaxiome,
  `typeDeps` 18, `proofDeps` 174 Einträge.
- **R3 Reproduktion: PASS.** run1/run2 byte-identisch für alle fünf Artefakte (Hashes
  im Receipt); `ok/recordEqualsPin/noSorryAx=true`, Exit-Codes 0/0/0, Zielrecord
  deep-JSON-gleich mit dem Pin; Axiomprobe 41 Linien, Ziel zuerst, kein `sorryAx`,
  nur Whitelist-Axiome; `compile.log` endet `ENDE 0`; **11/11** Receipt-Hashes
  unabhängig nachgerechnet und bestätigt.
- **R4 Seitenmathematik: PASS.** Fünf Schritte decken sich mit der Taktikfolge und den
  Zielen nach jeder Umformung; `(a−b)²+4ab=(a+b)²` unabhängig hergeleitet; alle
  Tabellenbeispiele mit exakter rationaler Arithmetik nachgerechnet (u=4: 20/5, 3/5,
  4/5, 5/4; u=1/4: −3/5; u=2: 1/3, 2√2/3, 3√2/4; u=1: 0/1); beide Gegenbeispiele
  unter Lean-Semantik bestätigt (9≠1 bzw. 0≠1); Visualisierungsformeln aus
  `f₊=f₀√u`, `f₋=f₀/√u` hergeleitet; eingebettete Gesamtquelle nach HTML-Unescape
  **byte-identisch**; Ehrlichkeitsaussagen wahr — unabhängig bestätigt über die
  Pin-`proofDeps`: kein `hf0`/`hprod`, aber `hfPlus`/`hfMinus`/`fSum_pos` enthalten;
  Historie-Commits `e033990`/`2dc7467` verifiziert.
- **R5 Goldset: PASS** (gegen die aktuelle Datei nach dem CSV-Quoting-Fix erneut
  geprüft): wohlgeformte 10 Spalten, 8 Zeilen P01–P08, 7× PASS closed + P05 JUDGMENT
  not-applicable mit begründeter required-action, keine offenen P0/P1.
- **R6 Ehrlichkeits-Scan: PASS.** Alle Vorkommen von Validierungs-/Uhren-/Nanoda-/
  Drittprüfungs-Begriffen sind Disclaimer, keine Overclaims.
- **R7 Hash-Stabilität: PASS.** 14/15 Dateien byte-identisch zur Erstprüfung; CSV
  nach Fix sauber neu geparst.

**P2-Befunde (kosmetisch, geschlossen, keine Inhaltsfehler):**

- **P2-1:** Die Einheitenbeschreibung nennt „Zeilen 103–109“; Theorem steht in 103,
  Beweis 104–108, Zeile 109 ist leer. Disposition: als Bereichsangabe mit leerer
  Schlusszeile dokumentiert, Inhalt exakt; geschlossen ohne Seitenänderung, um die
  vom Reviewer geprüften Hashes nicht zu invalidieren.
- **P2-2:** Player-Schritt 3 zeigt `4·f₊·f₋`, das wörtliche Ziel nach dem `rw` lautet
  `2²·(f₊·f₋)`; die Seite erklärt 2²=4 selbst. Rein darstellerisch; geschlossen.
- **P2-3:** `recordCount=162` zählt alle Records des Roh-Exports, der Pin enthält
  genau einen; durchgehend konsistent beschriftet (in diesem Review präzisiert);
  geschlossen.

Audit-Grenzen des Reviewers (keine Befunde): keine Lean-Ausführung gemäß L0-Mandat;
Working-Tree-Sauberkeit nicht prüfbar, stattdessen direkte Datei-Hashes plus
`.git`-HEAD/Ref/Reflog-Verifikation, alle übereinstimmend. Ein zweiter, kompakter
Zweit-Reviewer (`v26-freq-review2`) wurde nach dem vollständigen PASS des Erst-Reviews
gestoppt, um Ressourcen zu schonen; er lieferte keine Befunde.

## 5. Schema-2-Integritätsaudit (acht Prinzipien)

Goldset: `data/proof-atlas/review/v26-freq-betarec-principles.csv` (acht Zeilen P01–P08).
Ergebnis: sieben PASS (L0) und Predictive Validation als begründet nicht anwendbar
(JUDGMENT, `not-applicable`, mit Begründung in `required-action`) — reines algebraisches
Theorem ohne empirisches Modell. Keine offenen P0/P1-Befunde; `openFindings=[]`.
Die maschinelle Prüfung `integrity_audit_evidence` (fail-closed: Spalten, Prinzipiennamen,Status-/Severitäts-/Level-/Resolution-Werte, PASS nur mit L0/L1, keine negativen
Endverdikte, keine offenen P0/P1) läuft grün gegen Policy `docs/SCIENTIFIC_INTEGRITY.md`,
dieses Review, das Goldset und `run1/reproduction.json`.

Korrektur während des Reviews: Drei Goldset-Zeilen (P05–P07) enthielt zunächst
unquotierte Kommas im Claim-Text; die CSV wurde mit dem CSV-Modul neu geschrieben und
die Integritätsprüfung anschließend frisch grün wiederholt. Inhaltliche Aussagen
unverändert.

## 6. Scope-Grenzen

Verifiziert sind genau: die Theoremaussage und ihre Herleitung, die exakten Beispiele
und Gegenbeispiele, die deklarationsbezogenen Kernel-/Axiom-Fakten am HEAD `0bf3722`,
die Zwei-Lauf-Reproduktion und die Seiten-Interaktionen (Browser-QA separat).
Nicht verifiziert und nicht behauptet: physikalische Uhrenselektion, Messanordnung,
empirische Bestätigung, Beschleunigungsrekonstruktion/Eigenzeitintegral
(andere Module/Einheiten), Nanoda-Replay, externe Drittprüfung, RH/M1/SSZ-Aussagen.
