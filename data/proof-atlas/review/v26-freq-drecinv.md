# Review `drec_eq_inv_gammarec-055236f1fb` — `SSZ.V26.Freq.dRec_eq_inv_gammaRec`

Stand: 2026-12-22. Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Einheit: genau ein Theorem, keine Schwester-Übertragung, kein Evidenztransfer.
Schwester-Einheiten derselben Datei: `betarec_sq_add_drec_sq-eccf303f41` und
`one_le_gammarec-b6b8de8aa6` (beide bereits 14/14).

## 1. Individueller Gegenstand

```lean
theorem dRec_eq_inv_gammaRec : dRec R = 1 / gammaRec R := by
  rw [gammaRec_eq_div R, dRec_eq_div R]
  field_simp [ne_of_gt (fSum_pos R), ne_of_gt R.hf0]
```

Quelle: `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean:98–100`,
SHA-256 `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
Direkte Importabhängigkeit: `DiscreteSagnacTicks.lean`, SHA-256
`6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60` (importiert nur Mathlib).

**Beweislänge (ehrlich):** Der Beweis besteht aus genau zwei Taktiken. Die Dokumentation
bläht keine formalen Zwischenschritte künstlich auf; der Proof Player bildet die
tatsächliche Taktikfolge ab (die beiden Rewrites stehen in einer `rw`-Zeile und werden
nur didaktisch getrennt).

**Abhängigkeits-Abgrenzung (maschinell über die Pin-proofDeps geprüft):** Direkt enthalten
sind `hf0`, `fSum_pos`, `gammaRec_eq_div` und `dRec_eq_div`. `hfPlus`, `hfMinus`, `hprod`
und `sqrt_fPlus_fMinus` sind **keine** direkten proofDeps; die Produktidentität geht
transitiv über die beiden Rewrite-Theoreme ein (deren Beweise `sqrt_fPlus_fMinus`
verwenden, das seinerseits `R.hprod` benutzt). Damit unterscheidet sich die Lage von beiden
Schwester-Einheiten: `betaRec_sq_add_dRec_sq` nutzt nur `hfPlus`/`hfMinus`/`fSum_pos`,
`one_le_gammaRec` nutzt `hf0` direkt und `fSum_pos` nicht.

## 2. Mathematische Gegenprüfung der Herleitung (Koordinator, unabhängig nachgerechnet)

1. `rw [gammaRec_eq_div R]`: die rechte Seite `1 / gammaRec R` wird zu
   `1 / ((f₊+f₋)/(2·f₀))` (Schwester-Theorem Zeile 80; sein Beweis nutzt
   `sqrt_fPlus_fMinus`).
2. `rw [dRec_eq_div R]` (dieselbe `rw`-Zeile): die linke Seite wird zu
   `2·f₀/(f₊+f₋)` (Zeile 85).
3. Nenner-Bedingungen: `fSum_pos R : 0 < f₊+f₋` und `R.hf0 : 0 < f₀` liefern mit
   `ne_of_gt` genau die beiden Hypothesen, die `field_simp` zum Kürzen benötigt
   (f₊+f₋ ≠ 0 und 2·f₀ ≠ 0).
4. `field_simp [...]` multipliziert mit den Nennern, kürzt und normalisiert ringförmig:
   `1 / ((f₊+f₋)/(2·f₀)) = 2·f₀/(f₊+f₋)`, also sind beide Seiten identisch. ∎

Rechnerisch ist das genau die Identität `1/(a/b) = b/a` für `a = f₊+f₋`, `b = 2·f₀`,
angewandt auf `D = b/a` und `γ = a/b`.

Exakte Gegenproben (unabhängig mit Python nachgerechnet):

- u = f₊/f₋ = 4, f₀ = 10: f₊ = 20, f₋ = 5, γ = 25/20 = 5/4, D = 20/25 = 4/5,
  γ·D = (5/4)·(4/5) = 1, 1/γ = 4/5 = D.
- u = 1/4: f₊ = 5, f₋ = 20, ebenfalls (γ, D) = (5/4, 4/5) — das Vertauschen der
  Frequenzen ändert weder γ noch D.
- u = 1: f₊ = f₋ = f₀, γ = D = 1.
- u = 2, f₀ = 10: f₊ = 10√2, f₋ = 5√2, γ = 3√2/4, D = 2√2/3,
  γ·D = (3√2/4)·(2√2/3) = 12/12 = 1.
- Allgemein mit f₊ = f₀√u, f₋ = f₀/√u: γ = (u+1)/(2√u), D = 2√u/(u+1) = 1/γ für alle
  u > 0; γ·D = 1 identisch.

**Degenerations-Analyse statt erfundener Gegenbeispiele:** Unter Leans totalisierter
Division (x/0 = 0) und `Real.sqrt` negativer Zahlen = 0 degenerieren viele
Hypothesenverletzungen zu `0 = 0`. Beispiel f₊ = 2, f₋ = −1 (verletzt `hfMinus`):
D = 2·0/1 = 0 und γ = 1/(2·0) = 0, also 1/γ = 1/0 = 0 — beide Seiten 0. Das ist eine
Eigenschaft der Lean-Semantik, **keine** Widerlegung der Voraussetzungen: Für den
geführten Beweisweg sind die Hypothesen tragend (`field_simp` braucht die
Nenner-Bedingungen aus `fSum_pos` und `hf0`; die Rewrite-Theoreme setzen die
Produktidentität voraus). Eine allgemeine Unabhängigkeit der Aussage von allen
Hypothesen wird ausdrücklich **nicht** formal bewiesen und nicht behauptet.

Grenzfälle: u = 1 ergibt γ = D = 1; für u → ∞ oder u → 0⁺ gilt γ → ∞ und D → 0, das
Produkt bleibt exakt 1; endliche positive Frequenzen erreichen die Achsen nicht.

## 3. Formale Evidenz (frisch in dieser Einheit erzeugt)

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit `-DwarningAsError=true`
  in einem frischen temporären Verzeichnis: Exit 0, `compile.log` endet `ENDE 0`.
  Kein Gesamt-Repository-Build.
- Kernel-Export mit `trustLevel 0` (`scripts/export_kernel_deps.lean`, SHA-256 gepinnt in
  `reproduction-inputs.json`): 162 Records des gesamten Modul-Exports; der versionierte
  Pin `data/proof-atlas/kernel-exports/ssz_v26_freq_drec_eq_inv_gammarec.jsonl` enthält
  genau den einen Zielrecord (`kind=theorem`, öffentlich/nicht intern, elaborierter Typ
  `∀ (R : SSZ.V26.Freq.RecipDoppler), Eq (SSZ.V26.Freq.dRec R) (1 / SSZ.V26.Freq.gammaRec R)`
  in Kernel-Normalform, `typeDeps` 12 Einträge, `proofDeps` 125 Einträge, Axiome genau
  `Classical.choice`, `Quot.sound`, `propext`).
- Ziel-voran-Axiomprobe über alle 41 Theoreme/Lemmata des Moduls: 41/41 abgedeckt,
  kein `sorryAx`, Zielaxiome genau die drei Standardaxiome.
- Reproduktion: `scripts/reproduce_v26_freq_drecinv_unit.py` mit fixierten
  `reproduction-inputs.json` (Quell-HEAD, Quell-/Abhängigkeits-Hashes, Zielsignatur
  Zeile 98, Lean 4.35.0-rc4, neun Paketrevisionen, Exporter-SHA-256, Whitelist,
  Abnahmekriterien). Zwei unabhängige Invocationen (`run1`, `run2`): `compile.log`,
  `kernel-export.raw.log`, `axiom-probe.log`, `target.jsonl`, `reproduction.json`
  jeweils byte-identisch; beide Olean-Hashes identisch; Exit-Codes
  `compile=0, kernelExport=0, axiomProbe=0`; `recordEqualsPin=true` in beiden Läufen.
- Prozess-Offenlegung (P06): Der Pin wurde aus einem **preliminären** Exportlauf erstellt
  (`--allow-missing-pin`, temporäres Ausgabeverzeichnis außerhalb des Evidence-Baums,
  `recordEqualsPin=false`, ausdrücklich keine Evidenz); die beiden offiziellen Läufe
  wurden danach frisch ausgeführt und prüfen jeweils deep-JSON-Gleichheit mit dem Pin.
  Fixed Inputs, Whitelist und Akzeptanz blieben unverändert.
- Historie (per `git show` verifiziert): Das Theorem ist in den Fassungen `e033990`,
  `2dc7467` und am aktuellen HEAD **byte-identisch** in Zeilen 98–100 enthalten;
  eingeführt im algebraischen Kern `e033990`.
- Nicht behauptet: unabhängiger Nanoda-Replay, externe Drittprüfung,
  Gesamt-Repository-Build, allgemeine Versionsunabhängigkeit.

Vollständige Hashes und Pfade: `data/proof-atlas/evidence/v26_freq_drecinv_b64ceaa0_0bf3722/receipt.json`.

## 4. Unabhängiges Read-only-Review

Reviewer: `v26-drecinv-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung).

Abschlussbericht: **R1–R6 PASS**, keine P0/P1-Befunde. Ein zunächst offener Unterpunkt
betraf ausschließlich die historische Git-Byte-Identität; er ist unten durch den Koordinator
mit direktem `git show` geschlossen. Der Reviewer führte keine Lean-Ausführung, keine Schreib-
zugriffe und keine Commits aus.

- **R1 Quelle: PASS.** Quell-SHA-256 `b64ceaa0…d82` und Abhängigkeit
  `6148e6e1…de60` unabhängig neu berechnet; Theorem exakt in Zeilen 98–100;
  `gammaRec` Zeile 50, `dRec` 53, `fSum_pos` 58, `gammaRec_eq_div` 80,
  `dRec_eq_div` 85 und `RecipDoppler` 35–42 bestätigt. Beide Rewrite-Beweise
  verwenden `sqrt_fPlus_fMinus`; die Abhängigkeit importiert allein Mathlib.
  Einschränkung: Working-Tree-Sauberkeit war ohne Git für den Reviewer nicht prüfbar;
  der Koordinator hat sie separat mit `git status --porcelain` leer verifiziert.
- **R2 Kernel-Pin: PASS.** Pin-SHA-256 `305a9c70…8231`, genau ein öffentlicher
  Theorem-Record, elaborierter Typ mit `dRec` und `gammaRec`, `typeDeps=12`,
  `proofDeps=125`, Axiome genau `Classical.choice`/`Quot.sound`/`propext`.
  Alle acht geprüften proofDeps-Mitgliedschaften entsprechen der Abgrenzung in
  Abschnitt 1: `hf0`, `fSum_pos`, `gammaRec_eq_div`, `dRec_eq_div` enthalten;
  `hfPlus`, `hfMinus`, `hprod`, `sqrt_fPlus_fMinus` nicht enthalten.
- **R3 Reproduktion: PASS.** run1/run2 für alle fünf Artefakte byte-identisch;
  `target.jsonl` byte-gleich mit dem Pin; `ok`, `recordEqualsPin`, `noSorryAx`
  jeweils true und Exit-Codes exakt 0/0/0. Axiomprobe 41/41, Ziel zuerst, kein
  `sorryAx`; Compile endet `ENDE 0`. Elf Receipt-Hash-Angaben stichprobenartig
  unabhängig nachgerechnet und bestätigt. Die beiden Olean-Hashes bleiben
  ausdrücklich Coordinator-Angaben, da die Build-Artefakte nicht im Evidence-Baum
  liegen und der Read-only-Reviewer keinen Re-Run ausführte.
- **R4 Seitenmathematik: PASS.** Vier didaktische Player-Schritte bilden die zwei
  realen Taktiken ehrlich ab. Sämtliche Beispiele und die allgemeinen Formeln
  γ=(u+1)/(2√u), D=2√u/(u+1)=1/γ wurden unabhängig nachgerechnet. Die
  Degenerationsrechnung f₊=2, f₋=−1 unter `Real.sqrt(−2)=0` und `x/0=0`
  ist korrekt und wird nicht als Hypothesenunabhängigkeit oder Gegenbeweis
  ausgegeben. Visualisierungsformeln und Hyperbel γ·D=1 folgen aus den
  Definitionen. Die eingebettete Gesamtquelle ist nach vollständigem
  HTML-Entity-Decoding byte-identisch. Honesty-Aussagen zu transitivem `hprod`,
  fehlendem Nanoda-Replay, fehlender externer Drittprüfung und fehlendem
  Gesamt-Repository-Build sind korrekt.
- **R5 Goldset: PASS.** Genau acht Zeilen P01–P08 in der geforderten Reihenfolge;
  sieben PASS mit Resolution `closed`, P05 JUDGMENT mit `not-applicable` und
  Begründung; keine offenen P0/P1.
- **R6 Ehrlichkeits-Scan: PASS.** Keine Overclaims zu RH/M1, empirischer
  Validierung, Uhrenselektion, Nanoda, externer Drittprüfung,
  Gesamt-Repository-Build oder Hypothesenunabhängigkeit; die Gegenbehauptungen
  und Scope-Begrenzungen sind vorhanden.

**Geschlossener Review-Vorbehalt Historie (P2, keine inhaltliche Abweichung):**
Der Reviewer konnte die Commits `e033990` und `2dc7467` im Reflog bestätigen,
aber ohne Shell/Git die historischen Blob-Inhalte nicht lesen. Der Koordinator
führte deshalb direkt `git show <commit>:<sourcePath>` für `e033990`, `2dc7467`
und HEAD `0bf3722` aus. In allen drei Fassungen sind die UTF-8-Zeilen 98–100
inklusive Zeilenenden byte-identisch: 154 Bytes, Block-SHA-256
`236871c2c80396b5551908d591da76c7fb9b2aeeffd6e31b09da6d4ab1646513`.
Die vollständigen Commit-IDs, Zeilen und Hashes liegen in
`data/proof-atlas/evidence/v26_freq_drecinv_b64ceaa0_0bf3722/history-verification.json`
(SHA-256 `22b622b7854792c8774bd8502bbaf4e1699067c99813b320cf28a93d388ea765`).
Damit ist auch dieser letzte Unterpunkt geschlossen; eine allgemeine
Versionsunabhängigkeit über diese drei geprüften Fassungen hinaus wird nicht
behauptet.

## 5. Schema-2-Integritätsaudit (acht Prinzipien)

Goldset: `data/proof-atlas/review/v26-freq-drecinv-principles.csv` (acht Zeilen P01–P08,
mit dem CSV-Modul geschrieben). Ergebnis: sieben PASS (L0) und Predictive Validation als
begründet nicht anwendbar (JUDGMENT, `not-applicable`, mit Begründung in `required-action`)
— reine algebraische Identität ohne empirisches Modell. Keine offenen P0/P1-Befunde;
`openFindings=[]`. Die maschinelle Prüfung `integrity_audit_evidence` (fail-closed) läuft
grün gegen Policy `docs/SCIENTIFIC_INTEGRITY.md`, dieses Review, das Goldset und
`run1/reproduction.json`.

## 6. Scope-Grenzen

Verifiziert sind genau: die Theoremaussage `dRec R = 1 / gammaRec R` und ihre Herleitung,
die exakten Beispiele, die Degenerations-Analyse, die deklarationsbezogenen
Kernel-/Axiom-Fakten am HEAD `0bf3722`, die Zwei-Lauf-Reproduktion mit Pin-Gleichheit und
die Seiten-Interaktionen (Browser-QA separat). Nicht verifiziert und nicht behauptet:
physikalische Uhrenselektion, Messanordnung, empirische Bestätigung, eine allgemeine
Hypothesenunabhängigkeit der Aussage, Beschleunigungsrekonstruktion/Eigenzeitintegral
(andere Einheiten), Nanoda-Replay, externe Drittprüfung, RH/M1/SSZ-Aussagen.
