# Review `one_le_gammarec-b6b8de8aa6` — `SSZ.V26.Freq.one_le_gammaRec`

Stand: 2026-12-22. Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Einheit: genau ein Theorem, keine Schwester-Übertragung, kein Evidenztransfer.
Schwester-Einheit derselben Datei: `betarec_sq_add_drec_sq-eccf303f41` (bereits 14/14).

## 1. Individueller Gegenstand

```lean
theorem one_le_gammaRec : 1 ≤ gammaRec R := by
  have hsqrt_mul : Real.sqrt (R.fPlus * R.fMinus) =
      Real.sqrt R.fPlus * Real.sqrt R.fMinus :=
    Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus
  have hsq1 : (Real.sqrt R.fPlus) ^ 2 = R.fPlus := Real.sq_sqrt (le_of_lt R.hfPlus)
  have hsq2 : (Real.sqrt R.fMinus) ^ 2 = R.fMinus := Real.sq_sqrt (le_of_lt R.hfMinus)
  have hamgm : 2 * Real.sqrt (R.fPlus * R.fMinus) ≤ R.fPlus + R.fMinus := by
    rw [hsqrt_mul]
    have hnonneg : 0 ≤ (Real.sqrt R.fPlus - Real.sqrt R.fMinus) ^ 2 := by positivity
    nlinarith
  rw [gammaRec_eq_div R]
  apply (one_le_div (by linarith [R.hf0] : 0 < 2 * R.f0)).mpr
  calc
    (2 : ℝ) * R.f0 = 2 * Real.sqrt (R.fPlus * R.fMinus) := by
      rw [sqrt_fPlus_fMinus R]
    _ ≤ R.fPlus + R.fMinus := hamgm
```

Quelle: `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean:111–126`,
SHA-256 `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
Direkte Importabhängigkeit: `DiscreteSagnacTicks.lean`, SHA-256
`6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60` (importiert nur Mathlib).

**Abhängigkeits-Abgrenzung (wichtig, Unterschied zur Schwester-Einheit):** Verwendet werden
`hfPlus`, `hfMinus`, `hf0` direkt sowie `gammaRec_eq_div` und `sqrt_fPlus_fMinus`.
Über `sqrt_fPlus_fMinus` (Beweis: `rw [R.hprod, Real.sqrt_sq (le_of_lt R.hf0)]`) geht die
Produktidentität `hprod` **transitiv** ein. `fSum_pos` und `hprod` (direkt) sind nicht in den
proofDeps des Pin-Records enthalten (maschinell geprüft). Die Seite und der Datensatz sagen
das ausdrücklich.

## 2. Mathematische Gegenprüfung der Herleitung (Koordinator, unabhängig nachgerechnet)

1. `Real.sqrt_mul (le_of_lt R.hfPlus) R.fMinus`: √(f₊·f₋) = √f₊·√f₋ (Wurzelprodukt-Regel,
   zulässig wegen 0 ≤ f₊).
2. `Real.sq_sqrt` zweimal: (√f₊)² = f₊, (√f₋)² = f₋.
3. AM-GM-Kern: nach `rw [hsqrt_mul]` lautet das Ziel 2·√f₊·√f₋ ≤ f₊+f₋. Mit
   `hnonneg : 0 ≤ (√f₊−√f₋)²` (`positivity`) und `nlinarith` (unter Verwendung von
   hsq1/hsq2) folgt es aus (√f₊−√f₋)² = f₊+f₋−2√f₊√f₋ ≥ 0. Das ist genau die
   AM-GM-Ungleichung 2G ≤ f₊+f₋ mit G = √(f₊·f₋).
4. `rw [gammaRec_eq_div R]` formt γ = (f₊+f₋)/(2√(f₊·f₋)) zu (f₊+f₋)/(2·f₀) um
   (unter Verwendung von `sqrt_fPlus_fMinus`); `one_le_div` mit 0 < 2·f₀ (aus `hf0`)
   reduziert 1 ≤ (f₊+f₋)/(2f₀) auf 2f₀ ≤ f₊+f₋.
5. `calc`: 2f₀ = 2√(f₊·f₋) (mit `sqrt_fPlus_fMinus`) ≤ f₊+f₋ (mit `hamgm`). ∎

Exakte Gegenproben (unabhängig mit Python nachgerechnet):

- u = f₊/f₋ = 4, f₀ = 10: f₊ = 20, f₋ = 5, G = 10, A = 25/2, γ = A/G = 5/4 ≥ 1,
  A−G = 5/2, (√f₊−√f₋)² = f₊+f₋−2G = 5 ≥ 0.
- u = 1/4: f₊ = 5, f₋ = 20, ebenfalls γ = 5/4 (Symmetrie γ(u) = γ(1/u)).
- u = 1: f₊ = f₋ = f₀, γ = 1 — genau der Gleichheitsfall der AM-GM-Ungleichung.
- u = 2, f₀ = 10: f₊ = 10√2, f₋ = 5√2, A = 15√2/2, γ = 3√2/4 ≈ 1.06066 ≥ 1.
- Allgemein mit f₊ = f₀√u, f₋ = f₀/√u: γ = (u+1)/(2√u) und
  γ−1 = (u+1−2√u)/(2√u) = (√u−1)²/(2√u) ≥ 0 für alle u > 0, Gleichheit genau bei u = 1.

Gegenbeispiele bei verletzten Voraussetzungen (Lean-Semantik):

- f₊ = 2, f₋ = −1: `Real.sqrt(−2) = 0`, Nenner 2·0 = 0, also `gammaRec = 1/0 = 0`
  (Division durch null ist in Lean 0); die Behauptung 1 ≤ 0 wäre falsch.
- f₊ = 1, f₋ = −1: Zähler 0, Nenner 0, γ = 0/0 = 0; wieder 1 ≤ 0 falsch.
- Ohne `hf0` wäre der `one_le_div`-Schritt in Schritt 4 nicht zulässig.

Grenzfälle: Gleichheit genau bei u = 1; für u → ∞ oder u → 0⁺ gilt γ = (u+1)/(2√u) → ∞
(γ ist im Gegensatz zu β ∈ (−1,1) unbeschränkt); γ(u) = γ(1/u).

## 3. Formale Evidenz (frisch in dieser Einheit erzeugt)

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit `-DwarningAsError=true`
  in einem frischen temporären Verzeichnis: Exit 0, `compile.log` endet `ENDE 0`.
  Kein Gesamt-Repository-Build.
- Kernel-Export mit `trustLevel 0` (`scripts/export_kernel_deps.lean`, SHA-256 gepinnt in
  `reproduction-inputs.json`): 162 Records des gesamten Modul-Exports; der versionierte Pin
  `data/proof-atlas/kernel-exports/ssz_v26_freq_one_le_gammarec.jsonl` enthält genau den einen
  Zielrecord (`kind=theorem`, öffentlich/nicht intern, elaborierter Typ
  `∀ (R : SSZ.V26.Freq.RecipDoppler), Real.instLE.le 1 (SSZ.V26.Freq.gammaRec R)`,
  `typeDeps` 8 Einträge, `proofDeps` 211 Einträge, Axiome genau `Classical.choice`,
  `Quot.sound`, `propext`).
- Ziel-voran-Axiomprobe über alle 41 Theoreme/Lemmata des Moduls: 41/41 abgedeckt,
  kein `sorryAx`, Zielaxiome genau die drei Standardaxiome.
- Reproduktion: `scripts/reproduce_v26_freq_onele_unit.py` mit fixierten
  `reproduction-inputs.json` (Quell-HEAD, Quell-/Abhängigkeits-Hashes, Zielsignatur
  Zeile 111, Lean 4.35.0-rc4, neun Paketrevisionen, Exporter-SHA-256, Whitelist,
  Abnahmekriterien). Zwei unabhängige Invocationen (`run1`, `run2`): `compile.log`,
  `kernel-export.raw.log`, `axiom-probe.log`, `target.jsonl`, `reproduction.json`
  jeweils byte-identisch; beide Olean-Hashes identisch; Exit-Codes
  `compile=0, kernelExport=0, axiomProbe=0`; `recordEqualsPin=true` in beiden Läufen.
- Prozess-Offenlegung (P06): Der Pin wurde aus einem **preliminären** Exportlauf erstellt
  (`--allow-missing-pin`, ein temporäres Ausgabeverzeichnis außerhalb des Evidence-Baums,
  `recordEqualsPin=false`, ausdrücklich keine Evidenz); die beiden offiziellen Läufe
  wurden danach frisch ausgeführt und prüfen jeweils deep-JSON-Gleichheit mit dem Pin.
  Fixed Inputs, Whitelist und Akzeptanz blieben unverändert. Zusätzlich wurde der
  Reproduzierer vor den offiziellen Läufen von einer hartkodierten Zeilennummer (103)
  auf das Fixed-Input-Feld `targetLine` (111) parametrisiert; der preliminary Lauf mit
  der falschen Zeilennummer scheiterte fail-closed („target signature/line mismatch“)
  und erzeugte keine Evidenz.
- Nicht behauptet: unabhängiger Nanoda-Replay, externe Drittprüfung,
  Gesamt-Repository-Build, allgemeine Versionsunabhängigkeit.

Vollständige Hashes und Pfade: `data/proof-atlas/evidence/v26_freq_onele_b64ceaa0_0bf3722/receipt.json`.

## 4. Unabhängiges Read-only-Review

Reviewer: `v26-onele-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung).

Reviewer: `v26-onele-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung). Abschlussbericht:
**R1–R6 alle PASS**, keine P0/P1-Befunde; zwei einschränkende Anmerkungen (unten).

- **R1 Quelle: PASS (mit einer Korrektur).** Quell-SHA-256 `b64ceaa0…d82`, HEAD `0bf3722…`,
  Theorem 111–126 exakt wie zitiert (hsqrt_mul 112–114, hsq1/hsq2 115–116, hamgm 117–120,
  gammaRec_eq_div 121, one_le_div 122, calc 123–126; Zeile 127 leer); `RecipDoppler` 35–42;
  Abhängigkeit SHA-256 `6148e6e1…de60` mit einziger Importzeile `import Mathlib`;
  `sqrt_fPlus_fMinus` (61–62) benutzt nachweislich `R.hprod`. **Abweichung:** `gammaRec` steht
  in Zeile **50** (Doc-Kommentar 49), nicht 51 — die Seite nannte zunächst Zeile 51.
- **R2 Kernel-Pin: PASS.** Pin SHA-256 `b920a1d3…078a5b`, genau ein Record, `kind=theorem`,
  öffentlich/nicht intern, Axiome exakt die drei Standardaxiome, elaborierter Typ mit
  `gammaRec`, `typeDeps` 8, `proofDeps` 211; proofDeps enthalten `hf0`/`hfPlus`/`hfMinus`,
  `gammaRec_eq_div`, `sqrt_fPlus_fMinus` und **nicht** `hprod`/`fSum_pos` — die
  Abhängigkeits-Abgrenzung der Seite ist damit unabhängig bestätigt.
- **R3 Reproduktion: PASS.** run1/run2 byte-identisch für alle fünf Artefakte plus
  AxiomProbe.lean (Hashes im Receipt); `ok/recordEqualsPin/noSorryAx=true`, Exit-Codes 0/0/0,
  Zielrecord deep-JSON-gleich mit dem Pin (target.jsonl byte-gleich mit der Pin-Datei);
  Axiomprobe 41 Linien, Ziel zuerst (`one_le_gammaRec`), kein `sorryAx`; `compile.log` endet
  `ENDE 0`; **12 Receipt-Hash-Claims stichprobenartig nachgerechnet, alle stimmen**.
  Einschränkung: die Olean-Hash-Claims sind im read-only L0-Scope nicht verifizierbar
  (keine .olean-Dateien im Evidence-Baum, kein Re-Run); sie stammen aus den beiden
  Coordinator-Läufen und sind dort byte-identisch verglichen worden.
- **R4 Seitenmathematik: PASS.** Fünf Player-Schritte decken sich mit der Taktikfolge; das
  Theorem-`<pre>` ist byte-gleich mit den Quellzeilen 111–126; alle Beispiele unabhängig
  nachgerechnet (u=4: 20/5, G=10, A=12.5, γ=1.25, A−G=2.5, Quadrat=5; u=1/4: γ=1.25;
  u=1: γ=1 Gleichheit; u=2: γ=3√2/4; allgemein γ=(u+1)/(2√u),
  γ−1=(√u−1)²/(2√u)≥0 mit Gleichheit genau bei u=1, über u∈{0.01…100} verifiziert);
  beide Gegenbeispiele unter Lean-Semantik bestätigt (1/0=0 bzw. 0/0=0, also 1≤γ falsch);
  Visualisierungsformeln hergeleitet; eingebettete Gesamtquelle nach HTML-Unescape
  **byte-identisch** (20.874 Zeichen); Ehrlichkeitsaussagen wahr. Numerik vom Reviewer in
  einer TS-Sandbox nachgerechnet (python3/bash ihm nicht freigegeben) — gleichwertige
  unabhängige Rechnung, keine offene Prüfung.
- **R5 Goldset: PASS.** Acht Zeilen P01–P08 in Ordnung, 7× PASS closed + P05 JUDGMENT
  not-applicable mit begründeter required-action, keine offenen P0/P1.
- **R6 Ehrlichkeits-Scan: PASS.** Alle Treffer für Validierungs-/Uhren-/Nanoda-/
  Drittprüfungs-Begriffe sind negierte Kontexte (Disclaimer), keine Overclaims.

**Korrektur nach Review (P2, behoben statt nur dokumentiert):** Der Zeilenverweis
„gammaRec Zeile 51“ war um eins daneben (tatsächlich 50). Er wurde in der onele-Seite
korrigiert (neuer Seiten-SHA-256
`c76c0c7accd6f1f53f72758c255abb8b63a7dabbf7875c2dce36a2695036e148`; vorher
`1bc483ef42ba884aa5a7f4ad5cac3302d1dd2778c9dfad721134650ca59b3a52`). Derselbe Off-by-one
 („51 (γ)“) bestand auch in der bereits veröffentlichten Schwester-Seite
`proofs/ssz-v26-freq-betarec-sq-add-drec-sq.html` der Einheit
`betarec_sq_add_drec_sq-eccf303f41`; er wurde dort ebenfalls korrigiert (genau eine
Textzeile laut `git diff`, neuer SHA-256
`df983d13eea63c5446247f4420c65fd63f1b65b7e2a110108a4aca69e4521ec9`, vorher `756a39bf…`).
Beide Korrekturen wurden dem Reviewer zur unabhängigen Nachprüfung vorgelegt
(Follow-up-Nachricht); die eingebetteten Lean-Quellen blieben byte-identisch, die übrige
Mathematik unverändert. Die öffentliche Evidenz der Schwester-Einheit wird im selben
Deployment-Zyklus frisch verifiziert und ihr `publicEvidence` auf den neuen Hash
aktualisiert (dokumentiert im Handover).

## 5. Schema-2-Integritätsaudit (acht Prinzipien)

Goldset: `data/proof-atlas/review/v26-freq-onele-principles.csv` (acht Zeilen P01–P08,
mit dem CSV-Modul geschrieben). Ergebnis: sieben PASS (L0) und Predictive Validation als
begründet nicht anwendbar (JUDGMENT, `not-applicable`, mit Begründung in `required-action`)
— reine mathematische Ungleichung ohne empirisches Modell. Keine offenen P0/P1-Befunde;
`openFindings=[]`. Die maschinelle Prüfung `integrity_audit_evidence` (fail-closed) läuft
grün gegen Policy `docs/SCIENTIFIC_INTEGRITY.md`, dieses Review, das Goldset und
`run1/reproduction.json`.

## 6. Scope-Grenzen

Verifiziert sind genau: die Theoremaussage 1 ≤ gammaRec R und ihre Herleitung, die exakten
Beispiele und Gegenbeispiele, die deklarationsbezogenen Kernel-/Axiom-Fakten am HEAD
`0bf3722`, die Zwei-Lauf-Reproduktion mit Pin-Gleichheit und die Seiten-Interaktionen
(Browser-QA separat). Nicht verifiziert und nicht behauptet: physikalische Uhrenselektion,
Messanordnung, empirische Bestätigung, Beschleunigungsrekonstruktion/Eigenzeitintegral
(andere Einheiten), Nanoda-Replay, externe Drittprüfung, RH/M1/SSZ-Aussagen.

### Nachprüfung der Korrektur durch denselben Reviewer (Turn 3, read-only)

Der Reviewer hat die Korrektur unabhängig bestätigt:

- **onele-Seite: PASS.** Neuer SHA-256 `c76c0c7a…e148` selbst nachgerechnet und bestätigt;
  Text jetzt „gammaRec steht in Zeile 50“, „Zeile 51“ kommt 0-mal vor; Zeile 50 gegen die
  Quelle verifiziert. Diff-Umfang gegen die früheren Audit-Baselines: **genau ein
  abweichendes Zeichen** (51→50) im sichtbaren Text und im Roh-HTML, alle übrigen
  Textblöcke, Headings und `<pre>`-Blöcke identisch, Dateilänge unverändert; eingebettete
  Lean-Quelle byte-identisch; Quelldatei unverändert (`b64ceaa0…d82`).
- **betarec-Schwester-Seite: PASS (Current State).** Neuer SHA-256 `df983d13…1ec9`
  bestätigt; alle vier Zeilenangaben (47 β, 50 γ, 53 D, 58 fSum_pos) gegen die Quelle
  verifiziert und korrekt; kein „Zeile 51“ mehr; eingebettete Quelle byte-identisch.
  Einschränkung des Reviewers: der Diff-Umfang der betarec-Seite ist für ihn nicht
  unabhängig reproduzierbar (keine eigene Baseline, kein Git-Zugriff); die
  Current-State-Prüfungen sind vollständig grün, die Ein-Zeilen-Änderung ist zusätzlich
  per `git diff` des Coordinators belegt.
- **Neuer Minor-Befund (P2, zurückgestellt mit Begründung):** Die betarec-Seite zitiert
  ihr Theorem als „Zeilen 103–109“ (Header, GitHub-Link, Abschnitt 7), das Theorem belegt
  exakt 103–108 (Zeile 109 ist leer). Disposition: als inklusive Bereichsangabe mit
  leerer Schlusszeile bereits in der betarec-Eigenreview (P2-1) geschlossen dokumentiert;
  Inhalt exakt, keine falsche mathematische Aussage. Die Präzisierung auf „103–108“ ist
  für den nächsten Wartungszyklus vorgesehen, der diese Seite ohnehin anfasst (konkreter
  Wiedereinstieg im Handover vermerkt); sie wird nicht in einem weiteren separaten
  Evidenz-Zyklus allein dafür ausgerollt. Der inline-`<script>`-Block beider Seiten war
  für den Reviewer nicht byte-verglichen (keine alte Roh-Baseline); Coordinator-seitig
  sind `node --check` und Playwright-Smoke-Tests beider Seiten nach der Korrektur grün.
