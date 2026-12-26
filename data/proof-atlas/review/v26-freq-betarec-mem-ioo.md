# Review `betarec_mem_ioo-04263ec48b` — `SSZ.V26.Freq.betaRec_mem_Ioo`

Stand: 2026-12-22. Quellen-HEAD: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`.
Portal-Einheit: genau ein Theorem, keine Schwester-Übertragung, kein Evidenztransfer.
Schwester-Einheiten derselben Datei: `betarec_sq_add_drec_sq-eccf303f41`,
`one_le_gammarec-b6b8de8aa6` und `drec_eq_inv_gammarec-055236f1fb` (alle 14/14).

## 1. Individueller Gegenstand

```lean
theorem betaRec_mem_Ioo : betaRec R ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩
```

Quelle: `forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean:73–74`,
SHA-256 `b64ceaa0d815846d1b1d567cd7d5d49938e2770e3f9a10643128c2d796cd8d82`.
Direkte Importabhängigkeit: `DiscreteSagnacTicks.lean`, SHA-256
`6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60` (importiert nur Mathlib).

**Beweisform (ehrlich):** Das Ziel ist ein Term aus `And.intro` und zwei Komponententheoremen,
keine Taktikfolge. Der Proof Player zerlegt nur didaktisch die Intervallmitgliedschaft in das
Paar und zeigt die beiden zitierten Beweise; er erfindet keine zusätzlichen formalen Schritte.

**Komponenten:** `betaRec_lt_one` Zeilen 64–66 benutzt `unfold betaRec`,
`div_lt_one (fSum_pos R)` und `linarith [R.hfMinus]`; `neg_one_lt_betaRec` Zeilen 68–71
benutzt `unfold betaRec`, `lt_div_iff₀ (fSum_pos R)` und `linarith [R.hfPlus]`.
`betaRec` steht in Zeile 47, `fSum_pos` in Zeile 58, `RecipDoppler` in Zeilen 35–42.

**Abhängigkeits-Abgrenzung (maschinell über die Pin-proofDeps geprüft):** Der Zielrecord hat
13 typeDeps und 14 proofDeps. Enthalten sind `betaRec`, `neg_one_lt_betaRec`,
`betaRec_lt_one` und `And.intro`. `hfPlus`, `hfMinus`, `hf0`, `hprod` und `fSum_pos` sind
keine direkten proofDeps dieses Zielrecords; Positivität und Nennerpositivität stecken in
den Komponententheoremen. Die Produktidentität wird für diese beiden Schranken nicht benötigt.

## 2. Mathematische Gegenprüfung der Herleitung (Koordinator, unabhängig nachgerechnet)

Sei `a=f₊`, `b=f₋` und `s=a+b`. Aus `hfPlus`/`hfMinus` folgt `s>0` (`fSum_pos`).

1. **Untere Schranke:** `lt_div_iff₀ s` formt `-1 < (a-b)/s` in `-s < a-b` um.
   Das ist `-(a+b) < a-b`, äquivalent zu `0 < 2a`; genau das liefert `linarith [R.hfPlus]`.
2. **Obere Schranke:** `div_lt_one s` formt `(a-b)/s < 1` in `a-b < s` um.
   Das ist `a-b < a+b`, äquivalent zu `0 < 2b`; genau das liefert `linarith [R.hfMinus]`.
3. **Intervallmitgliedschaft:** `Set.Ioo (-1) 1` verlangt genau das Paar aus diesen beiden
   strikten Ungleichungen. Der Zielterm `⟨neg_one_lt_betaRec R, betaRec_lt_one R⟩`
   setzt genau dieses Paar zusammen. ∎

Für `u=a/b>0` folgt durch Kürzen des positiven Faktors `b`:
`β=(a-b)/(a+b)=(u-1)/(u+1)`. Die Visualisierung wählt die zur Struktur passende
Parametrisierung `a=f₀√u`, `b=f₀/√u` (dann `a·b=f₀²`) und rechnet β zusätzlich direkt aus
den Frequenzen. β ist mathematisch unabhängig von f₀; die Differenz beider Rechenwege wird
live ausgegeben. Die offenen Endpunkte werden nicht als erreichte Punkte dargestellt.

Exakte Gegenproben mit Python `Fraction` (auch im Builder und QA-Skript assertiert):

- u=4, f₀=10: a=20, b=5, β=3/5, β+1=8/5, 1−β=2/5.
- u=2, f₀=10: a=10√2, b=5√2, β=1/3, β+1=4/3, 1−β=2/3.
- u=1: a=b=f₀, β=0, beide Abstände 1.
- u=1/2: β=−1/3, Abstände 2/3 und 4/3.
- u=1/4, f₀=10: a=5, b=20, β=−3/5, β+1=2/5, 1−β=8/5.
- Allgemein gilt `β(1/u)=−β(u)`; für endliches u>0 bleibt `-1<β<1` strikt.
  Für u→∞ gilt β→1 von unten, für u→0⁺ gilt β→−1 von oben.

**Gegenbeispiele und Degeneration (Falsification First):**

- a=2, b=−1: Nenner 1, β=3; die obere Schranke ist falsch. Das Tripel ist keine
  `RecipDoppler`-Instanz und verletzt `hfMinus` sowie `hprod`.
- a=−1, b=2: Nenner 1, β=−3; die untere Schranke ist falsch. Das Tripel verletzt
  `hfPlus` sowie `hprod`.
- a=1, b=−1: Nenner 0. Leans totalisierte Division ergibt `2/0=0`, also β=0 und
  degenerativ eine wahre Intervallmitgliedschaft, obwohl keine zulässige Struktur vorliegt.
  Daraus wird **keine** allgemeine Hypothesenunabhängigkeit abgeleitet.

## 3. Formale Evidenz (frisch in dieser Einheit erzeugt)

- Frischer Compile von Zielmodul und direkter Abhängigkeit mit `-DwarningAsError=true`
  in einem frischen temporären Verzeichnis: Exit 0, `compile.log` endet `ENDE 0`.
  Kein Gesamt-Repository-Build.
- Kernel-Export mit `trustLevel 0`: 162 Records des gesamten Modul-Exports; der versionierte
  Pin `data/proof-atlas/kernel-exports/ssz_v26_freq_betarec_mem_ioo.jsonl` enthält genau den
  einen Zielrecord (`kind=theorem`, öffentlich/nicht intern, elaborierter Typ
  `∀ (R : SSZ.V26.Freq.RecipDoppler), Set.instMembership.mem (Set.Ioo (-1) 1)
  (SSZ.V26.Freq.betaRec R)`, 13 typeDeps, 14 proofDeps, Axiome genau
  `Classical.choice`, `Quot.sound`, `propext`). Pin-SHA-256
  `a021c7cd09557501a9a9b333585397f9c3d26f4b70c3c91a9c8b5f853b8338ef`.
- Ziel-voran-Axiomprobe über alle 41 Theoreme/Lemmata des Moduls: 41/41 abgedeckt,
  kein `sorryAx`, Zielaxiome genau die drei Standardaxiome. Probe-SHA-256
  `d00455379a878c6ccbf9c4ec615cfd90090792c801ef9c6f9ec8e1e33e040294`.
- Fixed Inputs vor dem Lauf: `reproduction-inputs.json` (SHA-256
  `8cd2bdabf5f94eb5777234aca05a2f3a713e6cf1f5309c97a602f5bc96332217`) friert Quell-HEAD,
  Quell-/Abhängigkeits-Hashes, beide Zielzeilen 73–74, Lean 4.35.0-rc4, neun Paketrevisionen,
  Exporter-SHA-256, Whitelist, Elaborated-Type-Substrings `betaRec`/`Ioo` und die beiden
  Komponenten-proofDeps ein. Das Skript prüft alle fail-closed.
- Zwei offizielle Invocationen (`run1`, `run2`): `AxiomProbe.lean`, `compile.log`,
  `kernel-export.raw.log`, `axiom-probe.log`, `target.jsonl`, `reproduction.json`
  jeweils byte-identisch; beide Olean-Hashes identisch; Exit-Codes 0/0/0;
  `recordEqualsPin=true`, `noSorryAx=true`. Reproduktionsbericht SHA-256
  `adf4b05da1e45ec074e37c9420e6ad7cbd348e4d77cc070492c9313072c39c76`.
- Prozess-Offenlegung (P06): Der Pin wurde aus einem **preliminären** Exportlauf erstellt
  (`--allow-missing-pin`, temporäres Ausgabeverzeichnis außerhalb des Evidence-Baums,
  `recordEqualsPin=false`, ausdrücklich keine Evidenz); die beiden offiziellen Läufe
  wurden danach frisch ausgeführt und prüfen jeweils deep-JSON-Gleichheit mit dem Pin.
  Fixed Inputs, Whitelist und Akzeptanz blieben unverändert.
- Receipt: `data/proof-atlas/evidence/v26_freq_betarec_mem_ioo_b64ceaa0_0bf3722/receipt.json`,
  SHA-256 `cf4d01840bf5aa1740f9be42a6f74480f6dfd1565edc42d8ad76c47816a8a8fb`;
  alle eingebetteten Hash-Claims wurden nachgerechnet.
- Historie (per `git show` verifiziert): Zeilen 73–74 sind in `e033990`,
  `2dc7467` und HEAD byte-identisch (111 Bytes, Block-SHA-256
  `e9d579b118f58717cfd2c882f6d3ccbbe9003e140518424aa593862050a35d5e`).
  Evidence: `history-verification.json`, SHA-256
  `dc5676b5437d5f70012252878d25c2c1b902c1ba2107dafc6e0f657c3779c244`.
  Keine allgemeine Versionsunabhängigkeit darüber hinaus.
- Seite: `proofs/ssz-v26-freq-betarec-mem-ioo.html`, SHA-256
  `bf2970785bb0d99564cffb4679b8ed051d6a15bd62ab25e3573bb2a9f2869875`;
  Builder SHA-256 `239d1003ec64dcb1bfa3fc38e3b664883e5213b0f53ec51df0ff5dc9162a0e4f`,
  QA-Skript SHA-256 `2f7d6fe5a4c81f4f111ab29b42226adc2ea9b3ebfb00cb8040192a02764a7061`.
  Node-Syntaxcheck, byte-exakte Quellen-Einbettung und Playwright-Smoke (Presets, f₀-Slider,
  Player) sind grün; die vollständige QA mit Kurationsdatensatz ist ein separater späterer Lauf.
- Nicht behauptet: unabhängiger Nanoda-Replay, externe Drittprüfung,
  Gesamt-Repository-Build, allgemeine Versionsunabhängigkeit.

## 4. Unabhängiges Read-only-Review

Reviewer: `v26-betarec-mem-ioo-reviewer` (Explore-Konfiguration, read-only, L0-Hash-/Text-Audit;
keine Lean-Ausführung, kein Nanoda-Replay, keine externe Drittprüfung).

Abschlussbericht (Turn 3): **R1–R6 PASS**, keine P0/P1. R4 hatte genau einen
PENDING-Unterpunkt zur Git-Historie, der unten durch den Koordinator geschlossen ist.
Methode: sämtliche Dateien mit `read_file`, SHA-256 unabhängig in pure TypeScript
implementiert und gegen `sha256("abc")=ba7816bf…` sowie den Empty-Vector validiert;
kein bash, kein Lean-Lauf, kein Git, keine Dateiänderungen.

- **R1 Quelle: PASS.** Quell- und Dependency-Hashes unabhängig bestätigt; alle
  Zeilenpositionen (RecipDoppler 35–42, betaRec 47, fSum_pos 58, Komponenten
  64–66/68–71, Ziel 73–74) stimmen. Das einzige „sorry“ steht in einem Doc-Kommentar,
  kein echtes `sorry`.
- **R2 Kernel-Pin: PASS.** Pin-Hash und Framing bestätigt, genau ein Record;
  elaborierter Typ mit `betaRec`/`Set.Ioo`, 13 typeDeps/14 proofDeps nachgezählt,
  nur die drei Standardaxiome. Alle vier erwarteten Komponenten-proofDeps sind
  enthalten; `hfPlus`/`hfMinus`/`hf0`/`hprod`/`fSum_pos` sind nicht direkt enthalten.
- **R3 Reproduktion: PASS.** Alle sechs Artefakte run1/run2 byte-identisch;
  Receipt-, Fixed-Input- und Historien-Hashes sowie die eingebetteten Compile-,
  Export-, Probe- und Reproduktions-Hashes unabhängig bestätigt. `ok`,
  `recordEqualsPin`, `noSorryAx` true, Exit-Codes 0/0/0, Probe 41/41 Ziel zuerst
  ohne `sorryAx`, Compile `ENDE 0`, Roh-Export 162 Records, `target.jsonl`
  byte-gleich mit dem Pin. Olean-Hashes bleiben ausdrücklich Coordinator-Angaben,
  weil die Artefakte nicht im Evidence-Baum liegen. Der Block-Hash der Zeilen
  73–74 wurde zusätzlich unabhängig nachgerechnet (111 Bytes, `e9d579b1…`).
- **R4 Seite/Mathematik: PASS mit Historien-Vorbehalt.** HTML-Hash bestätigt;
  Schranken-Äquivalenzen `0<2a`/`0<2b`, alle fünf Beispielzeilen einschließlich
  f₊·f₋=f₀²=100, β(1/u)=−β(u), f₀-Unabhängigkeit und offene Endpunkte unabhängig
  bestätigt. Alle drei Gegenbeispiele/Degenerationsfälle sind korrekt und ohne
  Hypothesenunabhängigkeits-Overclaim. Drei Player-Schritte bilden den kurzen Term
  und die beiden Komponententheoreme ehrlich ab. Eingebettete Gesamtquelle nach
  HTML-Unescape byte-identisch; die angegebenen 21.582 Bytes stimmen.
- **R5 Goldset: PASS.** CSV-Hash bestätigt, genau P01–P08, sieben PASS/closed,
  P05 JUDGMENT/not-applicable mit Begründung, keine offenen P0/P1.
- **R6 Ehrlichkeit: PASS.** Seite, Receipt-Boundaries und Review-Dokument
  disklaimieren übereinstimmend fehlende Uhrenselektion, Messanordnung/Empirie,
  Nanoda-Replay, externe Drittprüfung, Gesamt-Repository-Build sowie allgemeine
  Hypothesen-/Versionsunabhängigkeit; spätere Rapiditätstheoreme werden nicht
  mitverifiziert. Keine Overclaims gefunden.

**Geschlossener Review-Vorbehalt Historie und Olean-Scope (P2-informational):**
Der Reviewer konnte ohne Git die Revisionsbehauptungen nicht selbst öffnen;
`history-verification.json` und der Block-Hash waren für ihn bereits intern konsistent.
Der Koordinator hatte die Zeilen 73–74 direkt per `git show` in
`e033990af3ba34e1dca1d2f21a4570ee6141f190`,
`2dc7467bae070633b8525f39697ec8c4ab312c8d` und HEAD
`0bf3722a4e9bb07344f3b615fa00cf148182b36c` verglichen: alle byte-identisch,
111 Bytes, Block-SHA-256
`e9d579b118f58717cfd2c882f6d3ccbbe9003e140518424aa593862050a35d5e`.
Evidence: `data/proof-atlas/evidence/v26_freq_betarec_mem_ioo_b64ceaa0_0bf3722/history-verification.json`
(SHA-256 `dc5676b5437d5f70012252878d25c2c1b902c1ba2107dafc6e0f657c3779c244`).
Damit ist der einzige fachliche Vorbehalt geschlossen; eine allgemeine
Versionsunabhängigkeit wird weiterhin nicht behauptet. Die Olean-Hashes bleiben
ausdrücklich Coordinator-Angaben, da die Build-Artefakte nicht im Evidence-Baum
aufbewahrt werden.

## 5. Schema-2-Integritätsaudit (acht Prinzipien)

Goldset: `data/proof-atlas/review/v26-freq-betarec-mem-ioo-principles.csv` (acht Zeilen P01–P08,
mit dem CSV-Modul geschrieben). Ergebnis: sieben PASS (L0) und Predictive Validation als
begründet nicht anwendbar (JUDGMENT, `not-applicable`, mit Begründung in `required-action`)
— reine algebraische Intervallmitgliedschaft ohne empirisches Modell. Keine offenen P0/P1-Befunde;
`openFindings=[]`. Die maschinelle Prüfung `integrity_audit_evidence` (fail-closed) lief gegen
Policy `docs/SCIENTIFIC_INTEGRITY.md`, dieses Review, das Goldset und `run1/reproduction.json`
grün (Goldset-SHA-256 `62410c7367ac11857346448f9ba52953a6586296dd54cf655cd5fdf13caea92c`).
Nach Einarbeitung des unabhängigen Reviews wird sie vor der Kurationsfreigabe erneut ausgeführt.

## 6. Scope-Grenzen

Verifiziert sind genau: die Theoremaussage `betaRec R ∈ Set.Ioo (-1 : ℝ) 1` und ihre Herleitung
aus den beiden Komponententheoremen, die exakten Beispiele, Grenzfälle und Gegenbeispiele,
die deklarationsbezogenen Kernel-/Axiom-Fakten am HEAD `0bf3722`, die Zwei-Lauf-Reproduktion
mit Pin-Gleichheit und die Byte-Identität der Zeilen 73–74 in genau den drei per `git show`
geprüften Fassungen. Die Seiten-Interaktionen werden separat versioniert browser-geprüft.
Nicht verifiziert und nicht behauptet: physikalische Uhrenselektion, Messanordnung,
empirische Bestätigung, allgemeine Hypothesenunabhängigkeit, spätere Rapiditätstheoreme,
Nanoda-Replay, externe Drittprüfung, RH/M1/SSZ-Aussagen.
