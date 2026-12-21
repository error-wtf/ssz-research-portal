# Unabhängiger Review – vier individuelle V27-Beweisseiten

**Datum:** 2026-12-21
**Reviewer:** `v27-review`, read-only Subagent
**Quellrevision:** beweise@91657a998625fdf77502494b60793dad094ee4cc
**Umfang:** `tick_unit_circle`, `betaOfRatio_mul`, `fixed_budget_step`, `fixed_budget_not_closed`

## Ergebnis

Alle vier Theoremaussagen, Herleitungen und Gegenrechnungen sind als mathematische Ableitungen bestätigt. `derivation_verified` wird für jede der vier Herleitungen separat gesetzt, nachdem die vom Reviewer verlangten Korrekturen R1–R4 und die Präzisierungen eingearbeitet wurden.

## Korrekturen

- **R1:** Die Evidenztabellen nennen jetzt den tatsächlich vorhandenen elaborierten Typ und Axiomeintrag in `v26_sagnac.jsonl` sowie den Exporter, statt einen nicht im JSONL enthaltenen `trustLevel`-Eintrag zu behaupten.
- **R2:** `betaOfRatio_mul` unterscheidet jetzt die tatsächlich verbrauchten Hypothesen `h1/h2` von der im finalen `rw` nicht benötigten Zusatzhypothese `h12`.
- **R3:** `fixed_budget_step` erklärt die Subtraktion ausdrücklich erst nach dem Cast in ℝ; abgeschnittene ℕ-Subtraktion wird nur in den Summenidentitäten verwendet.
- **R4:** `hNpos` ist jetzt im dargestellten Beweis enthalten.
- **Präzisierungen:** `hsq` wird erst in Schritt 3 verwendet; bei genau einer Null gilt die Einheitskreisidentität weiter und nur `a=b=0` ist singulär; die Nennerpositivität bei `betaOfRatio_mul` folgt direkt aus der geschlossenen Form; die SVG-Nullposition wurde korrigiert.

## Frische formale Gegenprüfung durch den Coordinator

- `RationalLorentzGroup.lean` und `DiscreteSagnacTicks.lean` mit `-DwarningAsError=true` frisch kompiliert.
- `#check` für alle vier Endpunkte erfolgreich.
- `#print axioms` für alle vier Endpunkte: ausschließlich `propext`, `Classical.choice`, `Quot.sound`.
- Ergebnis: `V27_FRESH_VERIFY_OK modules=2 endpoints=4`, `PROCESS_EXIT=0`.
- Öffentliches Protokoll: `data/proof-atlas/evidence/v27_four_fresh_91657a9.log`
  SHA-256: `7cd9bcc6e39fc58a54930a309e8c7f4c435979637878d2a3018e9d100a549a28`.

## Grenzen

Der Subagent führte keine eigene Kompilierung und keinen Browsertest aus. Die frische Kompilierung wurde separat vom Coordinator ausgeführt. Browserinteraktion und responsive Darstellung werden in einem eigenen QA-Protokoll mit Screenshots geprüft. Physikalische Interpretationen über die formalen Tick-Definitionen hinaus sind nicht Gegenstand dieser Verifikation.
