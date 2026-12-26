# Lokale QA-Evidenz — `proofs/totderiv-a1-3195a7bc.html` (Einheit `a1-3949f7f4d5`)

Deklaration: `TotDeriv.a1` (`noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2`),
indexiert aus der Originalvorlage `projekte/mathverify/Mathverify/E067B2A3Derivative.lean`
(SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, Zeile 99,
byte-identische Kopie unter `eigen/ssz/Mathverify/E067B2A3Derivative.lean`).

**Zentraler ehrlicher Befund dieser Einheit:** Die projekte-Datei­fassung kompiliert als
Ganzes **nicht** (frischer Compile mit `-DwarningAsError=true`: 9 Fehler in den Zeilen
78, 80, 88, 116, 128, 131, 151, 168, 186 — ausschließlich in Theorem-Beweisskripten,
keiner in den Slot-Definitionszeilen 99–102). Die Seite dokumentiert das ausdrücklich;
es wird kein Compile-/Replay-/Nanoda-Erfolg für diese Fassung behauptet. Formale Evidenz
siehe `data/proof-atlas/evidence/a1_totderiv_projekte_91657a9/`.

## Inhalt

- `totderiv-a1-3195a7bc-report.json`: **165/165 Checks grün** lokal gegen
  `http://127.0.0.1:46065` (QA-Skript `scripts/qa_totderiv_a1_3195a7bc_page.py`).
  Referenzen unabhängig mit exakter rationaler Arithmetik (`fractions.Fraction`)
  nachgerechnet; φ-Preset mit mpmath. Abgedeckt: Kernel-Record-Fakten, Compile-Log-
  Fehlerzeilen gegen unabhängige Erwartungstabelle, Ehrlichkeits-Marker (Badge ohne
  STRENG_NANODA, VORLAGE_GEPRUEFT, byte-identisch, alle 9 Fehlerzeilen, jede
  STRENG_NANODA-Erwähnung an die Korrekturfassung gebunden oder ehrlich negiert),
  byte-treuer eingebetteter Lean-Quelltext (Vergleich mit Originaldatei), Slot-Explorer
  (Defaults, φ-Preset, q=0, Extreme, exakte Referenzen), Versionskomparator (alle 16
  Theorem-Buttons gegen unabhängige Defekt-Tabelle), Proof-Player (6 Schritte, Presets,
  manuelle Parameter, Reset), Mobile 390 px, keine Konsolen-/Seiten-/Response-Fehler.
- `totderiv-3195-slots-desktop.png`, `totderiv-3195-version-desktop.png`,
  `totderiv-3195-mobile.png`: Browser-Screenshots (Slot-Explorer, Versionskomparator
  mit defektem Satz, Mobile).
- `content-hashes.json`: SHA-256-Pins der Seite (final:
  `0416c179e1c13b2e87a10933f286f3bc8dc5cb0da6df6d60bb534eb4135a357e`), des Reports,
  der Screenshots und der Fault-Injection-Reports.
- `fault-injection/`: zwei Negativnachweise, dass die QA tatsächlich prüft (Details dort).

Die öffentliche Verifikation (HTTP 200, byte-identischer Remote-Hash, öffentliche
QA-Läufe) ist in `data/proof-atlas/qa/public-<commit>/` versioniert (Follow-up-Commit).
