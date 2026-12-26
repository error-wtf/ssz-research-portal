# Compile-Probe für `a3-43f9fddf88` / `TotDeriv.a3` (projekte-Fassung 3195a7bc…) — NUR Probe, KEINE Kuration

**Scope:** ausschließlich Dokumentation des Compile-Verhaltens der Originalvorlage und Sicherung des Wiedereinstiegspunkts. Das Queue-Item `a3-43f9fddf88` bleibt **unkuratiert**; es wird kein STRENG_NANODA-/Nanoda-Status und kein Kernel-Export für diese Dateifassung behauptet. Kein RH-/M1/T09-/SSZ-Abschluss.

## Gegenstand

- Queue-Item: `a3-43f9fddf88`, Deklaration `TotDeriv.a3` (noncomputable def, Zeile 101)
- Datei: `projekte/mathverify/Mathverify/E067B2A3Derivative.lean` (197 Zeilen, `import Mathlib`)
- Source-SHA-256: `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a` (gegen Queue-Pin, Datei und Strict-Replay-Quittung verifiziert)
- Quell-Commit: `91657a998625fdf77502494b60793dad094ee4cc`

## Zentrales Ergebnis (frischer Compile, `-DwarningAsError=true`, Lean v4.35.0-rc4)

Die Gesamtdatei **kompiliert nicht**: Exit-Code 1, kein olean erzeugt. **9 Fehler**, alle in Theorem-Beweisskripten, keiner in den Slot-Definitionen:

| Zeile | Fehler |
|---|---|
| 78, 88, 116, 128, 131 | `No goals to be solved` |
| 80 | `simp` made no progress |
| 151, 168, 186 | Tactic `rewrite` failed: Did not find an occurrence of the pattern |

Fehlerzeilen: 78, 80, 88, 116, 128, 131, 151, 168, 186. Da Fehler **nach** Zeile 102 auftreten, hat Lean die Verarbeitung über die Slot-Definitionen (Zeilen 99–102, inkl. `a3` in Zeile 101) hinaus fortgesetzt — die Definitionen elaborieren fehlerfrei; die Defekte betreffen ausschließlich die Beweisskripte. Vollständiges Log: `compile-attempt-E067B2A3Derivative.log` (SHA-256 `aebde72e…`, in `probe.json` gepinnt).

## Version-spezifische Fakten, die vorliegen

- Die Deklarationszeile `noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q` ist in **allen drei Dateifassungen byte-identisch** (Line-SHA-256 `6a918237…`, in `probe.json` je Datei gepinnt): projekte (`…:101`), eigen/ssz (`…:101`), Korrekturfassung 7d005c89… (`…:100`).
- projekte und eigen/ssz sind als **ganze Dateien byte-identisch** (cmp).
- Strict-Replay-Referenz (hash-gepinnte Volld-Quittung): projekte-Fassung nur **VORLAGE_GEPRUEFT**; Korrekturfassung 7d005c89… ist **STRENG_NANODA** (exit 0).

## Dokumentierter Wiedereinstiegspunkt

Der Standardpfad (Gesamt-Compile → Kernel-Export → Axiom-Probe → Replay) ist für diese Dateifassung blockiert. Zwei ausführbare Wege, in der Präzedenz-Einheit `a1-3949f7f4d5` (gleiche Datei, Deklaration `TotDeriv.a1`, LEVEL 10 erreicht) etabliert:

1. **Vorrangig (in diesem Checkpoint durchgeführt):** Kuratierung der Korrekturfassung 7d005c89… — Queue-Item `a3-a9227694a0`, kompiliert sauber, STRENG_NANODA, volle frische Evidenz möglich.
2. **Alternativ später:** Minimal-Excerpt-Ansatz für die 3195a7bc-Fassungen (projekte + eigen/ssz, byte-identisch → gemeinsame Seite wie bei `proofs/totderiv-a1-3195a7bc.html`): byte-identische Deklarationszeile + Minimal-Auszug-Compile + empirische Record-Identität mit dem aus der Korrekturfassung kompilierten Export, mit ausdrücklicher Dokumentation des Gesamt-Compile-Fehlschlags auf der Seite.

Maschinelle Details, alle Hashes und die Quittungs-Referenzen: `probe.json`.
