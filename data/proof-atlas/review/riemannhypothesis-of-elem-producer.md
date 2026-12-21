# Unabhängiger Review – riemannHypothesis_of_elem_producer

**Datum:** 2026-12-21
**Reviewer:** `a11-review`, read-only Subagent, getrennt vom Seitenautor
**Quellrevision:** beweise@91657a998625fdf77502494b60793dad094ee4cc
**Geprüfter Geltungsbereich:** ausschließlich die bedingte Implikation `hprod → RiemannHypothesis`

## Ergebnis

Die sechs Herleitungsschritte sind auf Quelltextebene als bedingte Implikation kohärent. `derivation_verified` darf deshalb nur für diese Implikation gesetzt werden. Die Producer-Annahme `hprod` bleibt ausdrücklich offen; es gibt keinen unbedingten RH-Beweis.

## Vom Reviewer verlangte und nun ausgeführte Korrekturen

1. **R1 – Beleglücke:** Das öffentliche Beweisprotokoll wurde durch einen vollständigen frischen Lauf ersetzt. Es enthält alle 14 `COMPILE_OK`-Zeilen, die Lean-Kommandos mit `-DwarningAsError=true`, `#print RiemannHypothesis`, vier `#check`-Zieltypen, vier `#print-axioms`-Ausgaben, `A11_FRESH_VERIFY_OK modules=14` und `PROCESS_EXIT=0`.
2. **R2 – Endtaktik:** Die Seite zeigt im letzten Codeblock `linarith`, passend zu `ZetaPoleFactor.lean`.
3. **R3 – Funktionalgleichung:** Schritt 6 erklärt nun zuerst den Nachweis `ζ(1−ρ)=0`, einschließlich Nichtverschwinden von `2·(2π)^(-w)Γ(w)cos(πw/2)` und des ganzzahligen `k`-Widerspruchs, bevor die obere Schranke übertragen wird.
4. **R4 – Taylor-Invariante:** Schritt 3 beschreibt Integrabilität und Kugelgleichheit jetzt als gekoppeltes Invariantenpaar; die Holomorphie folgt aus der Integrabilitätsfamilie.
5. **Präzision:** Schritt 5 spricht von jeder Nullstelle `ρ≠1`, passend zu `hno_gt`.

## Formale Gegenprüfung durch den Coordinator

- Frischer Kompilierlauf in einem separaten Build-Verzeichnis, Exit 0, 14/14 Module.
- `#print RiemannHypothesis` bestätigt die erwartete Mathlib-Definition; die Quelldefinition liegt in `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`.
- Axiome der vier zentralen Endpunkte: ausschließlich `propext`, `Classical.choice`, `Quot.sound`.
- Öffentliches Build-Log: `data/proof-atlas/evidence/rh_a11_fresh_91657a9.log`
  SHA-256: `1413b855fa4a9637967c36f25aca297c3c02850d4ad8d8bbc9c126df1825d86d`.
- Datenschutzredaktion: Ausschließlich absolute lokale Toolchain-, Build- und Repositorypfade wurden durch neutrale Platzhalter beziehungsweise repositoryrelative Pfade ersetzt; Kompilier-/Axiomausgaben und Exit-Stände blieben unverändert. Der Hash oben bezieht sich auf diese veröffentlichungsfähige Fassung.

## Grenzen des Reviews

Der Subagent konnte selbst nicht kompilieren; die Kernelwiederholung wurde separat vom Coordinator ausgeführt und ist oben verlinkt. Die klassische Richtung `RH ⇒ gewichtete Mertens-Schranke` ist nicht im Repository formalisiert. Die Seite behauptet deshalb zu Recht keine nachweisbar schwächere Producer-Bedingung und keine eigenständige RH-Schließung.
