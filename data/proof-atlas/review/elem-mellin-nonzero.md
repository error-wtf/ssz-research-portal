# Unabhängiger Review – elemMellinClosed_ne_zero_of_re_ne_zero

**Datum:** 2026-12-21
**Reviewer:** `mellin-nonzero-review`, unabhängiger Read-only-Subagent
**Quellrevision:** beweise@91657a998625fdf77502494b60793dad094ee4cc
**Quell-SHA-256:** `50b32ac98a5bf130e99190610930c712a9ef47d5cfe4df45c0d6d94663288d74`
**Review-Ergebnis:** passed=true; vier minor-Befunde, alle vom Coordinator eingearbeitet

## Mathematisch geprüfter Umfang

Der Reviewer bestätigte die fünf Herleitungsschritte zeilenweise gegen `ElementaryMellinKernel.lean:136-157`:

1. `s.re≠0` impliziert `s≠0` und reduziert die definierte Fallunterscheidung.
2. `Complex.cpow_def_of_ne_zero` und `Complex.exp_ne_zero` zeigen `(eA:ℂ)^s≠0`.
3. `Complex.norm_cpow_eq_rpow_re_of_pos` liefert `‖(eQ:ℂ)^s‖=eQ^(s.re)`.
4. Aus `(eQ:ℂ)^s=1` folgen `eQ^(s.re)=1`, dann `s.re·log(eQ)=0` und wegen `log(eQ)>0` der Widerspruch `s.re=0`.
5. `pow_ne_zero`, `sub_ne_zero`, `mul_ne_zero`, `neg_ne_zero` und `div_ne_zero` schließen den Quotienten.

Die exakte Gegenbeispielsfamilie `sₖ=2πik/log(q)` wurde einschließlich `k=0` und der definierten Wertsetzung `F(0)=0` bestätigt. Die Verwendung in `ZetaPoleFactor.lean:212` wurde ebenfalls bestätigt. Es gibt keine RH-, Producer- oder separat formal bewiesene Hebbarkeits-Überbehauptung.

## Formale Evidenz

- Kernel-Export: elaborierter Typ `∀ {s : Complex}, Ne s.re 0 → Ne (RH.A11.Elem.elemMellinClosed s) 0`.
- Frische Deklarationsprüfung: Lean v4.35.0-rc4, `-DwarningAsError=true`, `PROCESS_EXIT=0`.
- Axiome: ausschließlich `propext`, `Classical.choice`, `Quot.sound`.
- Öffentliches Prüfprotokoll: `data/proof-atlas/evidence/elem_mellin_nonzero_fresh_91657a9.log`
  SHA-256: `50536c7eff071740e2e60278e27e8cd8c211fb589b3ff85fe8d8fc54e353cd5e`.

## Minor-Befunde und ausgeführte Korrekturen

1. **Zeilenanker:** Der Quellenlink wurde von `#L136-L161` auf das tatsächliche Theoremintervall `#L136-L157` korrigiert.
2. **Modulkopf-Drift:** Die Seite und `scopeNote` listen jetzt alle vier Abweichungen: `elemMellin_explicit` versus `elemMellin_eq_closed`, der abweichende Name/Typ in Punkt 6, das fehlende `elemMellin_limit_zero` und `elemT_eq_two_interval_sum` versus das anders formulierte `elemT_term_support`. Eine Quellkorrektur bleibt ein separater Auftrag und wurde nicht stillschweigend mit dieser Portaländerung vermischt.
3. **Familienheuristik:** Die toleranzbasierte Positive-Meldung wurde durch eine exakte Double-Ganzzahlprüfung ersetzt. Near-Misses werden nicht mehr als Familienmitglieder ausgegeben; `s=0` erhält eine eigene definitionsbezogene Meldung ohne irreführenden Rundungshinweis.
4. **Review-Datei:** Diese Datei beseitigt die zuvor geplante, noch nicht auflösbare Evidenzreferenz.

## Technische Gegenprobe nach den Korrekturen

`scripts/qa_elem_mellin_page.py`: **16/16 Checks bestanden**, keine Konsolen- oder Seitenfehler. Enthalten sind eine unabhängige Python-Komplexauswertung, positive und negative Realteile, das k=1-Gegenbeispiel, `s=0`, ein Near-Miss, Proof-Player-Synchronisation und mobiles Layout bei 390 px ohne horizontale Überbreite.

Die später hinzugefügten Favicon-Links betreffen ausschließlich den HTML-Head und ändern keine mathematische Herleitung oder Beweislogik.

## Grenze

`derivationVerified=true` bezieht sich auf die deklarationsbezogene Herleitung dieses einen Satzes. Es bedeutet weder öffentliche Erreichbarkeit noch 14/14-Vollständigkeit und schließt keine offene RH-, Poisson–Fourier-, M1/T09- oder SSZ-Verpflichtung.
