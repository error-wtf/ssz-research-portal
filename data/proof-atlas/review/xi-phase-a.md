# Unabhängiger Review für `a-8b6baf2f14` / `RHPhaseParity.A`

**Status: VERIFIED – zwei unabhängige mathematische Read-only-Reviews, jeweils `derivationVerified=true`, plus ein technischer Code-Review mit Follow-up.**
**Review-Zeitpunkt:** 2026-12-21T22:44–22:55Z
**Logikbefunde (Mathematik):** keine — alle sechs Herleitungsschritte gegen den Lean-Quelltext verifiziert.
**Sicherheitsbefunde:** keine (kein XSS, keine Secrets; ein privater Pfad im Receipt wurde vor Veröffentlichung sanitisiert).

Diese Freigabe betrifft nur die mathematische Herleitung und Darstellung dieser einen öffentlichen Definition. Sie ist kein RH-, Producer-, M1/T09- oder SSZ-Abschluss und ersetzt nicht die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- ID: `a-8b6baf2f14`
- Atlas-Name / Kernel-Name: `RHPhaseParity.A` (öffentlich, exakter FullName-Abgleich)
- Quelle: `forschung/riemann/xi/XiPhase.lean:46`
- Source-SHA-256: `504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6`
- Seite: `proofs/xi-phase-a.html`

## Unabhängige Reviewer und ihre Befunde

1. **`xi-math-review`** (ausführlich): alle sechs Herleitungsschritte zeilenweise gegen den Quelltext verifiziert; Beispielwerte unabhängig mit Euler-Maclaurin (anderer Algorithmus als die Browser-η-Reihe) nachgerechnet und bestätigt; Hardy-Z-Faktor inklusive Vorzeichen hergeleitet und numerisch bestätigt; Hashes, Commit-Pin und Axiom-Probe unabhängig verifiziert. `derivationVerified=true`. Befunde: (a) falsche Modul-Atribution `P_derivative` → XiTransverse statt XiPhase im Kurationsdatensatz; (b) Review-Status-Inkonsistenz zwischen Seite und Datensatz (transitorisch, siehe unten); Anregungen: Z(t)-Konvention nennen, recordCount=15 erläutern.
2. **`xi-math-review-compact`** (unabhängig kompakt): Kernargumente unabhängig verifiziert (Symmetrieargument, Kettenregel-Vorzeichen `Re(i·w)=−Im w`/`Im(i·w)=Re w` nachgerechnet, Laguerre-Ring-Identität symbolisch und mit Zufallstests numerisch bestätigt); Beispielwerte auf 50 Stellen mit mpmath bestätigt; Hardy-Z-Faktor unabhängig hergeleitet und auf 50 Stellen bestätigt (Diff ≤ 1e−52). `derivationVerified=true`. Befunde: dieselbe transitorische Status-Inkonsistenz; Anregungen: Attribution von `xi_eq_completed` vs. Mathlib-Aufklappung präzisieren, Zitat „The sign hypothesis remains open“ korrekt dem Doku-Kommentar von `rh_of_P` zuordnen.
3. **`xi-code-review`** (technisch): JS-Numerik durch unveränderte Ausführung des Original-Codes gegen unabhängige 50-stellige mpmath-Referenz verifiziert (Euler-Transformation mit Vorzeichen `(-1)^k`, Lanczos+Reflexion korrekt; Übereinstimmung ~1e-15 bei kleinen |t|, ~1e-8 am Rand t=±30; kein NaN/Infinity in [−30,30]); Player-Logik fehlerfrei; QA-Skript mit algorithmisch unabhängiger Referenz und sinnvollen Toleranzen; kein `innerHTML`/XSS, keine Secrets. Befunde: transitorische Status-Inkonsistenz, Präzisionshinweis für große |t|, QA-Robustheit (Abbruch beim ersten Fehlschlag), `manual`-Flag wird nicht zurückgesetzt.

## Einarbeitung der Review-Befunde

1. **Modul-Atribution korrigiert:** `P_derivative` steht in XiPhase.lean:74 (nicht XiTransverse); Kurationsdatensatz Schritt 6 und Laguerre-Panel der Seite präzisiert (`P` definiert in XiTransverse, `P_derivative`/`laguerre_boundary`/`laguerre_limit` in XiPhase).
2. **Attribution `xi_eq_completed` präzisiert** (Seite Definitionspanel, Player-Schritt 1, Kurationsdatensatz Schritt 1): `xi_eq_completed` liefert `s(s−1)/2·completedRiemannZeta s`; die klassische Form `π^(−s/2)·Γ(s/2)·ζ(s)` folgt durch Aufklappen der Mathlib-Definition.
3. **Zitat-Zuordnung geschärft:** „The sign hypothesis remains open“ ist der Doku-Kommentar des vollen Halbebenen-Tors `rh_of_P`; die Seite sagt das jetzt explizit.
4. **Z(t)-Konvention genannt:** Z(t) = e^{iθ(t)}·ζ(½+it) mit θ(t) = Im log Γ(¼+it/2) − (t/2)·log π.
5. **Präzisionshinweis ergänzt:** Browser-Genauigkeit ~Maschinengenauigkeit für kleine |t|, ~1e-8 relativ für |t|→30 (Euler-Transformierte K=60); im Explorer-Panel dokumentiert.
6. **recordCount=15 erläutert** in receipt.json (13 Deklarationen + 2 compiler-erzeugte eq_1-Lemmas; nur der A-Record geht in den Ingest).
7. **Privacy:** absoluter lokaler Pfad im Receipt sanitisiert (Hash-Pin in der Kuration nachgezogen); `check_secrets.py` sauber.
8. **Review-Status-Inkonsistenz (transitorisch):** Die Seite trug den Review-Badge bereits vor Abschluss der Reviews. Nach diesem Dokument und der Finalisierung des Kurationsdatensatzes (`review.status=verified`, `derivationVerified=true`) sind Seite, Datensatz und Dateisystem konsistent; ein Follow-up des Code-Reviews bestätigt den Endzustand.

## Maschinelle Evidenz

- Frischer Compile von XiCenter, XiTransverse, XiPhase aus der Quelle mit `-DwarningAsError=true` (Lean v4.35.0-rc4); Abhängigkeits-Olean-Cache integer gegen die Quittung des strengen Volldiagnose-Nanoda-Replays desselben Tages geprüft (Quelle `91657a9`, mathlib `2da3ab0`); XiPhase selbst ist dort als `STRENG_NANODA` geführt (13 Deklarationen nanoda-nachgerechnet, Quell-Hash byte-identisch).
- Kernel-Export `trustLevel=0`: genau ein Record `RHPhaseParity.A`, Typ `Real → Real`, `typeDeps=[Real]`, Axiome nur `propext`, `Classical.choice`, `Quot.sound`; voller Modulexport (15 Records) bleibt in der Evidenz erhalten.
- Frische `#print axioms`-Probe für A, A_real, X_deriv_axis, A_derivative, A_second, laguerre_boundary, laguerre_limit: nur die drei Standardaxiome.
- Deklarationsspezifische Browser-/Mathematik-QA: **59/59 Checks** mit unabhängiger 50-stelliger mpmath-Referenz (A, A′, A″, L an t=0/5/10 und den Nullstellenordinaten), Kreuzcheck zweier unabhängiger Browser-Berechnungen von A′, Numerisch-Null-Checks für Im ξ (A_real) und Re X′ (X_deriv_axis), Geradheits-Konsistenz, Player- und Mobile-Checks; keine Konsolen-, Seiten- oder Response-Fehler. Report: `data/proof-atlas/qa/xi-phase-a-local/xi-phase-a-report.json`.

## Scope

Es werden keine RH-, arithmetischen Producer-, Poisson–Fourier-, M1/T09- oder SSZ-Abschlüsse behauptet. Das Vorzeichentor `rh_of_P_region` bleibt eine bedingte Implikation mit offener Voraussetzung. Alle Browserwerte sind Gleitkomma-Approximationen; die formalen Aussagen bleiben an die verlinkten Lean-Quellen und Kernel-Records gebunden.
