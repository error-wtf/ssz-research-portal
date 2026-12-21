# Unabhängiger mathematischer Review für `a-4ca9f74256` / `ThetaSeriesDifferentiation.A`

**Status: VERIFIED – zwei unabhängige Read-only-Reviews, jeweils `passed=true` und `derivationVerified=true`.**
**Review-Zeitpunkt:** 2026-12-21T22:21:19Z
**Logikbefunde:** keine
**Sicherheitsbefunde:** keine

Diese Freigabe betrifft nur die mathematische Herleitung und Darstellung dieser einen privaten Definition. Sie ist kein RH-, Producer-, M1/T09- oder SSZ-Abschluss und ersetzt nicht den separaten Code-Review oder die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- ID: `a-4ca9f74256`
- Atlas-Name: `ThetaSeriesDifferentiation.A`
- Kernel-Name: `_private.ThetaSeriesDifferentiation.0.ThetaSeriesDifferentiation.A`
- Quelle: `eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean:113`
- Source-SHA-256: `f65d0adbb8fe243db10b42871e47db03f9a440f15f9cf14f792b393ff61c45f5`
- Seite: `proofs/theta-a.html`

## Unabhängige Reviewer

1. **`a-math-review`**: prüfte die vollständigen Quellmodule, Seite, QA-Skript und Report, Kernel-Record, Replay-Receipt und Kurationsdatensatz. Ergebnis: `passed=true`, `derivationVerified=true`, `logic_errors=[]`, `security_concerns=[]`.
2. **`a-math-review-compact`**: unabhängiger kompakter Read-only-Review der relevanten Quellabschnitte, Seite, Kuration und QA-Report ohne Shell. Ergebnis ebenfalls `passed=true`, `derivationVerified=true`, `logic_errors=[]`, `security_concerns=[]`.

Beide Reviewer bestätigten unabhängig:

- die Entfaltung zu `A(x)=1+2·∑′_n exp(−π(n+1)²e^{2x})` einschließlich `k=0`, `negExp` und `modeParameter`;
- `weightedLogTheta(x)=W(x)·A(x)` und das Kürzen mit `W(x)=exp(x/2)≠0`;
- Vorzeichen und Faktoren der Kette `gaussianMoment_hasDerivAt`, `hv`, `hg` und `hA`;
- die Restgliedschranke `0≤A−A_N≤exp(−πyN²)/(πyN)` für `y=exp(2x)>0`, `N≥1`, einschließlich Integralvergleich und Faktor 2;
- die Grenzfall- und `y=0`-Argumente sowie ihre Kennzeichnung als informelle Analyse, nicht als separate Lean-Theoreme;
- Zahlenbeispiele, Player-/Quell-Snippets, private Kernel-Bindung und Scope-Aussagen.

## Maschinelle Evidenz

- Frischer Replay von sechs Modulen mit gepinnten Abhängigkeiten, `-DwarningAsError=true` und negativer Axiom-Kontrolle: `data/proof-atlas/evidence/theta_a_replay_91657a9/receipt.json`.
- Kernel-Export mit `trustLevel=0`: `data/proof-atlas/kernel-exports/theta_a.jsonl`; der vollständige Modulexport bleibt unter `data/proof-atlas/evidence/theta_a_replay_91657a9/kernel-export-full.jsonl` erhalten, wird aber nicht vollständig in den Ingest übernommen.
- Elaborierter Typ `Real → Complex`; Typabhängigkeiten `Real`, `Complex`; nur `propext`, `Classical.choice`, `Quot.sound`.
- Deklarationsspezifische Browser-/Mathematik-QA nach den Review-Hinweisen: **41/41 Checks**, keine Konsolen-, Seiten- oder Response-Fehler. Report: `.qa-output/theta-a/report.json` (Arbeitsnachweis); die öffentliche QA wird nach Deployment separat versioniert.

## Review-Hinweise und ihre Behandlung

1. **Zirkularität der Zahlenreferenz:** Vier Vergleiche gegen eine unabhängige 80-stellige `Decimal`-Referenz mit literalem π wurden ergänzt. Hardcodierte Literale, finite Differenzen und beide Reviewer bleiben zusätzliche Gegenproben.
2. **Trivialer Tail-Test bei `x=0`:** Ein sichtbarer Fall `x=-2, N=12` wurde ergänzt; die Differenz zur unabhängig berechneten `N=240`-Summe ist größer als `1e-6` und liegt innerhalb der Schranke.
3. **Limes-Formulierung:** Die Seite sagt jetzt präzise, dass der Limes inferior von `A` für jedes feste `M` mindestens `1+2M` ist.
4. **`W._proof_1`:** Die Seite erklärt den Record als compiler-erzeugten Literalnachweis `(1+1).AtLeastTwo` für die `2` in `W`, nicht als Theta-Voraussetzung.
5. **Replay-Zitat:** Die Seite zitiert jetzt direkt die Receipt-Felder (sechs Modul-Stages, 19 Axiom-Reports, `negative_control_pass=true`) statt eine nicht in der Receipt stehende Logzeile als Receipt-Inhalt auszugeben.
6. **Veralteter Modulkopf:** als separater Quelldokumentationsbefund unten vermerkt; die Quelle und ihr Hash wurden nicht verändert.

## Separate Quelldokumentationsbefunde – nicht durch diese Seite gelöst

Der Modulkopf von `ThetaSeriesDifferentiation.lean` ist nach Reviewer-Befund veraltet: Er bezieht sich auf ein nicht vorhandenes `_sum`-Lemma, bezeichnet die Serienidentifikation als offene Verpflichtung, obwohl `logThetaDifferential_eq_series` sie beweist, und schreibt `J(exp x)` statt des tatsächlichen Arguments `J(I·(exp x)²)`. Diese Punkte werden auf der Proof-Seite nicht wiederholt. Eine Korrektur im Quellrepository würde den Source-Hash ändern und ist ein eigener, danach neu zu kurierender Arbeitsauftrag.

## Separater Code-Review (Technik, nicht Mathematik)

1. **`a-code-review` (v1):** `passed=true`, `security_concerns=[]`, `logic_errors=[]`. Drei Vorschläge wurden danach umgesetzt: Duplikate interner Kernel-Namen werden mit `None` markiert und abgelehnt statt "last wins"; abgelehnte Overrides speichern `rejectedKernelName` statt eines wie gebunden wirkenden `kernelName`; der Player-Preset-Index in `proofs/theta-a.html` wird auf den gültigen Bereich begrenzt. Ein Negativtest zeigte außerdem, dass bei ungültiger Namensendung der öffentliche statt des versuchten Kernel-Namens protokolliert wurde; die Rückgabe meldet jetzt den tatsächlich versuchten Namen.
2. **`a-code-review` (v2, Follow-up nach den Härtungen):** erneut `passed=true`, `security_concerns=[]`, `logic_errors=[]`. Der Reviewer bestätigte das Delta als fail-closed (Duplikat-Vergiftung bleibt bestehen, `select_kernel_record` lehnt `None`-Records ab, neuer Negativtest würde unter last-wins fehlschlagen) und den real unverändert einzigen semantischen Diff `a-4ca9f74256` mit `kernelMatchBasis=curation-private-name-v1`.

Nicht übernommene, nicht blockierende Follow-up-Härtungen (als eigene künftige Arbeitseinheit dokumentiert, in dieser Einheit nicht rekursiert):

- Der gepinnte `curation.kernelEvidence.sha256` wird zur Match-Zeit in `select_kernel_record` noch nicht gegen die Export-Datei verifiziert; der Pin wird derzeit nur durch die externe Hash-Prüfung in der Evidenz erzwungen.
- Der Modul-Check vergleicht `Path(file).stem` mit `record.module`, weil das Exportformat bare Stems verwendet; bei gleichnamigen Dateien in verschiedenen Verzeichnissen wäre ein voller Modulpfad präziser.
- Typ-Hygiene: `internal_kernel_map: dict[str, dict]` ist nach der `None`-Markierung als `dict[str, dict | None]` annotierbar.
- Defensive Prüfung, ob `event.detail` im Preset-Guard undefined ist (_proof-page.js dispatcht laut grüner 41/41-QA immer integer-detail_).

## Scope

Es werden keine RH-, arithmetischen Producer-, Poisson–Fourier-, M1/T09- oder SSZ-Abschlüsse behauptet. Endliche Browsersummen und Gleitkommawerte sind Approximationen; die formalen Aussagen bleiben an die verlinkten Lean-Quellen und Kernel-Records gebunden.
