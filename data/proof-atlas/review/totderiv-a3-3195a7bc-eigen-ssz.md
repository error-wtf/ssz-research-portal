# Review — `a3-e924cab95c` / `TotDeriv.a3` (eigen/ssz-Indexierung, Dateifassung 3195a7bc…)

**Status: VERIFIED — zwei unabhängige Read-only-Reviews dieser Einheit, beide `derivationVerified: true` und `fitnessUrteil/MathUrteil: "tragfaehig"`; alle Befunde vor dem ersten Commit eingearbeitet (siehe „Eingearbeitete Befunde").**
**Review-Zeitpunkt:** 2026-12-22 (Einheit nach Checkpoint-Fortschreibung)

Dieses Dokument belegt die unabhängige mathematische und Fitness-/Ehrlichkeits-Prüfung der Kurations-Einheit `a3-e924cab95c` (Deklaration `TotDeriv.a3`, indexiert aus `eigen/ssz/Mathverify/E067B2A3Derivative.lean:101`, Source-Hash `3195a7bce959c8f5`, Voll-Hash `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, Quell-Commit `91657a998625fdf77502494b60793dad094ee4cc`). Es ist **kein** RH-, Producer-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschluss und ersetzt nicht die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- **Neue Seite:** `proofs/totderiv-a3-3195a7bc.html` (finale SHA-256 `b97e072d61f2be09474779caaac9c2aee3d34f330ab1d76251e5b3c3b970beeb`, erzeugt allein durch den versionierten Generator, nie von Hand editiert).
- **Kurationsdatensatz:** `data/proof-atlas/curation/a3-e924cab95c.json` (`publicEvidence: null` vor Deployment).
- **Evidenz:** `data/proof-atlas/evidence/a3_totderiv_3195a7bc_91657a9/` (Receipt finale SHA-256 `cad80ad576594240cbbcafee53b5575da86b6aff4e65aafaea279ec006099ab0`).
- **Quelle:** `eigen/ssz/Mathverify/E067B2A3Derivative.lean` (197 Zeilen), per `cmp` byte-identisch mit `projekte/mathverify/Mathverify/E067B2A3Derivative.lean`.
- **QA-Skript:** `scripts/qa_totderiv_a3_3195a7bc_page.py` (parametrisiert aus `scripts/qa_totderiv_a3_page.py`).

## Unabhängige Reviewer und ihre Urteile

### 1. `a3-3195a7bc-math-review` (mathematischer Read-only-Review) — `derivationVerified: true`, `mathUrteil: "tragfaehig"`
- **Quell-Integrität frisch gerechnet:** SHA-256 der Quelle exakt der Pin, 197 Zeilen, eigen/ssz == projekte (ganze Datei), Slot-Zeilen in allen drei Fassungen byte-identisch.
- **Zeilennummern:** 22/22 Claims programmatisch gegen die Quelle geprüft (structure 22, zero' 29, one 34, nat_const 39, neg_one 49, const_mul 57, inv_const 63, div_two 74, div_four 84, sq 93, a1 99, a4 100, a3 101, a3closed 102, a3_eq_closed 105, deriv_scale_q1/q2 110/122, deriv_a3_prule 135, deriv_a3_eq_closed 157, deriv_a3closed_explicit 163, deriv_forms_consistent 177, end 189, #print 191–197).
- **Compile-Fehler-Zuordnung:** alle 9 Fehler (78, 80, 88, 116, 128, 131, 151, 168, 186) programmatisch dem umschließenden Theorem zugeordnet und mit der Seiten-Zuordnung abgeglichen (9/9 korrekt); fehlerfreie Zonen 99–102, 105–109, 157–162 bestätigt; Defekt-Ursachen („No goals to be solved" = überzähliger Taktik-Schritt; rw-Fehler 151: Subtraktion vs. `hadd`-Addition) entsprechen dem Log wörtlich.
- **Mathematik exakt nachgerechnet (rationale Arithmetik):** a1(2,4)=−8, a4(1,4)=2, Term1=12, Term2=−4, a3(2,3,1,4)=8=a3closed, Residuum 0; (1,2,3,5): a3=a3closed=−5; Ableitungs-Default: D(a1)=−69/2, D(a4)=−7/2, Weg A = Weg B = 513/4 = 128,25, Differenz 0; Ring-Identität symbolisch (Koeffizientenvergleich) und auf 5 zufälligen rationalen Tupeln numerisch bestätigt; Grenzfälle r=0/q=0 korrekt.
- **Seiteninhalt:** 6 Player-Schritte mathematisch korrekt; alle quoted Lean-Zeilen wörtlich in der Quelle; eingebettete Gesamtquelle byte-identisch (6586 Zeichen); JS-Labore implementieren die beschriebenen Formeln; Presets tun, was die Labels sagen; Grenzfall-Behauptungen korrekt.
- **Datensatz:** alle Zeilennummern und Rechenwerte in derivation (7 Schritte), explanation, scopeNote verifiziert; Ehrlichkeitsgrenzen eingehalten.

### 2. `a3-3195a7bc-fitness-review` (Fitness-/Ehrlichkeits-Read-only-Review) — `derivationVerified: true`, `fitnessUrteil: "tragfaehig mit Auflagen"` (Auflagen vor Commit erfüllt, siehe unten)
- **Hash-Verifikation:** alle 23 gepinnten Hashes frisch nachgerechnet und OK (kernelEvidence, replayEvidence inkl. aller 7 Unter-Einträge, receipt-interne Pins, Zeilen-Hashes aller drei Fassungen, projekte-Probe-Log == compile-attempt-Log, Korrekturdatei-Hash).
- **Selbstreferenz-Check:** `evidenceFiles` trägt nur `receipt`+`note`, kein `receiptSha256`; der eigene Hash kommt im Receipt-Text nicht vor — sauber.
- **Byte-Identität:** eigen/ssz == projekte frisch bestätigt (6714 Bytes, 197 Zeilen); a3-Deklarationszeile in allen drei Dateien hash-gleich (`6a918237…`, Konvention ohne Zeilenumbruch).
- **Seiten-Ehrlichkeit:** kein Compile-/Replay-/Nanoda-Erfolg für 3195a7bc behauptet; Versionsstatus prominent; alle lokalen Linkziele existieren; eingebettete Quelle byte-identisch; Privacy-Scan sauber (keine absoluten Pfade, kein U+00AD, kein Kyrillisch/CJK, keine Secrets); Anker vorhanden; `publicEvidence=null` korrekt; Worker-State konsistent (Kernel-Flags per FullName-Match bereits true, `remainingActions=["mathematical_curation"]`).
- **Mathematik-Stichprobe** exakt bestätigt (Deckung mit Review 1).

## Eingearbeitete Befunde (alle vor dem ersten Commit behoben)

1. **[wichtig, beide Reviewer] Falsche Zeilennummern in der JS-Labor-Ausgabe.** Die von der Korrekturseite übernommene Labor-Engine beschriftete `a3` als „Zeile 100" und `a3closed` als „Zeile 101" (Korrekturfassungs-Nummerierung); in dieser Fassung ist a3 Zeile 101 und a3closed Zeile 102. **Behoben im Generator** (zwei assertierte String-Ersetzungen im extrahierten JS, alles andere byte-identisch), Seite neu erzeugt, `node --check` grün; Transparenz-Hinweis auf der Seite ergänzt; QA-Checks auf die korrekten Labels erweitert.
2. **[wichtig, Fitness] „objektidentisch" war semantisch wahr, aber nicht byte-weise.** Der Excerpt-Record (kompakt serialisiert, 523 Bytes) und der gepinnte jsonl-Record (560 Bytes, andere Separatoren) sind deep-JSON-gleich, nicht byte-identisch. **Behoben:** Vergleichskonvention (deep-JSON-Gleichheit nach Kanonisierung, `differingKeys: []`) im Receipt dokumentiert (`minimalExcerpt.kernelExport.comparisonConvention`); Wortlaut auf Seite und im Datensatz durchgehend auf „inhaltlich identisch (deep-JSON-gleich, nicht byte-weise)" präzisiert.
3. **[hinweis, beide Reviewer] sorryAx in dieser Fassung nicht ausdrücklich ausgewiesen.** Das Compile-Log zeigt in der `#print axioms`-Fehlerrecovery `sorryAx` für `deriv_a3_prule`, `deriv_a3closed_explicit`, `deriv_forms_consistent` (Log-Zeilen 46/48/49). **Behoben:** ausdrückliche Klarstellung auf der Seite (eigene Versionsstatus-Zeile, Axiome-Zeile, Quellenblock-Absatz: diese drei Theoreme existieren hier nur als sorryAx-admittierte, unbewiesene Deklarationen; die „nur Standardaxiome"-Aussagen gelten nicht für sie) und im Receipt (`freshCompileAttempt.sorryAxNote`).
4. **[hinweis, Math] Player-Schritt 3 enumerierte `neg_one`/`inv_const` nicht.** **Behoben:** beide mit korrekten Zeilennummern (49/63) und korrekten Aussagen (`D(−1)=0`; `D(c⁻¹)=0` bei `D c = 0`) ergänzt.
5. **[blockierend-prozessual, Fitness] Review-Evidence-Link.** `review.evidence` und zwei Seiten-Links zeigen auf dieses Dokument — es wird **im selben Commit** wie Datensatz und Seite angelegt (dieses Dokument), damit kein „vorweggenommenes verified-Badge mit totem Evidenz-Link" entsteht.
6. **[Eigener Befund vor den Reviews] Selbstreferenzieller Receipt-Selbst-Hash.** Das Evidenz-Skript hatte `evidenceFiles.receiptSha256` auf eine Zwischenversion gepinnt (inhärent veraltet). **Behoben** nach Präzedenz `a1_totderiv_projekte_91657a9`: Feld entfernt, Honesty-Note stattdessen; Integrität über Git und den Hash-Pin im Datensatz. Generator-Skript entsprechend korrigiert.

## Finale Hash-Pins (nach Einarbeitung aller Befunde)

| Artefakt | SHA-256 |
|---|---|
| `proofs/totderiv-a3-3195a7bc.html` | `b97e072d61f2be09474779caaac9c2aee3d34f330ab1d76251e5b3c3b970beeb` |
| `evidence/a3_totderiv_3195a7bc_91657a9/receipt.json` | `cad80ad576594240cbbcafee53b5575da86b6aff4e65aafaea279ec006099ab0` |
| `kernel-exports/totderiv_a3.jsonl` | `9960d532967847fc19108ffd9b2f586bd00d27251b7c9eaf27bb0a6b9f7baa77` |
| Compile-Attempt-Log | `aebde72eb78b1608746f92e308135ec2dc33071d5b3f79a2c420b860ec71b86a` |
| Minimal-Excerpt-Compile-Log (leer, Exit 0) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Excerpt-Kernel-Export-Rohlog | `9ca37cc713e08437fb8afab0490267df4fb8dc281a1cfae7cd0b83f74f30560e` |
| Excerpt-Axiom-Probe | `e93af13f8c7977a69525aae6a347c1f87e56c63af74c1b4b3a83adaf739d5dae` |
| Strict-Replay-Quittung (Auszug) | `d46a042d780341b92d11342d47cad88333f8518c5a9e04e5b0fd7d3d67776e75` |
| Aussagen-Abgleich (Eintrag) | `4b242f0f6dc0f2414e6663d77403283b7db4f847971cfeb100f1340c39d34f4f` |
| Aussagen-Abgleich (Check-Log) | `81fc2a4ae4b66e54dda0ed7b203a2d414aec0c9e5056daeb959b9b934d205ecf` |
| Quelle (eigen/ssz, 197 Zeilen) | `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a` |

## Maschinelle Verifikation dieser Einheit

- `scripts/qa_totderiv_a3_3195a7bc_page.py` (versioniert): statische Checks (Kernel-Record, alle Datensatz-Hash-Pins, byte-exakte Komplettquelle, Versionsstatus-Ehrlichkeit inkl. sorryAx-Klarstellung und deep-JSON-Konvention, Privacy-Scans, Linkziele) plus Browser-Checks (drei Labore gegen unabhängige Fraction-Referenz, Presets, Proof Player mit 6 Schritten, Tastatur, Mobile) — lokaler Lauf und öffentlicher Lauf, Berichte unter `data/proof-atlas/qa/totderiv-a3-3195a7bc-local/` bzw. `data/proof-atlas/qa/public-<commitprefix>/`.
- Vollständige Suiten vor Commit: unittest, `validate_provenance` (Review-Evidence-Pins), `validate_content`, `validate_claims`, `validate_json_schemas`, `check_secrets`, `ruff`, `node --check`, `git diff --cached --check`, Added-Line-Privacy-Scan inkl. `.log`.

## Scope

Wie in Datensatz und Seite dokumentiert: keine RH-, Producer-, Poisson–Fourier-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschlüsse. Für die Dateifassung `3195a7bc…` wird ausdrücklich **kein** Compile-/Replay-/Nanoda-Erfolg behauptet (9 dokumentierte Fehler in Beweisskripten; drei Theoreme nur sorryAx-admittiert; Status nur `VORLAGE_GEPRUEFT`); die verifizierten Beweise liegen in der Korrekturfassung `7d005c89…` (STRENG_NANODA, eigene Seite `proofs/totderiv-a3.html`, Item `a3-a9227694a0`). Die byte-identische projekte-Einheit `a3-43f9fddf88` bleibt vorerst blockiert/unkuratiert; eine spätere Anhängung an diese geteilte Seite ist vorbereitet, aber nicht Teil dieser Einheit. Alle Browserwerte sind Gleitkomma-Approximationen, keine Beweise.
