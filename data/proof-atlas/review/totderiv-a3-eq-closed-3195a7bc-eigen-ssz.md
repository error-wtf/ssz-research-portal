# Review-Addendum — `a3_eq_closed-511415a241` / `TotDeriv.a3_eq_closed` (eigen/ssz-Indexierung, geteilte Seite)

**Status: VERIFIED — zwei unabhängige Read-only-Reviews dieser Einheit, beide `derivationVerified: true`; Math-Urteil „tragfaehig", Fitness-Urteil „tragfaehig" (konditional auf dieses Dokument, das im selben Commit wie der Datensatz angelegt wird). Alle Befunde vor dem Commit eingearbeitet oder dokumentiert (siehe „Eingearbeitete Befunde").**
**Review-Zeitpunkt:** 2026-12-22 (Einheit nach Checkpoint-Fortschreibung; Reviews abgeschlossen vor der Pause, Befunde hier konsolidiert)

Dieses Addendum ergänzt das Haupt-Review-Dokument `data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-projekte.md` (projekte-Einheit `a3_eq_closed-23777376cc`). Es betrifft ausschließlich die Frage, ob das Queue-Item `a3_eq_closed-511415a241` (Indexierung aus `eigen/ssz/Mathverify/E067B2A3Derivative.lean`) die **geteilte** Forschungsseite `proofs/totderiv-a3-eq-closed-3195a7bc.html` referenzieren darf, und prüft den zugehörigen Kurationsdatensatz `data/proof-atlas/curation/a3_eq_closed-511415a241.json`. Es ist **kein** RH-, Producer-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschluss und ersetzt nicht die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- **Queue-Item:** `a3_eq_closed-511415a241`, Deklaration `TotDeriv.a3_eq_closed` (`theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by`), indexiert aus `eigen/ssz/Mathverify/E067B2A3Derivative.lean:105` (Domain mathverify), Source-Hash `3195a7bce959c8f5`, Voll-Hash `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, Quell-Commit `91657a998625fdf77502494b60793dad094ee4cc`, GitHub-URL `…/eigen/ssz/Mathverify/E067B2A3Derivative.lean#L105`.
- **geteilte Seite:** `proofs/totderiv-a3-eq-closed-3195a7bc.html` (SHA-256 `2879148fb7d9c7879af48510a058937196791ec0ee4ad19030a9a4815303e05a`, öffentlich deployed, HTTP 200), erstellt von der Schwester-Einheit `a3_eq_closed-23777376cc` (projekte-Pfad). Die Seite bleibt **unverändert** (ihr `publicEvidence.contentSha256` der Schwester ist gepinnt).
- **Kurationsdatensatz:** `data/proof-atlas/curation/a3_eq_closed-511415a241.json` (`publicEvidence: null` vor Deployment; SHA-256 `7f02f0a91ed612ab995ab43329835762b75291649c24fa0c9311aa19d187b4e5`).
- **Geteilte Evidenz:** `data/proof-atlas/evidence/a3_eq_closed_projekte_3195a7bc_91657a9/` (Receipt SHA-256 `83fa451ecb25a00ab7436f7a1d7b3d7ddd50f56660d34b3bdc763a626d05e6dc` + 9 Sub-Pins) und `data/proof-atlas/kernel-exports/totderiv_a3_eq_closed.jsonl` (SHA-256 `0dc0b224efb1a14846d3c0f82414be492b65628e06abc442025fd45ab8f2db53`).
- **Kernfrage:** Wiederverwendung der bestehenden Seite statt einer neuen (duplikaten) Seite — Präzedenz `a1-cc72d70ee8` (Addendum `totderiv-a1-3195a7bc-eigen-ssz.md`).

## Unabhängige Reviewer und ihre Urteile

### 1. `a3eqclosed-eigen-ssz-math-review` (mathematischer Read-only-Review) — `derivationVerified: true`, `mathUrteil: "tragfaehig"`
- **Anhängung zutreffend:** die geteilte Seite dokumentiert beide Pfade und beide Queue-Items ausdrücklich; die eigen/ssz-Indexierung (Pfad, Zeile 105, GitHub-URL) steht im Datensatz (explanation/scopeNote).
- **Mathematik unabhängig nachgerechnet:** beide Seiten der Identität als Polynome in r, p, F, q über ℝ; Normalform `p·r²·q/4 − r·F·q/2` beidseitig bestätigt; Beispiele exakt: (r,p,F,q)=(2,3,1,4) → a3 = a3closed = 8; (1,2,3,5) → a3 = a3closed = −5; **500 deterministische Zufalls-Tupel: 0 Abweichungen**. Beweis-Semantik (`simp only [a3, a1, a4, a3closed]` entfaltet genau die vier Definitionen, `ring` schließt die Polynomgleichheit über ℝ): vollständig und korrekt.
- **Zeilennummern exakt** gegen die eigen/ssz-Quelle geprüft (a1: 99, a4: 100, a3: 101, a3closed: 102, Doc: 104, Theorem: 105, simp: 106, ring: 107, deriv_a3_eq_closed: 157).
- **Alle Hashes frisch verifiziert** (Datensatz `7f02f0a9…`, Seite `2879148f…`, Kernel-Export `0dc0b224…`, Receipt `83fa451e…`, beide Quelldateien `3195a7bc…060a` cmp-identisch, Theorem-Line `642b6ce0…`, Sub-Pins).
- **Blockierender Befund (prozessual, erfüllt):** das Review-Dokument `data/proof-atlas/review/totderiv-a3-eq-closed-3195a7bc-eigen-ssz.md` muss **im selben Commit** wie der Datensatz angelegt werden (dieses Dokument).
- **Hinweise:** (2) der geteilte Receipt trägt `unit=a3_eq_closed-23777376cc` — die eigen/ssz-Zuordnung ruht auf der per cmp verifizierten Byte-Identität und ist im Datensatz transparent dokumentiert; (3) das compile-attempt.log zeigt sorryAx bei **anderen** Deklarationen (`deriv_a3_prule` u. a.) — der Datensatz behauptet dazu nichts und grenzt korrekt ab.

### 2. `a3eqclosed-eigen-ssz-fitness-review` (Fitness-/Ehrlichkeits-Read-only-Review) — `derivationVerified: true` (Fitness-Sicht), `fitnessUrteil: "tragfaehig"` (konditional auf dieses Dokument)
- **15/15 Hash-Pins frisch nachgerechnet** (eigene SHA-256-Implementierung, gegen Known-Vectors validiert) — alle korrekt.
- **Schema:** 17 Top-Keys = Schwester-Datensatz (16) + `sharedPageNote` — identisch zur a1-Präzedenz `a1-cc72d70ee8`.
- **Privacy sauber:** 0 absolute Pfade, 0 Soft-Hyphens, 0 Kyrillisch, 0 CJK, 0 Secrets.
- **Worker-State/Queue konsistent:** Claim `a3_eq_closed-511415a241` aktiv (claimedAt 05:37:14Z), blockiertes Item `a3-43f9fddf88` vorhanden.
- **Ehrlichkeits-Claims alle bestätigt:** kein Gesamt-Compile-Erfolg behauptet, Status `VORLAGE_GEPRUEFT` korrekt, sorryAx-Abgrenzung stichhaltig, `publicEvidence: null` korrekt, `sharedPageNote` wahr (Seite dokumentiert beide Items, keine zweite a3-eq-closed-Seite im `proofs/`-Verzeichnis).
- **Blockierender Befund (prozessual, erfüllt):** Review-Dokument im selben Commit wie der Datensatz.
- **Wichtiger Befund (vom Koordinator aufgelöst):** die Git-History-Behauptung „bei main `b5b44c4` unverändert" war für den Reviewer nicht unabhängig prüfbar (git per Policy denied). **Koordinator-Verifikation mit echtem git:** `git diff 91657a9..b5b44c4 -- eigen/ssz/Mathverify/E067B2A3Derivative.lean` ist leer (0 Diff-Zeilen); die Datei ist auf `b5b44c4` byte-identisch mit `91657a9`.
- **Hinweise:** `compare-statements-check.log` ist repo-weit (die „0 Abweichungen" beziehen sich auf das Modulpaar, 21 Deklarationen); `minimalExcerptCompileLog` ist 0-Byte (Exit-0 ruht auf den Receipt-Feldern — dokumentierte Konvention); `trustLevel 0` steht im Receipt, nicht am jsonl-Pin; `queue-items.json`-Einzeiler nur teilinspizierbar.

## Koordinator-Frischverifikation (vor Commit, diese Session)

- `cmp` der beiden Quelldateien: **byte-identisch** (exit 0); beide SHA-256 `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`.
- `git diff 91657a998625fdf77502494b60793dad094ee4cc..b5b44c41028742449ac9ce5bdf80b3219718f2b6` für die eigen/ssz-Datei: **leer** (0 Zeilen) — die Git-History-Behauptung des Datensatzes stimmt.
- Geteilte Seite unverändert: SHA-256 `2879148fb7d9c7879af48510a058937196791ec0ee4ad19030a9a4815303e05a`.
- Receipt `83fa451e…`, Kernel-Export `0dc0b224…`, Theorem-Line-SHA (ohne Newline) `642b6ce0ae0b0d7a9e804ede43994c9f70c55947f151809cc9c1842accc8aa62` — alle frisch nachgerechnet und korrekt.
- Quelltext Zeilen 105–107: `theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by` / `simp only [a3, a1, a4, a3closed]` / `ring` — exakt wie im Datensatz beschrieben.

## Begründung der geteilten Evidenz (ausdrücklich dokumentiert)

Das Evidenz-Verzeichnis `data/proof-atlas/evidence/a3_eq_closed_projekte_3195a7bc_91657a9/` wurde in der projekte-Einheit erzeugt; sein `receipt.json` referenziert das projekte-Item. Die Teilung mit `a3_eq_closed-511415a241` ist gerechtfertigt durch die **frisch per cmp verifizierte Byte-Identität** der beiden Quelldateien (beide SHA-256 `3195a7bc…060a`, 197 Zeilen; Theoremzeile 105 in beiden Pfaden hash-gleich `642b6ce0…`): Jede dort dokumentierte Tatsache (Compile-Scheitern der Gesamtdatei mit 9 Fehlern in Zeilen 78–186, keiner in 105–109; Minimal-Auszug-Compile exit 0; #print-axioms ohne sorryAx für dieses Theorem; Kernel-Record-Objektidentität via deep-JSON; Aussagen-Abgleich 21/0/„Beweis"; Replay-Status VORLAGE_GEPRUEFT) gilt für die eigen/ssz-Datei in gleichem Maße, da es sich um dieselben Bytes handelt. Die geteilten Referenzen im Datensatz (`kernelEvidence`, `replayEvidence` inkl. aller Sub-Pins) sind daher für dieses Item zutreffend; die Notizen im Datensatz sagen das ausdrücklich.

## Eingearbeitete Befunde

1. **[blockierend-prozessual, beide Reviewer] Review-Evidence-Link.** `review.evidence` zeigt auf dieses Dokument — es wird **im selben Commit** wie der Datensatz angelegt (dieses Dokument); die Commit-Zeit-Absicherung läuft über den `validate_provenance.py`-Review-Evidence-Pin.
2. **[wichtig, Fitness] Git-History-Behauptung.** Vom Reviewer nicht unabhängig prüfbar; vom Koordinator mit echtem git verifiziert (diff leer, siehe oben). Im Datensatz als frisch verifiziert dokumentiert.
3. **[hinweis, Math] Geteilter Receipt mit projekte-`unit`-Pin.** Zuordnung über cmp-Byte-Identität, im Datensatz (`kernelEvidence.note`, `replayEvidence.note`, `sharedPageNote`) transparent begründet — keine Änderung nötig.
4. **[hinweis, Math] sorryAx im Gesamt-Compile-Log bei anderen Deklarationen** (`deriv_a3_prule` u. a.): Der Datensatz behauptet für diese nichts; die Abgrenzung „kein Compile-Erfolg für die Gesamtdatei" ist auf Seite und im Datensatz ausdrücklich dokumentiert.
5. **[hinweis, Fitness] Konventionen** (repo-weiter compare-statements-Log, 0-Byte-Minimal-Log, trustLevel im Receipt, queue-items-Einzeiler): dokumentiert, etablierte Konventionen der Schwester-Einheit, keine Änderung.
6. **[bewusst unterlassen] Seitenänderung.** Eine symmetrische Header-Änderung oder ein zweiter Seitentyp würde den gepinnten `publicEvidence.contentSha256` (`2879148f…`) der Schwester-Einheit invalidieren; die Seite dokumentiert beide Pfade und Items bereits ausdrücklich — keine zweite Seite mit identischem Inhalt erzeugt.

## Maschinelle Verifikation dieser Einheit

- `scripts/qa_totderiv_a3_eq_closed_3195a7bc_eigen_ssz_page.py` (versioniert, parametrisierte Variante des Schwester-Skripts): statische Checks (Datensatz-Hash-Pins, Review-Evidence-Ziel existiert, Kernel-Record, byte-exakte Quelle, Privacy-Scans, Linkziele, sharedPageNote-Konsistenz) plus Browser-Checks auf der geteilten Seite (Identitäts- und Expansions-Labor gegen unabhängige Fraction-Referenz, Presets, 4-Schritt-Player, Reset, Step-Slider, Tastatur, Mobile) — lokaler Lauf und öffentlicher Lauf, Berichte unter `data/proof-atlas/qa/totderiv-a3-eq-closed-3195a7bc-eigen-ssz-local/` bzw. `data/proof-atlas/qa/public-<commitprefix>/`.
- `scripts/build_a3eqclosed_eigen_record.py` (versioniert, Pfade als Argumente — privacy-sauber): deterministischer Builder des Datensatzes mit assertierten Frisch-Verifikationen (cmp-Byte-Identität, alle Hashes, Zeilen 105–107, Theorem-Line-SHA, alle Shared-Pins, git-diff-Leere gegen HEAD). **Reproduzierbarkeits-Nachweis:** frisch ausgeführter Lauf mit Ausgabe abseits des Standardpfads erzeugt den Datensatz **byte-identisch** (SHA-256 `7f02f0a91ed612ab995ab43329835762b75291649c24fa0c9311aa19d187b4e5`, cmp exit 0) — der Datensatz ist aus dem Schwester-Datensatz plus den assertierten Verifikationen deterministisch reproduzierbar.
- Vollständige Suiten vor Commit: unittest, `validate_provenance` (Review-Evidence-Pins), `validate_content`, `validate_claims`, `validate_json_schemas`, `check_secrets`, `ruff` (neue Skripte), `git diff --cached --check`, Added-Line-Privacy-Scan.

## Scope

Wie im Haupt-Review-Dokument: keine RH-, Producer-, Poisson–Fourier-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschlüsse. Für die byte-identische Dateifassung `3195a7bc…` wird ausdrücklich **kein** Compile-/Replay-/Nanoda-Erfolg der Gesamtdatei behauptet (9 dokumentierte Fehler in anderen Beweisskripten; Status nur `VORLAGE_GEPRUEFT`); dieses Theorem ist intakt und aus dieser Fassung heraus echt verifiziert (Minimal-Auszug exit 0, Axiom-Probe ohne sorryAx, Kernel-Record deep-JSON-gleich mit dem aus der STRENG_NANODA-Korrekturfassung `7d005c89…` gepinnten Record). Es wurde keine zweite Seite mit identischem Inhalt erzeugt; zwischen projekte und eigen/ssz existieren per cmp keine Fassungsunterschiede, die verschwiegen werden könnten. Alle Browserwerte sind Gleitkomma-Approximationen, keine Beweise.
