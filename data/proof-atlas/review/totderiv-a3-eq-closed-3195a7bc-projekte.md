# Review — `a3_eq_closed-23777376cc` / `TotDeriv.a3_eq_closed` (projekte-Indexierung, Dateifassung 3195a7bc…)

**Status: VERIFIED — zwei unabhängige Read-only-Reviews dieser Einheit, beide `derivationVerified: true`; Math-Urteil „tragfaehig", Fitness-Urteil „tragfähig" — beide ausdrücklich auf den FINALEN Seitenstand `2879148f…` bezogen. Alle Befunde vor dem ersten Commit eingearbeitet oder dokumentiert (siehe „Eingearbeitete Befunde").**
**Review-Zeitpunkt:** 2026-12-22 (Einheit nach Checkpoint-Fortschreibung)

Dieses Dokument belegt die unabhängige mathematische und Fitness-/Ehrlichkeits-Prüfung der Kurations-Einheit `a3_eq_closed-23777376cc` (Theorem `TotDeriv.a3_eq_closed`, indexiert aus `projekte/mathverify/Mathverify/E067B2A3Derivative.lean:105`, Source-Hash `3195a7bce959c8f5`, Voll-Hash `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`, Quell-Commit `91657a998625fdf77502494b60793dad094ee4cc`; byte-identisch mit `eigen/ssz/…`, Item `a3_eq_closed-511415a241`). Es ist **kein** RH-, Producer-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschluss und ersetzt nicht die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- **Neue Seite:** `proofs/totderiv-a3-eq-closed-3195a7bc.html` (finaler SHA-256 `2879148fb7d9c7879af48510a058937196791ec0ee4ad19030a9a4815303e05a`, 35087 Bytes; erzeugt allein durch den Generator `build_totderiv_a3_eq_closed_3195a7bc_page.py` im Benutzerverzeichnis, nie von Hand editiert).
- **Kurationsdatensatz:** `data/proof-atlas/curation/a3_eq_closed-23777376cc.json` (`publicEvidence: null` vor Deployment).
- **Evidenz:** `data/proof-atlas/evidence/a3_eq_closed_projekte_3195a7bc_91657a9/` (Receipt SHA-256 `83fa451ecb25a00ab7436f7a1d7b3d7ddd50f56660d34b3bdc763a626d05e6dc`).
- **Gepinnter Kernel-Export:** `data/proof-atlas/kernel-exports/totderiv_a3_eq_closed.jsonl` (SHA-256 `0dc0b224efb1a14846d3c0f82414be492b65628e06abc442025fd45ab8f2db53`, frisch aus einem Ganz-Compile der Korrekturfassung 7d005c89… exportiert).
- **QA-Skript:** `scripts/qa_totderiv_a3_eq_closed_3195a7bc_page.py`.

## Unabhängige Reviewer und ihre Urteile

### 1. `a3eqclosed-3195a7bc-math-review` (mathematischer Read-only-Review) — `derivationVerified: true`, `mathUrteil: "tragfaehig"`
- **Bezugsstand ausdrücklich bestätigt:** finaler Stand `2879148f…` (frisch gemessen; Drift-Kontrolle am Review-Ende: keine weitere Datei geändert).
- **Zeilennummern:** alle exakt gegen die projekte-Quelle geprüft (structure 22, a1 99, a4 100, a3 101, a3closed 102, Doc 104, Theorem 105, simp 106, ring 107, deriv_a3_eq_closed 157, end 189, #print 191–197; Korrekturfassung: Theorem Zeile 104). Zeilen-SHA-Pins des Receipts verifiziert (Theoremzeile `642b6ce0…`, 3-Zeilen-Skript `e33a5688…`, alle Slot-Zeilen — ohne Newline gehasht, 3/3-Dateien-Match).
- **Compile-Log:** exakt 9 Fehler in 78, 80, 88, 116, 128, 131, 151, 168, 186; **keiner** in 99–102 oder 105–109; `#print axioms`-Recovery: `TotDeriv.a3_eq_closed` → `[propext, Classical.choice, Quot.sound]` **ohne sorryAx**; sorryAx exakt bei `deriv_a3_prule`, `deriv_a3closed_explicit`, `deriv_forms_consistent` — die Seite grenzt korrekt ab.
- **Mathematik exakt nachgerechnet:** (2,3,1,4): a1=−8, a4=2, Term1=12, Term2=−4, a3=8=a3closed, e1=12, e2=4, Residuum 0; (1,2,3,5): a3=−5=a3closed; **symbolisch** (Polynom-Koeffizientenvergleich): beide Seiten = Normalform `p·r²·q/4 − r·F·q/2`; Grenzfälle r=0/q=0/p=0/F=0/negative Tupel: Residuum exakt 0; **200 deterministische Zufalls-Tupel**: 0 Residuen-Fehler. Beweis-Semantik (`simp only` entfaltet genau die vier Definitionen, `ring` schließt die Polynomgleichheit über ℝ): vollständig und korrekt.
- **Seite (finaler Stand):** Inline-JS bindet die Player-Controls nicht selbst (proofstep-Listener-Pattern wie Schwesterseite, keine Doppelbindung), Presets exakt `[{2,3,1,4},{2,3,1,4},{1,2,3,5},{2,3,1,4}]`, Labor-Formeln deckungsgleich mit den Lean-Definitionen, `<pre id="lean-proof">` byte-exakt (6714 Bytes), alle Evidenz-Links hash-matchend, Anker vorhanden, Ehrlichkeitsgrenzen eingehalten.
- **Datensatz:** derivation (5 Schritte) Zeilengen und Mathematik verifiziert; explanation/scopeNote konsistent; Hash-Pins matchen.
- **Kernel-Record:** Kind `theorem`, elaborierter Typ exakt, typeDeps exakt, Axiome exakt die 3 Standardaxiome; **Deep-JSON-Gleichheit frisch nachgerechnet**: Records aus dem Excerpt-Export (29 Records) und dem Korrektur-Export (72 Records) sind beide kanonisch gleich dem gepinnten Einzelrecord.

### 2. `a3eqclosed-3195a7bc-fitness-review` (Fitness-/Ehrlichkeits-Read-only-Review, 2 Turns) — `derivationVerified: true`, `fitnessUrteil: "tragfähig"` (Finalstand)
- **Turn 1:** alle 20 Hash-Pins frisch nachgerechnet und OK (Evidenz-Dateien, Lean-Quellen, Zeilen-Hashes, Record-Pins); Record-Vergleiche unabhängig bestätigt (deep-JSON-gleich, nicht byte-weise — Separatoren, exakt wie im Receipt dokumentiert); Schwester-Export byte-identisch reproduziert (`17878d2a…`); Privacy-Scan sauber; sorryAx-Abgrenzung im Compile-Log belegt; Worker-State konsistent; `publicEvidence=null` korrekt; Feldsatz schema-konform.
- **Turn 2 (nach Klarstellung, exklusiv Finalstand `2879148f…`, über 4 Probes stabil):** Player-Integration vollständig bestätigt (keine Doppelbindung, proofstep-Pattern, Reset-Hook funktional korrekt bei defer-Ladung, Pattern identisch mit Schwesterseite); Labor-Ausgaben numerisch simuliert (20736-Tupel-Sweep: max |Residuum| = 1.1e-13, nur Float-Rauschen); Anker 12/12; Quelle byte-exakt; Privacy 0/0/0/0/0/0; alle Key-Links existieren.

## Eingearbeitete Befunde (alle vor dem ersten Commit behoben oder dokumentiert)

1. **[blockierend-prozessual, beide Reviewer] Review-Evidence-Link.** `review.evidence` und zwei Seiten-Links zeigen auf dieses Dokument — es wird **im selben Commit** wie Datensatz und Seite angelegt (dieses Dokument), damit kein „vorweggenommenes verified-Badge mit totem Evidenz-Link" entsteht.
2. **[wichtig, Fitness Turn 1] Seiten-Hash als bewegliches Ziel.** Die Seite wurde nach Review-Start einmal neu generiert (JS-Player-Integration auf das proofstep-Event-Muster umgestellt, um eine Doppelbindung der Player-Buttons mit dem externen `proof-page.js` zu vermeiden — von mir selbst im Smoke-Test verhindert bzw. nachträglich korrigiert; Prosa und Labor-Mathematik unverändert). **Auflösung:** beide Reviewer wurden per Follow-up über den finalen Stand `2879148f…` informiert und haben ihre Urteile ausdrücklich auf diesen Stand bezogen (Math-Review: Drift-Kontrolle; Fitness Turn 2: 4 stabile Probes). Das Seiten-Pinning erfolgt erst in `publicEvidence` nach dem Deployment — bis dahin ist keine Repo-Datei an einen Seiten-Hash gebunden. **Lehre: Seite vor Review-Start einfrieren; nach jeder Regeneration die Reviewer informieren.**
3. **[hinweis, Math] `proofDeps` ohne `TotDeriv.a4`.** Definitional entfaltete Definitionen erscheinen nicht als proofDeps (plausible Erklärung, vom Reviewer als nicht eigenständig entscheidbar markiert); die Seite behauptet das Nicht-Vorhandensein nicht („u. a."-Liste erfüllt). Dokumentiert, keine Änderung nötig.
4. **[hinweis, Math] Kernel-Export ist kein striktes JSONL** (`KERNEL_EXPORT_BEGIN/END`-Rahmen) — etablierte Konvention aller gepinnten Einzel-Exporte (identisch zu `totderiv_a3.jsonl`), bei automatisierter Weiterverarbeitung zu beachten. Dokumentiert.
5. **[hinweis, Math] Review-Verifikationsgrenze:** Shell/Lean-Ausführung war im Review per Policy blockiert; die Compile-Behauptungen wurden über interne Evidenz-Konsistenz plus unabhängige mathematische Nachrechnung verifiziert. Die Compile-Fakten selbst stammen aus dem versionierten Evidenz-Skript-Lauf (Exit-Codes im Receipt gepinnt).
6. **[hinweis, Fitness Turn 1] favicon-Link als „tot" gemeldet — False Positive:** `favicon.ico` existiert im Portal-Root (32038 Bytes, Binärdatei; das Read-Tool meldet „Binary files are not supported"). Die Schwesterseiten verwenden denselben Link und bestehen die Link-Ziel-QA. Zurückgenommen.
7. **[hinweis, Fitness] Queue-/Domain-Einzeiler nur teilverifizierbar** (10-MB-/273-KB-Einzeiler über dem Read-Fenster des Review-Tools); Twin-Eintrag `a3_eq_closed-511415a241` konsistent verifiziert. Der eigene Domain-Eintrag wurde vom Koordinator direkt gegen `data/proof-atlas/domains/mathverify.json` verifiziert (id, file projekte/…, line 105, kind theorem, fullName, beide Hashes — exakt).
8. **[hinweis, Fitness Turn 2] Reset-Hook hängt an der defer-Ladekonfiguration** von `proof-page.js` (Kommentar „unabhängig von der Registrierungsreihenfolge" gilt nur solange defer + readyState-Check bestehen); `preset()` setzt `manual=true` (Player überschreibt nach Preset-Klick nicht mehr bis Reset) — identisches Pattern auf der Schwesterseite, konsistent, kein Defekt. Dokumentiert.
9. **[hinweis, beide] Strict-Replay-Vollbeleg außerhalb des Publishable-Tree** (`.local/share/…`), Integrität nur über `quittungSha256`-Pin — etablierte Redaktionskonvention, akzeptabel.
10. **[Eigener Smoke-Test vor QA] Player-Integration in Headless-Chromium verifiziert:** ein Schritt pro Klick (keine Doppelbindung), Schritt-3-Preset `[1,2,3,5]` → a3=−5, prev/next/reset korrekt, sync-note aktualisiert, **keine JS-Fehler**.

## Finale Hash-Pins (Finalstand, nach allen Änderungen)

| Artefakt | SHA-256 |
|---|---|
| `proofs/totderiv-a3-eq-closed-3195a7bc.html` | `2879148fb7d9c7879af48510a058937196791ec0ee4ad19030a9a4815303e05a` |
| `evidence/a3_eq_closed_projekte_3195a7bc_91657a9/receipt.json` | `83fa451ecb25a00ab7436f7a1d7b3d7ddd50f56660d34b3bdc763a626d05e6dc` |
| `kernel-exports/totderiv_a3_eq_closed.jsonl` | `0dc0b224efb1a14846d3c0f82414be492b65628e06abc442025fd45ab8f2db53` |
| Compile-Attempt-Log (Gesamtdatei, exit 1) | `aebde72eb78b1608746f92e308135ec2dc33071d5b3f79a2c420b860ec71b86a` |
| Minimal-Excerpt-Compile-Log (leer, exit 0) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Excerpt-Kernel-Export-Rohlog | `6d7fffe27a127e88602930ccf5846524086c13f1351f5a91d72fc83a49735d05` |
| Excerpt-Axiom-Probe | `c97c7997b7d6f39bcf9ffee2c37c263f3eecc430059f3f9d9accc5465368880f` |
| Korrektur-Compile-Log (exit 0) | `7c9542bd9e6592da944c66764a405a5241c9aa1f9e38b48eb5b52a09bda100ad` |
| Korrektur-Kernel-Export-Rohlog | `17878d2a57dfcf8e56a2f465b91abf9d5c282f6308cd30c23e8419f740ea3dd2` |
| Strict-Replay-Quittung (Auszug) | `d46a042d780341b92d11342d47cad88333f8518c5a9e04e5b0fd7d3d67776e75` |
| Aussagen-Abgleich (Eintrag) | `4b242f0f6dc0f2414e6663d77403283b7db4f847971cfeb100f1340c39d34f4f` |
| Aussagen-Abgleich (Check-Log) | `81fc2a4ae4b66e54dda0ed7b203a2d414aec0c9e5056daeb959b9b934d205ecf` |
| Quelle (projekte, 197 Zeilen) | `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a` |
| Theoremzeile (ohne Newline, 3/3 Dateien) | `642b6ce0ae0b0d7a9e804ede43994c9f70c55947f151809cc9c1842accc8aa62` |

## Maschinelle Verifikation dieser Einheit

- `scripts/qa_totderiv_a3_eq_closed_3195a7bc_page.py` (versioniert): statische Checks (Kernel-Record Kind `theorem`, alle Datensatz-Hash-Pins, byte-exakte Komplettquelle, Versionsstatus-Ehrlichkeit inkl. sorryAx-Abgrenzung und deep-JSON-Konvention, Player-Integrationspattern (keine Doppelbindung, proofstep-Listener), Privacy-Scans, Linkziele) plus Browser-Checks (Identitäts- und Expansions-Labor gegen unabhängige Fraction-Referenz, Presets, 4-Schritt-Player mit Presets, manueller Parameter-Schutz, Reset, Step-Slider, Tastatur, Mobile) — lokaler Lauf und öffentlicher Lauf, Berichte unter `data/proof-atlas/qa/totderiv-a3-eq-closed-3195a7bc-local/` bzw. `data/proof-atlas/qa/public-<commitprefix>/`.
- Vollständige Suiten vor Commit: unittest, `validate_provenance` (Review-Evidence-Pins), `validate_content`, `validate_claims`, `validate_json_schemas`, `check_secrets`, `ruff` (neues Skript), `node --check` (Inline-JS), `git diff --cached --check`, Added-Line-Privacy-Scan inkl. `.log`.

## Scope

Wie in Datensatz und Seite dokumentiert: keine RH-, Producer-, Poisson–Fourier-, M1/T09-, SSZ-Physik- oder P5-Numerik-Abschlüsse. Für die **Gesamtdatei** `3195a7bc…` wird ausdrücklich **kein** Compile-/Replay-/Nanoda-Erfolg behauptet (9 dokumentierte Fehler in anderen Beweisskripten; Status nur `VORLAGE_GEPRUEFT`); dieses Theorem ist jedoch intakt und wurde aus dieser Fassung heraus echt verifiziert (Minimal-Auszug mit Theorem und Beweisskript exit 0, Axiom-Probe ohne sorryAx, Kernel-Record deep-JSON-gleich mit dem frisch aus der STRENG_NANODA-Korrekturfassung gepinnten Record). Die verifizierten Modul-Beweise liegen in der Korrekturfassung `7d005c89…` (STRENG_NANODA). Die byte-identische eigen/ssz-Schwester `a3_eq_closed-511415a241` kann in einer künftigen Einheit an diese geteilte Seite angehängt werden. Alle Browserwerte sind Gleitkomma-Approximationen, keine Beweise.
