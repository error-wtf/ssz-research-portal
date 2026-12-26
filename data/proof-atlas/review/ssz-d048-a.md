# Unabhängiger Review für `a-fb646160f6` / `SSZ.D048.a`

**Status: VERIFIED – zwei unabhängige mathematische Read-only-Reviews, jeweils `derivationVerified=true`, plus ein technischer Code-Review (passed) mit Follow-up.**
**Review-Zeitpunkt:** 2026-12-21T22:55–23:15Z
**Logikbefunde (Mathematik):** keine — alle sechs Herleitungsschritte gegen den Lean-Quelltext verifiziert. Zwei kosmetische Numerik-/Attribution-Befunde, eingearbeitet (siehe unten).
**Sicherheitsbefunde:** keine (kein XSS, keine Secrets; das Seiten-JS ist benign, keine Netzwerkaufrufe, kein `eval`; Clipboard-Zugriff nur nutzerinitiert).

Diese Freigabe betrifft nur die mathematische Herleitung und Darstellung dieser einen öffentlichen Definition. Sie ist kein RH-, Producer-, M1/T09- oder SSZ-Physik-Abschluss und ersetzt nicht die öffentliche Deployment-Prüfung.

## Geprüfter Gegenstand

- ID: `a-fb646160f6`
- Atlas-Name / Kernel-Name: `SSZ.D048.a` (öffentlich, exakter FullName-Abgleich)
- Quelle: `forschung/ssz/originale/Spirale.lean:8` (Namespace `SSZ.D048`, einziger Import Mathlib)
- Source-SHA-256: `a637a298379b3970350a1371e704e36364e897dfc9f0f7692904a75e2729fad0`
- Quell-Commit: `91657a998625fdf77502494b60793dad094ee4cc`
- Seite: `proofs/ssz-d048-a.html`
- Gegenstand: `def a : ℝ := phi / (2 * π)` — reelle Konstante (elaborierter Typ `Real`), radiale Wachstumsparameter der logarithmischen Spirale Variante A.

## Unabhängige Reviewer und ihre Befunde

1. **`ssz-math-review`** (ausführlich): Evidenzkette vorab unabhängig verifiziert (Source-Hash, Git-HEAD-Pin, Single-Record-Hash `be898e6d…5dc8`, Receipt-Hash `875fea3f…e731`, Full-Export-Hash, Strict-Replay-Vollquittung `6c34e772…dcc9ca`, Axiom-Probe für exakt die 11 genannten Deklarationen). Alle sechs Derivationsschritte zeilenweise gegen den Quelltext verifiziert: Definitionskette; `phi_bounds` (nlinarith mit `sq_sqrt`/`sqrt_nonneg`, 1.6129 < φ < 1.62); komplette `slopes`-Kette (`log_le_sub_one_of_pos` an (127/100)⁻¹ → log(127/100) ≥ 27/127; `log_lt_log` mit (127/100)² = 16129/10000 < φ → 2·log(127/100) < log φ; daraus φ < 4·log φ per `linarith`; `div_lt_div_iff₀` + `convert`/`ring` → a < b); `printed` (a·π = φ/2, a·2π = φ exakt, Monotonie über `increasing a 0 slopes.1`); `quarters`/`modelB` (a·π/2 = φ/4, b·π/2 = log φ, exp(φ/4) < φ via `exp_lt_exp`, rpow-Identität via `rpow_def_of_pos`); `speed_eq`/`curvature_eq`/`arc` (vx²+vy² = r²(1+k²) algebraisch nachgerechnet, Krümmungszähler = speed², Bogenlängen-Stammfunktion gegen numerische Integration auf 1.7·10⁻⁸⁰ bei 80 Stellen gegengeprüft). Alle 10-stelligen Beispielwerte auf 50 Stellen nachgerechnet korrekt. `derivationVerified=true`. Befunde: (a) zwei 20-stellige Tabellenwerte (speed, Bogenlänge) in den letzten 1–2 Stellen falsch (Rundungsfortpflanzung aus gerundeten Anzeige-Strings; speed-Seitenwert war exakt 1/(gerundeter curvature-String)); (b) Attribution: e^(φ/4) bei t = π/2 wurde dem Satz `printed` zugeschrieben, der nur t ∈ {0, π, 2π} abdeckt; (c) QA-mpmath-Referenz nur doppelgenau; (d) Review-Link zunächst tot (ehrlich als ausstehend gekennzeichnet).
2. **`ssz-math-review-compact`** (unabhängig kompakt): alle sechs Herleitungsschritte unabhängig gegen den Quelltext verifiziert (gleiche Kette, unabhängig nachgerechnet); alle Beispielwerte bei 50-stelliger mpmath-Rechnung bestätigt; Evidenzkette zusätzlich geprüft (62 Records im Full-Export, `_proof_1` = `(4+1).AtLeastTwo` und `_proof_2` = `(1+1).AtLeastTwo` exakt im Full-Export bestätigt, Axiome nur die drei Standardaxiome). `derivationVerified=true`, `logic_errors=[]`. Befunde: (a) Bogenlängen-Tabellenwert als Zero-Padding-Artefakt (…500 statt korrekt …497, Abweichung 3.3e-20); (b) dieselbe Attribution-Ungenauigkeit zu `printed`; (c) optional: Ellipsen in Schritt-Auszügen expliziter als Kürzung markieren.
3. **`ssz-code-review`** (technisch, Turn 1): `passed=true` — alle Hash-Pins verifiziert, keine XSS/Secrets, Review-Status konsistent (ausstehend↔pending). Eingearbeitete Minor-Befunde: Panel-Highlight-Mapping `stepPanel=[0,0,0,1,2,3]`, Reset-Hook (`#reset` setzt `manual=false`), proofstep-Index mit `Number.isFinite`-Klemmen, QA-Toleranzen von rel=1e-12 auf rel=1e-9 gelockert (12-stellige Anzeige fraß 94 % des alten Budgets) plus neue Checks (Preset-Werte nach Reset, manueller Parameter-Schutz). Nicht übernommen (dokumentiert): QA fail-fast ohne report.json, QA liest Sibling-Repo ../beweise-repo, portalweit kein MathJax. Follow-up zum Endzustand: siehe unten.

## Einarbeitung der Review-Befunde

1. **Tabellenwerte mit echter Hochpräzision neu erzeugt:** speed(a,0,π) = `2.31896659657751205238` und Bogenlänge π→2π = `11.21760038066155566497`, beide mit mpmath bei 80 Stellen und Decimal ROUND_HALF_UP auf 20 Nachkommastellen gerundet — nicht aus Anzeige-Strings abgeleitet. Der curvature-Wert `0.43122656508975494589` war bereits korrekt (κ = 1/(r·√(1+k²)) = 1/speed; der alte speed-Wert war das Rundungsfortpflanzungsartefakt 1/(gerundeter curvature-String)).
2. **QA gehärtet:** `scripts/qa_ssz_d048_a_page.py` rechnet jetzt bei `mp.dps = 80`; ein neuer Block prüft die neun statischen 20-Dezimalen-Zellen der Beispiele-Tabelle **string-exakt** gegen korrekt gerundete 80-stellige Referenzen (`fmt20`: mp.nstr mit 60 signifikanten Stellen + Decimal quantize) und fängt damit die alten Fehlerwerte (…240 / …500) sowie Zero-Padding-Artefakte ab. Zusätzlich ein Attribution-Check (e^(φ/4) bei t = π/2 nicht allein `printed` zugeschrieben). Finale lokale QA: **87/87 Checks grün**, keine Konsolen-, Seiten- oder Response-Fehler.
3. **Attribution präzisiert** (Seite Marken-Panel und Curation-`explanation`): `printed` beweist die drei Radien bei t = 0, π, 2π; der Wert e^(φ/4) bei t = π/2 folgt direkt aus der Definition von `r` zusammen mit der in `quarters` bewiesenen Identität a·(π/2) = φ/4.
4. **Review-Dokument angelegt** (diese Datei) und **Status synchron finalisiert**: Seite trägt jetzt den Badge „Herleitung von zwei unabhängigen Read-only-Reviews geprüft" (`#review-status.ok`), Kurationsdatensatz `derivationVerified=true`, `review.status="verified"` mit Reviewer-String — Seite, Datensatz und Dateisystem konsistent.
5. **Offen gelassen (bewusst, dokumentiert):** Die Ellipsen in den Player-Schritt-Auszügen (Schritte 3/5/6) sind im Seitenkontext als Auszüge erkennbar, der Volltext steht im `lean-proof`-Block; mehrzeilige Taktikblöcke wurden zu Semikolon-Einzeilern komprimiert (Inhalt identisch). Keine Mathematik betroffen.

## Maschinelle Evidenz

- Frischer Compile von `SSZ-Originale/Spirale` aus der Quelle mit `-DwarningAsError=true` (Lean-Toolchain des Repos); Strict-Replay desselben Moduls: `STRENG_NANODA`, exit 0, 50 Theoreme nanoda-nachgerechnet, Quell-Hash byte-identisch mit aktueller Datei und Queue (`a637a298…fad0`).
- Kernel-Export `trustLevel=0`: genau ein Record `SSZ.D048.a`, Modul `Spirale`, Kind `def`, elaborierter Typ `Real`, `typeDeps=[Real]`, proofDeps u. a. `SSZ.D048.phi`, `Real.pi` sowie die compiler-erzeugten Literalnachweise `SSZ.D048.phi._proof_1`/`._proof_2`; Axiome nur `propext`, `Classical.choice`, `Quot.sound`; öffentlich, nicht intern. Voller Modulexport (62 Records) in der Evidenz erhalten.
- Frische `#print axioms`-Probe für a und die 10 Nachbarn (phi, b, r, phi_bounds, slopes, printed, quarters, modelB, speed_eq, curvature_eq, arc, models): nur die drei Standardaxiome.
- Evidenz-Verzeichnis: `data/proof-atlas/evidence/ssz_d048_a_replay_91657a9/` (Receipt privacy-sanitisiert, Logs EOF-normalisiert mit Original-Hashes in `receipt.json` `normalization`); Einzelrecord: `data/proof-atlas/kernel-exports/ssz_d048_a.jsonl`.
- Deklarationsspezifische Browser-/Mathematik-QA: **87/87 Checks** lokal gegen `http://127.0.0.1:46065` mit unabhängiger 80-stelliger mpmath-Referenz (φ, a, b, r, X, Y, Wachstumsfaktoren, speed/curvature/arc an t = 0 und t = π, preset k = b mit φ/φ²/φ⁴, preset t = 2π mit r = e^φ, Wachstumsratio r(t+π/2)/r(t), Marker-Geometrie, Slider-Extreme k = 0.5/t = 2π mit r = e^π, Player Start/Advance/6/6/prev/reset inkl. Preset-Werte nach Reset, manueller Parameter-Schutz, Mobile, string-exakte 20-Dezimalen-Tabellenprüfung, Attribution-Check); keine Konsolen-, Seiten- oder Response-Fehler. Report und Screenshots: `data/proof-atlas/qa/ssz-d048-a-local/` (Seiten-SHA-256 `7aa2b73b5362ed6ccb1128e192bf90dab4ff0f054f7af1125729e27168a6df84`, in `content-hashes.json` gepinnt).

## Scope

Es werden keine RH-, arithmetischen Producer-, Poisson–Fourier-, M1/T09- oder SSZ-Physik-Abschlüsse behauptet. Die Seite kennzeichnet ausdrücklich: mathematische Identität ≠ physikalischer Nachweis; Modellannahme und empirische Bestätigung sind strikt zu trennen; alle Browserwerte sind Gleitkomma-Approximationen und keine Beweise. Die formalen Aussagen bleiben an die verlinkten Lean-Quellen und Kernel-Records gebunden.

## Follow-up des technischen Code-Reviews (Endzustand)

**`ssz-code-review`, Turn 2: `passed=true`.** Stichprobenartige Bestätigung des finalisierten Endzustands:

- **Badge/Status-Konsistenz:** `#review-status.ok` mit Text „Herleitung von zwei unabhängigen Read-only-Reviews geprüft" konsistent mit Curation `derivationVerified=true` / `review.status="verified"`; Seiten-SHA-256 `7aa2b73b…df84` exakt bestätigt. (Der Reviewer meldete zunächst, die Review-Datei fehle im Working Tree — das betraf den Prüfzeitpunkt vor ihrer Anlage; die Datei wurde anschließend in derselben Arbeitseinheit geschrieben und wird mit diesem Commit versioniert, womit Link und Evidence-Pfad belegbar sind.)
- **Tabellenwerte:** eigene unabhängige Rechnung (mpmath 80 dps + Decimal ROUND_HALF_UP, nicht aus Anzeige-Strings abgeleitet) bestätigt **alle 9 Zellen string-exakt**, inklusive der zwei korrigierten Werte speed = `2.31896659657751205238` und arc = `11.21760038066155566497`; die Altwerte …240/…500 waren nachweislich falsch gerundet.
- **Fang-Test des neuen QA-Tabellenblocks:** gegen die aktuelle Seite 9/9 string-exakt korrekt; gegen eine Kopie mit den Altwerten exakt die zwei erwarteten Failures (`speed(a,0,pi)`, `arc pi->2pi`) — der alte Fehler wird zuverlässig gefangen.
- **QA-Report:** 87/87 Checks grün, keine Konsolen-/Seiten-/Response-Fehler; Report-Zeitstempel liegt nach der letzten Seitenänderung (Lauf gegen die aktuelle Version). Attribution auf Seite (Marken-Panel) und in der Curation-explanation korrekt präzisiert; QA-Attribution-Check findet seine Phrasen.
- **Kosmetik (nicht geändert, begründet):** Das Badge nennt „zwei unabhängige Read-only-Reviews" (die beiden mathematischen), der Curation-Reviewer-String nennt zusätzlich den technischen Code-Review — dieselbe Zählweise wie in der Referenz-Einheit `xi-phase-a`; die Formulierung ist als „zwei mathematische Reviews plus technischer Code-Review" lesbar und bleibt zur Konsistenz mit dem etablierten Muster unverändert.
