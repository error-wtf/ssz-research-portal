# Lokale Pre-Deployment-Evidenz für `a1-38357fc6e2` / `E067B2A3Radial.a1`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/e067b2a3radial-a1.html`
- Seiten-SHA-256: `45165b28b3545dd576c0567769f001095eb4610ca9231b1f2666a4636ad55c8c`
- Checkpoint: finaler Stand nach Review-Einarbeitung und Badge-Finalisierung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `e067b2a3radial-a1-report.json`: **116/116** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit **exakten rationalen Referenzen** (`fractions.Fraction`; die Profile f=(r+a)², h=(r+c)² machen q=(r+a)(r+c) auf dem nichtnegativen Definitionsbereich exakt): Profil-Defaults (a=2,c=1,e=0,g=3,r=1 → f=9, h=4, q=6, φ=1, F=1, p=3, a1=−3, a4=3, a3=a3closed=3/2, residual=0, hyp_pos=true) und Slider-Extreme, Residuum ≈ 0 (a3_eq_closed), Presets (Default, Profil-Modus p=φ′, Voraussetzung verletzt), Ableitungs-Labor Defaults/Extreme/zweiter Parametersatz mit Satzformel gegen direkter Gegenprobe (Default beide exakt 71/4 = 17,75; Profil-Modus beide exakt 12; zweiter Satz 244; deriv_diff ≈ 0), Wurzel-Kettenregel Dq=(df·h+f·dh)/(2q)=2r+a+c, Hypothesen-Verletzung (a=c=r=0 → hyp_pos=false, Ableitungsgrößen n/a, dp als Profil-Steigung weiter angezeigt), Proof-Player (6 Schritte inkl. Hypothesen-Preset in Schritt 3 und Profil-Modus in Schritt 5, Preset-Werte nach Reset, manueller Parameter-Schutz), Mobile-Layout, Kernel-Record-Prüfung (genau ein Record `E067B2A3Radial.a1`, Modul `E067B2A3Radial`, Kind `def`, Typ `(Real → Real) → (Real → Real) → Real → Real`, `typeDeps=[Real]`, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `E067B2A3Radial.q` und `E067B2A3Radial.F._proof_1`) und originale Lean-Snippets in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.
- `fault-injection/`: versionierte **Negativnachweise** für beide Abbruchpfade der QA — (1) sabotierte q-Formel (√(f·h)+1) wird vom Check „default slot q_r" gefangen (Browser 7,0 vs exakt 6, exit 1, ok=false, 34 Checks protokolliert; check()-Fail-fast-Pfad), (2) unerwartete Exception außerhalb von check() (Page.goto gegen nicht erreichbare Basis-URL) wird vom `__main__`-Wrapper mit failure-Kontext persistiert (8 Checks; Wrapper-Pfad). Zusätzlich dokumentiert: ein während der Entwicklung von der QA selbst gefangener Parser-Bug (Ziffern aus Erklärtext) und dessen Fix (First-Token-Parser plus `has_line`-Flag gegen falsch-grüne n/a-Checks).

## Screenshots

- `e067b2a3radial-a1-slots-desktop.png`: Profil-Explorer mit Default-Koeffizienten (q=6, a1=−3, a3=a3closed=1,5, residual=0, hyp_pos=true).
- `e067b2a3radial-a1-deriv-desktop.png`: Ableitungs-Labor mit Default (Dq=5, deriv_formel=deriv_direkt=17,75, deriv_diff=0).
- `e067b2a3radial-a1-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset „Voraussetzung verletzt" angewendet).

Alle drei Aufnahmen wurden visuell geprüft. `content-hashes.json` bindet die Seite und alle versionierten Evidenzdateien (inkl. beider Fault-Injection-Nachweise). Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
