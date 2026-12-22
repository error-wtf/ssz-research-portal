# Lokale Pre-Deployment-Evidenz für `a3-06d0d2f3a6` / `E067B2A3Radial.a3`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/e067b2a3radial-a3.html`
- Seiten-SHA-256: `97eeaa2ba8aacaaeaddfbe1eabe4222554bc057de2f73988d5bea4efa6e9d939` (finaler Stand nach Tippfehler-Korrektur „kombiniert" und Neuerzeugung per Generator)
- Checkpoint: finaler Stand nach Review-Einarbeitung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `e067b2a3radial-a3-report.json`: **206/206** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit **exakten rationalen Referenzen** (`fractions.Fraction`; die Labor-Mathematik — Profile f=(r+a)², h=(r+c)², φ=r²+e·r, p=g·r bzw. p=φ′=2r+e; Slots F=2−φ, q=√(f·h)=(r+a)(r+c) auf dem Definitionsbereich, a1=−r²q/2, a4=Fq/2, a3=−p·a1/2−r·a4, a3closed=q·(p·r²/4−r·F/2); Ableitungsformeln von `hasDerivAt_a3_expanded`/`_profile` und direkte Produktregel-Gegenprobe — wurde aus den Lean-Definitionen reimplementiert, nicht aus dem Page-JS importiert): Default frei (a=2,c=1,e=0,g=3,r=1 → q=6, F=1, p=3, a1=−3, a4=3, Term1=9/2, Term2=−3, a3=a3closed=3/2, residual=0, hyp_pos=true, Dq=5, deriv_formel=deriv_direkt=71/4=17,75, deriv_diff=0), Preset Profil-Modus (p=2, a3=0, deriv=12 beide Wege), Mode-Toggle, Preset Voraussetzung verletzt (a=c=r=0 → q=0, a3=0, hyp_pos=false, Ableitungsgrößen n/a), freier Slider a=1 (q=4, a3=1, Residuum 0), zweiter Parametersatz per Slider (a=1,c=3,e=2,g=1,r=2 → q=15, a3=a3closed=120, deriv=244 beide Wege); alle drei Labor-Panels (slot-calc, expansion-calc mit Term1/Term2/t1c/t2c/a3closed und drei Residuen, deriv-calc mit Dq/Satzformel/direkter Gegenprobe/Differenz) gegen die unabhängige Referenz; Proof-Player (6 Schritte inkl. Presets je Schritt — Default, Term-Zerlegung, r=2 mit a3=96, a3_eq_closed, Profil-Modus mit deriv=12, Voraussetzung verletzt mit n/a —, Vor/Zurück, manueller Parameter-Schutz mit Hinweis, Reset, Step-Slider, Tastatursteuerung); Mobile-Layout bei 390 px ohne horizontalen Überlauf; Kernel-Record-Prüfung (genau ein Record `E067B2A3Radial.a3`, Modul `E067B2A3Radial`, Kind `def`, Typ `(Real → Real) → (Real → Real) → (Real → Real) → (Real → Real) → Real → Real`, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `E067B2A3Radial.a1`, `.a4`, `.F._proof_1`), alle 5 Datensatz-Hash-Pins gegen die Dateien nachgerechnet, byte-exakte Einbettung der kompletten Lean-Quelle in `#lean-proof` sowie 10 originale Lean-Snippets in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.

## Screenshots

- `e067b2a3radial-a3-explorer-desktop.png`: Slot-Labor mit Default-Koeffizienten (q=6, F=1, p=3, a1=−3, a4=3, a3=a3closed=1,5, residual=0, hyp_pos=true).
- `e067b2a3radial-a3-expansion-desktop.png`: Expansions-Labor mit Default (Term1=4,5, Term2=−3, a3=1,5, a3closed=1,5, alle Residuen 0).
- `e067b2a3radial-a3-deriv-profil-desktop.png`: Ableitungs-Labor im Profil-Modus (p=φ′=2, deriv_formel=deriv_direkt=12, deriv_diff=0).
- `e067b2a3radial-a3-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset „Voraussetzung verletzt" angewendet, hyp_pos=false, Ableitungsgrößen n/a).

`content-hashes.json` bindet die Seite, den Report, alle Screenshots, das Review-Dokument und den Kurationsdatensatz. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
