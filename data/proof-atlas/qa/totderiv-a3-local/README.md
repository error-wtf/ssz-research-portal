# Lokale Pre-Deployment-Evidenz für `a3-a9227694a0` / `TotDeriv.a3`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/totderiv-a3.html`
- Seiten-SHA-256: `efa9cf7676b552e01b00f204a9c8a2cfb7d14c7d5f616f4051e51ca792664d28` (finaler Stand nach Befund-Einarbeitung: LaTeX-Block mit einfachen Backslashes, Schritt-3-Präzisierung)
- Checkpoint: finaler Stand nach Review-Einarbeitung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `totderiv-a3-report.json`: **186/186** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit **exakten rationalen Referenzen** (`fractions.Fraction`; Slot-Mathematik a1=−r²q/2, a4=Fq/2, a3=−p·a1/2−r·a4=Term1+Term2, a3closed=q·(p·r²/4−r·F/2), volle Expansion p·r²·q/4−r·F·q/2 und Ableitungs-Labor D=d/dx mit linearen Slot-Funktionen, Weg A (Produktregel-Kette von deriv_a3_prule) und Weg B (geschlossene Form von deriv_a3closed_explicit) — aus den Lean-Definitionen reimplementiert, nicht aus dem Page-JS importiert): Default (2,3,1,4) mit a1=−8, a4=2, Term1=12, Term2=−4, a3=a3closed=8, Residuum 0; φ-Preset (Residuum bleibt ~0, F=2−φ); preset-zero (alle Slots 0, nach Default-Reset); freier Slider r=1; zweiter Parametersatz (1,2,3,5) mit a3=a3closed=−5; Deriv-Labor Default (wegA=wegB=513/4=128,25, D_a1=−69/2, D_a4=−7/2, diff=0) und x0=0-Fall (wegA=wegB=28); alle drei Labor-Panels (slot-calc, expansion-calc mit Term1/Term2/Expansion/zwei Residuen, deriv-calc) gegen die unabhängige Referenz; Proof-Player (6 Schritte inkl. Presets je Schritt — Schritt-3-Preset mit wegA=wegB=12 —, Vor/Zurück, manueller Parameter-Schutz mit Hinweis, Reset, Step-Slider, Tastatursteuerung); Mobile-Layout bei 390 px ohne horizontalen Überlauf; Kernel-Record-Prüfung (genau ein Record `TotDeriv.a3`, Modul `E067B2A3Derivative`, Kind `def`, Typ `Real → Real → Real → Real → Real`, typeDeps [Real], nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `TotDeriv.a1`, `TotDeriv.a4`, `TotDeriv.a1._proof_1`), alle 5 Datensatz-Hash-Pins gegen die Dateien nachgerechnet, byte-exakte **vollständige** Einbettung der kompletten Lean-Quelle in `#lean-proof` (inkl. Modulkommentar und #print-Schwanz) sowie 12 originale Lean-Snippets, LaTeX-Block-Integrität (keine doppelten Backslashes) und Existenz aller lokalen Link-Ziele; keine Konsolen-, Seiten- oder Response-Fehler.

## Screenshots

- `totderiv-a3-explorer-desktop.png`: Slot-Explorer mit Default-Parametern (a1=−8, a4=2, a3=a3closed=8, residual=0).
- `totderiv-a3-expansion-desktop.png`: Expansions-Labor mit Default (Term1=12, Term2=−4, a3=8, voll expandiert 12−4=8, a3closed=8, beide Residuen 0).
- `totderiv-a3-deriv-desktop.png`: Ableitungs-Labor mit Default (D_a1=−34,5, D_a4=−3,5, deriv_wegA=deriv_wegB=128,25, deriv_diff=0).
- `totderiv-a3-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset „q = 0" angewendet, alle Slots 0).

`content-hashes.json` bindet die Seite, den Report, alle Screenshots, das Review-Dokument und den Kurationsdatensatz. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
