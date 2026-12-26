# Lokale Pre-Deployment-Evidenz für `a1-0804667fad` / `TotDeriv.a1`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/totderiv-a1.html`
- Seiten-SHA-256: `11337f92a45098d1338ed54393d5f1363658cb0f3bcb3d7038774271587c9731`
- Checkpoint: finaler Stand nach Review-Einarbeitung und Badge-Finalisierung (siehe `content-hashes.json` für den genauen Zeitpunkt)

## Ergebnisse

- `totderiv-a1-report.json`: **83/83** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit **exakten rationalen Referenzen** (`fractions.Fraction`; das F=2−φ-Preset mit mpmath): Slot-Defaults (r=2,p=3,F=1,q=4 → a1=−8, a4=2, a3=a3closed=8, residual=0) und Slider-Extreme, Residuum ≈ 0 (a3_eq_closed), Presets (Default, F=2−φ, q=0), Ableitungs-Labor Defaults/Extreme/Step-3-Preset mit unabhängiger Weg-A/Weg-B-Rechnung (Default beide exakt 513/4 = 128,25, deriv_diff ≈ 0; deriv_forms_consistent), unabhängige Literale (−8, 513/4, −10, 0,3819660112501051), Proof-Player (6 Schritte, Preset-Werte nach Reset, manueller Parameter-Schutz), Mobile-Layout, Kernel-Record-Prüfung (genau ein Record `TotDeriv.a1`, Modul `E067B2A3Derivative`, Kind `def`, Typ `Real → Real → Real`, `typeDeps=[Real]`, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `TotDeriv.a1._proof_1`) und originale Lean-Snippets in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.
- `fault-injection/`: versionierter **Negativnachweis** — sabotierte a1-Formel (−r²q/3 statt −r²q/2) wird von Check #29 gefangen (exit 1, ok=false, 29 Checks protokolliert); belegt, dass die QA die Kernmathematik tatsächlich prüft und das Protokoll bei fail-fast nicht verliert (incrementelles `_write_report`).

## Screenshots

- `totderiv-a1-slots-desktop.png`: Slot-Explorer mit Default-Parametern (a1=−8, a3=a3closed=8, residual=0).
- `totderiv-a1-deriv-desktop.png`: Ableitungs-Labor mit Default-Steigungen (wegA=wegB=128,25, deriv_diff=0).
- `totderiv-a1-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset q=0 angewendet).

Alle drei Aufnahmen wurden visuell geprüft. `content-hashes.json` bindet die Seite und alle versionierten Evidenzdateien (inkl. Fault-Injection). Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
