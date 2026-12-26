# Lokale Pre-Deployment-Evidenz für `a-fb646160f6` / `SSZ.D048.a`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-Physik-Abschluss.

- Proof-Seite: `proofs/ssz-d048-a.html`
- Seiten-SHA-256: `7aa2b73b5362ed6ccb1128e192bf90dab4ff0f054f7af1125729e27168a6df84`
- Checkpoint: `2026-12-21T23:10:58Z` (finaler Stand nach Review-Einarbeitung und Badge-Finalisierung)

## Ergebnisse

- `ssz-d048-a-report.json`: **87/87** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, einschließlich unabhängiger mpmath-Referenzen (80 Stellen) für φ, a, b, r, X, Y, die Wachstumsfaktoren pro Viertel-/halber/voller Umdrehung sowie speed, curvature und Bogenlänge (speed_eq/curvature_eq/arc) an t = 0 und t = π; Konsistenzcheck des Wachstumsverhältnisses r(t+π/2)/r(t) gegen den angezeigten Viertelumdrehungs-Faktor (growth); Druckpunkte-Check r(a,0,2π) = e^φ (printed); Viertelumdrehungs-Vergleich quarter_A = e^{φ/4} < quarter_B = φ (quarters/modelB); Proof-Player- und Mobile-Checks; keine Konsolen-, Seiten- oder Response-Fehler.
- **Neu nach Review-Einarbeitung:** die neun statischen 20-Dezimalen-Zellen der Beispiele-Tabelle werden string-exakt gegen korrekt gerundete 80-stellige mpmath-Referenzen geprüft (`fmt20`: mp.nstr mit 60 signifikanten Stellen + Decimal ROUND_HALF_UP; Werte werden nicht aus Anzeige-Strings abgeleitet). Dies fängt die von den Mathe-Reviews gefundenen Rundungsfortpflanzungsfehler (speed …240 statt …238, Bogenlänge …500 statt …497) sowie das Zero-Padding-Artefakt ab. Zusätzlich prüft ein Attribution-Check, dass e^{φ/4} bei t = π/2 nicht allein dem Satz `printed` zugeschrieben wird.
- Kernel-Record-Prüfung im selben Lauf: genau ein Record `SSZ.D048.a`, Modul `Spirale`, Kind `def`, elaborierter Typ `Real`, `typeDeps=[Real]`, Axiome nur `propext`/`Classical.choice`/`Quot.sound`, öffentlich und nicht intern; proofDeps enthalten `SSZ.D048.phi` und `Real.pi`.
- Originale Lean-Snippets (def phi/a/b/r bis curvature_eq) in Quelle und Seite identisch.

## Screenshots

- `ssz-d048-a-spiral-desktop.png`: logarithmische Spirale über eine volle Umdrehung [0, 2π] mit den vier Marken t = 0, π/2, π, 2π und aktueller Position.
- `ssz-d048-a-metric-desktop.png`: Viertelumdrehungs-Vergleich (quarters/modelB) und metrische Panel (speed_eq/curvature_eq/arc) mit Player.
- `ssz-d048-a-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf.

Alle drei Aufnahmen wurden visuell geprüft. `content-hashes.json` bindet die Seite und die versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
