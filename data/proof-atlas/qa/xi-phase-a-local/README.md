# Lokale Pre-Deployment-Evidenz für `a-8b6baf2f14` / `RHPhaseParity.A`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-Abschluss.

- Proof-Seite: `proofs/xi-phase-a.html`
- Seiten-SHA-256: `58980cd173f3c56b1ac72be0dffd97b894dc98fc37ea08cb045286d41177abf8`
- Checkpoint: `2026-12-21T22:52:54.070499Z`

## Ergebnisse

- `xi-phase-a-report.json`: **59/59** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, einschließlich unabhängiger 50-stelliger mpmath-Referenzen für A(t), A′(t), A″(t) und L(t) an t = 0, 5, 10 sowie den externen Nullstellenordinaten 14.134725141734695 und 21.022039638771552; Kreuzcheck der beiden unabhängigen Browser-Berechnungen von A′(t) (Zentraldifferenz gegen −Im X′(it) aus reeller Richtungsdifferenz); Numerisch-Null-Checks für Im ξ(½+it) (A_real) und Re X′(it) (X_deriv_axis); Geradheits-Konsistenz A(−5)=A(5); Proof-Player- und Mobile-Checks; keine Konsolen-, Seiten- oder Response-Fehler.
- Kernel-Record-Prüfung im selben Lauf: genau ein Record `RHPhaseParity.A`, Modul `XiPhase`, Kind `def`, elaborierter Typ `Real → Real`, `typeDeps=[Real]`, Axiome nur `propext`/`Classical.choice`/`Quot.sound`, öffentlich und nicht intern.
- Originale Lean-Snippets (def A bis laguerre_limit) in Quelle und Seite identisch.

## Screenshots

- `xi-phase-a-explorer-desktop.png`: linearer A(t)-Plot über [−15,15] mit Nulllinie und Skalenlabels sowie log₁₀|A(t)|-Plot über [0,30] mit den drei externen Nullstellenmarken.
- `xi-phase-a-laguerre-desktop.png`: Laguerre-Panel mit L(t)-Plot über [0,15].
- `xi-phase-a-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf.

Alle drei Aufnahmen wurden visuell geprüft. `content-hashes.json` bindet die Seite und die versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
