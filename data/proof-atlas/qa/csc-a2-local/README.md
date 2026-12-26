# Lokale Pre-Deployment-Evidenz für `a2-234e24229c` / `ContinuousSpectralCertificate.A2`

**Scope:** ausschließlich lokale Prüfung dieser einen öffentlichen Definition; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/csc-a2.html`
- Seiten-SHA-256: `951ae96f6df7c6ef8edfd0069edb69d8af67524fb86db3ddf75096c43a6039a0`
- Checkpoint: finaler Stand nach Review-Einarbeitung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `csc-a2-report.json`: **108/108** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit unabhängigen Referenzen (math.sin/cos plus exakte Literale für θ=0°/90°/180°/270°, G={e₁}, G={e₀,e₁}, θ=45° → q=1/2): Default-Zustand θ=45° (u=(cos45°,sin45°), q=1/2, Residuum ≈ 0 gemäß quadForm_A2, λ_actual=0), Presets θ=0° (u=e₀, q=0=λ_actual, Minimierer, Eigenvektor μ=0, A2 u = 0), θ=90° (q=1 Maximum, Eigenvektor μ=1), Randwinkel 180°/270°, Raster-Labor (leer → n/a; G={e₁} → gridCert=1 exakt, Gate FALSCH, gridCert_A2_pos anwendbar, 1 SVG-Punkt; G={e₀,e₁} → gridCert=0, Gate WAHR trivial, getroffen; feines Raster 8 Punkte bei 22,5°+k·45° → gridCert = min sin²(22,5°+k·45°) ≈ 0,1464 gegen unabhängige Referenz, Gate weiter FALSCH gemäß negativeProbe, 8 SVG-Punkte; hinzugefügter θ=0°-Punkt → trifft Minimierer, gridCert=0), Proof-Player (9 Schritte, Presets je Schritt inkl. G={e₁} in Schritt 8, manueller θ-Parameter-Schutz, Reset mit Preset-Wiederanwendung), Mobile-Layout bei 390 px ohne horizontalen Überlauf, Kernel-Record-Prüfung (genau ein Record `ContinuousSpectralCertificate.A2`, Modul `ContinuousSpectralCertificate`, Kind `def`, elaborierter Typ `ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin 2)) (EuclideanSpace Real (Fin 2))`, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `EuclideanSpace.proj`/`EuclideanSpace.single`/`ContinuousLinearMap.smulRight`), Datensatz-Hash-Pins (kernelEvidence, fullExport, replayEvidence, strictReplayExcerpt, kernelExportReceipt alle gegen die Dateien nachgerechnet), byte-exakte Einbettung der kompletten Lean-Quelle in `#lean-proof` sowie originale Lean-Snippets in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.
- Während der Entwicklung von der QA selbst gefangener und behobener Befund: ein Regex-Fehler im QA-Skript selbst (fehlende Capture-Group beim u-Zeilen-Parser, IndexError) — behoben, danach 108/108 grün; außerdem zwei ruff-Befunde am QA-Skript (EXE001 Shebang/Executable-Bit, FURB167 re.S → re.DOTALL) behoben.

## Screenshots

- `csc-a2-circle-desktop.png`: Einheitskreis-Explorer bei θ=45° mit Operatorpfeil A2 u = (0, u 1), Minimierergerade und Eigenvektor-Markierungen.
- `csc-a2-grid-desktop.png`: Raster-Zertifikats-Labor mit G={e₁} (gridCert=1, naives Gate FALSCH — negativeProbeExplicit).
- `csc-a2-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset G={e₁} angewendet).

`content-hashes.json` bindet die Seite und alle versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
