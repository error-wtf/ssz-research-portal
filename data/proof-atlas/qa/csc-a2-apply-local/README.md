# Lokale Pre-Deployment-Evidenz für `a2_apply-428480261e` / `ContinuousSpectralCertificate.A2_apply`

**Scope:** ausschließlich lokale Prüfung dieses einen öffentlichen Lemmas; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/csc-a2-apply.html`
- Seiten-SHA-256: `97b0d883f197298e7bf07af88dbf8b0d39c89941b81a558e180a3a9f3a044c6d`
- Checkpoint: finaler Stand nach Review-Einarbeitung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `csc-a2-apply-report.json`: **122/122** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit unabhängigen Referenzen (exakte Literale für alle Presets und den Default-Punkt; die drei Labor-Routen aus der Lemma-Aussage reimplementiert, nicht aus dem Page-JS importiert): Default (0,6/0,8), Presets e₀=(1,0) → A2 u = 0 mit Kern-Geraden-Anzeige, e₁=(0,1) → A2 u = e₁, Nullvektor (0,0) → A2 u = 0 mit ausgeblendetem u-Pfeil, neg (2,−3) → A2 u = (0,−3) inkl. Viewport-Check (u-Punkt innerhalb viewBox ±3,5, Slider nicht geclampt — Review-Befund behoben), Kern-Gerade (1,5/0), freie Slider (−1,25/1,75), rationales Beispiel (3/5,4/5) → A2 u = (0,4/5) exakt; alle drei Routen (Definitionsroute s = proj 1 u = x₁ dann s·e₁; Lemma-Route (u 1)·single 1 1; Matrix-Route diag(0,1) als Konsistenz-Anzeige) mit Residuen ≈ 0; Proof-Player (6 Schritte inkl. Presets je Schritt, Nullvektor-Preset in Schritt 5, manueller Parameter-Schutz, Reset mit Preset-Wiederanwendung); Mobile-Layout bei 390 px ohne horizontalen Überlauf; Kernel-Record-Prüfung (genau ein Record `ContinuousSpectralCertificate.A2_apply`, Modul `ContinuousSpectralCertificate`, Kernel-Kind `theorem` — lemma elaboriert als thmInfo, Queue-Kind `lemma` aus Source-Parsing, elaborierter Typ wörtlich gegen den Export-String geprüft, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `ContinuousSpectralCertificate.A2`/`EuclideanSpace.proj`/`PiLp.proj_apply`/`EuclideanSpace.single`); Datensatz-Hash-Pins (kernelEvidence, fullExport, replayEvidence, strictReplayExcerpt, kernelExportReceipt alle gegen die Dateien nachgerechnet, inkl. kernelKindNote und sharedArtifactNote); byte-exakte Einbettung der kompletten Lean-Quelle in `#lean-proof` sowie originale Lean-Snippets in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.
- Unterwegs von der QA selbst gefangene und behobene Befunde: fünf ruff-RUF059-Befunde (unbenutzte Unpack-Variablen im Rational-Beispiel-Block) — behoben; zwei zusätzliche Viewport-Checks für den neg-Preset nach dem Review-Befund ergänzt (120 → 122 Checks).

## Screenshots

- `csc-a2-apply-lab-desktop.png`: Operatorformel-Labor am Default-Punkt (0,6/0,8) mit u-Pfeil, A2-Pfeil (0, 0,8) und Projektionslinie.
- `csc-a2-apply-neg-desktop.png`: Labor am Preset (2, −3) — negativer Koordinatenfall innerhalb des erweiterten Viewports.
- `csc-a2-apply-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Preset Nullvektor angewendet).

`content-hashes.json` bindet die Seite und alle versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
