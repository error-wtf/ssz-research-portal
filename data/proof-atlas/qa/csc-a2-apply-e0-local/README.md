# Lokale Pre-Deployment-Evidenz für `a2_apply_e0-bdedac5ce9` / `ContinuousSpectralCertificate.A2_apply_e0`

**Scope:** ausschließlich lokale Prüfung dieses einen öffentlichen Lemmas; keine öffentliche Erreichbarkeit und kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Proof-Seite: `proofs/csc-a2-apply-e0.html`
- Seiten-SHA-256: `39d3269226373eb05111b3df244231a53bb133bb561263b7686ee83b651c07f1`
- Checkpoint: finaler Stand nach Review-Einarbeitung (genauer Zeitpunkt in `content-hashes.json`)

## Ergebnisse

- `csc-a2-apply-e0-report.json`: **127/127** deklarationsspezifische Browser-/Mathematikchecks gegen `http://127.0.0.1:46065`, mit unabhängigen Referenzen (A2 (x₀,x₁) = (0,x₁) aus der Lemma-Aussage `A2_apply` reimplementiert, nicht aus dem Page-JS importiert; exakte rationale Literale): Default-Modus e₀ (Lemma-Block mit (e₀ 1) = 0, A2 e₀ = (e₀ 1) • e₁ = 0 = 0 · e₀, Residuum 0, Operatorpfeil ausgeblendet, u-Pfeil bei (1,0)), Modus e₁ (A2 e₁ = (0,1) = 1·e₁, μ-Block mit Residuum 0, A2-/μ-Pfeile sichtbar), freier Modus mit Presets axis0 (1,5/0) → Eigenraum λ=0, axis1 (0/2) → λ=1, generic (1/1) → kein Eigenvektor (μ-Pfeil ausgeblendet), neg-e0 (−1/0) → λ=0 inkl. Viewport-Checks (u-/A2-Punkt innerhalb viewBox ±3,5) und Slider-nicht-geclampt-Check, freie Slider (−1,25/1,75) → generischer Punkt, Grenzfall u = 0 (Statustext „0 = μ·0 für jedes μ", u-Pfeil ausgeblendet), rationales Beispiel (3/5,4/5) → A2 u = (0,4/5) exakt; Proof-Player (6 Schritte inkl. Presets je Schritt — Schritte 1–4 Modus e₀, Schritt 5 Modus e₁, Schritt 6 freier Punkt (1,0) —, manueller Parameter-Schutz gegen Player-Überschreibung, Reset mit Preset-Wiederanwendung, Step-Slider-Sprung, Tastatursteuerung ArrowLeft/ArrowRight); Mobile-Layout bei 390 px ohne horizontalen Überlauf inkl. Modus-Wechsel; Kernel-Record-Prüfung (genau ein Record `ContinuousSpectralCertificate.A2_apply_e0`, Modul `ContinuousSpectralCertificate`, Kernel-Kind `theorem` — lemma elaboriert als thmInfo, Queue-Kind `lemma` aus Source-Parsing, elaborierter Typ wörtlich gegen den Export-String geprüft, nur Standardaxiome, öffentlich/nicht intern, proofDeps mit `ContinuousSpectralCertificate.A2_apply`/`ContinuousSpectralCertificate.A2`/`EuclideanSpace.single`); Datensatz-Hash-Pins (kernelEvidence, fullExport, replayEvidence, strictReplayExcerpt, kernelExportReceipt alle gegen die Dateien nachgerechnet, inkl. kernelKindNote); byte-exakte Einbettung der kompletten Lean-Quelle in `#lean-proof` sowie originale Lean-Snippets (Lemma 271, A2_apply 236, A2_rayleighAssumption 278, rayleighMin_A2_eq_zero 286) in Quelle und Seite; keine Konsolen-, Seiten- oder Response-Fehler.
- Unterwegs von der QA bzw. den Reviews gefangene und behobene Befunde: doppelter `PROBE_NAMES`-Eintrag im Evidenz-Skript (Axiom-Probe-Log listete A2_apply_e0 doppelt) — korrigierter Re-Probe gegen denselben frischen Build, Log jetzt 17 eindeutige Deklarationen; übertreibende Probe-Abdeckungs-Formulierung („17/17 Deklarationen des Moduls") — präzisiert auf „17 ausgewählte Deklarationen" plus modulweiter Beleg über den vollständigen Kernel-Export (56 Records); falsche Normalisierungsnotizen im Receipt — auf verifizierte Byte-Fakten korrigiert; ungelabelte Platzhalter im Export-Kommando — als bewusste Privacy-Redaktion gekennzeichnet (`commandRedactionNote`).

## Screenshots

- `csc-a2-apply-e0-lab-e0-desktop.png`: Eigenvektor-Labor im Default-Modus e₀ (Lemma-Fall: A2 e₀ = 0, Operatorpfeil ausgeblendet, Residuum 0).
- `csc-a2-apply-e0-lab-generic-desktop.png`: Labor im freien Modus am generischen Punkt (1,1) — kein Eigenvektor, μ-Pfeil ausgeblendet.
- `csc-a2-apply-e0-mobile.png`: mobile Darstellung bei 390 px ohne horizontalen Überlauf (Modus e₁ angewendet).

`content-hashes.json` bindet die Seite und alle versionierten Evidenzdateien. Öffentliche HTTP-/Hash-Evidenz wird erst nach dem Pages-Deployment in einem separaten Verzeichnis ergänzt.
