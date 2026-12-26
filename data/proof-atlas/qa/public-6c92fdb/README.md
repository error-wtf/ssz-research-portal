# Öffentliche Post-Deployment-Evidenz für `a2_apply_e0-bdedac5ce9` / `ContinuousSpectralCertificate.A2_apply_e0`

**Scope:** ausschließlich öffentliche Erreichbarkeits- und Inhaltsprüfung dieser einen Seite nach dem Pages-Deployment von Portal-Commit `6c92fdb89724988e3878185f9dec11751e577e70`; kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Öffentliche URL: https://error-wtf.github.io/ssz-research-portal/proofs/csc-a2-apply-e0.html
- HTTP-Status: **200** (curl, 2026-12-22T02:27Z)
- Remote-SHA-256: `39d3269226373eb05111b3df244231a53bb133bb561263b7686ee83b651c07f1` — **byte-identisch** mit der versionierten Seite `proofs/csc-a2-apply-e0.html`
- Deployment: Pages-Workflow-Run `50953929135` (success), `publishedAt=2026-12-22T02:26:36Z`, `portalCommit=6c92fdb…` (Snapshot in `deployment.json`)

## Ergebnisse

- `csc-a2-apply-e0-public-report.json`: **127/127** deklarationsspezifische Browser-/Mathematikchecks gegen die **öffentliche** URL `https://error-wtf.github.io/ssz-research-portal` (dieselbe Check-Suite wie lokal: Default-Modus e₀ mit Lemma-Block und Residuum 0, Modus e₁ mit μ=1, freier Modus mit allen vier Presets inkl. Viewport- und Slider-Checks, freie Slider, Grenzfall u = 0, rationales Beispiel (3/5,4/5) → (0,4/5) exakt, Proof-Player mit 6 Schritten inkl. Presets und manuellem Parameter-Schutz, Step-Slider, Tastatursteuerung, Mobile 390 px ohne Overflow, Kernel-Record- inkl. Kind-Annotation und wörtlichem elaboriertem Typ, Datensatz-Hash-, Byte-exaktheits- und Snippet-Checks); **keine Konsolen-, Seiten- oder Response-Fehler**.
- `worker-state.json` / `work-queue.json`: Snapshots des Portal-Worker-Zustands zum Verifikationszeitpunkt (Einheit mit `nextActions=["deploy_and_http_verify"]`, `publicly_reachable` wird erst durch die Registration in Commit C2 auf true gesetzt).

`content-hashes.json` bindet alle versionierten Evidenzdateien dieses Verzeichnisses sowie die öffentliche Seite. Die Registration von `publicEvidence` im Kurationsdatensatz erfolgt in Commit C2.
