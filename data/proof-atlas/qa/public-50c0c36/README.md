# Öffentliche Post-Deployment-Evidenz für `a2_apply-428480261e` / `ContinuousSpectralCertificate.A2_apply`

**Scope:** ausschließlich öffentliche Erreichbarkeits- und Inhaltsprüfung dieser einen Seite nach dem Pages-Deployment von Portal-Commit `50c0c36cace3dfb168b657194b5c44254dd34daa`; kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Öffentliche URL: https://error-wtf.github.io/ssz-research-portal/proofs/csc-a2-apply.html
- HTTP-Status: **200** (curl, 2026-12-22T01:55Z)
- Remote-SHA-256: `97b0d883f197298e7bf07af88dbf8b0d39c89941b81a558e180a3a9f3a044c6d` — **byte-identisch** mit der versionierten Seite `proofs/csc-a2-apply.html`
- Deployment: Pages-Workflow-Run `50948875946` (success), `publishedAt=2026-12-22T01:54:21Z`, `portalCommit=50c0c36…` (Snapshot in `deployment.json`)

## Ergebnisse

- `csc-a2-apply-public-report.json`: **122/122** deklarationsspezifische Browser-/Mathematikchecks gegen die **öffentliche** URL `https://error-wtf.github.io/ssz-research-portal` (dieselbe Check-Suite wie lokal: Default-Punkt, alle Presets inkl. Nullvektor und neg (2,−3) mit Viewport-Check, freie Slider, rationales Beispiel (3/5,4/5) → (0,4/5) exakt, drei Labor-Routen mit Residuen ≈ 0, Kern-Geraden-Anzeige, Proof-Player mit 6 Schritten und Presets, Mobile ohne Overflow, Kernel-Record- inkl. Kind-Annotation und elaboriertem Typ, Datensatz-Hash-, Byte-exaktheits- und Snippet-Checks); **keine Konsolen-, Seiten- oder Response-Fehler**.
- `work-queue.json` / `worker-state.json`: öffentliche Snapshots direkt nach dem C1-Deployment — erwartungsgemäßer Zwischenstand: `fullyComplete14of14=14`, genau ein offenes `deploy_and_http_verify` (dieses Item), Worker-Claim `a2_apply-428480261e` mit `remainingActions=['deploy_and_http_verify']`. Die Finalisierung (publicly_reachable=true, complete=true, Claim-Abschluss, full14=15) erfolgt mit dem Evidenz-Commit C2.
- Screenshots (öffentlich gerendert): `csc-a2-apply-lab-desktop.png` (Operatorformel-Labor Default-Punkt), `csc-a2-apply-neg-desktop.png` (Preset (2,−3)), `csc-a2-apply-mobile.png` (390 px ohne Overflow).

`content-hashes.json` bindet alle versionierten Dateien dieses Verzeichnisses sowie die Seite. Die lokale Pre-Deployment-Evidenz liegt separat unter `data/proof-atlas/qa/csc-a2-apply-local/`.
