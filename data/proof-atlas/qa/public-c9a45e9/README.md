# Öffentliche Post-Deployment-Evidenz für `a2-234e24229c` / `ContinuousSpectralCertificate.A2`

**Scope:** ausschließlich öffentliche Erreichbarkeits- und Inhaltsprüfung dieser einen Seite nach dem Pages-Deployment von Portal-Commit `c9a45e936627c120d21e8a5924fde86f56e1a1a6`; kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Öffentliche URL: https://error-wtf.github.io/ssz-research-portal/proofs/csc-a2.html
- HTTP-Status: **200** (curl, 2026-12-22T01:30Z)
- Remote-SHA-256: `951ae96f6df7c6ef8edfd0069edb69d8af67524fb86db3ddf75096c43a6039a0` — **byte-identisch** mit der versionierten Seite `proofs/csc-a2.html`
- Deployment: Pages-Workflow-Run `50944943664` (success), `publishedAt=2026-12-22T01:28:52Z`, `portalCommit=c9a45e9…` (Snapshot in `deployment.json`)

## Ergebnisse

- `csc-a2-public-report.json`: **108/108** deklarationsspezifische Browser-/Mathematikchecks gegen die **öffentliche** URL `https://error-wtf.github.io/ssz-research-portal` (dieselbe Check-Suite wie lokal: Default-Zustand, Presets, Randwinkel, Raster-Labor inkl. negativeProbeExplicit G={e₁} → gridCert=1 und Gate FALSCH, feines Raster gegen unabhängige Referenz, Proof-Player mit 9 Schritten und Presets, Mobile ohne Overflow, Kernel-Record-, Datensatz-Hash-, Byte-exaktheits- und Snippet-Checks); **keine Konsolen-, Seiten- oder Response-Fehler**.
- `work-queue.json` / `worker-state.json`: öffentliche Snapshots direkt nach dem C1-Deployment — erwartungsgemäßer Zwischenstand: `fullyComplete14of14=13`, genau ein offenes `deploy_and_http_verify` (dieses Item), Worker-Claim `a2-234e24229c` mit `remainingActions=['deploy_and_http_verify']`. Die Finalisierung (publicly_reachable=true, complete=true, Claim-Abschluss) erfolgt mit dem Evidenz-Commit C2.
- Screenshots (öffentlich gerendert): `csc-a2-circle-desktop.png` (Einheitskreis-Explorer θ=45°), `csc-a2-grid-desktop.png` (Raster-Labor G={e₁}), `csc-a2-mobile.png` (390 px ohne Overflow).

`content-hashes.json` bindet alle versionierten Dateien dieses Verzeichnisses sowie die Seite. Die lokale Pre-Deployment-Evidenz liegt separat unter `data/proof-atlas/qa/csc-a2-local/`.
