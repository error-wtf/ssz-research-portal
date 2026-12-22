# Öffentliche Post-Deployment-Evidenz für `a2_rayleighassumption-93331040ad` / `ContinuousSpectralCertificate.A2_rayleighAssumption`

**Scope:** ausschließlich öffentliche Erreichbarkeits- und Inhaltsprüfung dieser einen Seite nach dem Pages-Deployment von Portal-Commit `38341c6daa82e912a55248dc6d58c2f2e19aa0d0`; kein RH-/M1/T09-/SSZ-/P5-Numerik-Abschluss.

- Öffentliche URL: https://error-wtf.github.io/ssz-research-portal/proofs/csc-a2-rayleighassumption.html
- HTTP-Status: **200** (curl, 2026-12-22T02:55Z)
- Remote-SHA-256: `8a2abb6cf5ef3ee6f175452d10dc8a4052df9a7c4f5068ae5ecec903aa51eec8` — **byte-identisch** mit der versionierten Seite `proofs/csc-a2-rayleighassumption.html`
- Deployment: Pages-Workflow-Run `50958132697` (success), `publishedAt=2026-12-22T02:54:00Z`, `portalCommit=38341c6…` (Snapshot in `deployment.json`)

## Ergebnisse

- `csc-a2-rayleighassumption-public-report.json`: **139/139** deklarationsspezifische Browser-/Mathematikchecks gegen die **öffentliche** URL `https://error-wtf.github.io/ssz-research-portal` (dieselbe Check-Suite wie lokal: Default-Modus e₀ mit eigvec-Festwert und Residuum 0, freier Modus mit allen vier Presets inkl. Viewport- und Slider-Checks, freie Slider, Grenzfall u = 0 mit Q n/a, rationale Beispiele (3/5,4/5) → 16/25 exakt und (1,1) → Q = 1/2 exakt, Proof-Player mit 6 Schritten inkl. Presets und manuellem Parameter-Schutz, Step-Slider, Tastatursteuerung, Mobile 390 px ohne Overflow, Kernel-Record- inkl. Kind-Annotation und wörtlichem elaboriertem Typ, Datensatz-Hash-, Byte-exaktheits- und Snippet-Checks); **keine Konsolen-, Seiten- oder Response-Fehler**.
- `worker-state.json` / `work-queue.json`: Snapshots des Portal-Worker-Zustands zum Verifikationszeitpunkt (Einheit mit `nextActions=["deploy_and_http_verify"]`, `publicly_reachable` wird erst durch die Registration in Commit C2 auf true gesetzt).

`content-hashes.json` bindet alle versionierten Evidenzdateien dieses Verzeichnisses sowie die öffentliche Seite. Die Registration von `publicEvidence` im Kurationsdatensatz erfolgt in Commit C2.
