# Öffentliche Post-Deployment-Evidenz für `a3closed-48a02cfd15` / `TotDeriv.a3closed` (projekte-Anhängung an die geteilte Seite)

**Scope:** ausschließlich öffentliche Erreichbarkeits- und Inhaltsprüfung der geteilten Seite nach dem Pages-Deployment von Portal-Commit `afa6f73888642fbbeaaf6f9e988e4dabdac8a477` (C1 dieser Einheit); kein RH-/M1/T09-/SSZ-Abschluss. Die Seite `proofs/totderiv-a3closed.html` wurde bei diesem Deployment **nicht verändert** (SHA-256 `2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b`); sie dokumentiert beide Pfade (eigen/ssz und projekte) und beide Queue-Items (`a3closed-1122fca9d3`, `a3closed-48a02cfd15`) bereits ausdrücklich. Ehrlicher Status der Datei Fassung 3195a7bc…: Gesamtdatei kompiliert NICHT (9 Taktik-Fehler in anderen Theoremen, dokumentiert); Deklaration elaboriert fehlerfrei (Minimal-Auszug, Exit 0); Kernel-Fakten versionsunabhängig. Es wird kein Compile-/Replay-/Nanoda-Erfolg der Gesamtdatei behauptet.

- Öffentliche URL (geteilte Seite): https://error-wtf.github.io/ssz-research-portal/proofs/totderiv-a3closed.html
- HTTP-Status: **200** (urllib, 2026-12-22T06:48:04.611Z)
- Remote-SHA-256: `2ca2f098936f876ccf041f816baa39f4ca4e952761d8d5c48fc7ab7e819e636b` — **byte-identisch** mit der versionierten Seite (und mit dem Stand der Schwester-Einheit)
- Öffentlicher Datensatz dieser Einheit: https://error-wtf.github.io/ssz-research-portal/data/proof-atlas/curation/a3closed-48a02cfd15.json — HTTP **200** (Stand C1, `publicEvidence` noch null)
- Öffentlicher Schwester-Datensatz: https://error-wtf.github.io/ssz-research-portal/data/proof-atlas/curation/a3closed-1122fca9d3.json — HTTP **200** (dessen `publicEvidence` bleibt gültig, Seite unverändert)
- Öffentliches Review-Dokument dieser Einheit: https://error-wtf.github.io/ssz-research-portal/data/proof-atlas/review/totderiv-a3closed-projekte.md — HTTP **200**
- Deployment: Pages-Workflow-Run `50993527753` (success), Pages-Deployment created `2026-12-22T06:47:02Z`, Deploy-Schritt abgeschlossen `2026-12-22T06:47:32Z`, `portalCommit=afa6f73888642fbbeaaf6f9e988e4dabdac8a477` (Snapshot in `deployment.json`)

## Ergebnisse

- `report.json`: **225/225** Checks gegen die **öffentliche** URL (QA-Variante `scripts/qa_totderiv_a3closed_projekte_page.py`: alle statischen Pins des eigenen Datensatzes inkl. aller 10 per-Datei-Evidenz-Einträge, cmp-Frischverifikation projekte == eigen/ssz, Schwester-publicEvidence-Gültigkeit, Seiten-Unverändertheit, Link-Existenz, Privacy, ehrlicher Versionsstatus; Browser: Explorer gegen unabhängige Fraction-Referenz bei 6 Parametersets, Presets, SVG-Labs, 6-Schritt-Player mit Schritt-Rechnung-Sync, Tastatur, Play/Pause, Mobile 390 px); **keine Konsolen-, Seiten- oder Response-Fehler**. Der Lauf verifiziert bewusst den C1-Deployment-Stand (`publicEvidence` noch null).
- Screenshots: `totderiv-a3closed-projekte-desktop.png`, `totderiv-a3closed-projekte-mobile.png` (von der öffentlichen URL aufgenommen).
- `worker-state.json` / `work-queue.json`: Snapshots zum Verifikationszeitpunkt (Claim `a3closed-48a02cfd15` aktiv, 13/14, remaining `deploy_and_http_verify`).

`content-hashes.json` bindet alle versionierten Evidenzdateien dieses Verzeichnisses, die geteilte Seite, beide Datensaätze und das Review-Dokument im Stand **nach** publicEvidence-Registration (Commit C2). Die Registration erfolgt in C2 mit `sharedWith: a3closed-1122fca9d3`.
