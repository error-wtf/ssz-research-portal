# Public verification — portal `e054f2181af308170abd416f956c7325faa8c1eb`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50919249058` (build and deploy successful)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `e054f2181af308170abd416f956c7325faa8c1eb`
- `publishedAt`: `2026-12-21T22:54:18Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `xi-phase-a-report.json`: **59/59 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/xi-phase-a.html`,
  including independent 50-digit mpmath references for A(t), A′(t), A″(t) and
  L(t) at t = 0, 5, 10 and the external zero ordinates
  14.134725141734695 / 21.022039638771552, the dual independent browser
  derivative computations, numerically-zero checks for Im ξ(½+it) (A_real)
  and Re X′(it) (X_deriv_axis), evenness consistency, proof player and
  mobile layout; no console, page or response errors.
- `general-report.json`: **27/27 checks passed** against the public portal
  base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary
  Mellin page; no console or page errors.
- `content-hashes.json`: **8/8 individual curated proof pages** returned
  HTTP 200 with byte-identical remote and local SHA-256 hashes, including the
  new `proofs/xi-phase-a.html`
  (`58980cd173f3c56b1ac72be0dffd97b894dc98fc37ea08cb045286d41177abf8`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=7`, active claim `a-8b6baf2f14`
  with `remainingActions=['deploy_and_http_verify']`, `blocked={}`.
  The public `publicly_reachable` flag for `a-8b6baf2f14` is intentionally
  still false in this snapshot; it is set only by the follow-up evidence
  commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are
already basenames); `general-report.md` was normalized only by stripping
trailing whitespace (27 PASS / 0 FAIL unchanged). Check results were not
altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
xi-phase-a runner, twelve from the general runner and two from the Mellin
runner. The three xi-phase-a captures were visually reviewed after capture
and show the linear A(t) plot with zero line and scale labels, the
log10|A(t)| plot with the three external zero ordinate markers, the Laguerre
panel, and the mobile layout at 390 px including the precision note.

## Scope

This evidence covers only the public reachability and technical/mathematical
browser checks of the curated pages. It is not an RH, producer, M1/T09 or SSZ
closure and does not mark any open mathematical problem as solved; the P sign
gate remains open.
