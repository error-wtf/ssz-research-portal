# Public verification — portal `9d61ee6d5179b30aa0d6b9656c880fe9810c7a71`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50922542971` (build and deploy successful, headSha `9d61ee6d5179b30aa0d6b9656c880fe9810c7a71`)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `9d61ee6d5179b30aa0d6b9656c880fe9810c7a71`
- `publishedAt`: `2026-12-21T23:12:55Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `ssz-d048-a-report.json`: **87/87 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/ssz-d048-a.html`,
  including independent 80-digit mpmath references for φ, a, b, r, X, Y, the
  growth factors per quarter/half/full turn, speed/curvature/arc
  (speed_eq/curvature_eq/arc) at t = 0 and t = π, preset k = b (φ, φ², φ⁴),
  preset t = 2π (r = e^φ), growth-ratio consistency r(t+π/2)/r(t), marker
  geometry, slider extremes (k = 0.5, t = 2π → r = e^π), proof player
  (start/advance/6/6/prev/reset incl. preset values after reset), manual
  parameter protection, mobile layout, the string-exact check of all nine
  static 20-decimal table cells against correctly rounded 80-digit references,
  and the attribution check (exp(φ/4) at t = π/2 credited to the definition
  plus the quarters identity, not to `printed` alone); no console, page or
  response errors.
- `general-report.json` / `general-report.md`: **27/27 checks passed** against
  the public portal base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary
  Mellin page; no console or page errors.
- `content-hashes.json`: **9/9 individual curated proof pages** returned
  HTTP 200 with byte-identical remote and local SHA-256 hashes, including the
  new `proofs/ssz-d048-a.html`
  (`7aa2b73b5362ed6ccb1128e192bf90dab4ff0f054f7af1125729e27168a6df84`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=8`, active claim `a-fb646160f6`
  with `remainingActions=['deploy_and_http_verify']`, `blocked={}`.
  The public `publicly_reachable` flag for `a-fb646160f6` is intentionally
  still false in this snapshot; it is set only by the follow-up evidence
  commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are
already basenames); `general-report.md` was normalized only by stripping
trailing whitespace (27 PASS / 0 FAIL unchanged). Check results were not
altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
ssz-d048-a runner, twelve from the general runner and two from the Mellin
runner. The three ssz-d048-a captures are byte-identical (SHA-256) to the
locally captured and visually reviewed images in
`data/proof-atlas/qa/ssz-d048-a-local/` (logarithmic spiral over one full
turn [0, 2π] with the four markers t = 0, π/2, π, 2π and the current
position; quarters/modelB and metric panels with the player at step 5/6;
mobile layout at 390 px including the precised attribution text), so the
visual review carries over to the public deployment.
