# Public verification — portal `f8d375bd29cb78ec3e268af0c269b41cc7b654e3`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50930450158` (build and deploy successful, headSha `f8d375bd29cb78ec3e268af0c269b41cc7b654e3`)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `f8d375bd29cb78ec3e268af0c269b41cc7b654e3`
- `publishedAt`: `2026-12-21T23:59:12Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `e067b2a3radial-a1-report.json`: **116/116 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/e067b2a3radial-a1.html`,
  with exact rational references (`fractions.Fraction`; profiles chosen so that
  f·h is a perfect square): profile defaults and slider extremes, residual ≈ 0
  (a3_eq_closed), presets (default, profile mode, hypothesis violated), the
  closed-form derivative theorems vs the direct recomputation on the definition
  (default both exactly 71/4 = 17.75; profile mode both exactly 12; second
  parameter set 244; extremes 21050), the root chain rule Dq = 2r+a+c,
  hypothesis violation (n/a with has_line flag), independent literals (−3, 6, 5,
  71/4, 12, 15, 120, 244), proof player (6 steps incl. hypothesis preset and
  profile mode, preset values after reset, manual parameter protection), mobile
  layout, kernel-record and original Lean snippet checks; no console, page or
  response errors.
- `general-report.json` / `general-report.md`: **27/27 checks passed** against
  the public portal base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary
  Mellin page; no console or page errors.
- `content-hashes.json`: **11/11 individual curated proof pages** returned
  HTTP 200 with byte-identical remote and local SHA-256 hashes, including the
  new `proofs/e067b2a3radial-a1.html`
  (`45165b28b3545dd576c0567769f001095eb4610ca9231b1f2666a4636ad55c8c`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=10`, active claim `a1-38357fc6e2`
  with `remainingActions=['deploy_and_http_verify']`, `blocked={}`.
  The public `publicly_reachable` flag for `a1-38357fc6e2` is intentionally
  still false in this snapshot; it is set only by the follow-up evidence
  commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are
already basenames); `general-report.md` was normalized only by stripping
trailing whitespace (27 PASS / 0 FAIL unchanged). Check results were not
altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
e067b2a3radial-a1 runner, twelve from the general runner and two from the
Mellin runner. The three e067b2a3radial-a1 captures are byte-identical
(SHA-256) to the locally captured and visually reviewed images in
`data/proof-atlas/qa/e067b2a3radial-a1-local/` (profile explorer with default
parameters q=6, a1=−3, a3=a3closed=3/2, residual=0; derivative lab with
deriv_formel=deriv_direkt=71/4=17.75 and diff=0; mobile layout at 390 px),
so the visual review carries over to the public deployment.
