# Public verification — portal `84fea91a1657835839ec0e37ff804d8493dea079`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50915050686` (build and deploy successful)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `84fea91a1657835839ec0e37ff804d8493dea079`
- `publishedAt`: `2026-12-21T22:31:02Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `theta-a-report.json`: **41/41 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/theta-a.html`,
  including four 80-digit `Decimal` reference comparisons, visible tail,
  finite difference, proof player and mobile layout; no console, page or
  response errors.
- `general-report.json`: **27/27 checks passed** against the public portal
  base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary
  Mellin page; no console or page errors.
- `content-hashes.json`: **7/7 individual curated proof pages** returned
  HTTP 200 with byte-identical remote and local SHA-256 hashes, including the
  new `proofs/theta-a.html`
  (`60031e20fa398ad3302315ec2647c193bb3f1bd20ba3677335e6008042351435`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=6`,
  `nextActionCounts.deploy_and_http_verify=1`, active claim `a-4ca9f74256`
  with `remainingActions=['deploy_and_http_verify']`, `blocked={}`.
  The public `publicly_reachable` flag for `a-4ca9f74256` is intentionally
  still false in this snapshot; it is set only by the follow-up evidence
  commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are
already basenames); `general-report.md` was normalized only by stripping
trailing whitespace (27 PASS / 0 FAIL unchanged). Check results were not
altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
Theta-A runner, twelve from the general runner and two from the Mellin
runner. The three Theta-A captures were visually reviewed after capture and
are byte-identical to the locally reviewed captures in
`data/proof-atlas/qa/theta-a-local/` (same file sizes and content), showing
the finite Gaussian series with current parameters and term contributions,
the weighted identity with derivative plot, and the mobile layout at 390 px.

## Scope

This evidence covers only the public reachability and technical/mathematical
browser checks of the curated pages. It is not an RH, producer, M1/T09 or SSZ
closure and does not mark any open mathematical problem as solved.
