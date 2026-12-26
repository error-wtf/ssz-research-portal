# Public verification — portal `a23127fafdbc34c3afd806808c1bcd36d1af86e8`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50925508819` (build and deploy successful, headSha `a23127fafdbc34c3afd806808c1bcd36d1af86e8`)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `a23127fafdbc34c3afd806808c1bcd36d1af86e8`
- `publishedAt`: `2026-12-21T23:29:50Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `totderiv-a1-report.json`: **83/83 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/totderiv-a1.html`,
  with exact rational references (`fractions.Fraction`; the F=2−φ preset with
  mpmath): slot defaults and slider extremes, residual ≈ 0 (a3_eq_closed),
  presets (default, F=2−φ, q=0), derivative lab defaults/extremes/step preset
  with independent Weg-A/Weg-B computation (default both exactly 513/4 =
  128.25, deriv_diff ≈ 0; deriv_forms_consistent), independent literals
  (−8, 513/4, −10, 0.3819660112501051), proof player (6 steps, preset values
  after reset, manual parameter protection), mobile layout, kernel-record and
  original Lean snippet checks; no console, page or response errors.
- `general-report.json` / `general-report.md`: **27/27 checks passed** against
  the public portal base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary
  Mellin page; no console or page errors.
- `content-hashes.json`: **10/10 individual curated proof pages** returned
  HTTP 200 with byte-identical remote and local SHA-256 hashes, including the
  new `proofs/totderiv-a1.html`
  (`11337f92a45098d1338ed54393d5f1363658cb0f3bcb3d7038774271587c9731`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=9`, active claim `a1-0804667fad`
  with `remainingActions=['deploy_and_http_verify']`, `blocked={}`.
  The public `publicly_reachable` flag for `a1-0804667fad` is intentionally
  still false in this snapshot; it is set only by the follow-up evidence
  commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are
already basenames); `general-report.md` was normalized only by stripping
trailing whitespace (27 PASS / 0 FAIL unchanged). Check results were not
altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
totderiv-a1 runner, twelve from the general runner and two from the Mellin
runner. The three totderiv-a1 captures are byte-identical (SHA-256) to the
locally captured and visually reviewed images in
`data/proof-atlas/qa/totderiv-a1-local/` (slot explorer with default
parameters a1=−8, a3=a3closed=8, residual=0; derivative lab with
wegA=wegB=128.25, deriv_diff=0 and the ℝ[x] precision sentence; mobile
layout at 390 px), so the visual review carries over to the public
deployment.
