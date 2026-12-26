# Public verification — portal `b3816665729f443e9989fb15ae99be2aeafe6396`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50935996618` (build and deploy successful, headSha `b3816665729f443e9989fb15ae99be2aeafe6396`)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `b3816665729f443e9989fb15ae99be2aeafe6396`
- `publishedAt`: `2026-12-22T00:32:42Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `totderiv-a1-3195a7bc-report.json`: **165/165 checks passed** against the public page
  `https://error-wtf.github.io/ssz-research-portal/proofs/totderiv-a1-3195a7bc.html`,
  with exact rational references (`fractions.Fraction`; phi preset mpmath): kernel record
  facts, compile-log error lines against an independent defect table, honesty markers
  (badge without STRENG_NANODA, every STRENG_NANODA mention tied to the korrektur version
  or honestly negated, all 9 error lines, VORLAGE_GEPRUEFT, byte-identical embedded Lean
  source equal to the original file), slot explorer (defaults/phi/q=0/extremes), version
  comparator (all 16 theorem buttons against the independent defect table), proof player
  (6 steps, presets, manual parameter protection, reset), mobile 390 px, no console, page
  or response errors. The page documents honestly that the projekte file version does not
  compile as a whole (9 errors in proof scripts, lines 78-186, none in the slot definition
  lines 99-102) and claims no compile/replay/nanoda success for this version.
- `general-report.json` / `general-report.md`: **27/27 checks passed** against the public
  portal base URL; no console, page or response errors.
- `mellin-report.json`: **16/16 checks passed** against the public elementary Mellin page.
- `content-hashes.json`: **12/12 individual curated proof pages** returned HTTP 200 with
  byte-identical remote and local SHA-256 hashes, including the new
  `proofs/totderiv-a1-3195a7bc.html`
  (`0416c179e1c13b2e87a10933f286f3bc8dc5cb0da6df6d60bb534eb4135a357e`).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at verification
  time: `fullyComplete14of14=11`, active claim `a1-3949f7f4d5` with
  `remainingActions=['deploy_and_http_verify']`. The public `publicly_reachable` flag for
  `a1-3949f7f4d5` is intentionally still false in this snapshot; it is set only by the
  follow-up evidence commit that registers this directory.

The reports are stored as produced by the QA runners (screenshot names are already
basenames); `general-report.md` was normalized only by stripping trailing whitespace
(27 PASS / 0 FAIL unchanged). Check results were not altered.

## Screenshots

Seventeen actual public browser captures are retained: three from the
totderiv-a1-3195a7bc runner, twelve from the general runner and two from the Mellin
runner. The three totderiv-a1-3195a7bc captures are byte-identical (SHA-256) to the
locally captured images in `data/proof-atlas/qa/totderiv-a1-3195a7bc-local/` (slot
explorer with default parameters a1=−8, a3=a3closed=8, residual=0; version comparator
with a defective theorem selected; mobile layout at 390 px), so the local review carries
over to the public deployment.
