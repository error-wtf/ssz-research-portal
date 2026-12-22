# Public verification — portal `92725cff8e6824794075299bb2d271bf718c691e`

This directory records verification against the actual GitHub Pages deployment for the
eigen/ssz unit `a1-cc72d70ee8` (TotDeriv.a1, shared page), not merely a push or a
successful workflow.

## Deployment

- Pages workflow: `50938990596` (build and deploy successful, headSha `92725cff8e6824794075299bb2d271bf718c691e`)
- Public `data/proof-atlas/deployment.json`: HTTP 200, snapshot in `deployment.json`
- `portalCommit`: `92725cff8e6824794075299bb2d271bf718c691e`
- `publishedAt`: `2026-12-22T00:51:16Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `totderiv-a1-3195a7bc-report.json`: **165/165 checks passed** against the public shared
  page `https://error-wtf.github.io/ssz-research-portal/proofs/totderiv-a1-3195a7bc.html`
  (fresh run in this unit; exact rational references via `fractions.Fraction`, phi preset
  mpmath; kernel record facts, compile-log error lines vs independent defect table,
  honesty markers, byte-identical embedded Lean source, slot explorer, all 16 version
  comparator buttons, proof player, mobile; no console, page or response errors).
  Transparency note: a first public run in this unit failed transiently at page load
  (0 steps loaded, network hiccup); the page was per curl throughout HTTP 200 with the
  correct hash `0416c179e1c13b2e87a10933f286f3bc8dc5cb0da6df6d60bb534eb4135a357e`, and
  the immediate retry passed fully. The failed attempt is not a page defect.
- `content-hashes.json`: **13/13 curated-page entries** returned HTTP 200 with
  byte-identical remote and local SHA-256 hashes. The shared page
  `proofs/totderiv-a1-3195a7bc.html` appears twice (once per referencing item
  `a1-3949f7f4d5` and `a1-cc72d70ee8`) — this documents the intentional page sharing
  between the two byte-identical file indexings; there are 12 unique page paths.
- `binding-report-pre-publicevidence.json`: the item-specific binding verification
  (`scripts/verify_a1_cc72d70ee8_binding.py`) at the pre-publicEvidence state —
  40/41 checks passed, the only open check being the publicEvidence registration
  itself (completed by the follow-up commit that registers this directory).
- `work-queue.json` and `worker-state.json` are the actual public snapshots at
  verification time: `fullyComplete14of14=12`, active claim `a1-cc72d70ee8` with
  `remainingActions=['deploy_and_http_verify']`. The public `publicly_reachable` flag
  for `a1-cc72d70ee8` is intentionally still false in this snapshot; it is set only by
  the follow-up evidence commit that registers this directory.
- The three public screenshots of the shared page are byte-identical (SHA-256) to the
  local captures in `data/proof-atlas/qa/totderiv-a1-3195a7bc-local/`.

The reports are stored as produced by the QA runners; check results were not altered.
Raw stdout logs with local traceback paths are deliberately not versioned (privacy).
