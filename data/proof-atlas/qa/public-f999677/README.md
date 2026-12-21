# Public verification — portal `f9996776571ca3f66878c911626014109dc516d6`

This directory records verification against the actual GitHub Pages deployment, not merely a push or a successful workflow.

## Deployment

- Pages workflow: `50908304457` (build and deploy successful)
- Public `data/proof-atlas/deployment.json`: HTTP 200
- `portalCommit`: `f9996776571ca3f66878c911626014109dc516d6`
- `publishedAt`: `2026-12-21T21:54:50Z`
- Public source revision: `beweise@91657a998625fdf77502494b60793dad094ee4cc`

## Browser and content checks

- `general-report.json`: **27/27 checks passed** against `https://error-wtf.github.io/ssz-research-portal`; no console errors, page errors or response errors. This includes the element-level mobile source-path wrapping regression check.
- `mellin-report.json`: **16/16 checks passed** against the public elementary Mellin page; no console or page errors. The script does not maintain a separate response-error list, explicitly recorded as `responseErrorsStatus`.
- `content-hashes.json`: **6/6 individual proof pages** returned HTTP 200 and had byte-identical remote and local SHA-256 hashes. All six hashes also match the previously registered `public-b496100` evidence.
- `work-queue.json` and `worker-state.json` are the actual public snapshots: `fullyComplete14of14=6`, `publicly_reachable=6`, `active=null`, and `blocked={}`.

The reports were normalized only for portable evidence storage: screenshot paths were changed to basenames, deployment commit/timestamps were added from the public deployment metadata, and the Mellin report enumerates its two actual screenshot files. Check results were not altered.

## Screenshots

Fourteen actual public browser captures are retained: twelve from the general runner and two from the Mellin runner. All fourteen were visually reviewed after capture. They cover the public home page, search/detail view, full Proof Atlas, mobile layouts and all six individual curated proof pages.

Notable verified visible state:

- Home page shows portal commit `f999677`, six curated pages and six 14/14 records.
- The mobile source path wraps inside its 304 px panel (measured path width 296.65625 px; right edges 339.65625 px versus panel 347 px).
- Interactive unit-circle, ratio-composition, fixed-budget, counterexample, conditional RH and complex Mellin visualizations render with their mathematical explanations.

## Reproduction

```bash
python3 scripts/qa_proof_portal.py \
  https://error-wtf.github.io/ssz-research-portal \
  .qa-output/public-f999677/general

python3 scripts/qa_elem_mellin_page.py \
  https://error-wtf.github.io/ssz-research-portal \
  .qa-output/public-f999677/mellin
```

The Mellin runner expects the portal base URL and appends `/proofs/elem-mellin-nonzero.html` itself.

## Scope

These checks verify publication, interaction and evidence consistency for six curated declarations. They do not close RH, the unconditional arithmetic producer, Poisson–Fourier, M1/T09 or open SSZ physics obligations. The 6,770 source-derived steppers and 6,771 visualization suggestions remain excluded from curated completeness.
