# Public atlas QA — failed attempts before the successful run (infrastructure only)

Unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
Scope: transient infrastructure timeouts, not content or mathematical failures.

## What happened

The public deep-link QA (`scripts/qa_xi_phase_p_derivative_atlas.py` against
`https://error-wtf.github.io/ssz-research-portal`) failed twice with
`Page.goto: Timeout 30000ms exceeded` while navigating to
`proof-atlas.html#id=p_derivative-031384e8ce` with `wait_until="networkidle"`.
At that moment two portal-wide theme QA runs were executing concurrently against
the same public site (self-inflicted contention), and `proof-atlas.html` loads
the large single-line domain bundles (among them the ~956 KB `rh.json`) over the
public network, so the 500 ms network-idle window was not reached within the
default 30 s navigation timeout.

- Attempt 1: failed (timeout). Raw console log preserved outside the publishable
  tree (coordinator home directory, exact path withheld), SHA-256
  `2c252e3e6f1ca81c760b3f553377fd2e11abd4f6cb2ad892754f0846df129612`; the raw
  traceback contains absolute local paths and is therefore not committed.
- Attempt 2: failed (same timeout; console output identical in kind, not
  separately preserved).
- Attempt 3 (after the concurrent theme pre run finished): **10/10 OK**,
  report at `xi-phase-p-derivative-public-c2-atlas/report.json`.

No page content, mathematical expectation, formal evidence or review record was
involved or changed. The successful report is the evidence used for
publication; this note preserves the failed attempts honestly. No QA script was
modified: the retry succeeded without any code change, confirming the cause was
transient contention rather than a defect.
