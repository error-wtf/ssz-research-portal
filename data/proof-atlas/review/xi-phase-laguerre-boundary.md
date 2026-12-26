# Independent review — laguerre_boundary (Turn 1)

```
Verdict: LOCAL_L0_PASS
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: laguerre_boundary-476ac6558f · RHPhaseParity.laguerre_boundary
reviewer: laguerre-boundary-independent-review (Explore configuration, strictly read-only)
reviewedPageSha256: be9f4bd138aad607a6d35c718806a5a17de1cec922399c9a7522f9a13e4a47fe
```

## Hash bindings (independently computed by the reviewer, all MATCH)

| Artifact | SHA-256 |
|---|---|
| proofs/xi-phase-laguerre-boundary.html (turn-1 page revision) | be9f4bd138aad607a6d35c718806a5a17de1cec922399c9a7522f9a13e4a47fe |
| data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl | 15f377a0f6490f803fbbc65c7c7fe0eb686a9281fe652a1dfbd132d573c2ba60 |
| official-run1/reproduction.json | c60e5a0a661c1ff6225478bf1f37a56a1c9ff9b2b022a14ddb3275e050c08b2a |
| official-control-run1/reproduction.json | 89e0bebe10ef7f0315d0dc30608ee639c794fec450d507c32b0d79831cbcb439 |
| reproduction-inputs.json (target) | 55ed10e3425c23e9e9ae64dca6cf09caaf52e2fe531495dfbe90893735be1626 |
| negative-controls/reproduction-inputs.json | 8663f089cfab1d0ded013b0af912d4f416aafed7fa44f77cfaa9bd6d1e5d9da0 |
| numerical-references.json | c3f6f9340af0b80981207ab45622a29737b8535207702bfb2370d4af38f68d21 |
| source-record.json | d976b9416e286ff69f26a7e522912d60a8303a6def9c7b4ce3df888c00e6d590 |

Byte-identity confirmed by the reviewer: official-run1 vs official-run2 (7/7 files), official-control-run1 vs official-control-run2 (10/10 files). Source file XiPhase.lean = 504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6; beweise-repo HEAD = 0bf3722a4e9bb07344f3b615fa00cf148182b36c; history snapshots byte-identical to the worktree file.

## Mathematics (independent derivation, PASS)

The reviewer re-derived the identity from the actual sources: P(x,t)=Re(X'(x+it)·conj(X(x+it))); P_derivative 0 t gives Re(X''(it)·conj(X(it)))+‖X'(it)‖²; A_real makes X(it) real (Im X(it)=0, conj X(it)=A(t)); X_deriv_axis gives Re X'(it)=0; A_derivative gives A'(t)=−Im X'(it); A_second gives A''(t)=−Re X''(it); algebra closes to A'(t)²−A(t)·A''(t). The Lean block (XiPhase.lean:85-92) was checked tactic-by-tactic; after the rw list both sides reduce to (Im X'(it))²+Re X(it)·Re X''(it) and ring closes. Sign cross-checked numerically at t=0. The page's German and English derivations match; no invented steps; the six proof-player panels correspond 1:1 to the actual proof block plus one explicitly labeled consumer/anti-circularity step.

## Anti-circularity (PASS)

Kernel pin: 219 proofDeps / 76 typeDeps; required predecessors P_derivative, A_derivative, A_second, A_real, X_deriv_axis present; forbidden absent: no self-reference laguerre_boundary, no consumer laguerre_limit, no RiemannHypothesis/rh_of_P_region, no sorryAx; axioms exactly [Classical.choice, Quot.sound, propext]. laguerre_limit (XiPhase.lean:94-99) is the sole consumer via (laguerre_boundary t).tendsto_slope_zero (line 98) and appears in no target dependency.

## Zero Fitting / Fixed-Input (PASS)

reproduction-inputs.json status OFFICIAL_FROZEN_AFTER_PRELIMINARY; acceptance frozen before official runs; numerical-references.json fixedInputs.fitting=false, selection FIXED_BEFORE_BROWSER_VALIDATION, t values (0, 1, −2.5, 14.134725141734695, 30), h=1e-3, mpmath dps=60, generator hash matches. process-incidents.md preserves all failed preliminary iterations with artifacts on disk; nothing hidden.

## Negative controls (PASS)

BrokenTarget.lean differs from XiPhase.lean by exactly one byte (line 87: − → + before A t * deriv (deriv A) t); strict compile rejects it (unsolved goals at 87:53 and sign-specific type mismatch at 97:2 in downstream laguerre_limit); sorryAx appears only in the two downstream #print axioms renderings; SorryControl rejected under warningAsError; contamination axiom laguerreBoundaryArchiveContamination detected and outside the whitelist; independent_chain_no_target contains zero occurrences of laguerre_boundary/laguerre_limit/P_derivative and proves the identity with an inlined product rule; all construction checks depend only on the whitelist axioms.

## Findings (honestly preserved)

| Severity | Finding | Coordinator disposition |
|---|---|---|
| P2 | Reviewer: "theme toggle button inert on this page; assets/js/theme.js not loaded; site.js/proof-page.js contain zero theme references". | **REFUTED by coordinator direct evidence**: assets/js/site.js lines 1374-1375 (restores savedTheme into root.dataset.theme) and 1480-1488 (binds every [data-theme-toggle] button, toggles root.dataset.theme, persists to localStorage, dispatches ssz-theme-change). The page loads ../assets/js/site.js?v=20261222.3 in its head (line 7), exactly like the published P_derivative page whose browser QA verified "theme toggle changes state". theme.js is a separate mechanism used only by euler-controller.html. Empirical browser confirmation followed in the local page QA on the delta revision (check "theme toggle changes state" passed: html data-theme before=None, after=dark), and the reviewer withdrew this P2 in the turn-2 delta record after a full byte-exact read of site.js (their turn-1 read was silently byte-truncated). No page change was made for this finding. |
| P2 | Reviewer: inline lab JS hardcodes step-highlight border colors (#78dce8/#31405e) not theme-adapted; low contrast in light theme; cosmetic only. | **Accepted as cosmetic, no content change**: the pattern is identical to the already published P_derivative page (same shared proof-page.js player, same inline highlight); the shared CSS overrides all SVG plot colors theme-aware via CSS variables (reviewer INFO item confirms no light/dark breakage in the plots); the portal-wide theme QA includes contrast checks and will re-verify this page. Recorded here rather than silently fixed, to keep the turn-1 page revision hash-stable. |
| INFO | SVG fixed dark fills are properly overridden for both themes via proof-page.css attribute selectors and CSS variables. | Confirmed; no action. |
| INFO | "Exactly one changing commit c426505" rests on the recorded git method; snapshots byte-identity verified directly, commit enumeration not re-executed (read-only constraint). | Accepted; history-verification.json records the method and hashes. |
| INFO | Axiom probe intentionally runs without warningAsError to cover all 15 constants; openly documented, no warnings occurred. | Accepted; documented in source-record.json warningScope. |
| INFO | Proof-player step 6 quotes consumer source (line 98), explicitly labeled as consumer/anti-circularity. | Accepted; transparent labeling, not misleading. |

No P0, no P1. No wrong math, no circularity, no hash mismatch, no hidden failure found. Adversarial attempts (sign flip, self-reference, consumer-in-deps, sorryAx, fitted numerics, one-character source mutation) all failed to break the unit.

## Numerical references (PASS)

A(0)=0.4971207781883141… equals ξ(1/2) (reviewer recomputed from first principles); A'(0)=0 (A even in t); at t=14.134725141734695, A≈−1.67e−18≈0 and the target 1.9119120796830248e−6 is dominated by A1²; all five rows internally consistent (target=A1²−A·A2; pDerivativeForm==target; residuals reproduced).

## Scope

LOCAL_L0 only: read-only inspection of file bytes and logged artifacts in the two local repositories with locally computed SHA-256. No public verification, no external third-party review, no fresh Lean compilation (prohibited by the read-only constraint), and no closure claim of any kind for RH, M1/T09 or SSZ — those remain open. The unit's artifacts claim no RH proof, no sign statement about A'²−A·A'', and no Laguerre inequality; this review confirms those scope limits are honestly stated and mathematically respected.
