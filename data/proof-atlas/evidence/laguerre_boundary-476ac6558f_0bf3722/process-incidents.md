# Process incidents — laguerre_boundary-476ac6558f

Scope: exactly one declaration, `RHPhaseParity.laguerre_boundary`, at source commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`. No official result is inferred from a preliminary run.

## 1. Preliminary target validation iterations

`preliminary-target-validation-01-failed-requiredeps` failed closed before any official run: two entries of the required proofDep list were over-specified as bare `ofReal_zero`/`ofReal_im`, while the actual kernel constants are `Complex.ofReal_zero`/`Complex.ofReal_im`. The failed directory and log are preserved; only the required list was corrected.

`preliminary-target-validation-02-superseded` was green (`REPRODUCTION_OK`, `recordEqualsPin=false` as expected before any pin existed) but was superseded after `Complex.ofReal_zero` and `Complex.ofReal_im` were added to the required list, so that the frozen acceptance covers the complete actually-observed rewrite lemmas. It is preserved and explicitly not official evidence.

`preliminary-target-validation-03` re-validated the corrected 16-entry required list and was green. The exact elaborated type, the dependency counts (76 typeDeps / 219 proofDeps), the required/forbidden dependency lists and the versioned kernel pin `data/proof-atlas/kernel-exports/xi_phase_laguerre_boundary.jsonl` were then frozen in `reproduction-inputs.json` before `official-run1` and `official-run2`. Both official reports are byte-identical and satisfy `recordEqualsPin=true`.

## 2. Out-of-repo discovery pretest for the controls

Before the controls inputs were frozen, a workspace-local read-only helper script (outside both repositories, not versioned) freshly compiled XiCenter/XiTransverse/XiPhase and the four control modules once, in order to discover the expected fresh-olean hashes, the construction-check axiom lines and the sign-specific broken-target log substrings. Its logs were verified free of private paths and are preserved as `preliminary-control-discovery-pretest/` with an explicit NOT-official README. No repository state was changed by this discovery run.

## 3. Failed control-input revision: single-line axiom parser

`preliminary-control-validation-01-failed-axiom-parse` failed closed with `unparseable axiom line`: Lean wraps the contamination probe's axiom list across several lines (`'laguerreBoundaryContaminated' depends on axioms: [laguerreBoundaryArchiveContamination,` …), while the inherited parser expected one line per axiom statement. The failed run is preserved. The parser in `scripts/reproduce_xi_phase_laguerre_boundary_negative_controls.py` was made wrap-robust (DOTALL match plus a fail-closed occurrence-count check and duplicate-name rejection); no mathematical statement, control source or expected result was changed. `preliminary-control-validation-02` then passed fully green and its actual sign-specific rejection text was frozen before `official-control-run1` and `official-control-run2`.

## 4. Successful preliminary and official controls

`preliminary-control-validation-02` was green. Both official control reports and all ten text artifacts per run are byte-identical.

The intentional `BrokenTarget.lean` differs from the original `XiPhase.lean` only by changing `-` to `+` before the `A t * deriv (deriv A) t` term. Strict compilation rejects it and produces no olean; the log shows both the unsolved ring goal and the sign-specific type mismatch in the downstream consumer `laguerre_limit`. As Lean also renders downstream declarations after that intentional failure, the isolated log contains `sorryAx` for `laguerre_boundary` and `laguerre_limit`. This is not target evidence and is never imported by the actual target or construction checks. The actual target pin and both official target axiom probes contain no `sorryAx`.

The independent construction check `independent_chain_no_target` proves the same boundary identity with an inlined product rule and references neither `laguerre_boundary`, `laguerre_limit` nor `P_derivative`; all three construction checks depend only on `Classical.choice`, `Quot.sound` and `propext`.

## 5. Boundaries

Only `XiCenter`, `XiTransverse` and `XiPhase` are freshly compiled in each official target run. The other 20 modules are a hash-pinned dependency cache, not a fresh repository/Nanoda rebuild. No RH, sign-gate, Laguerre-inequality, M1/T09, SSZ, empirical, external-review or public-curation completion claim follows from these formal artifacts. In particular the theorem is a derivative identity at the symmetry axis; no sign of `A'^2 - A*A''` is proved or claimed anywhere in this unit.

## 6. Page-authoring corrections before any browser validation

Two authoring defects in the page builder were caught by inspection before the page was ever built or browser-tested: a malformed HTML fragment (`</code}` instead of `</code>)`) in the German proof-idea paragraph, and proof-player panel IDs that did not match the document order of the six authored steps (the shared `proof-page.js` indexes steps by document order). Both were corrected in the builder before the first page build; no numerical expectation, reference value or formal artifact was changed. The numerical references (`numerical-references.json`) were generated and frozen before any browser expectation existed.

## 7. Browser QA found a real UI defect: t-slider clamp at t=30

The first local page QA on the turn-1 page revision (be9f4bd1…) finished 106/109. The three failures were all at the fixed preset/reference value t=30: the t range slider had min=-25 max=25, so the preset button data-t="30" was clamped to 25 and the laboratory computed at t=25 while the QA compared against the fixed t=30 mpmath references ("t=30 t displayed"=25.0; A1/A2 mismatched). The failed report is preserved unchanged at data/proof-atlas/qa/xi-phase-laguerre-boundary-local-preliminary/report.json. The coordinator fixed only the slider attributes (min=-35 max=35) in the page builder and rebuilt the page (new revision 80904e3a…; git diff vs the committed turn-1 revision is exactly one line). No mathematical content, formula, proof step, reference value or scope statement changed; the independent reviewer confirmed the delta cryptographically (reverting the single attribute pair reproduces the turn-1 hash exactly) and re-confirmed derivationVerified: true for the new revision (see review/xi-phase-laguerre-boundary-delta.md). The post-fix QA run passed 109/109 with zero console/page/response errors (data/proof-atlas/qa/xi-phase-laguerre-boundary-local-preliminary-02/report.json). No numerical expectation was changed to make the failure disappear; the fixed t=30 reference row that exposed the defect is unchanged.

## 8. QA pending-branch check corrected to test curation state

The inherited page-QA script checked the pending-curation branch against the review file's verdict text ("Verdict: PENDING" in review_text). That coupling was wrong for this unit's honest order of events: the turn-1 independent review verdict (LOCAL_L0_PASS) was recorded before the first local QA run, while the curation record was still legitimately pending (portal-wide QA, goldset and verified upgrade outstanding). The check was corrected to test what it actually claims — that the curation record does not claim verified review (review.status == pending, publicEvidence is None, derivationVerified is False) — instead of requiring the review file to still say PENDING. No page, mathematical, formal or review content was changed by this QA-script correction; the script hash is bound into every QA report.
