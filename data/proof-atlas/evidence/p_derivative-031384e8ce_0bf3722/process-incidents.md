# Process incidents — p_derivative-031384e8ce

Scope: exactly one declaration, `RHPhaseParity.P_derivative`, at source commit `0bf3722a4e9bb07344f3b615fa00cf148182b36c`. No official result is inferred from a preliminary run.

## 1. Preliminary target validation

`preliminary-target-validation-01` completed before a versioned pin existed and is explicitly marked `recordEqualsPin=false`. Its actual elaborated record was inspected. The exact type, 91 typeDeps, 177 proofDeps, required/forbidden dependencies and the resulting pin were then frozen in `reproduction-inputs.json` before `official-run1` and `official-run2`. Both official reports are byte-identical and satisfy `recordEqualsPin=true`.

## 2. Failed control-input revision: missing construction import

`preliminary-control-validation-01-failed-import/failure.json` records the actual terminal error `construction must import actual XiPhase once`. The stop occurred during input validation before fresh compilation. The directory is preserved. `ConstructionChecks.lean` was corrected only by adding the required import; no mathematical statement or expected result was changed.

## 3. Failed control-input revision: missing isolated-module imports

`preliminary-control-validation-02-failed-control-imports` preserves the successful construction logs and the actual failed contamination log. The contamination module lacked `import Mathlib`, so numerals and the intentionally injected axiom could not elaborate. `Contamination.lean` and `SorryControl.lean` were corrected together before `preliminary-control-validation-03`; no target source or official target evidence was changed.

## 4. Successful preliminary and official controls

`preliminary-control-validation-03` was green. Its actual sign-specific rejection text was frozen before `official-control-run1` and `official-control-run2`. Both official control reports and all ten text artifacts per run are byte-identical.

The intentional `BrokenTarget.lean` differs from the original `XiPhase.lean` only by changing `+` to `-` before the norm-squared term. Strict compilation rejects it and produces no olean. As Lean also renders downstream declarations after that intentional failure, the isolated log contains `sorryAx` for `P_derivative`, `laguerre_boundary` and `laguerre_limit`. This is not target evidence and is never imported by the actual target or construction checks. The actual target pin and both official target axiom probes contain no `sorryAx`.

## 5. Boundaries

Only `XiCenter`, `XiTransverse` and `XiPhase` are freshly compiled in each official target run. The other 20 modules are a hash-pinned dependency cache, not a fresh repository/Nanoda rebuild. No RH, sign-gate, M1/T09, SSZ, empirical, external-review or public-curation completion claim follows from these formal artifacts.

## 6. Numerical reference correction before browser validation

The first generated reference file used a second central difference for the first derivative of P. Its large residuals were investigated rather than hidden or fitted away. The preserved file `numerical-references-second-difference-failed.json` is explicitly not evidence for the theorem. The generator and the planned browser laboratory were corrected to the first central difference `(P(x+h)-P(x-h))/(2h)` and all references were regenerated before any browser expectation was run. No formal source, official Lean report or fixed (x,t) pair was changed.

## 7. Pending curation wrong-page reference stopped before ingest

The first generated pending curation still referenced `proofs/xi-phase-a-second.html` and the A_second review path because hyphenated paths had not been included in the identifier conversion. The mismatch was caught by an explicit identity assertion before ingest or browser QA. `preliminary-curation-wrong-page.json` preserves that non-official pending record. All hyphenated page/review/QA/theme paths were then corrected and the pending curation regenerated. No queue state, public evidence or verification claim was produced from the wrong reference.

## 8. Browser laboratory syntax failure preserved

The first browser QA stopped because `updateHPlot` redeclared its parameter `x` with `const x`; the inline script therefore never ran and no mathematical check passed. The failed page bytes are preserved as `preliminary-page-js-failed.html` in this evidence directory (SHA-256 `7b657267973b5ed7dade09d68768d5b1e2bc2b45b2fbc15d05859d55f64931b2`) and the actual browser error output as `qa/xi-phase-p-derivative-local-preliminary-failed-js.log`. The formerly referenced directory `qa/xi-phase-p-derivative-local-preliminary-failed-js/` was empty and has been removed after the independent review noted the misleading path; no failure artifact is lost, both preserving files remain. Before publication the log's three absolute local path prefixes were relativized to `ssz-research-portal/` (original 608 bytes, SHA-256 `bd236aa604363d53d4227d5adfead3281e00a21e23113a87536208ec02af5583`, preserved outside the publishable tree; redacted 572 bytes, SHA-256 `3809e2e61597f9a150427b24a95f7ac746f863b18b0fe630a8bc0632da1ff8b6`; see `path-redaction-manifest.json`). The traceback text, line numbers and TypeError are unchanged; this is packaging/provenance redaction only. The marker coordinate was renamed to `markerX`, and the page builder now runs `node --check` on the inline script before writing the page. No numerical expectation was changed.

## 9. Portal-shell QA font-cache crash on the formula-heavy page

The first portal-wide shell run (`qa/portal-shell-p-derivative-local`) passed 43/44 pages; the only failure was this page, where the shared QA script `scripts/qa_portal_shell.py` crashed inside its MathJax contrast probe: `getComputedStyle` was called on `null` because the probe assumed every `mjx-container svg` contains an inline `<g>` glyph. This formula-heavy page triggers MathJax's font cache, which emits svgs whose only glyph-bearing child is a `<use>` element referencing the shared cache (`#MJX-TEX-S4-…`). The page itself was verified correct: the `<use>`-based svgs compute fill/stroke/color exactly equal to `var(--text)` with transparent background and no border in both light and dark theme. The QA script was fixed minimally and equally strictly (`svg.querySelector('g') || svg.querySelector('use')`, skipping svgs with neither); no page content, no mathematical expectation and no other check was changed. The failed run is preserved at `qa/portal-shell-p-derivative-local`; the repeat run `qa/portal-shell-p-derivative-local-02` passed 44/44 pages with 1237 checks and 463 checked local links, zero failed links. This is a QA-tooling robustness fix, not a content change; earlier shell reports remain valid historical records bound to their own script hash.

## 10. Public pre-QA review-marker expectation fixed after C1 deployment

The first public pre-QA run against the deployed C1 page (`qa/xi-phase-p-derivative-public-c1-pre`) passed 98/99; the single failure was the QA script's verified-curation branch, which still expected the outdated single-marker format ("Verdict: VALID" plus the current page hash in one review file). The honest review chain splits bindings across records (turn 1 LOCAL_L0_PASS binding the turn-1 page revision; delta binding the current page revision; turn-3/5/6 confirmations), and the earlier local 99/99 reports had run under pending curation, so that branch had never been exercised. No page, mathematical, formal or review content was wrong; the failed public report is preserved unchanged at `qa/xi-phase-p-derivative-public-c1-pre`. The QA script check was rewritten to require the complete honest chain (turn-1 verdict and bindings, delta binding the current page hash, turn-3 curation-binding confirmation, turn-5 redaction confirmation, turn-6 final-bindings confirmation, preserved pending placeholder) — strictly stronger than the old single-marker check. Local page QA was re-run twice under verified curation (`qa/xi-phase-p-derivative-local-preliminary-04` and `qa/xi-phase-p-derivative-local-repeat-03`, both 99/99 and byte-identical, SHA-256 `629f8b220fad0cea040cd2dd62000bbcc10539bddc5043061270ae5b22bc381b`); the local finalizer now also asserts the QA script hash matches the report. The verified curation was regenerated against the new repeat report and the local finalizer re-run; the earlier reports remain committed as historical records. This is a QA-expectation correction, not a content change; the independent reviewer confirms the fix in turn 7.
