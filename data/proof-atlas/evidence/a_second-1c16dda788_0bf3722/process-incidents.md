# Process incidents in the A_second curation revision

These are coordinator/QA process findings, not changes to the Lean theorem or its official fixed inputs. No commit, push or public deployment has occurred for this unit.

## 1. Preliminary target-path and type-expectation failures

The first preliminary invocation stopped with `wrong unit`: the adapted runner still pointed to the A_derivative evidence directory. It produced no official evidence and stopped before writing compile artifacts. The path was corrected and the script hash in the preliminary inputs was updated. After the independent reviewer noted the initially empty failure directory, `failure.json` was added there as an explicitly retrospective coordinator record of the original terminal error; it is not represented as an original Lean log.

The second preliminary invocation freshly compiled and exported the module but stopped at `elaborated type substring mismatch`: the inherited substring expected `HasDerivAt RHPhaseParity.A`, while the actual A_second type contains `HasDerivAt (deriv RHPhaseParity.A)`. The actual trustLevel-0 record was inspected. The exact elaborated type, 74 typeDeps, 148 proofDeps and the A_second-specific required/forbidden dependency lists were then frozen before the successful preliminary run 03 and before either official run. These preliminary failures remain versioned and are not official evidence.

## 2. Official target and control evidence

After pin creation and input freezing, two official target runs passed and all seven text artifacts were byte-identical. The report SHA-256 is `16aeccac95cd65da68138c92839d5ca5faec53b88b3a152d9d842801bfb9a350`; the kernel pin SHA-256 is `a7df26822819c817d4f307c9179f48dc133b021de721fc04cdffe93a9c06dab2`.

The first preliminary control validation passed. Its actual sign-specific rejection text was frozen before two official control runs. Both official control reports are byte-identical with SHA-256 `9d189cd35c05dcd93413c2ab81b21d5690118ee3e6a24cff4085c4c3cfe698a3`. The independent chain check references neither A_second nor A_derivative. The sign-mutated target and sorry control fail strictly without producing an olean; the intentionally injected axiom is detected and rejected by the whitelist. The failed BrokenTarget log contains `sorryAx` only as Lean's standard representation of its own failed declarations; this intentional negative control is isolated and is not target evidence.

## 3. Evidence boundary

XiCenter, XiTransverse and XiPhase are freshly compiled in each official target run. The other 20 modules are a hash-pinned dependency cache, not a fresh whole-repository or Nanoda rebuild. No external third-party review, public curation, RH/sign-gate closure, M1/T09/SSZ result or empirical confirmation is claimed by these formal artifacts.

## 4. Local page-generation and QA failures

The first browser invocation found that the assembled HTML lacked `</script></body></html>`; the inline laboratory therefore did not execute and `#calc` remained empty. The builder was corrected to emit the closing elements. A subsequent QA invocation then stopped on a stale `dA` key inherited from the first-derivative test; the assertion was corrected to the actual `d2A` field. Neither incident was treated as a mathematical result.

The next complete report preserved as `data/proof-atlas/qa/xi-phase-a-second-local-slider-failed/report.json` failed five checks at the fixed preset `t=21.022039638771552`: the slider maximum 20 clamped the input to 20. The input domain was corrected to `[-25,25]`; the fixed preset and the independent mpmath expectations were not changed. The rerun passed all 83 checks on page SHA-256 `6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc`.

The shell artifact test initially retained the historical current-page count 72 and failed with 73 pages. Only the current-page assertion was advanced to 73; the pinned historical favicon report correctly remains at 72 pages/970 checks. All 13 shell tests then passed. All 18 builders passed regeneration: 17 byte-identical and the previously documented single a4 breadcrumb override. The full local theme crawl passed 73 pages/984 checks and the native shell crawl passed 43/43 pages with 1,206 checks and 453 links.
