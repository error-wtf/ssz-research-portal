# Process Incidents — `a_ramp-6b7a7389f5` / `RH.ChebyshevRamp.A_ramp`

Source commit: `0bf3722a4e9bb07344f3b615fa00cf148182b36c`
Source file: `forschung/riemann/prim-inversion/ChebyshevRamp.lean` (SHA-256 `119d01d22fe7bae88f6e788cdb873b5c194920e16d17ed62266aa4e8c012825d`)

## §1 Preliminary Target Validation 01 — `#print axioms` syntax failure on private numeric name components

- Directory preserved untouched: `preliminary-target-validation-01/`
- Strict compilation (`-DwarningAsError=true`) and `trustLevel=0` kernel export (17 constants) both succeeded.
- `AxiomProbe.lean` failed on the two private lemmas `_private.ChebyshevRamp.0.RH.ChebyshevRamp.integral_inv_sq_eq` and `_private.ChebyshevRamp.0.RH.ChebyshevRamp.intervalIntegrable_indicator_inv_sq` because Lean's `#print axioms` parser rejects the numeric name component `0`.
- Resolution: updated `scripts/reproduce_chebyshev_ramp_a_ramp_unit.py` to keep `#print axioms` target-first for all 15 public/non-private constants and to invoke `Lean.collectAxioms` via `Name.num` for the 2 private constants.
- `preliminary-target-validation-02/` succeeded with 17/17 coverage, zero warnings, and byte-identical `ChebyshevRamp.olean` matching the historical replay receipt `6c34e772…` (no project olean cache used on `LEAN_PATH`).
- Inputs were frozen only after `preliminary-target-validation-02` (`reproduction-inputs.json` SHA `71e6209f…`, pin SHA `4baa18cd…`). Official runs `official-run1` and `official-run2` are byte-identical (report SHA `45bdebc2…`).

## §2 Control Discovery Iterations 01–04 — preserved non-official pretests

All four early discovery attempts were strictly before freezing `negative-controls/reproduction-inputs.json` and are preserved untouched:

1. `preliminary-control-discovery-pretest/` (empty): `brokenTarget` single-line mutation anchor was not unique (appeared 4 times in `ChebyshevRamp.lean`). Switched to the unique 3-line `def A_ramp` block.
2. `preliminary-control-discovery-pretest-02/`: `target_at_two_eq_zero` had a redundant `ring` after `simp` closed all goals. Removed `ring`.
3. `preliminary-control-discovery-pretest-03/`: `IndependentChain.lean` omitted `noncomputable section`, triggering `dependsOnNoncomputable` on `Real.linearOrder`. Added `noncomputable section`.
4. `preliminary-control-discovery-pretest-04/`: all compiles and probes succeeded, but `parse_axioms` used single-line regex matching and missed Lean's 80-column wrapped output on `independent_ramp_integral_no_target`. Switched to `re.finditer(..., re.S)`.

`preliminary-control-discovery-pretest-05/` succeeded (`CONTROLS_OK`, report SHA `ee691d95…`). Exact `requiredSubstrings` were inspected from its logs and frozen in `negative-controls/reproduction-inputs.json` (SHA `c2781603…`) before official control runs. Official runs `official-control-run1` and `official-control-run2` are byte-identical (report SHA `fbf09a27…`).

## §3 Filesystem Ownership Blocker (`proofs/` owned by `root`)

- While building `proofs/chebyshev-ramp-a-ramp.html`, writing failed with `PermissionError: [Errno 13] Permission denied` because `proofs/` (and legacy files inside it) are owned by `root:root` (`0755`) from the previous agent session, whereas this session runs as uid `1000` (`error`) without passwordless `sudo`.
- Formal evidence (`evidence-summary.json` SHA `8b5a7064…`, `source-record.json` SHA `fc60f788…`, `history-verification.json` SHA `e7561992…`) and frozen 60-dps numerical references (`numerical-references.json` SHA `f9b1c0e7…`) are complete and verified.
- Page build, browser QA, portal-wide QA, review turns, curation, ingest, and Phase D wait for write permission on `proofs/`.
- **Resolved (2026-12-26):** ownership of `proofs/` and `worker-state.json` was restored to uid `1000` (`error`), unblocking page build, browser QA, review, curation, and Phase D.

## §4 Turn-1 Independent Review (`LOCAL_L0_FAIL` → Delta Remediation)

- Read-only reviewer caught **1× P1** (`[:12]` string slicing truncated scientific exponents on 9 `∫-Residuum` and 2 `Knick-Res.` static table cells), **2× P2** (QA only checked row counts; `#r-point` marker clamped out-of-bounds for `X=0.5`), and **9× P3** (rounding vs. truncation, Olean SHA vs. receipt SHA wording, float64 phrasing, DE grammar, 18 vs. 19 integral points, integer/potential-jump wording, DE/EN consumer parity, mobile `table-wrap` in section 5, incident resolution note).
- Turn-1 review record preserved verbatim (`data/proof-atlas/review/chebyshev-ramp-a-ramp.md`, bound to Turn-1 page SHA `2f94dbcc…`).
- All P1/P2/P3 findings remediated in the builder and QA scripts (`Decimal` formatting preserving full exponents, static cell residual checks, hidden markers for `X<1`, `table-wrap`, parity/wording fixes).
- First Atlas QA run (`chebyshev-ramp-a-ramp-atlas-local-01/`, preserved empty) hit a Playwright strict-mode clash on `[data-x="3"]` (preset button vs. table row button); scoped to `.controls button[data-x="3"]`, reruns `chebyshev-ramp-a-ramp-atlas-local-02/` and final `chebyshev-ramp-a-ramp-atlas-local-03/` (SHA `036ca354…`) both passed 10/10.
- Turn-2 Page-QA pair `chebyshev-ramp-a-ramp-local-run-02/` and `chebyshev-ramp-a-ramp-local-repeat-02/` are byte-identical (258/258 OK, SHA `77b5084f…`); Turn-1 pair `local-run-01`/`local-repeat-01` (225/225, SHA `77f48e99…`) is preserved untouched.
- Independent read-only Delta-Turn 2 (`data/proof-atlas/review/chebyshev-ramp-a-ramp-delta.md`) returned `LOCAL_L0_PASS_DELTA_CONFIRMED` with `derivationVerified: true`, binding page SHA `ba22f1fb…`; all Turn-1 P1/P2/P3 findings verified resolved, zero open P0/P1/P2.
- Operative note: `scripts/qa_chebyshev_ramp_a_ramp_page.py:221` was updated to verify `LOCAL_L0_PASS_DELTA_CONFIRMED` in `chebyshev-ramp-a-ramp-delta.md` (with `derivationVerified: true`), keeping the Turn-1 `LOCAL_L0_FAIL` record verbatim and unmodified.
