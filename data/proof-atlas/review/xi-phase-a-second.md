All verification complete. Here is the full review text for the coordinator.

---

# INDEPENDENT READ-ONLY REVIEW — `a_second-1c16dda788` / `RHPhaseParity.A_second`

```
VERDICT:            VALID
derivationVerified: true
scope:              LOCAL_L0 only (local bytes at review time; no public, external, or closure claim)
unit:               a_second-1c16dda788  ·  declaration RHPhaseParity.A_second
source:             beweise-repo/forschung/riemann/xi/XiPhase.lean:66-72
                    commit 0bf3722a4e9bb07344f3b615fa00cf148182b36c (= .git/refs/heads/main, verified)
page:               proofs/xi-phase-a-second.html  SHA-256 6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc (recomputed, match)
review file:        data/proof-atlas/review/xi-phase-a-second.md — confirmed PENDING placeholder, not used as evidence
```

## 0. Hash verification (independent)

SHA-256 recomputed by the reviewer with a from-scratch FIPS 180-4 implementation (validated against the `abc` test vector `ba7816bf…15ad`) over byte-exact file reads; shell was denied by policy, so no `sha256sum` was used.

| Group | Files | Result |
|---|---|---|
| manifest.json (20 files) | page, build/QA scripts, kernel pin, source-record, evidence-summary, 2 target + 2 control reproductions, numerical-references, process-incidents, 6 QA reports, curation, worker-state, work-queue | 20/20 byte-size + SHA-256 match |
| official-run1 + official-run2 artifacts | AxiomProbe.lean, axiom-probe.log, cache-closure.json, compile.log, kernel-export.raw.log, target.jsonl, reproduction.json | 14/14 match; run1 ≡ run2 byte-identical (claim confirmed independently) |
| official-control-run1 + run2 artifacts | 10 artifacts each incl. brokenTarget/sorryControl/construction/contamination logs | 20/20 match; run1 ≡ run2 byte-identical |
| negative-controls sources | BrokenTarget.lean `5667bdfa…`, SorryControl.lean `bf68f8e6…`, Contamination.lean `4f34f796…`, ConstructionChecks.lean `9b78e9be…`, reproduction-inputs.json `d651d5f5…` | 5/5 match |
| history + integrity | c426505.XiPhase.lean, HEAD.XiPhase.lean (both `504484e0…`), history-verification.json `e92d3fb4…`, integrity-reproduction.json `0a4741cf…` | 4/4 match |
| Lean sources | XiPhase.lean `504484e0…` (5023 B), XiCenter.lean `7909977b…`, XiTransverse.lean `f277cbac…` | match frozen inputs; target block lines 66–72 = 437 B, SHA-256 `8da5050c…` match |

## 1. Independent mathematical derivation (reviewer-derived, then compared)

Convention confirmed at source: `XiCenter.lean:17 def X (z : ℂ) : ℂ := xi (1/2 + z)`, `XiCenter.lean:22 theorem X_entire : Differentiable ℂ X`; `XiPhase.lean:46 def A (t : ℝ) : ℝ := (X (t*I)).re`.

```
(A_derivative v).deriv                    -- XiPhase.lean:60-64 (preceding theorem)
  ⊢ deriv A v = -(deriv X (v*I)).im       -- pointwise .deriv
funext v                                  -- XiPhase.lean:67-68
  ⊢ deriv A = fun v => -(deriv X (v*I)).im -- function equality; rw replaces only the differentiated function
hv := ((hasDerivAt_id' (t:ℂ)).mul_const I).comp_ofReal   -- line 69: tangent I
hd := (X_entire.deriv (t*I)).hasDerivAt.comp t hv         -- line 70:
  ⊢ HasDerivAt (fun v => deriv X (v*I)) (deriv (deriv X) (t*I) * I) t   -- complex chain rule on deriv X
(imCLM.hasFDerivAt.comp_hasDerivAt t hd).neg               -- line 72:
  ⊢ HasDerivAt (fun v => -(deriv X (v*I)).im) (-((deriv (deriv X) (t*I) * I)).im) t
simpa [Function.comp_def, one_mul, imCLM_apply, mul_I_im]  -- Im(w·I) = Re(w), outer neg
  ⊢ HasDerivAt (deriv A) (-(deriv (deriv X) (t*I)).re) t   -- EXACT target type
```

Independent calculus cross-check: `A'(t) = Re(X'(it)·i) = −Im X'(it)` (matches A_derivative); `A''(t) = −Im(X''(it)·i) = −Re X''(it)` since `Im(iw)=Re(w)`. ✔

- Elaborated kernel type (pin `a7df2682…`, source-record, both official reports, identical): `∀ (t : Real), HasDerivAt (deriv RHPhaseParity.A) (Real.instNeg.neg (deriv (deriv RHPhaseParity.X) (instHMul.hMul (Complex.ofReal t) Complex.I)).re) t` — matches the derivation exactly.
- The BrokenTarget compile log independently corroborates the elaborated proof type: `HasDerivAt (-fun x => (deriv X (↑x * I)).im) (-(deriv (deriv X) (↑t * I)).re) t`.
- German derivation (page §1 "Idee", §3 steps 1–6) and English derivation (§7 items 1–6): both match the source line-by-line (pointwise `.deriv` → `funext`/`rw` → `hv` tangent `I` → `X_entire.deriv` + `.comp` → `imCLM` + `.neg` + `mul_I_im`). No DE/EN discrepancy found.
- Axioms: exactly `Classical.choice, Quot.sound, propext`; no `sorryAx` (axiom-probe.log, 15/15 constants, target first).

## 2. Anti-circularity (actual 74 typeDeps / 148 proofDeps + consumer scan)

- Counts equal array lengths (74/74, 148/148) in pin, source-record, and both official reports.
- `RHPhaseParity.A_derivative` **present in proofDeps**, absent from typeDeps; it is preceding (XiPhase.lean:60 < 66) and separately validated (worker-state.json: `a_derivative-6a41c19cdd completed_evidence_validated 2026-12-23T00:34`, before `a_second` claimed `00:53`).
- Absent from both dep lists (scanned programmatically): `A_second` (self), `laguerre_boundary`, `laguerre_limit`, `RiemannHypothesis`, `rh_of_P_region`, `sorryAx`, and any RH/zeta-like name.
- Consumer direction: direct kernel consumer `laguerre_boundary` (XiPhase.lean:90, downstream, uses `(A_second t).deriv`), indirect `laguerre_limit`; `XiKernel.lean:1 import XiPhase` references no target; `targetDependsOnConsumers: false`. Acceptance `requireProofDeps`/`forbidProofDeps`/`forbidTypeDeps` in reproduction-inputs.json match the actual record.

## 3. Official runs, controls, fixed inputs

- Two official target runs: byte-identical (independently recomputed); XiCenter/XiTransverse/XiPhase freshly compiled, exit 0, `warningAsError=true`; remaining 20-module closure is a hash-pinned cache (quittung `6c34e772…`), explicitly disclosed as not a fresh rebuild in every report.
- Fixed inputs frozen before official runs (`reproduction-inputs.json`, status OFFICIAL_FROZEN_AFTER_PRELIMINARY): script/exporter hashes, Lean 4.35.0-rc4, package revisions, exact elaborated type, 74/148, required/forbidden deps. Preliminary failures (wrong-unit path; inherited type substring) versioned in `source-record.json failedAttempts` + `process-incidents.md` §1.
- Exact sign mutation: diff of `BrokenTarget.lean` vs source = **exactly one line (line 66)**, removal of `-` before `(deriv (deriv X) (t*I)).re` (5022 vs 5023 bytes). Strict compile rejected, exit 1, no olean; log shows the precise type mismatch (proof yields `−Re`, mutated target expects `+Re`) and the propagated downstream goal `a−b = a+b` in `laguerre_boundary`. The `sorryAx` appearing in that log is Lean's rendering of its own failed declarations — documented in process-incidents.md §2; the control is isolated.
- Sorry rejection: exit 1, `declaration uses 'sorry'` under warningAsError, no olean.
- Injected-axiom rejection: `aSecondArchiveContamination` detected in contamination-axiom-probe.log, whitelist-rejected.
- Independent chain: `ConstructionChecks.lean` `independent_chain_no_target` uses only `X_entire.deriv`, `hasDerivAt_id'`, `.mul_const`, `.comp_ofReal`, `.comp`, `imCLM`, `mul_I_im`, `.neg` — **neither `A_second` nor `A_derivative`** (verified by reading source); compiles exit 0 with standard axioms only, as do `target_reapplication` and `target_deriv_eq`.

## 4. Interactive lab — genuine second-derivative mathematics

Page inline JS `evaluate(t,h)` (proofs/xi-phase-a-second.html, final `<script>`): `d2A=(A(t+h)−2A(t)+A(t−h))/h²` from `ξ(½+it)` (Euler-transformed η, K=60, Lanczos Γ); `Xpp` = second central difference of ξ in the real s-direction at `½+it` (equals complex `X''(it)` by holomorphy); `minusReXpp=−Re Xpp`; `rotatedRe=Re(i²·Xpp)`; `residual=d2A−minusReXpp`. Controls: t slider `[−25,25]`, log₁₀(h) `[−5,−1]`, five presets equal to the fixed inputs; two SVG plots (complex plane with w/iw/i²w=−w arrows; h-convergence curves of D²A vs −Re D²X over 17 samples); 5-row h-table with wired selection buttons. Not a source stepper (the separate 6-step proof player is explicitly labeled authored source steps). QA script contains **0 hardcoded `ok:true`** and recomputes references independently at mpmath dps=50.

## 5. Numerical references and preserved failures

- Fixed inputs `t ∈ {0, 5, −5, 14.134725141734695, 21.022039638771552}`, `fitting:false`, fixed before browser validation; 60-dps coordinator mpmath vs independent 50-dps browser QA; near-zero values compared with absolute tolerance (60-dps vs 50-dps near-zero A differ, e.g. −1.67e-18 vs −1.16e-18 — disclosed, tolerance-compared).
- Internal consistency verified: A even / A′ odd / A″ even at t=±5; `Re X' ≈ 1e-71 ≈ 0` consistent with `X_deriv_axis`; every row satisfies `App = −Re Xpp = Re(i²Xpp)`.
- Failed slider report **preserved**: `qa/xi-phase-a-second-local-slider-failed/report.json` — 78/83, five failed checks at t=21.022… clamped to 20.0 (old slider max 20), old page hash `2d7c6cee…`; process-incidents.md §4 documents the domain fix to `[−25,25]` with fixed preset and mpmath expectations unchanged; rerun 83/83 on current page hash `6f2c4fbd…` (repeat report also 83/83).

## 6. Local evidence inventory (all reports hash-verified; totals recomputed where possible)

| Evidence | Claimed | Reviewer check |
|---|---|---|
| Page QA | 83/83 | confirmed (preliminary + repeat), failedChecks `[]`, page hash `6f2c4fbd…` |
| Theme crawl | 73 pages / 984 checks | recomputed per-page total = 984, 0 failed; 90 CSP console diagnostics (10 legacy pages) + 2 atlas.html page errors present and separately documented in curation `themeEvidence.residualDiagnostics`; a_second page itself 14/14 checks, 0 errors |
| Shell crawl | 43/43, 1206 checks, 453 links | recomputed = 1206 checks, 453/453 links ok, 0 failures |
| Library | 210/210, 47 records / 43 pages / 6909 rows | confirmed; pagination recomputed 6909 rows, 0 missing/extra; 8 CSP samplePageErrors preserved |
| Atlas deep-link | 10/10 | confirmed |
| Shell unit tests | 13 | 8 `PortalShellArtifactTest` + 5 `PortalShellFixtureTest`, all ok, within 125-test run `OK (skipped=9)` |
| Builders | 18 (17 byte-identical + 1 documented a4 override) | confirmed; a_second builder regenerates byte-identical to `6f2c4fbd…`; a4 override flagged `byteIdentical:false, curatedBreadcrumbOverridePreserved:true` |

Pending-status consistency: review md = PENDING placeholder; curation `derivationVerified:false`, `review.status:pending`, `publicEvidence:null`, `integrityAudit.status:pending`; work-queue `fullyComplete14of14: 46` of 47 records. No premature VALID/verification claim found anywhere.

## 7. Findings

- **P0: none.**
- **P1: none.**
- **P2 (non-blocking observations):**
  1. `preliminary-target-validation/` (failed wrong-unit run) is an empty directory (0 bytes); the failure is documented in `source-record.json failedAttempts` and `process-incidents.md` §1 but no artifacts are preserved there (asymmetric with `preliminary-target-validation-02`, which retains logs). Documentation exists; artifact preservation is incomplete for that one failure.
  2. Formal verification freshness boundary: only XiCenter/XiTransverse/XiPhase are freshly compiled; the 20-module import closure is a hash-pinned cache, not a fresh whole-repository/Nanoda rebuild. Disclosed in every report's `boundaries`; stated here as a scope fact, not a hidden defect.
  3. Residual legacy-page diagnostics remain open and separately documented: 90 CSP console diagnostics + 2 atlas.html page errors (theme report), 8 library samplePageErrors. They do not touch the a_second page (14/14 theme checks, 0 errors) but remain open portal-wide items.
  4. The page links to `github.com/error-wtf/beweise/blob/0bf3722…`; the unit files are uncommitted local inputs and no public deployment has occurred (manifest `workingTree`). Public availability of that commit was not verifiable offline.
  5. Browser-served byte identity and the 50-dps browser QA are coordinator-executed browser evidence; the reviewer did not re-execute them (read-only mandate, no browser).

## 8. P01–P08 assessments (goldset `data/proof-atlas/review/xi-phase-a-second-principles.csv`)

| ID | Principle | Assessment | Basis |
|---|---|---|---|
| P01 | Zero Fitting | **PASS** | `fitting:false` in numerical-references.json and both QA reports; presets fixed before validation; slider-domain fix changed no fixed input or expectation |
| P02 | Anti-Circularity | **PASS** | §2 above: A_derivative preceding and present; self/consumers/RH targets absent from 74/148 deps; consumer direction downstream only |
| P03 | Independent Derivation | **PASS** | §1: reviewer independently derived the full chain from source; DE/EN page derivations and elaborated kernel type match exactly |
| P04 | Fixed-Input Validation | **PASS** | §3: inputs frozen pre-run; all hashes recomputed; two byte-identical target + two byte-identical control runs |
| P05 | Predictive Validation | **N/A, justified** | Pure formal proof; page and references explicitly state numerical agreement is not a proof and claim no empirical prediction — consistent with the integrity policy's N/A rule |
| P06 | No Post-hoc Adjustment | **PASS** | Preliminary and QA failures versioned/preserved (failed slider report, prelim dirs, process-incidents.md); target block unchanged since single introducing commit `c4265056…`, byte-identical to HEAD (history snapshots hash-verified); acceptance frozen after inspecting the actual record, before official runs |
| P07 | Independent Verification | **PASS within LOCAL_L0** | This review is independent, read-only, hash-bound; external third-party review and public HTTP binding remain open and are not claimed |
| P08 | Falsification First | **PASS** | §3: exact sign mutation, sorry, and injected axiom all actively executed and strictly rejected; independent chain without target/A_derivative compiles |

## 9. Limitations (explicit)

- No new Lean compile, no browser run, no network use performed by this reviewer; all formal/browser results are coordinator-executed artifacts whose bytes and internal consistency were verified read-only.
- Hash verification used an independent pure-TypeScript SHA-256 over byte-exact reads (shell denied by policy), not the `sha256sum` binary; git commit verified via `.git/refs/heads/main`, not via a `git` command.
- No Nanoda replay; no external third-party review; no public evidence exists or is claimed (`publicEvidence:null`).
- No RH, sign-gate (`rh_of_P_region`), M1/T09, or SSZ closure is claimed or implied by this verdict; `laguerre_boundary`/`laguerre_limit` remain downstream consumers whose own curation is not asserted here.
- VALID applies only to the actual current local bytes listed in §0, at scope LOCAL_L0.

**Verdict: VALID — derivationVerified: true — scope: LOCAL_L0 only.**


---

All delta artifacts verified. Here is the addendum for the coordinator.

---

# DELTA ADDENDUM — packaging response to P2 observation 1
## `a_second-1c16dda788` / `RHPhaseParity.A_second`

```
DELTA VERDICT:      VALID
derivationVerified: true (unchanged from initial review; no mathematical content touched)
scope:              LOCAL_L0 only — packaging delta only; no page-byte change, no public evidence
initial verdict:    VALID / derivationVerified=true / LOCAL_L0 (preserved, hash-verified below)
```

## 1. Hash verification (independent, same method as initial review: from-scratch FIPS 180-4 SHA-256 over byte-exact reads)

All 7 files listed in `delta-review-input/manifest.json` recomputed — **7/7 byte-size + SHA-256 match**:

| File | SHA-256 | Result |
|---|---|---|
| `proofs/xi-phase-a-second.html` | `6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc` | match — **page bytes unchanged** (43781 B) |
| `data/proof-atlas/review/xi-phase-a-second-initial.md` | `3a8de7c36b95b047a458f825066e62fd4f793536e83bb965162b74e4b1785d98` | match (15070 B); content spot-checked = my initial review text |
| `data/proof-atlas/review/xi-phase-a-second-pending.md` | `2eb088275aa0c7effd3836bd492a3421b0fe756898f5ba9243251ded8e725ea5` | match (1092 B); content identical to the former PENDING placeholder |
| `.../preliminary-target-validation/failure.json` | `03766d84fab0f2722607651ebe21e4cb8d0d5af82202938e0a5ca7f56a79502a` | match (1136 B) |
| `.../process-incidents.md` (updated) | `362b95205f4e55330a9152f168f51087ef8d3e65152e1b2ddad0ab3a769e67da` | match (4283 B; supersedes `c6c19b89…`) |
| `qa/xi-phase-a-second-local-repeat/report.json` | `1a91541f994f3564458126c4f2ebc181ab25161546934048e57ddef92d03f99b` | match (17571 B; byte-identical to the preliminary 83/83 report — identical QA output, consistent) |
| `qa/portal-unittests-a-second-local.log` (corrected) | `e201dd704c2f77a87e3796a7fd86de66f220a070891425809ad27cd9747c1154` | match (22440 B) |

Unittest log content re-checked: `Ran 125 tests in 1.332s`, `OK (skipped=9)`; counted 116 `... ok` + 9 `... skipped` + 0 FAIL/ERROR = 125; the 13 `test_portal_shell` tests (8 Artifact + 5 Fixture) all `... ok`.

## 2. Honesty of the packaging fix — P2 observation 1

`preliminary-target-validation/failure.json` inspected line-by-line. It records:
- exact original terminal result: `returncode: 1`, `stderr: "REPRODUCTION_FAILED wrong unit\n"`, empty stdout;
- failure stage: `"input identity check before fresh compilation or kernel export"`;
- old script hash `9a9dcb1a…0501` and inputs hash `2ec58865…0d20` at failure, plus cause (runner pointed at the A_derivative evidence directory) and correction;
- **explicit self-disclosure**: `"retrospectiveArtifact": true`, `"notAnOriginalLeanLog": true`, `"status": "PRELIMINARY_FAILED_WRONG_UNIT_NOT_OFFICIAL_EVIDENCE"`, and a `preservationNote` stating it is not represented as an original Lean log or official evidence.

`process-incidents.md` §1 (new hash above) now states the invocation "stopped before writing compile artifacts" and that `failure.json` was added "after the independent reviewer noted the initially empty failure directory" as "an explicitly retrospective coordinator record… not represented as an original Lean log." Remaining sections are substantively unchanged from the version verified in the initial review.

**Assessment: the observation is honestly closed.** The artifact disclaims original-log provenance in three independent places (status field, boolean flags, preservation note), and the incident log attributes the addition to the reviewer's observation rather than presenting it as contemporaneous evidence. No provenance is fabricated; no official-evidence status is claimed for it.

## 3. Findings

- **P0: none. P1: none. New P2: none.**
- Initial P2 observation 1 (empty failure directory): **closed** by the retrospective, self-disclaiming `failure.json` + matching `process-incidents.md` update.
- Initial P2 observations 2–5 (cache-freshness boundary, legacy CSP/atlas diagnostics, external GitHub link vs. uncommitted local state, browser-evidence non-reexecution) are unaffected by this delta and remain as stated in the initial review.

## 4. Remaining limitations (delta-specific)

1. The retrospective `scriptSha256AtFailure`/`inputsSha256AtFailure` values cannot be independently re-verified — the original failed-state bytes no longer exist (the current reproduce script is `ea6bac17…` per the frozen `reproduction-inputs.json`). This is inherent to any retrospective record and is exactly what the `notAnOriginalLeanLog` marking discloses; it is a limitation, not a finding.
2. The original `review-input/manifest.json` still lists the superseded `process-incidents.md` hash `c6c19b89…` — historically correct for a frozen input manifest; the delta manifest carries the new bytes. No inconsistency.
3. All prior limitations stand: no new Lean/browser run by reviewer, no Nanoda, no external third-party review, no public evidence, no RH/sign-gate/M1/T09/SSZ closure; hash verification via independent pure-TS SHA-256 (shell denied by policy), not `sha256sum`.

**Delta verdict: VALID — P2 observation 1 honestly closed without fabricated provenance; no new P0/P1/P2; derivationVerified=true unchanged; scope LOCAL_L0 only.**


---

## Coordinator hash binding (not reviewer-authored text)

The initial and delta review documents above are preserved separately without editing their bytes. This appendix only supplies the full hashes required by the fail-closed curation builder; it does not create a new reviewer verdict or expand the LOCAL_L0 scope.

- `proofs/xi-phase-a-second.html` — SHA-256 `6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc`
- `data/proof-atlas/kernel-exports/xi_phase_a_second.jsonl` — SHA-256 `a7df26822819c817d4f307c9179f48dc133b021de721fc04cdffe93a9c06dab2`
- `data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/official-run1/reproduction.json` — SHA-256 `16aeccac95cd65da68138c92839d5ca5faec53b88b3a152d9d842801bfb9a350`
- `data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/official-control-run1/reproduction.json` — SHA-256 `9d189cd35c05dcd93413c2ab81b21d5690118ee3e6a24cff4085c4c3cfe698a3`
- `data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/numerical-references.json` — SHA-256 `e68923b85c9201477f9c6a427aac59a8e1090641ca8e3eec92df947b7b892ded`
- `data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/delta-review-input/manifest.json` — SHA-256 `f032cf6734fd80d1b65b8b91b65970610a14a839bd6fa9aeb689fd8c2f260e09`
- `data/proof-atlas/review/xi-phase-a-second-initial.md` — SHA-256 `3a8de7c36b95b047a458f825066e62fd4f793536e83bb965162b74e4b1785d98`
- `data/proof-atlas/review/xi-phase-a-second-delta.md` — SHA-256 `36631d4fdb405822ae16e9c50d2e5bdfa7a7a427655d1a5f6a37ce9861d4876d`

Public evidence remains absent. No Nanoda replay, external third-party review, RH/sign-gate/M1/T09/SSZ closure or public completion is claimed by this binding.
