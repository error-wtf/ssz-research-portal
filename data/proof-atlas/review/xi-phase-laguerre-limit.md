# Independent review — laguerre_limit (Turn 1)

```
Verdict: LOCAL_L0_PASS
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: laguerre_limit-c24fe88703 · RHPhaseParity.laguerre_limit
reviewer: laguerre-limit-independent-review (Explore configuration, strictly read-only)
reviewedPageSha256: ef2fcc845b92f27854dfcfe8965e5a8f2bfb5235032e6ba79aac6952dcc404a3
```

## Hash bindings (independently recomputed by the reviewer, all MATCH)

| Artifact | SHA-256 |
|---|---|
| proofs/xi-phase-laguerre-limit.html (turn-1 page revision) | ef2fcc845b92f27854dfcfe8965e5a8f2bfb5235032e6ba79aac6952dcc404a3 |
| data/proof-atlas/kernel-exports/xi_phase_laguerre_limit.jsonl | 465da493aa48530c0246d131b9dc60e577e3e25f2e0c0796b90d12b1ec53e4a2 |
| official-run1/reproduction.json | 74671f0b859dfb119d432077e11ba3bdadd4f027c9048c4a13a3444bf51c1da0 |
| official-control-run1/reproduction.json | 2ce869329f4df250acfb262f863d16d166ed8d9dece05ec07284e0a347b3029c |
| reproduction-inputs.json (target) | 638ec7abf607a71584adbe8c09c14089687ccbcb4b79aabf9bc38b6ddd944d81 |
| negative-controls/reproduction-inputs.json | 6b23a19859ab42a2f37a7bb079511b318890a71f3ff8fd1f043174e48f0e1e40 |
| numerical-references.json (turn-1 revision, now superseded) | 58257ccbe8d9599a32b2ce35371bcd1ba0f8735d1b12e7c9f72881cdc842253a |
| source-record.json | cf0606f30e5e53b31252be568ab19ca36ace170bf715bf14d1147dbc4a552181 |
| history-verification.json | ee9742e3bffc99bd37671df8adb986bd773d8d9bff667ec9a4960d08a0cb57a3 |
| evidence-summary.json | a7beab241ae535bf4e225ad2b5dacc3c05aec2f82fc8a6ef1f1b6ce6d5b009e6 |
| XiPhase.lean (whole source file) | 504484e0c0bbc3bd7565c2b1e2be3ae7c78a677e8b3764df6ce604d0d3af23a6 |
| target block lines 94–98 (274 bytes) | 8a8a4629dd673c94d3b30844f89e267f5a23bacc3ade9bea2b713ad09d413085 |

Byte-identity confirmed by the reviewer: official-run1 vs official-run2 (7/7 artifacts), official-control-run1 vs official-control-run2 (10/10 artifacts), recordEqualsPin=true, history snapshots c426505 and HEAD byte-identical to the worktree file. beweise-repo HEAD = 0bf3722a4e9bb07344f3b615fa00cf148182b36c.

## Mathematics (independent verification, PASS)

The reviewer read XiPhase.lean in full and verified at kernel level (parsing all 15 records of official-run1/kernel-export.raw.log): the target record has 110 proofDeps / 44 typeDeps, no self-reference, no RiemannHypothesis/rh_of_P_region, no sorryAx; axioms exactly [Classical.choice, Quot.sound, propext]; the elaborated type string matches the page exactly. Math spot-checks all passed: Q(u)=Q(−u) exact from P_horizontal; residual is O(u²) since P is odd in x (P''(0)=0) — confirmed by the 60-dps data (~100× per decade); A even ⇒ A'(0)=0; A'=−Im X'(it), A''=−Re X''(it); PDerivativeForm = Re(X''·conj X)+|X'|² = T on the axis (uses Im X(it)=0 and Re X'(it)=0), algebraically verified with pFormResidual=0.0 in all 5 rows; all display values on the page match numerical-references.json; roundoff disclosures consistent with the preserved preliminary smoke report; no broken local links; honesty scan of page + evidence clean (only disclaimer hits for RH/M1/T09/SSZ/Laguerre).

## Anti-circularity (PASS, both directions)

Zero records in the 15-record kernel export consume RHPhaseParity.laguerre_limit; the laguerre_boundary record (219 proofDeps / 76 typeDeps) does not reference laguerre_limit; the target routes through laguerre_boundary (genuine predecessor) with no self-reference and no RH target. Controls read as code, not comments: independent_chain_no_target references neither laguerre_limit, laguerre_boundary nor P_derivative (inlined product rule); BrokenTarget.lean is byte-exactly XiPhase.lean with one sign flipped (−→+ before the A·deriv(deriv A) term), strictly rejected, no olean; SorryControl rejected; injected axiom laguerreLimitArchiveContamination detected and whitelist-rejected.

## Zero Fitting / Fixed-Input (PASS with one P2 finding, see below)

reproduction-inputs.json frozen before the official runs (status OFFICIAL_FROZEN_AFTER_PRELIMINARY); numerical-references.json fixedInputs.fitting=false, selection FIXED_BEFORE_BROWSER_VALIDATION, 60 dps, 5 t rows × 10 u values, generator hash matched at turn 1. Timeline claims verified consistent via the hash chain (the artifacts deliberately contain no timestamps, so wall-clock order is not independently provable from the files — reviewer note, accepted).

## Findings (honestly preserved, with coordinator dispositions)

| Severity | Finding | Coordinator disposition |
|---|---|---|
| P2 | numerical-references.json boundaries[3] and generator docstring claimed the residual Q−T is "O(u)"; the true order is O(u²) (P odd in x ⇒ only odd powers, linear term cancels), as the page itself correctly stated and the data show. | **Fixed via delta process**: generator text corrected to O(u²) with the oddness justification; references regenerated deterministically — deep comparison confirms the ONLY differences are boundaries[3] and generatorSha256, every numeric value unchanged; old file preserved byte-identical as numerical-references.superseded-01-O(u)-erratum.json (SHA 58257ccb…), new file SHA 25137b17…. See delta review record. |
| P2 | The lab's internal step h=1e-3 "was chosen empirically against the frozen references" — a parameter tuned to match data; disclosed and confined to the lab labeled "not a proof", references generated independently of h, but browser-QA agreement is partly by construction w.r.t. h. | **Accepted as disclosed + wording strengthened in the delta revision**: DE+EN lab paragraphs and the EN scope sentence now classify h explicitly as a classical numerical differentiation step (truncation/roundoff tradeoff) verified against independently computed analytic 60-dps references — not a model parameter adapted to explained observations; the formal proof chain and its verification do not depend on h. No numerical change. The coordinator notes the QA tolerances (rel 5e-3) are loose enough that the h choice does not decide pass/fail at tolerance level; h only affects the disclosed ~1e-9 accuracy scale. |
| P3 | EN page sentence attributed the whole-file SHA-256 504484e0… to the lines 94–98 block (block hash is 8a8a4629…, 274 bytes); DE header was accurate. | **Fixed in the delta revision**: EN verification paragraph now attributes 504484e0… to the source file and gives the block its own hash 8a8a4629…. |
| P3 | Unit had no process-incidents.md (both predecessor units have one); the misleading preliminary console print was documented only indirectly. | **Fixed**: process-incidents.md created for this unit (preliminary runs, console-print incident, page precision fix, QA run-01 sequencing error, review findings). |
| P3 | negative-controls/reproduction-inputs.json officialStatus "FROZEN_BEFORE_OFFICIAL_RUN1_RUN2" reads as before the official target runs; it means before official control runs (clarified in fixedExpectationBasis.note). | **Accepted as cosmetic**: no file change; disposition recorded here and in process-incidents.md. |
| P3 | Proof-player step 5 attributes rewriting work to smul_eq_mul, which is absent from the elaborated proof term (not in the 110 proofDeps); the source simpa list does contain it. | **Fixed in the delta revision**: DE step 5, EN derivation item 5 and the player sync notes now honestly state that smul_eq_mul appears in the source list but does not fire in the elaborated term. |

No P0, no P1. The theorem statement, proof, elaborated type, dependency export, anti-circularity (both directions), negative controls, byte-identity of all official/control runs, and every cited hash were independently verified and are correct; no RH/sign-gate/Laguerre/M1-T09/SSZ closure claim exists anywhere in page or evidence.

## What the reviewer did NOT verify (honest scope)

Shell execution was denied by approval policy: no own Lean recompilation, no own script execution, no git. Compile success, exit codes, olean hashes, package revisions, the "exactly one changing commit c426505" history claim and the quittung.json hash rest on preserved logs plus the reviewer's independent hash verification of every text artifact. The 60-dps mpmath reference values were not recomputed (no Python/mpmath in the sandbox) — internal consistency (page ↔ JSON ↔ smoke report) and the algebra were verified, not the numeric ξ/ζ/Γ values. External GitHub URLs, other XiPhase pages' engine claims, consumer references outside forschung/riemann/xi/, and actual browser behavior of the lab JS (code read, not executed) were not verified. Coordinator note: the official 50-dps browser QA (159 checks, independent mpmath recomputation, byte-identical repeat) was executed by the coordinator after this turn and is bound in the curation record; the delta turn re-confirmed the revised artifacts.
