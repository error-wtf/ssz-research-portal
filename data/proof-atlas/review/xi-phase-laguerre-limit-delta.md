# Independent review — laguerre_limit (Delta turns 2 and 3)

```
Verdict: LOCAL_L0_PASS_DELTA_CONFIRMED (turn 2) and LOCAL_L0_PASS_DELTA2_CONFIRMED (turn 3)
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: laguerre_limit-c24fe88703 · RHPhaseParity.laguerre_limit
reviewer: laguerre-limit-independent-review (Explore configuration, strictly read-only)
finalPageSha256: c9b6caa3a9a2f855cbe632c7c2ad3a0bb528f64bde203d8678a2ec7177b32759
finalReferencesSha256: 25137b171bae963381d62a2b13b9aaa93c50c5d15d4e59bf76be057b4ef38ea3
```

This record covers the delta review turns that followed the turn-1 record (`xi-phase-laguerre-limit.md`, Verdict: LOCAL_L0_PASS, reviewed page revision ef2fcc845b92f27854dfcfe8965e5a8f2bfb5235032e6ba79aac6952dcc404a3). The pending placeholder (`xi-phase-laguerre-limit-pending.md`, Verdict: PENDING) is preserved unchanged as the honest pre-review state.

## Turn 2 — erratum and precision fixes (LOCAL_L0_PASS_DELTA_CONFIRMED)

The reviewer independently recomputed all hashes and confirmed:

1. **O(u)→O(u²) erratum (turn-1 P2)**: own recursive JSON diff of `numerical-references.superseded-01-O(u)-erratum.json` (SHA-256 58257ccbe8d9599a32b2ce35371bcd1ba0f8735d1b12e7c9f72881cdc842253a) vs the regenerated `numerical-references.json` (SHA-256 25137b171bae963381d62a2b13b9aaa93c50c5d15d4e59bf76be057b4ef38ea3) shows exactly two differing paths — `boundaries[3]` and `generatorSha256` (14265d97… → 01a28608…, equal to the recomputed hash of the corrected generator script). Every numeric value (all 5 rows × 10 quotients, targets, A/A1/A2, display values, residuals, fixedInputs) is unchanged. The new text states O(u²) with the correct justification (P odd in x by P_horizontal ⇒ only odd powers; the linear term cancels in Q−T), consistent with the frozen data.
2. **Page precision fixes (turn-1 P3s + P2 wording)**: page revision ef2fcc84… → 0017b899d03c8aa0ca0a5275459093d8f1ed2f88add2cc2bfef3f2f24f0f4378; exactly 7 lines differ (verified line-by-line): EN verification paragraph now attributes SHA-256 504484e0… to the whole source file and gives the target block lines 94–98 (274 bytes) its own SHA-256 8a8a4629dd673c94d3b30844f89e267f5a23bacc3ade9bea2b713ad09d413085 (both recomputed correct); DE step 5, EN derivation item 5 and the player notes now state that smul_eq_mul appears in the source simpa list but does not fire in the elaborated proof term (absent from the 110 proofDeps); DE+EN lab paragraphs classify h=1e-3 as a classical numerical differentiation step verified against independently computed analytic references, not a model parameter adapted to explained observations; the EN scope sentence now applies zero fitting to the evidence chain. No mathematical content, formula, reference value or scope limit changed; all formal evidence re-hashed unchanged.
3. New official QA on that revision: run-04/run-05 byte-identical (both report SHA-256 f9b9efed7368b317a2c38f10f38528567ad7a46771001dfc57665d06e8b2bc97, 159/159, binding page 0017b899… and references 25137b17…).

Turn-2 new findings (all cosmetic P3): lowercase sentence start in the EN lab paragraph; DE header hash asymmetry (accepted); process-incidents §3 present-tense citation of the superseded references SHA.

## Turn 3 — final mini-revision (LOCAL_L0_PASS_DELTA2_CONFIRMED)

The reviewer recomputed and confirmed: page revision 0017b899… → **c9b6caa3a9a2f855cbe632c7c2ad3a0bb528f64bde203d8678a2ec7177b32759** differs in exactly two lines — (a) DE header now gives both the whole-file hash 504484e0… (labeled "gesamte Datei") and the target-block hash 8a8a4629… (274 bytes) for DE/EN symmetry, both recomputed correct from source; (b) EN lab paragraph sentence start capitalized ("The lab residual"); old lowercase wording verified absent; all other 318 lines identical to the turn-2 verified revision; no mathematical content changed. process-incidents §3 reworded to past tense with pointer to §6 and honest disclosure that the pre-print-fix generator version is not preserved.

Final official QA pair on the final revision: `data/proof-atlas/qa/xi-phase-laguerre-limit-local-run-06/report.json` and `…-run-07/report.json` — byte-identical (both SHA-256 4bb571123d3df00935770c67020b9ff1388099be6a7dff54d411c2dca87d2222), ok:true, 159/159, pageSha256 == localPageSha256 == servedPageSha256 == c9b6caa3…, numericalReferenceSha256 == 25137b17…, qaScriptSha256 == 2b23933e… (corrected script). All formal evidence re-verified unchanged (kernel pin 465da493…, XiPhase.lean 504484e0… / block 8a8a4629…, references 25137b17…).

**derivationVerified: true continues to hold for the FINAL page revision c9b6caa3a9a2f855cbe632c7c2ad3a0bb528f64bde203d8678a2ec7177b32759 with references 25137b171bae963381d62a2b13b9aaa93c50c5d15d4e59bf76be057b4ef38ea3.** The formal derivation chain (XiPhase.lean @ 0bf3722a4e9bb07344f3b615fa00cf148182b36c, kernel export, dependency chain, controls) is byte-identical to the turn-1 verified state; the deltas touch only documentation text with old artifacts preserved and hash-bound.

## Turn-3 documentation findings and coordinator dispositions

| Severity | Finding | Coordinator disposition |
|---|---|---|
| P3 | process-incidents §6/§7 cited this delta record before it existed (dangling citation). | **Resolved by this record**: the file now exists and is hash-bound in the curation; the citation is no longer dangling. |
| P3 | process-incidents §7 was drafted while turn 3 was in progress and asserted the reviewer confirmation and the run-06/run-07 pair before that evidence existed at write time (reviewer observed concurrent writes; final state satisfies every claim). | **Amended honestly**: §7 now records the actual timeline — drafted during turn 3, confirmed in final state by the reviewer, with the concurrent-write observation disclosed. No evidence was fabricated; all cited artifacts exist in final state with the cited hashes. |

## What the reviewer did NOT verify (honest scope, turns 2–3)

Shell/git was policy-denied: the git diff itself was established by full line-by-line comparison plus programmatic equality checks against the unchanged pin/source/references, with all page hashes recomputed. The actual browser execution of the QA runs was not observed (reports, bindings and byte-identity verified, not the runs); PNG screenshots (binary) not verified; the pre-print-fix generator version not preserved (disclosed in process-incidents §3); file states at instants before the final reads not verified (concurrent coordinator writes observed — all confirmations refer to the final state read). No external/public verification, no fresh Lean compilation, no closure claim of any kind for RH, M1/T09 or SSZ.
