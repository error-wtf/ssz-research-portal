# Independent turn-7 review — P_derivative (QA-expectation correction after C1)

```
QA CORRECTION CONFIRMED
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (same read-only child, turn 7)
boundCurationSha256: 0206aa48b355a80a57969d8eeab711527b7ea7403fbe9a4adacd1b56236e6ccc
boundQaReportSha256: 629f8b220fad0cea040cd2dd62000bbcc10539bddc5043061270ae5b22bc381b
boundIncidentsSha256: 119f8833a8b16851ec1925677d1139c766ce7ff2327e587d0dc60d1620550d3e
boundFinalizationReportSha256: 2173f0ed5bef6d5cbd7c9d15007d45d58b306e604a94cd9eeb81f653258d8eae
```

This record registers the turn-7 verdict on the QA-expectation correction made after the C1 deployment. It is committed with C1b; the curation record was frozen by the finalizer run before this record existed (the finalizer is the last file-changing step for bound artifacts), exactly as with the turn-6 record.

## Verdict (reviewer)

QA CORRECTION CONFIRMED. The fix is strictly stronger, all new bindings verify, the complete verdict chain is intact and honestly preserved, and no new P0/P1/P2 arises. The unit is ready for C1b commit, redeploy, and the public pre-QA/registration run against C1b.

## Key verification results (reviewer-recomputed)

1. The rewritten verified-curation branch in `scripts/qa_xi_phase_p_derivative_page.py` (sha `c204a445fb908f421d514ab9c6edca652f04cce40a056397c8851494c495fc21`) requires a 7-part conjunction across six records plus a freshly computed page hash; every marker verified present in its file. The old check demanded a single marker (`Verdict: VALID`) that no honest record contains. Strictly stronger, not weaker. The 99-check suite diff is exactly one changed check (the curation branch); all 98 mathematical/browser checks and all fixedInputs are byte-identical to the earlier reports.
2. Failed public run preserved unchanged at `qa/xi-phase-p-derivative-public-c1-pre` (ok=false, 98/99, single failed check named, base = canonical public portal); incidents §10 accurate (reverse reconstruction reproduces the turn-6 incidents hash exactly; current incidents sha `119f8833a8b16851ec1925677d1139c766ce7ff2327e587d0dc60d1620550d3e`).
3. New local QA reports preliminary-04 = repeat-03, byte-identical, sha `629f8b220fad0cea040cd2dd62000bbcc10539bddc5043061270ae5b22bc381b`, 99/99, zero errors, page `e87561be…`, qaScriptSha256 = current script hash, numericalReferenceSha256 `12f45879…`.
4. Library local-03 (sha `cc1d259f06bdc7331c6dedc70eca819b099b78150f15e3164522a48d1af07519`): ok, 210/210, 48 records / 44 pages / 6909 declarations / 6909 rows over 70 pages, 8 samplePageErrors, testedInputs fresh.
5. Regenerated curation `0206aa48b355a80a57969d8eeab711527b7ea7403fbe9a4adacd1b56236e6ccc` and finalization report `2173f0ed5bef6d5cbd7c9d15007d45d58b306e604a94cd9eeb81f653258d8eae`: all previously-stale binding classes now correct (incidents `119f8833…` in both places; finalizationScript = current finalizer hash `fe3a8d8665667aea66e426582345252a9c3f10f81766aea84e675d23c964d527`; browserQA/report/repeatReport = `629f8b22…`; library = local-03; reviewArtifacts.finalBindingsReport = turn-6 record `346a3630cdd89e9909415b72adbd9f4c86adcc880b95f480007bb61437d65ff1`); finalization status VERIFIED_LOCAL_L0_PUBLICATION_PENDING, independentReviewTurns 5, openP0/1/2 = 0, publicEvidence null, derivationVerified true; the finalizer now asserts QA-script freshness fail-closed.
6. Verdict chain intact and honestly preserved: turn 1 LOCAL_L0_PASS · turn 2 DELTA INVALID · turn 3 CURATION BINDING CONFIRMED · turn 4 REDACTION DELTA REFUTED · turn 5 REDACTION DELTA CONFIRMED · turn 6 FINAL BINDINGS CONFIRMED · pending placeholder Verdict: PENDING. Nothing mathematical, formal, page-related or QA-mathematical changed (page `e87561be…`, pin `cd5c7e48…`, target `47d1a555…`, control `9a22262d…`, brokenTarget `34e7f242…`, references `12f45879…` all re-verified unchanged).

## Explicit reviewer statements (turn-7)

(a) The corrected check is strictly stronger: yes. (b) LOCAL_L0_PASS with derivationVerified=true continues to hold: yes. (c) New findings: none (no P0/P1/P2).
