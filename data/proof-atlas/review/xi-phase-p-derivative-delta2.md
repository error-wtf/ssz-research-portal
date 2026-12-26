# Independent turn-3 review — P_derivative (curation binding confirmation)

```
CURATION BINDING CONFIRMED
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (same read-only child, turn 3)
boundPageSha256: e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b
boundQaReportSha256: 9a5a4d049d72cbbaa86451efda1002ce7ef9f4b734960218ed94b7cc8f6c7e89
boundCurationSha256: 76a97f97819754193582a4435d1af945affdbcaeb263b7522f9df69bd34f3ea4
```

This file registers the independent reviewer's turn-3 verdict on the verified curation regeneration that resolved the turn-2 P1.

## Verdict summary (reviewer's words, condensed without changing substance)

CURATION BINDING CONFIRMED. Every verifiable check passes; the turn-2 P1 is resolved; no new P0/P1/P2 arises.

## Explicit reviewer statements

(a) Turn-2 P1 (stale curation bindings) — RESOLVED. The regenerated record (SHA-256 `76a97f97819754193582a4435d1af945affdbcaeb263b7522f9df69bd34f3ea4`) binds page `e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b` and QA report `9a5a4d049d72cbbaa86451efda1002ce7ef9f4b734960218ed94b7cc8f6c7e89`; both re-verified on disk by the reviewer.

(b) Turn-1 P1 (missing goldset CSV) — RESOLVED. `data/proof-atlas/review/xi-phase-p-derivative-principles.csv` (SHA-256 `d436c46970757a8805e2bb0ebc9eaaa53d6e90dccc5578981a93edc6a3971406`) parses as header + exactly 8 rows P01–P08: 7×PASS + P05 JUDGMENT with resolution not-applicable; no open P0/P1.

(c) LOCAL_L0_PASS continues to hold for page revision `e87561be…` with derivationVerified=true — YES. Page and QA hashes re-verified unchanged; the entire formal L0 chain is untouched; both review files record the reviewer's verdicts accurately (including turn-2's DELTA VERDICT: INVALID, preserved verbatim without misrepresentation).

(d) New findings: none (no P0/P1/P2).

## Verified bindings (reviewer-recomputed)

- Curation record: derivationVerified=true, publicEvidence=null, review.status="verified", integrityAudit.status="verified", openFindings=[]; review.evidence/deltaEvidence/pendingPlaceholder paths exact; themeEvidence.mathematicalPageSha256 == e87561be…; formalEvidence.browserQA == repeat-02 report sha 9a5a4d04…; themeEvidence.portalReport == theme-portal-p-derivative-full-01/report.json (reviewer-recomputed sha `9cf96c286265561cdecfc16e105d11090538fb28ee4c6b0635943fe5f2959997`, ok=true, 74 pages, 998 checks, 0 failedChecks/failedContrasts/responseErrors, 90 consoleErrors + 2 pageErrors, own page row clean).
- Pending placeholder `xi-phase-p-derivative-pending.md` unchanged (sha `75bbfd1fe9fa7b2c9a2f1df7a877e606ac18b7959cea06ba2f7f351208d72ecd`), still "Verdict: PENDING".
- Turn-1 review file (sha `80ab94700a771752ea62a2d616035326072cfab446062507874bf41337e5a38a`) and delta review file (sha `876d867b2c1baeb358c8ef8f66f013894d66e0e31522de71ea5ef6ed86523c13`) accurately record the actual verdicts.
- Queue aggregates: work-queue curationRecords=48, fullyComplete14of14=47, staleCount=0, derivation_verified=48, publicly_reachable=47, deploy_and_http_verify=1, no independent_derivation_review/scientific_integrity_audit counts; corroborated by worker-state.json (active item is this unit, remainingActions=["deploy_and_http_verify"]) and curation-index.json (count=48, current=true, derivationVerified=true, reviewStatus="verified", publicEvidence=null).
- QA evidence all verified: shell-02 44/44 / 1237 checks / 463 links / 0 failed (failed first run preserved, ok=false, 43/44); library 210/210, 48 records / 44 pages / 6909 rows / 70 pages / 8 samplePageErrors; atlas 10/10; builders 19 (18 byte-identical + 1 a4 override), own builder byte-identical at e87561be…; theme 74 pages / 998 checks; unittests "Ran 125 tests" / "OK (skipped=9)".
- Incidents §9 verified accurate by reverse reconstruction (removing §9 reproduces the turn-2 hash `ce7fe3a9…` exactly); the QA-script fix exists verbatim in `scripts/qa_portal_shell.py` (`querySelector('g') || querySelector('use')`, same contrast invariants) — minimal and equally strict. Incidents file now sha `2447a5a91e5e67f37420eb656018a996de48f2f4401bed3685122f2c3ab29ccb`.

## Disclosed reviewer limitation (not a finding)

The per-item claims inside the 10.5 MB single-line `queue-items.json` could not be read directly by the reviewer (read cap, no shell); all readable sources (work-queue aggregates, worker-state.json, curation-index.json, deployment.json) corroborate the claims and none contradicts them. The coordinator verified the per-item state directly (complete=false, nextActions=["deploy_and_http_verify"], derivation_verified=true, publicly_reachable=false, all other 12 fields true).
