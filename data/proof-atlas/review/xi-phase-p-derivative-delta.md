# Independent delta review — P_derivative (turn 2)

```
DELTA VERDICT: INVALID (sole reason: one new P1, stale pending-curation hash bindings — a known intermediate state resolved by the verified curation regeneration; both reviewed changes themselves verified VALID)
derivationVerified: true (turn-1 LOCAL_L0_PASS explicitly confirmed to still hold for page revision e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b)
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (same read-only child, turn 2)
```

## Change 1 — page disclosure (reviewer P2 "finite-difference direct value"): VERIFIED VALID

- Page changed from `81c66049d90a04d85caff48a5e20c1dc74011302b0d013e434a325a44bdf2324` (46571 B) to `e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b` (47163 B).
- Reviewer proved byte-exactness of the delta: removing only the two added disclosure fragments (304 + 288 bytes) from the new page reconstructs the turn-1 reviewed revision hash exactly. All mathematical content, formulas, Lean code, six proof steps, lab JavaScript, shell and theme wiring are byte-identical to the reviewed revision.
- Both disclosure sentences (German §2 muted paragraph, English §7) verified present and mathematically accurate against the inline script: `raw()` computes Xp/Xpp via central differences of cxi with the same h; central quotient and direct product rule share discretization error; the residual checks the algebraic product-rule identity, not independent derivative values.

## Change 2 — incidents wording (reviewer P2 "empty failed-js directory"): VERIFIED VALID

- `process-incidents.md` §8 corrected; new SHA-256 `ce7fe3a969ecb4fda880dfeea3508f0212aae312c44f3eb08015e7d513266493`. Reviewer proved by reverse reconstruction that only §8 changed (old §8 text reproduces turn-1 hash `38195e3f…` exactly).
- `preliminary-page-js-failed.html` still present (SHA-256 `7b657267973b5ed7dade09d68768d5b1e2bc2b45b2fbc15d05859d55f64931b2`); `qa/xi-phase-p-derivative-local-preliminary-failed-js.log` exists (608 B); empty directory removed; no other unit file references the removed path.

## New QA evidence: VERIFIED

- `qa/xi-phase-p-derivative-local-preliminary-03/report.json` and `qa/xi-phase-p-derivative-local-repeat-02/report.json`: both 99/99, byte-identical, SHA-256 `9a5a4d049d72cbbaa86451efda1002ce7ef9f4b734960218ed94b7cc8f6c7e89` each; embedded page hashes equal `e87561be…`; `numericalReferenceSha256` equals `12f45879…`; zero console/page/response errors.

## New finding (P1) and its resolution path

- P1: the pending curation record `data/proof-atlas/curation/p_derivative-031384e8ce.json` (SHA-256 `e2daed72…`) still bound the old page hash `81c66049…` and the old QA report `1bcbe25b…`. This is the expected intermediate state: the verified-mode curation regeneration re-binds `mathematicalPageSha256 → e87561be…` and `browserQA → 9a5a4d04…` (preliminary-03/repeat-02) before any publish/ingest. Confined to this record; no portal-level references to either page hash exist.
- Turn-1 P1 (missing goldset CSV) was created by the coordinator after this delta review's directory listing: `data/proof-atlas/review/xi-phase-p-derivative-principles.csv` with P01–P08.

## Explicit reviewer statements

1. Turn-1 LOCAL_L0_PASS still holds for page revision `e87561be…`: yes. The formal L0 chain (source `0bf3722…`, target block `fb1d5a87…`, kernel pin `cd5c7e48…`, target runs `47d1a555…`, control runs `9a22262d…`, anti-circularity) is untouched and re-verified.
2. P2 disclosure finding resolved: yes (change 1). P2 empty-directory finding resolved: yes (change 2).
3. Delta verdict INVALID solely because of the new P1 under the strict rule "VALID only if no new P0/P1/P2 arises"; both changes themselves valid, accurate, exactly as described. No P0 findings, no hash mismatches.
