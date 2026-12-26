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
