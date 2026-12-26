# Independent turn-4 review — P_derivative (redaction delta, first attempt)

```
REDACTION DELTA REFUTED
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (same read-only child, turn 4)
```

This file preserves the reviewer's turn-4 verdict honestly, including its refutation. The redaction itself was verified byte-exact and packaging-only; the refutation arose from two new P1 findings in the surrounding packaging, which the coordinator then fixed (see `xi-phase-p-derivative-redaction-delta2.md` for the turn-5 confirmation).

## What the reviewer verified as correct

- Original 608-byte log preserved outside the publishable tree, sha `bd236aa604363d53d4227d5adfead3281e00a21e23113a87536208ec02af5583`, byte-identical to the turn-2 verified original.
- Redacted in-repo log 572 bytes, sha `3809e2e61597f9a150427b24a95f7ac746f863b18b0fe630a8bc0632da1ff8b6`; traceback text, line numbers 298/208/205 and TypeError unchanged; exactly 3 label occurrences; zero absolute paths; byte-exact reconstruction proof that only the 3 prefixes changed.
- brokenTarget compile logs NOT altered: run1/run2 both sha `34e7f2420e34a3519f2ced1bf4ad0e37195e8ea75489ff70e31d672ff6cf9707`, trailing-whitespace lines still present, control reports unchanged — verbatim hash-pinned compiler evidence preserved.
- Page `e87561be…`, QA reports `9a5a4d04…`, formal evidence unchanged.

## P1 findings (turn-4)

1. **Manifest absolute-path leak (real, fixed).** The first manifest version's `method` field contained the literal originals-directory absolute path, re-introducing the private-path class into the publishable tree. Fixed by the coordinator: `method` now withholds the exact local path; manifest re-issued without any absolute path.
2. **Stale/mismatched curation bindings (partially real, fixed by re-running the fail-closed finalizer last).** The curation record produced by the earlier local-finalizer run bound the pre-§8-update incidents hash and the pre-edit finalization-script hash, because the coordinator edited those files after that run. Fixed by re-running the finalizer after all edits so every binding is computed fresh at run time (the finalizer fails closed on any stale input).
   - Sub-claim "domains/rh.json mismatch" was a **reviewer read-truncation artifact**: the file is 956,154 bytes and exceeds the reviewer's read cap; the coordinator recomputed sha256 `60ef5103dcb71bb4ae20954538d2f8ef77b4c45f847af7cd5fe29a1eaaa3193e`, which matches the curation binding exactly. No file change was needed.

## Reviewer's explicit statements (turn-4)

(a) The log redaction itself: packaging-only, proven byte-exact. (b) Turn-2 verification of the original log remains honestly represented (original hash in manifest and incidents; original preserved outside the tree). (c) LOCAL_L0_PASS with derivationVerified=true substantively continues to hold; the curation's binding integrity was degraded until re-bound. (d) No P0 findings.
