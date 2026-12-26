
---

# THIRD DELTA ADDENDUM — publication path redaction
## `a_second-1c16dda788` / `RHPhaseParity.A_second`

```
DELTA VERDICT:      VALID
derivationVerified: true (unchanged; no mathematical content touched)
scope:              LOCAL_L0 only — provenance/packaging redaction only; no scope extension
```

## 1. Original/redacted pair verification (independent SHA-256, same method as prior turns)

Originals preserved by the coordinator outside the publishable tree were hashed and compared against both the redaction manifest's `originalSha256`/`backupSha256` and its `SHA256SUMS.txt`; redacted portal files against `redactedSha256`. **All six hashes match.** Crucially, for each pair I reconstructed the redacted bytes from the original bytes by applying only the two documented prefix→label replacements, and required **byte-exact equality**:

| File (repository-relative) | Original SHA-256 | Redacted SHA-256 | Bytes Δ | Replacements (source/portal) | Exact transform |
|---|---|---|---|---|---|
| `data/proof-atlas/review/xi-phase-a-second-initial.md` | `3a8de7c36b95b047a458f825066e62fd4f793536e83bb965162b74e4b1785d98` | `d6afe38ea96d4910a99108c6c19faa2e390ebee96427005a5f86dfb3cc5f22ce` | 15070→15058 (−12) | 1 / 0 (as documented) | **byte-exact** |
| `data/proof-atlas/review/xi-phase-a-second.md` | `1cebae7e6e4abfbaf8b0fc0ec959edd9017f4a3e7515ce0b402ee29aa3caf1c6` | `55aea7ef4cbd78f4c100372918e1cab370a3b880c5e4d24c9b382ae8510cc21e` | 22101→22089 (−12) | 1 / 0 (as documented) | **byte-exact** |
| `data/proof-atlas/evidence/a_second-1c16dda788_0bf3722/review-input/README.md` | `89fb2eb1e91146c93ab69fc366df96e23551e2e4ceb3e48ec666917d20bc0176` | `cdb720ddd1e2e03bc827b8d4f2727c63d9de9ab3c255b395db34bec731b5aee8` | 1633→1609 (−24) | 1 / 1 (as documented) | **byte-exact** |

Because the reconstruction is byte-exact, **nothing else changed**: no mathematical derivation, evidence statement, limitation, P01–P08 assessment, or verdict line was altered — any such change would have broken equality. Replacement counts match the manifest exactly; the two replaced spans are single absolute prefixes (one per repository, lengths 25 and 31 characters), replaced by the labels `beweise-repo/` and `ssz-research-portal`. Residual scan of the redacted files: **0 remaining absolute-path patterns**.

## 2. Page unchanged

`proofs/xi-phase-a-second.html` recomputed: SHA-256 `6f2c4fbdeaa01cb973bcbcb8e83b8ed4149e11978dde6392af042c7f059efffc` — **match, unchanged** (43781 B).

## 3. Continued applicability of prior verdicts

The redacted `data/proof-atlas/review/xi-phase-a-second.md` still contains both prior verdicts verbatim (`VERDICT: VALID`, `DELTA VERDICT: VALID`, `derivationVerified: true` ×3, `LOCAL_L0` scope ×8, explicit no-RH/sign-gate/M1/T09/SSZ-closure statements). Since the mathematical and evidential content is byte-identical apart from path labels, the initial VALID and the packaging-delta VALID remain fully applicable. Hash references inside those documents to pre-redaction bytes (e.g., `3a8de7c3…`, `03766d84…`) are **historical pre-redaction references** — as the redaction manifest's own `limitations` section states.

## 4. No scope extension

The redaction manifest declares packaging/provenance only, records its own status as coordinator provenance "not an independent review verdict," and explicitly states no public or LOCAL_L0 extension. Nothing in the delta implies public deployment, Nanoda replay, external review, or RH/sign-gate/M1/T09/SSZ closure.

## 5. Findings

- **P0: none. P1: none. P2: none new.**
- Prior P2 observations stand as recorded (observation 1 closed in delta 2; observations 2–5 unchanged).
- *Informational note (not a finding):* the delta-2 manifest and the review documents reference pre-redaction hashes; the current portal bytes of the three redacted files carry the new hashes listed above. The redaction manifest documents this explicitly, so provenance remains traceable end-to-end (original hash → backup hash → redacted hash).

## 6. Limitations

- Read-only verification only; no Lean/browser run, no network, no credentials, no other work units started.
- The withheld prefix literals were handled computationally (length/absolute-ness/transform checks) and are not reproduced here.
- All prior limitations stand: no new Lean/browser execution by reviewer, no Nanoda, no external third-party review, no public evidence, no RH/sign-gate/M1/T09/SSZ closure; hashes computed with an independent pure-TypeScript SHA-256 (shell denied by policy).

**Third-delta verdict: VALID — redaction is byte-exact, documented, and provenance-preserving; derivationVerified=true unchanged; scope LOCAL_L0 only; no new P0/P1/P2.**
