# Independent turn-5 review — P_derivative (redaction delta, after fixes)

```
REDACTION DELTA CONFIRMED
derivationVerified: true
scope: LOCAL_L0 only; no public or closure claim
unit: p_derivative-031384e8ce · RHPhaseParity.P_derivative
reviewer: p-derivative-independent-review (same read-only child, turn 5)
boundPageSha256: e87561be378b7fd5f461e94f99ac642e5b1dcec1547c223264df00c0c281dd7b
boundQaReportSha256: 9a5a4d049d72cbbaa86451efda1002ce7ef9f4b734960218ed94b7cc8f6c7e89
boundManifestSha256: 119903119d671653534ebc158937b29976ccb348f61c1e417b552755f2b5d8ce
boundIncidentsSha256: 5395d24dc6f7e19e737829628d2e0dd2245b53f7a49845abe83846184fd73631
boundRedactedLogSha256: 3809e2e61597f9a150427b24a95f7ac746f863b18b0fe630a8bc0632da1ff8b6
boundOriginalLogSha256: bd236aa604363d53d4227d5adfead3281e00a21e23113a87536208ec02af5583
```

This file registers the reviewer's turn-5 verdict confirming both turn-4 P1 fixes. The turn-4 refutation is preserved unchanged in `xi-phase-p-derivative-redaction-delta.md`.

## Fix verification (reviewer)

FIX 1 — manifest absolute-path leak: RESOLVED. New manifest sha `119903119d671653534ebc158937b29976ccb348f61c1e417b552755f2b5d8ce` (1726 B) matches; zero `/home/`, `/tmp/`, `/root/` occurrences; JSON parses; files array intact (original `bd236aa6…` 608 B, redacted `3809e2e6…` 572 B, 3 replacements, backup hash); method now withholds the exact local path; scope unchanged (packaging/provenance only). Redacted log on disk still `3809e2e6…`.

FIX 2 — stale curation bindings: RESOLVED by verified fail-closed design. The reviewer read `scripts/finalize_xi_phase_p_derivative_local.py` (sha `5365378e4706bbfe58f2dbe711f1f5d5f407f82611af1b793fd781fc8c2bda75` at review time): every bound hash is computed fresh at run time; `require()` raises on any failed assertion; the script fresh-binds incidents, all QA reports, domains/rh.json and itself via `Path(__file__)`; it requires the honestly preserved turn-4 REFUTED record and this turn-5 CONFIRMED record and binds both plus the path-redaction manifest into reviewArtifacts. The coordinator re-runs it as the last file-changing step after this record exists.

Coordinator note on the reviewer's optional hardening suggestion: the finalizer already re-hashes every file listed in `redaction_manifest["files"]` against its `redactedSha256` (fail-closed loop over the manifest), which covers the redacted log `3809e2e6…`.

## rh.json sub-claim — retracted by the reviewer as own tooling artifact

The reviewer demonstrated that `domains/rh.json` is a 956,154-byte single-line JSON exceeding the reviewer's read cap; the turn-4 "mismatch" hash was exactly the hash of the truncated prefix. The reviewer explicitly accepts the coordinator's sha256sum evidence `60ef5103dcb71bb4ae20954538d2f8ef77b4c45f847af7cd5fe29a1eaaa3193e` (956,154 B), which equals the curation binding, and retracts the sub-claim. The same read-cap limitation applies to the 10.5 MB single-line `queue-items.json` (unchanged since turn 3; coordinator verified per-item state directly).

## Explicit reviewer statements (turn-5)

(a) Both turn-4 P1 findings resolved: yes. (b) LOCAL_L0_PASS with derivationVerified=true continues to hold: yes — nothing mathematical, formal, page or QA-related changed; all formal evidence re-verified byte-identical (page `e87561be…`, QA `9a5a4d04…`, pin `cd5c7e48…`, target `47d1a555…`, control `9a22262d…`, brokenTarget logs `34e7f242…` ×2 with trailing whitespace intact, incidents `5395d24d…` with §8 redaction documentation). (c) New findings: none (no P0/P1/P2).
