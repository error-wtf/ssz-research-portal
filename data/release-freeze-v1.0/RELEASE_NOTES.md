# Release Notes — `rh-hybrid-ptatg-v1.0`

**Authors:** Carmen Casu & Lino Philipp Casu (human research authors; AI = assistance only)
**Date:** 2026-12-28
**Base Freeze Tag (immutable):** `rh-hybrid-ptatg-v1.0-base`
- `error-wtf/beweise`: `6cdb37e637b0aa0553bd5ee9ce0ee2f0753de940`
- `error-wtf/ssz-research-portal`: `bacd2dbe3912fbc63c5f46fc7a7e0e1195e600f6`
- External dependency: `lsernau/grh-lean` (`grh-compact/`) at `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache-2.0)
- Toolchain: Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`

## Scientific Distinction (Three Tracks)

### Track A — Original Hybrid RH Proof
- `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` (compiled on Lean `v4.35.0`, `visited=207,729`, `forbiddenHits=[]`, `BAD=0`).
- External `grh-compact@72fead1` dependency explicitly documented. External `leanchecker` was **not** run separately on Track A.

### Track B — Hybrid–PTATG Bridge (Zero Parameters, Dual-Nanoda Verified)
- **`PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis : RiemannHypothesis`** (source **byte-unchanged**, SHA-256 `18b3bbc9688eb89c0ecf03c477a69a9e91f708e855510ed17c8dbf48bed131e1`):
  - `0` open proof parameters, `0` `sorryAx` dependencies, `0` extra axioms (`[propext, Classical.choice, Quot.sound]` only)
  - `HYBRID_PTATG_AUDIT`: `visited=208162`, `forbiddenHits=[]`, `BAD=0` (excludes `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, `Challenge`, `HybridB4.hybrid_riemannHypothesis`)
  - `leanchecker`: `PASS`
  - Dual-Nanoda: `PASS_BOTH_NANODA_BINARIES`, `nanoda_stdout_identical: true`, export SHA-256 `f6929dec7e3438f63546f1074e478765024c9845946df01ba24ea0a0bfaa0171`, stdout SHA-256 `265f30f01d9b59433867bc66c502e6535417f5d0ee395efd80afb772c5b8fc30`
- **`PTATGPerronClosure.lean`** (7 theorems, eliminates `hEM`, `hlog`, `hcontour`, `h_littlewood`):
  - `PASS_BOTH_NANODA_BINARIES`, `nanoda_stdout_identical: true`, export SHA-256 `b483e26213bedf72055251cc58057b5722a7e36e4695bc012472ffd3a002cf75`, stdout SHA-256 `2808a48f6320bfcbc4d3f9a771acaddbff96b0093f36696879e511db3d81aebb`
- **`PTATGHybridArithmeticProducer.lean`** (5 exported arithmetic producer theorems with actual finite Vaughan back-transfer over `Finset`, **zero `hsplit`**):
  - `mertens_bound_of_hybrid`, `elemT_abs_bound_of_hybrid`, `a11_producer_of_hybrid`, `vaughan_core_pair_abs_bound_of_hybrid`, `vaughan_core_pair_producer_of_hybrid`
  - `-DwarningAsError=true`, `leanchecker PASS`, `PRODUCER_AUDIT visited=208144 forbiddenHits=[] BAD=0`
  - Dual-Nanoda: `PASS_BOTH_NANODA_BINARIES` (`nanoda_stdout_identical: true`, stdout `deece33143c53ef4dd4155d2ea248610fde8c54081a216a23ebdf2655b503fe7`, export `411cc4407e84315a788059b62f7921cbc26fb64d3fb5c37af785c287809303e6`)
- **Independence limitation:** Track B depends on `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` from `grh-compact@72fead1`. It is **not** an independent proof of RH.

### Track C — Standalone Casu–Casu PTATG Programme
- `0` Hybrid imports. Remains **strictly open** awaiting an unconditional proof of $S_X \le C'_\varepsilon X^{-1/2+\varepsilon}$ (`hprod`).

## Included Publication Artifacts (`docs/release-freeze-v1.0/` & `data/release-freeze-v1.0/`)
- `PAPER_HYBRID_PTATG_RH.md` — 25-section English scientific manuscript
- `FREEZE_MANIFEST.json`, `DEPENDENCY_LOCK.json`, `VERIFICATION_RECEIPTS.json`, `SHA256SUMS` (non-self-referential)
- `CITATION.cff`, `PROVENANCE.md`, `REPRODUCE.md`, `RELEASE_NOTES.md`
- Portal page: `https://error-wtf.github.io/ssz-research-portal/rh-hybrid-ptatg-paper.html`

## Preservation & Peer Review
- Both original local proof-export archives (`4.9 GiB` and `419 MiB`) are retained off-Git with verified SHA-256 hashes recorded in `FREEZE_MANIFEST.json`.
- Zero `.pdf`, `.olean`, or `.export` binaries are committed to Git.
- Independent third-party reproduction and peer review remain **PENDING**.
