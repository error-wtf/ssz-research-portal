# Provenance & Authorship — Release Freeze `rh-hybrid-ptatg-v1.0`

## Human Research Authors

- **Carmen Casu**
- **Lino Philipp Casu**

Carmen Casu and Lino Philipp Casu are the sole human authors of the Casu–Casu Prime Torus Arithmetic Tensor Geometry (PTATG) framework, the `A11-DIRECT` elementary window formulation, the research programme connecting the verified `grh-compact` specialization to the Littlewood–Perron / finite Abel / PTATG pipeline, and all scientific integrity and release-freeze decisions.

## Role of AI Assistance

AI coding and writing tools assisted under human direction with:
- Drafting and editing documentation, manuscript prose, and portal HTML/CSS/JS;
- Formalizing Lean `v4.35.0` proofs in `PTATGPerronClosure.lean`, `PTATGHybridDirectClosure.lean`, and `PTATGHybridArithmeticProducer.lean`, plus verification scripts and dependency audits;
- Executing automated builds, proof-checker runs, SHA-256 inventory scripts, and browser checks.

AI tools hold **no authorship claim** and no independent mathematical authority. All mathematical statements are evaluated strictly by their machine-checked Lean terms, explicit assumptions, and independent checker receipts.

## External Mathematical and Formal Dependencies

This release **explicitly attributes and does not claim** the following external work:

1. **`lsernau/grh-lean` (`grh-compact/`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`)**
   - Compact Lean 4 rewriting (copyright 2026 Anthropic, PBC, Apache License 2.0) of Levent Alpöge's Lean proof of the Generalized Riemann Hypothesis for Dirichlet $L$-functions (573 `Lib` + 219 `New` Lean files).
   - Provides the arithmetic spine (`Parameters`, `primeError`, `eventually_primeError_le_rpow`, `entireL_ne_zero_of_primeError_le`, and the functional-equation bridge) imported via `HybridAdapter18480.lean`.
   - **Critical independence note:** Track A (`HybridB4.hybrid_riemannHypothesis`) and Track B (`PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis` and `PTATGHybridArithmeticProducer`) **depend transitively on `grh-compact@72fead1`**. They are **not** independent proofs of the Riemann Hypothesis.
2. **Lean 4 (`v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Apache-2.0)** and **Mathlib4 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0)**, plus pinned Mathlib dependencies (`batteries`, `aesop`, `Qq`, `ProofWidgets4`, `import-graph`, `LeanSearchClient`, `plausible` under Apache-2.0; `lean4-cli` under MIT).
3. **Nanoda proof-checker binaries (`nanoda_bin`)**: Two distinct compiled binaries pinned by SHA-256 in `DEPENDENCY_LOCK.json` and `VERIFICATION_RECEIPTS.json`.

## Separation of the Three Tracks

| Track | Primary Artifact | External `grh-compact` Dependency | Verification Status |
|---|---|---|---|
| **A. Original Hybrid RH** | `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` | Yes (`New.Main`) | Compiled (`v4.35.0`); transitive audit `visited=207,729, BAD=0`; external `leanchecker` NOT RUN |
| **B. Hybrid–PTATG Bridge** | `PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis : RiemannHypothesis` + `PTATGHybridArithmeticProducer` (5 theorems) | Yes (`HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re`, NOT `New.grh` / `HybridB4.hybrid_riemannHypothesis`) | `DirectClosure`: `leanchecker PASS` + Dual-Nanoda `PASS_BOTH_NANODA_BINARIES` (`visited=208,162, BAD=0`). `ArithmeticProducer`: see `VERIFICATION_RECEIPTS.json` |
| **C. Standalone Casu–Casu PTATG** | `B1–B14 × PTATG I–XXXVIII × A11-DIRECT` (`PTATGStandaloneRiemannHypothesis.lean`) | **None (`0` Hybrid imports)** | **STRICTLY OPEN** — awaits unconditional proof of $S_X \le C'_\varepsilon X^{-1/2+\varepsilon}$ (`hprod`) |

## Licensing Boundaries

- `error-wtf/beweise` repository contents (original Casu–Casu files): **Anti-Capitalist Software License v1.4** (`LICENSE` at repository root).
- `lsernau/grh-lean` (`grh-compact/`), Lean 4, Mathlib4, `batteries`, `aesop`, `Qq`, `ProofWidgets4`, `import-graph`, `LeanSearchClient`, `plausible`: **Apache License 2.0**.
- `lean4-cli` (`Cli`): **MIT License**.
- No `.export`, `.olean`, or private source PDF files are redistributed in Git; cryptographic hashes for the preserved local `.export` files are recorded in `FREEZE_MANIFEST.json` and `VERIFICATION_RECEIPTS.json`.

## Integrity Guarantees

- **Immutable base freeze tags:** `rh-hybrid-ptatg-v1.0-base` points strictly to `error-wtf/beweise@6cdb37e637b0aa0553bd5ee9ce0ee2f0753de940` and `error-wtf/ssz-research-portal@bacd2dbe3912fbc63c5f46fc7a7e0e1195e600f6`.
- **No history rewrites and no overwritten tags.**
- **No personal filesystem paths, credentials, tokens, or private conversation excerpts** appear in any release-freeze artifact.
- **No self-referential checksums:** `SHA256SUMS` covers all sibling release-freeze files and explicitly excludes itself.
- **Independent peer review:** **PENDING** (no third-party academic refereeing or external replication has occurred).
