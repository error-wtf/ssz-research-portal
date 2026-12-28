# PTATGHybridDirectClosure — Zero-Parameter Hybrid → Littlewood–Perron → PTATG → A11-DIRECT RH Bridge

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**Toolchain:** Lean `v4.35.0` (matching pinned `grh-compact@72fead1`; zero `.olean` mixing with `v4.35.0-rc4`).

> **Provenance Warning:** This is **NOT** an independent proof of the Riemann Hypothesis. It connects the external zero-free half-plane `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` (from `docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean` / `lsernau/grh-lean@72fead1`) through our unconditional analytic closure (`docs/ptatg-bridge/PTATGPerronClosure.lean`, **7/7 Dual-Nanoda PASS**) and finite Abel summation straight into `RH.A11.Closure.riemannHypothesis_of_elem_producer`.

## Central Formal Theorem
```lean
PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis : RiemannHypothesis
```

- **Eliminated hypotheses:** `hEM`, `hlog`, `hcontour`, `h_littlewood`, `h_a11`, `helemT`, `RH_target`.
- **Compile (`-DwarningAsError=true`):** `PASS`
- **Leanchecker:** `PASS`
- **Transitive axiom & constant audit (`hybrid_direct_compile_audit.txt`):**
  `HYBRID_PTATG_AUDIT axioms=[propext, Classical.choice, Quot.sound] extra=[] visited=208162 forbiddenHits=[] BAD=0`
  (zero occurrences of `HybridB4.hybrid_riemannHypothesis`, `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, or `Challenge`).
- **Dual-Nanoda replay (`4.9 GiB` export, SHA-256 `f6929dec7e3438f63546f1074e478765024c9845946df01ba24ea0a0bfaa0171`):** **`PASS_BOTH_NANODA_BINARIES`** (`nanoda_stdout_identical: true`, stdout SHA-256 `265f30f01d9b59433867bc66c502e6535417f5d0ee395efd80afb772c5b8fc30`; see `PTATG_HYBRID_DIRECT_CLOSURE_NANODA_REPORT.json`). No `.export`/`.olean`/`.pdf` files are uploaded to git.

## Exported Arithmetic Producer (`PTATGHybridArithmeticProducer.lean`)
Five theorems extracted with actual finite Vaughan back-transfer over `Finset` (**zero `hsplit` hypothesis**; Hybrid-dependent, NOT standalone):
- `mertens_bound_of_hybrid`
- `elemT_abs_bound_of_hybrid`
- `a11_producer_of_hybrid`
- `vaughan_core_pair_abs_bound_of_hybrid`
- `vaughan_core_pair_producer_of_hybrid`

- **Compile (`-DwarningAsError=true`) & `leanchecker`:** `PASS`
- **Transitive audit (`hybrid_arithmetic_producer_compile_audit.txt`):** `PRODUCER_AUDIT visited=208144 forbiddenHits=[] BAD=0` (excludes `HybridB4.hybrid_riemannHypothesis`, `PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis`, `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, `Challenge`).
- **Dual-Nanoda replay (`4.9 GiB` export, SHA-256 `411cc4407e84315a788059b62f7921cbc26fb64d3fb5c37af785c287809303e6`):** **`PASS_BOTH_NANODA_BINARIES`** (`nanoda_stdout_identical: true`, stdout SHA-256 `deece33143c53ef4dd4155d2ea248610fde8c54081a216a23ebdf2655b503fe7`; see `PTATG_HYBRID_ARITHMETIC_PRODUCER_NANODA_REPORT.json`).

