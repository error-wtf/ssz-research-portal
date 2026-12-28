# Complete Reproduction Commands

All commands run from `/home/error/.gemini/antigravity/scratch/ssz-grand-audit` (no `cd` required — pass working directory or absolute paths). Zero private PDFs are accessed or redistributed.

## 1. Environment Versions
- **Python (system):** `python3` (`numpy 2.4.6`, `scipy 1.17.1`, `mpmath 1.4.1`, `sympy 1.14.0`, `pandas 2.3.3`, `matplotlib 3.10.9+dfsg1`, `pytest 9.1.1`)
- **Lean (own modules):** `/home/error/.elan/bin` → `leanprover/lean4:v4.35.0-rc4` (Mathlib `2da3ab0a20dc0c66f56a557e37df39f7d36cb953`)
- **Lean (hybrid `grh-compact-72fead1`):** `leanprover/lean4:v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- **`leanchecker`:** `/home/error/.elan/bin/leanchecker` (`nanoda` not installed on this host)

## 2. Phase 1 — Repository Inventory & Lineage
```bash
python3 /home/error/.gemini/antigravity/scratch/ssz-grand-audit/pipeline/build_phase1_artifacts.py
```

## 3. Phase 2 & Phase 3 — Forensics, Corruption Audit & Historical Replay
Scripts reside in `/home/error/.gemini/antigravity/scratch/ssz-grand-audit/forensics/` and read `/mnt/Volume/github/Segmented-Spacetime-Mass-Projection-Unified-Results` (601 commits, full history) and `/mnt/Volume/ssz-audit-clones/Segmented-Spacetime-Mass-Projection-Unified-Results` (`a1a7545`) strictly read-only.

```bash
# Inspect exact commit 37075636 operator-precedence bug
git -C /mnt/Volume/github/Segmented-Spacetime-Mass-Projection-Unified-Results show 37075636f3309cc53395022db6e70535935bd46b:scripts/data_generators/fix_scientific_errors.py | sed -n '65,85p'
# Check exact row/cell diffs & regression tests
ls -la /home/error/.gemini/antigravity/scratch/ssz-grand-audit/artifacts/{CORRUPTED_ROWS.csv,RESTORATION_DIFF.csv,AFFECTED_ARTIFACTS.json,REGRESSION_TEST_REPORT.json,GEOM_HINT_REPRODUCTION.csv,CONSTANT_PROVENANCE_LEDGER.json,TARGET_LEAKAGE_AUDIT.json,HISTORICAL_RESULT_REPLAY.json,CORRECTED_RESULT_REPLAY.json}
```

## 4. Phase 4–9 — Immutable Manifest & Anti-Circular Blind Comparison
```bash
# 1) Build immutable raw manifest & strictly target-free inputs / separate targets
python3 /home/error/.gemini/antigravity/scratch/ssz-grand-audit/observations/build_manifest.py

# 2) Run Phase 10 independent V32-V36 verification (SymPy + mpmath dps=40/60/80 + RK4 + SciPy)
python3 /home/error/.gemini/antigravity/scratch/ssz-grand-audit/theory/verify_v32_v36.py

# 3) Run isolated OS-subprocess Producer-Validator suite + 10 anti-circularity tests
python3 /home/error/.gemini/antigravity/scratch/ssz-grand-audit/pipeline/run_anti_circularity_suite.py \
  --v34-b-ph-over-mu 4.876964976475622 \
  --v34-ode-source "theory/V32_V36_VERIFICATION.json:dps80_x8_m50"
```

## 5. Phase 12 — Lean Strict Replay
```bash
# Standalone strict compilation + leanchecker (example)
PATH="/home/error/.elan/bin:$PATH" lean -DwarningAsError=true /home/error/physics/clones/SSZ_FULL_CLOSURE/formal/ClosureEvidence.lean
# Hybrid 55e7c15 live replay in grh-compact-72fead1
PATH="/home/error/.elan/bin:$PATH" lake env lean --tstack=400000 -DwarningAsError=true <HybridAdapter18480.lean>
# Full logs & per-module results:
cat /home/error/.gemini/antigravity/scratch/ssz-grand-audit/lean/KERNEL_REPLAY_REPORT.json
```

## 6. Phase 14–16 — Portal Tests, Integrity Gates & Mutation Tests
Run inside the clean portal checkout/worktree (NEVER the dirty checkout):
```bash
python3 scripts/test_scientific_integrity.py
python3 scripts/test_grand_audit_gate.py
python3 -m unittest discover -s scripts -p 'test_*.py'
```
