# Independent Reproduction Guide — `rh-hybrid-ptatg-v1.0`

This guide enables an independent reviewer to reproduce the Lean `v4.35.0` compilation, `leanchecker` replay, transitive constant/axiom audit, and Dual-Nanoda kernel verification of the **Hybrid–PTATG Bridge** (`PTATGHybridDirectClosure.lean` and `PTATGHybridArithmeticProducer.lean`) without relying on any author-specific local paths.

## 1. Measured Reference Environment

| Resource | Reference Measurement |
|---|---|
| CPU | `16` logical threads (`11th Gen Intel(R) Core(TM) i9-11900K @ 3.50GHz`, `x86_64`) |
| OS / Kernel | Linux `7.3.7` (`x86_64`) |
| System RAM | `62 GiB` total (`~24 GiB` recommended for `grh-compact`; `~5.0 GiB` RSS per `nanoda_bin` replay) |
| Disk Space | Allow `>= 25 GiB` free for `grh-compact` + Mathlib build cache + `~11 GiB` if retaining all `.export` files |
| Lean Toolchain | `leanprover/lean4:v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) |
| Mathlib4 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| External Engine | `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/`) |
| Measured Wall Time | `grh-compact` build: ~1–2 hours on 12 cores (per upstream README); `PTATGPerronClosure` Dual-Nanoda (`419 MiB` export): < 1 min; `PTATGHybridDirectClosure` Dual-Nanoda (`4.9 GiB` export): ~50 min sequential (2 binaries); `PTATGHybridArithmeticProducer` Dual-Nanoda: ~50 min sequential (see `VERIFICATION_RECEIPTS.json`) |

## 2. Clone Pinned Sources

Use a clean working directory `$WORKDIR`:

```bash
export WORKDIR="$PWD/rh-hybrid-ptatg-repro"
mkdir -p "$WORKDIR/build" "$WORKDIR/nanoda"

# 1. External dependency grh-compact
git clone https://github.com/lsernau/grh-lean.git "$WORKDIR/grh-lean"
git -C "$WORKDIR/grh-lean" checkout 72fead102f663d5c7a407964a13dc0cf9d977207

# 2. Pinned Casu–Casu repositories
git clone https://github.com/error-wtf/beweise.git "$WORKDIR/beweise"
git -C "$WORKDIR/beweise" checkout rh-hybrid-ptatg-v1.0

git clone https://github.com/error-wtf/ssz-research-portal.git "$WORKDIR/ssz-research-portal"
git -C "$WORKDIR/ssz-research-portal" checkout rh-hybrid-ptatg-v1.0
```

Verify the release-freeze manifest checksums first:

```bash
(cd "$WORKDIR/beweise/docs/release-freeze-v1.0" && sha256sum -c SHA256SUMS)
```

Verify the base freeze tag commits match `FREEZE_MANIFEST.json`:

```bash
git -C "$WORKDIR/beweise" rev-parse rh-hybrid-ptatg-v1.0-base
# Expected: 6cdb37e637b0aa0553bd5ee9ce0ee2f0753de940

git -C "$WORKDIR/ssz-research-portal" rev-parse rh-hybrid-ptatg-v1.0-base
# Expected: bacd2dbe3912fbc63c5f46fc7a7e0e1195e600f6
```

## 3. Build `grh-compact` (Lean `v4.35.0`)

```bash
GC="$WORKDIR/grh-lean/grh-compact"
(cd "$GC" && lake exe cache get && lake build)
```

Expected toolchain output (`lean --version`):
`Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`

Do **not** mix `.olean` artifacts from `v4.35.0-rc4` or any other Lean version into this build.

## 4. Stage All Lean Sources into `$WORKDIR/build`

Copy the exact pinned Lean modules (all compiled cleanly on Lean `v4.35.0`) into `$WORKDIR/build`:

- From `$WORKDIR/beweise/docs/rh-green-v11-b4/hybrid/`: `HybridAdapter18480.lean` (1 module)
- From `$WORKDIR/beweise/forschung/abdeckung/dossiers/beweisversuche/RH_A11/`: the 12 modules in the transitive import closure (`ElementaryMellinKernel`, `LandauLaplace`, `LandauTaylorDirect`, `FiniteTaylorContinuation`, `ZetaPoleFactor`, `ZetaRealNonvanishing`, `EtaHolomorphicExtension`, `ElemMellinDirichlet`, `ElemLaplaceIdentity`, `ElemLaplaceSwap`, `A11DirectClosure`, `ElemArithmeticReduction`)
- From `$WORKDIR/beweise/docs/ptatg-bridge/`: the 6 modules (`PTATGLiouvilleParityTensor`, `PTATGCoupledPairAndPlateaus`, `PTATGKernelAndHybridBridge`, `PTATGLittlewoodPerron`, `PTATGPerronAndZetaLog`, `PTATGPerronClosure`)
- From `$WORKDIR/beweise/docs/ptatg-hybrid-bridge/`: `PTATGHybridDirectClosure.lean` and `PTATGHybridArithmeticProducer.lean` (each forming a 20-module local closure with the 19 modules above)

Compile the 19 prerequisite modules in topological import order using the `v4.35.0` binary and `LEAN_PATH`:

```bash
TC="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
export PATH="$TC:$PATH"
export LEAN_PATH="$WORKDIR/build:$GC/.lake/build/lib/lean:$(echo "$GC/.lake/packages"/*/.lake/build/lib/lean | tr ' ' :)"

for mod in \
  PTATGLiouvilleParityTensor PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge \
  PTATGLittlewoodPerron PTATGPerronAndZetaLog PTATGPerronClosure \
  ElementaryMellinKernel LandauLaplace LandauTaylorDirect \
  FiniteTaylorContinuation ZetaPoleFactor ZetaRealNonvanishing EtaHolomorphicExtension \
  ElemMellinDirichlet ElemLaplaceIdentity ElemLaplaceSwap \
  A11DirectClosure ElemArithmeticReduction \
  HybridAdapter18480; do
  lean -o "$WORKDIR/build/${mod}.olean" "$WORKDIR/build/${mod}.lean"
done
```

## 5. Verify `PTATGHybridDirectClosure` (Zero-Parameter Theorem)

```bash
lean -DwarningAsError=true \
  -o "$WORKDIR/build/PTATGHybridDirectClosure.olean" \
  "$WORKDIR/build/PTATGHybridDirectClosure.lean"
leanchecker PTATGHybridDirectClosure

echo "PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis" > "$WORKDIR/names_direct.txt"
leanexport PTATGHybridDirectClosure -- $(cat "$WORKDIR/names_direct.txt") \
  > "$WORKDIR/nanoda/ptatg_hybrid_direct_closure_proofs.export"
```

Expected audit line from `lean`:
`HYBRID_PTATG_AUDIT axioms=[propext, Classical.choice, Quot.sound] extra=[] visited=208162 forbiddenHits=[] BAD=0`

Expected export SHA-256 (`4.9 GiB`, `5,189,918,425` bytes):
`f6929dec7e3438f63546f1074e478765024c9845946df01ba24ea0a0bfaa0171`

*(Note: exact `.export` bytes can differ if re-exported with a different `leanexport` binary or build metadata; semantic equivalence is verified by running `nanoda_bin` against the exported file.)*

## 6. Run Dual-Nanoda Replay

Configure `nanoda_config.json`:

```json
{
  "export_file_path": "/ABS/PATH/TO/ptatg_hybrid_direct_closure_proofs.export",
  "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["PTATGHybridDirectClosure.hybrid_ptatg_riemannHypothesis"],
  "pp_to_stdout": true
}
```

Run both pinned Nanoda binaries (SHA-256 hashes in `DEPENDENCY_LOCK.json`) and confirm byte-identical stdout:

```bash
"$NANODA_1" nanoda_config.json > "$WORKDIR/nanoda/out_1.txt"
"$NANODA_2" nanoda_config.json > "$WORKDIR/nanoda/out_2.txt"
diff -u "$WORKDIR/nanoda/out_1.txt" "$WORKDIR/nanoda/out_2.txt"
```

Reference stdout SHA-256:
`265f30f01d9b59433867bc66c502e6535417f5d0ee395efd80afb772c5b8fc30`

## 7. Verify `PTATGHybridArithmeticProducer` (5 Exported Producer Theorems)

Repeat steps 5–6 with `PTATGHybridArithmeticProducer` and all 5 exported declarations:
- `PTATGHybridArithmeticProducer.mertens_bound_of_hybrid`
- `PTATGHybridArithmeticProducer.elemT_abs_bound_of_hybrid`
- `PTATGHybridArithmeticProducer.a11_producer_of_hybrid`
- `PTATGHybridArithmeticProducer.vaughan_core_pair_abs_bound_of_hybrid`
- `PTATGHybridArithmeticProducer.vaughan_core_pair_producer_of_hybrid`

Expected audit line:
`PRODUCER_AUDIT visited=208144 forbiddenHits=[] BAD=0`

See `VERIFICATION_RECEIPTS.json` for exact recorded hashes and replay status.

## 8. Verify `PTATGPerronClosure` (7 Standalone Analytic Closure Theorems)

Repeat steps 5–6 for `PTATGPerronClosure` using `docs/ptatg-bridge/ptatg_perron_closure_names.txt`.
Reference export SHA-256 (`419 MiB`):
`b483e26213bedf72055251cc58057b5722a7e36e4695bc012472ffd3a002cf75`
Reference Dual-Nanoda stdout SHA-256:
`2808a48f6320bfcbc4d3f9a771acaddbff96b0093f36696879e511db3d81aebb`

## 9. Scope Reminder

Passing this reproduction confirms kernel acceptance of the Hybrid–PTATG Bridge relative to `grh-compact@72fead1` and Lean `v4.35.0` / Mathlib `56a00585`. It does **not** run `leanchecker` on the original `HybridB4.hybrid_riemannHypothesis` artifact separately, does **not** prove the standalone Casu–Casu producer (`hprod`), and does **not** substitute for independent academic peer review.
