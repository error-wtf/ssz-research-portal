#!/usr/bin/env bash
set -euo pipefail

# Deterministic Lean 4.35.0-rc4 + leanchecker + leanexport + Dual-Nanoda verifier
# for SSZ V56-V60 + V61-V70 + PTATG IX-X (36 formal modules). Zero sorry, zero custom axioms.
# Human Research Authors: Carmen Casu & Lino Philipp Casu.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

PKG="${HOME}/math-verify/.lake/packages"
TC="${HOME}/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin"
N1="$TC/nanoda_bin"
N2="${HOME}/.gemini/antigravity/scratch/ssz-v37-closure/formal/nanoda/target/release/nanoda_bin"
NANODA_DIR="$(dirname "$SCRIPT_DIR")/nanoda"
mkdir -p "$NANODA_DIR"

export PATH="$TC:$PATH"
export LEAN_PATH=".:$(echo "$PKG"/*/.lake/build/lib/lean | tr ' ' :)"

# Strict topological order: dependencies before importers (36 modules total).
MODS=(
  V56CovariantSegmentationAction
  V56CausalCharacteristics
  V56ConstraintPropagation
  V57RelationalTwoBody
  V57MassRatioClosure
  V57InvariantObservables
  V58UniversalSegmentationScale
  V58TetrahedralGeometry
  V58ScalingClassification
  V58V67HarmonicDispersion
  V59ForwardModelIntegrity
  V59BlindPredictionProtocol
  V59ObservableIdentifiability
  V60ArithmeticPointwiseControl
  V60DirectedMoebiusCorrelation
  V60PrimeTorusProducer
  V61V70RelationalArchitecture
  V61TraversalNullSelection
  PTATGWeightedCorrelationKernel
  PTATGScaleEnergyIdentity
  PTATGDiagonalEulerProduct
  PTATGOffDiagonalProducer
  PTATGDyadicScaleEnergy
  PTATGLiouvilleConvolution
  PTATGFullConvolutionTransfer
  PTATGMellinHolomorphy
  PTATGStandaloneClosure
  PTATGPrimitiveCorrelation
  PTATGCoprimeEulerFactor
  PTATGWeightedPlancherel
  PTATGUniformTruncation
  PTATGMultiscaleRecursion
  PTATGOffDiagonalClosure
  PTATGFinalMellinTransfer
  PTATGStandaloneRiemannHypothesis
  V56V60ConsolidatedClosure
)

echo "=== Toolchain ==="
lean --version
sha256sum "$N1" "$N2" "$(which leanexport)" "$(which leanchecker)" | sed "s|^$HOME/|\${HOME}/|" > "$NANODA_DIR/TOOLCHAIN_SHA256SUMS"

echo "=== Static anti-sorry / anti-axiom scan (${#MODS[@]} modules, comments stripped) ==="
python3 - <<PY
import re
from pathlib import Path
mods = """${MODS[*]}""".split()
pat = re.compile(r"\b(sorry|admit|axiom)\b")
for m in mods:
    p = Path(f"{m}.lean")
    assert p.is_file(), f"MISSING {p}"
    txt = p.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ (including doc comments /-! ... -/) and line comments -- ...
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    stripped = re.sub(r"--.*", "", stripped)
    hits = pat.findall(stripped)
    assert not hits, f"FORBIDDEN token {hits} in code of {p}"
print(f"STATIC_SCAN_OK (0 sorry, 0 admit, 0 axiom in code across {len(mods)} modules)")
PY

echo "=== Generating v56_v60_names.txt ==="
python3 - <<PY
import re
from pathlib import Path
mods = """${MODS[*]}""".split()
names = []
for m in mods:
    txt = Path(f"{m}.lean").read_text()
    ns = None
    for line in txt.splitlines():
        mns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)\s*$', line)
        if mns:
            ns = mns.group(1)
            continue
        if re.match(r'^end\s+', line):
            ns = None
            continue
        mth = re.match(r'^(?:theorem|lemma)\s+([A-Za-z0-9_]+)', line)
        if mth:
            full = f"{ns}.{mth.group(1)}" if ns else mth.group(1)
            names.append(full)
assert len(names) == len(set(names)), f"Duplicate theorem names! {len(names)} vs {len(set(names))}"
Path("v56_v60_names.txt").write_text("\n".join(names) + "\n")
print(f"GENERATED v56_v60_names.txt ({len(names)} unique theorems across {len(mods)} modules)")
PY

echo "=== Compiling & leanchecker (sequential, RAM-safe) ==="
for m in "${MODS[@]}"; do
  echo "  -> $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
done

echo "=== leanexport ==="
leanexport V56V60ConsolidatedClosure -- $(cat v56_v60_names.txt) > "$NANODA_DIR/v56_v60_proofs.export"
EX_SHA=$(sha256sum "$NANODA_DIR/v56_v60_proofs.export" | awk '{print $1}')
echo "EXPORT_SHA256=$EX_SHA"

python3 - <<PY
import json, os
json.dump({
    "export_file_path": os.path.abspath("$NANODA_DIR/v56_v60_proofs.export"),
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": open("v56_v60_names.txt").read().split(),
    "pp_to_stdout": True,
}, open("$NANODA_DIR/v56_v60_nanoda_config.json", "w"), indent=2)
PY

echo "=== Dual Nanoda replay ==="
"$N1" "$NANODA_DIR/v56_v60_nanoda_config.json" > "$NANODA_DIR/nanoda_1_out.txt"
"$N2" "$NANODA_DIR/v56_v60_nanoda_config.json" > "$NANODA_DIR/nanoda_2_out.txt"

grep -E '^(theorem|lemma) ' "$NANODA_DIR/nanoda_1_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$NANODA_DIR/returned_1.txt"
grep -E '^(theorem|lemma) ' "$NANODA_DIR/nanoda_2_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$NANODA_DIR/returned_2.txt"
diff -u <(sort v56_v60_names.txt) "$NANODA_DIR/returned_1.txt"
diff -u <(sort v56_v60_names.txt) "$NANODA_DIR/returned_2.txt"
diff -u "$NANODA_DIR/nanoda_1_out.txt" "$NANODA_DIR/nanoda_2_out.txt"
echo "PASS BOTH NANODA BINARIES"

OUT1_SHA=$(sha256sum "$NANODA_DIR/nanoda_1_out.txt" | awk '{print $1}')
OUT2_SHA=$(sha256sum "$NANODA_DIR/nanoda_2_out.txt" | awk '{print $1}')

python3 - <<PY
import json, datetime, hashlib
from pathlib import Path
names = open("v56_v60_names.txt").read().split()
n1_sha = hashlib.sha256(Path("$N1").read_bytes()).hexdigest()
n2_sha = hashlib.sha256(Path("$N2").read_bytes()).hexdigest()
mod_hashes = {f"{m}.lean": hashlib.sha256(Path(f"{m}.lean").read_bytes()).hexdigest() for m in """${MODS[*]}""".split()}
rep = {
    "schema_version": "1.0.0",
    "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
    "toolchain": "Lean 4.35.0-rc4",
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "module_count": len(mod_hashes),
    "modules": mod_hashes,
    "theorem_count": len(names),
    "theorems": names,
    "status": "PASS_BOTH_NANODA_BINARIES",
    "proofs_sha256": "$EX_SHA",
    "nanoda_1_bin_sha256": n1_sha,
    "nanoda_2_bin_sha256": n2_sha,
    "nanoda_1_stdout_sha256": "$OUT1_SHA",
    "nanoda_2_stdout_sha256": "$OUT2_SHA",
    "nanoda_stdout_identical": "$OUT1_SHA" == "$OUT2_SHA",
}
Path("$NANODA_DIR/V56_V60_NANODA_REPORT.json").write_text(json.dumps(rep, indent=2) + "\n")
print(f"WROTE V56_V60_NANODA_REPORT.json ({len(mod_hashes)} modules, {len(names)} theorems, identical={rep['nanoda_stdout_identical']})")
PY
