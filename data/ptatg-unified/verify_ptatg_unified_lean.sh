#!/usr/bin/env bash
set -euo pipefail

# Deterministic Lean 4.35.0-rc4 + leanchecker + leanexport + Dual-Nanoda verifier
# for Unified PTATG x B1-B14 x A11-DIRECT closure suite (10 formal modules).
# Zero sorry, zero custom axioms. Human Research Authors: Carmen Casu & Lino Philipp Casu.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

PKG="/home/error/math-verify/.lake/packages"
TC="/home/error/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin"
N1="$TC/nanoda_bin"
N2="/home/error/.gemini/antigravity/scratch/ssz-v37-closure/formal/nanoda/target/release/nanoda_bin"
NANODA_DIR="$(dirname "$(dirname "$SCRIPT_DIR")")/nanoda"
mkdir -p "$NANODA_DIR"

export PATH="$TC:$PATH"
export LEAN_PATH=".:$(echo "$PKG"/*/.lake/build/lib/lean | tr ' ' :)"

MODS=(
  PTATGArithmeticMeasures
  PTATGExactVolterraConvolution
  PTATGMertensConvolution
  PTATGAllOrderRegularity
  PTATGExplicitBoundaryBound
  PTATGUnconditionalSigmaOne
  PTATGSourceNonvanishing
  PTATGQuantitativeZeroObstruction
  PTATGUnconditionalArithmeticProducer
  PTATGStandaloneRiemannHypothesis
)

echo "=== Toolchain ==="
lean --version

echo "=== Static anti-sorry / anti-axiom scan ==="
python3 - <<PY
import re
from pathlib import Path
for m in """${MODS[*]}""".split():
    txt = Path(f"{m}.lean").read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    stripped = re.sub(r"--.*", "", stripped)
    hits = re.findall(r"\b(sorry|admit|axiom)\b", stripped)
    assert not hits, f"FORBIDDEN token {hits} in {m}"
print(f"STATIC_SCAN_OK (0 sorry, 0 admit, 0 axiom across ${#MODS[@]} modules)")
PY

echo "=== Generating ptatg_unified_names.txt ==="
python3 - <<PY
import re
from pathlib import Path
names = []
for m in """${MODS[*]}""".split():
    ns = None
    for line in Path(f"{m}.lean").read_text().splitlines():
        mns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)\s*$', line)
        if mns: ns = mns.group(1); continue
        if re.match(r'^end\s+', line): ns = None; continue
        mth = re.match(r'^(?:theorem|lemma)\s+([A-Za-z0-9_]+)', line)
        if mth:
            names.append(f"{ns}.{mth.group(1)}" if ns else mth.group(1))
assert len(names) == len(set(names)), f"Duplicate names: {names}"
Path("ptatg_unified_names.txt").write_text("\n".join(names) + "\n")
print(f"GENERATED ptatg_unified_names.txt ({len(names)} unique theorems)")
PY

echo "=== Compiling & leanchecker (sequential, RAM-safe) ==="
for m in "${MODS[@]}"; do
  echo "  -> $m"
  lean -DwarningAsError=true -o "${m}.olean" "${m}.lean"
  leanchecker "${m}"
done

echo "=== leanexport ==="
leanexport PTATGStandaloneRiemannHypothesis -- $(cat ptatg_unified_names.txt) > "$NANODA_DIR/ptatg_unified_proofs.export"
EX_SHA=$(sha256sum "$NANODA_DIR/ptatg_unified_proofs.export" | awk '{print $1}')
echo "EXPORT_SHA256=$EX_SHA"

python3 - <<PY
import json, os
json.dump({
    "export_file_path": os.path.abspath("$NANODA_DIR/ptatg_unified_proofs.export"),
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": open("ptatg_unified_names.txt").read().split(),
    "pp_to_stdout": True,
}, open("$NANODA_DIR/ptatg_unified_nanoda_config.json", "w"), indent=2)
PY

echo "=== Dual Nanoda replay ==="
"$N1" "$NANODA_DIR/ptatg_unified_nanoda_config.json" > "$NANODA_DIR/ptatg_unified_nanoda_1_out.txt"
"$N2" "$NANODA_DIR/ptatg_unified_nanoda_config.json" > "$NANODA_DIR/ptatg_unified_nanoda_2_out.txt"

grep -E '^(theorem|lemma) ' "$NANODA_DIR/ptatg_unified_nanoda_1_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$NANODA_DIR/ptatg_unified_returned_1.txt"
grep -E '^(theorem|lemma) ' "$NANODA_DIR/ptatg_unified_nanoda_2_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$NANODA_DIR/ptatg_unified_returned_2.txt"
diff -u <(sort ptatg_unified_names.txt) "$NANODA_DIR/ptatg_unified_returned_1.txt"
diff -u <(sort ptatg_unified_names.txt) "$NANODA_DIR/ptatg_unified_returned_2.txt"
diff -u "$NANODA_DIR/ptatg_unified_nanoda_1_out.txt" "$NANODA_DIR/ptatg_unified_nanoda_2_out.txt"
echo "PASS BOTH NANODA BINARIES"

OUT1_SHA=$(sha256sum "$NANODA_DIR/ptatg_unified_nanoda_1_out.txt" | awk '{print $1}')
OUT2_SHA=$(sha256sum "$NANODA_DIR/ptatg_unified_nanoda_2_out.txt" | awk '{print $1}')

python3 - <<PY
import json, datetime, hashlib
from pathlib import Path
names = open("ptatg_unified_names.txt").read().split()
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
    "nanoda_1_bin_sha256": hashlib.sha256(Path("$N1").read_bytes()).hexdigest(),
    "nanoda_2_bin_sha256": hashlib.sha256(Path("$N2").read_bytes()).hexdigest(),
    "nanoda_1_stdout_sha256": "$OUT1_SHA",
    "nanoda_2_stdout_sha256": "$OUT2_SHA",
    "nanoda_stdout_identical": "$OUT1_SHA" == "$OUT2_SHA",
}
Path("$NANODA_DIR/PTATG_UNIFIED_NANODA_REPORT.json").write_text(json.dumps(rep, indent=2) + "\n")
print(f"WROTE PTATG_UNIFIED_NANODA_REPORT.json ({len(mod_hashes)} modules, {len(names)} theorems, identical={rep['nanoda_stdout_identical']})")
PY
