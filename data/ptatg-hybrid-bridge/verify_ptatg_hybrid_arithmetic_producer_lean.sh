#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

TC="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
GC="/home/error/research-builds/grh-compact-72fead1"
N1="$TC/nanoda_bin"
N2="/home/error/.gemini/antigravity/scratch/ssz-v37-closure/formal/nanoda/target/release/nanoda_bin"
OUT_DIR="/home/error/.gemini/antigravity/scratch/ssz-hybrid-ptatg-v435/nanoda"
mkdir -p "$OUT_DIR"

export PATH="$TC:$PATH"
export LEAN_PATH=".:$GC/.lake/build/lib/lean:$(echo "$GC/.lake/packages"/*/.lake/build/lib/lean | tr ' ' :)"

MOD="PTATGHybridArithmeticProducer"
cat <<'EOF' > ptatg_hybrid_arithmetic_producer_names.txt
PTATGHybridArithmeticProducer.mertens_bound_of_hybrid
PTATGHybridArithmeticProducer.elemT_abs_bound_of_hybrid
PTATGHybridArithmeticProducer.a11_producer_of_hybrid
PTATGHybridArithmeticProducer.vaughan_core_pair_abs_bound_of_hybrid
PTATGHybridArithmeticProducer.vaughan_core_pair_producer_of_hybrid
EOF

echo "=== Toolchain ==="
lean --version

echo "=== Compile PTATGHybridArithmeticProducer with -DwarningAsError=true ==="
lean -DwarningAsError=true -o "${MOD}.olean" "${MOD}.lean" > "$OUT_DIR/hybrid_arithmetic_producer_compile_audit.txt" 2>&1
cat "$OUT_DIR/hybrid_arithmetic_producer_compile_audit.txt"

echo "=== leanchecker PTATGHybridArithmeticProducer ==="
leanchecker "${MOD}"
echo "LEANCHECKER_OK"

echo "=== leanexport PTATGHybridArithmeticProducer ==="
leanexport "${MOD}" -- $(cat ptatg_hybrid_arithmetic_producer_names.txt) > "$OUT_DIR/ptatg_hybrid_arithmetic_producer_proofs.export"
EX_SHA=$(sha256sum "$OUT_DIR/ptatg_hybrid_arithmetic_producer_proofs.export" | awk '{print $1}')
EX_SZ=$(ls -lh "$OUT_DIR/ptatg_hybrid_arithmetic_producer_proofs.export" | awk '{print $5}')
echo "EXPORT_SIZE=$EX_SZ EXPORT_SHA256=$EX_SHA"

python3 - <<PY
import json, os
json.dump({
    "export_file_path": os.path.abspath("$OUT_DIR/ptatg_hybrid_arithmetic_producer_proofs.export"),
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": open("ptatg_hybrid_arithmetic_producer_names.txt").read().split(),
    "pp_to_stdout": True,
}, open("$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_config.json", "w"), indent=2)
PY

echo "=== Dual Nanoda replay (PTATGHybridArithmeticProducer) ==="
"$N1" "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_config.json" > "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_1_out.txt"
"$N2" "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_config.json" > "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_2_out.txt"
diff -u "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_1_out.txt" "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_2_out.txt"
echo "PASS BOTH NANODA BINARIES"
cat "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_1_out.txt"

OUT1_SHA=$(sha256sum "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_1_out.txt" | awk '{print $1}')
OUT2_SHA=$(sha256sum "$OUT_DIR/ptatg_hybrid_arithmetic_producer_nanoda_2_out.txt" | awk '{print $1}')

python3 - <<PY
import json, datetime, hashlib
from pathlib import Path
audit_txt = Path("$OUT_DIR/hybrid_arithmetic_producer_compile_audit.txt").read_text()
names = open("ptatg_hybrid_arithmetic_producer_names.txt").read().split()
rep = {
    "schema_version": "1.0.0",
    "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
    "scope": "Exported arithmetic producer theorems + actual finite Vaughan back-transfer (Hybrid-dependent, NOT standalone)",
    "toolchain": "Lean 4.35.0",
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "module_count": 1,
    "modules": {"PTATGHybridArithmeticProducer.lean": hashlib.sha256(Path("PTATGHybridArithmeticProducer.lean").read_bytes()).hexdigest()},
    "theorem_count": len(names),
    "theorems": names,
    "transitive_audit": [l.strip() for l in audit_txt.splitlines() if "PRODUCER_AUDIT" in l],
    "leanchecker_status": "PASS",
    "status": "PASS_BOTH_NANODA_BINARIES",
    "proofs_sha256": "$EX_SHA",
    "nanoda_1_bin_sha256": hashlib.sha256(Path("$N1").read_bytes()).hexdigest(),
    "nanoda_2_bin_sha256": hashlib.sha256(Path("$N2").read_bytes()).hexdigest(),
    "nanoda_1_stdout_sha256": "$OUT1_SHA",
    "nanoda_2_stdout_sha256": "$OUT2_SHA",
    "nanoda_stdout_identical": "$OUT1_SHA" == "$OUT2_SHA",
}
Path("$OUT_DIR/PTATG_HYBRID_ARITHMETIC_PRODUCER_NANODA_REPORT.json").write_text(json.dumps(rep, indent=2) + "\n")
print("WROTE PTATG_HYBRID_ARITHMETIC_PRODUCER_NANODA_REPORT.json")
PY
