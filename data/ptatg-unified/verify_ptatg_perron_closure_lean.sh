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

MOD="PTATGPerronClosure"

echo "=== Toolchain ==="
lean --version

echo "=== Static anti-sorry / anti-axiom scan ==="
python3 - <<PY
import re
from pathlib import Path
for fn in ["PTATGPerronClosure.lean", "PTATGHybridDirectClosure.lean"]:
    txt = Path(fn).read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    stripped = re.sub(r"--.*", "", stripped)
    hits = re.findall(r"\b(sorry|admit|axiom)\b", stripped)
    assert not hits, f"FORBIDDEN token {hits} in {fn}"
print("STATIC_SCAN_OK (0 sorry, 0 admit, 0 axiom)")
PY

cat <<'EOF' > ptatg_perron_closure_names.txt
PTATGPerronClosure.integral_boundary_rect_inv_eq
PTATGPerronClosure.integral_boundary_rect_exp_div_eq
PTATGPerronClosure.truncated_perron_kernel_bound
PTATGPerronClosure.riemannZeta_EM_bound
PTATGPerronClosure.littlewood_inv_zeta_global
PTATGPerronClosure.LSeries_moebius_eq_invZetaCont
PTATGPerronClosure.mertens_bound_of_zero_free
EOF

echo "=== Compile PTATGPerronClosure with -DwarningAsError=true ==="
lean -DwarningAsError=true -o "${MOD}.olean" "${MOD}.lean"
echo "COMPILE_OK"

echo "=== leanchecker PTATGPerronClosure ==="
leanchecker "${MOD}"
echo "LEANCHECKER_OK"

echo "=== leanexport PTATGPerronClosure ==="
leanexport "${MOD}" -- $(cat ptatg_perron_closure_names.txt) > "$OUT_DIR/ptatg_perron_closure_proofs.export"
EX_SHA=$(sha256sum "$OUT_DIR/ptatg_perron_closure_proofs.export" | awk '{print $1}')
echo "EXPORT_SHA256=$EX_SHA"

python3 - <<PY
import json, os
json.dump({
    "export_file_path": os.path.abspath("$OUT_DIR/ptatg_perron_closure_proofs.export"),
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": open("ptatg_perron_closure_names.txt").read().split(),
    "pp_to_stdout": True,
}, open("$OUT_DIR/ptatg_perron_closure_nanoda_config.json", "w"), indent=2)
PY

echo "=== Dual Nanoda replay (PTATGPerronClosure) ==="
"$N1" "$OUT_DIR/ptatg_perron_closure_nanoda_config.json" > "$OUT_DIR/ptatg_perron_closure_nanoda_1_out.txt"
"$N2" "$OUT_DIR/ptatg_perron_closure_nanoda_config.json" > "$OUT_DIR/ptatg_perron_closure_nanoda_2_out.txt"

grep -E '^(theorem|lemma) ' "$OUT_DIR/ptatg_perron_closure_nanoda_1_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$OUT_DIR/ptatg_perron_closure_returned_1.txt"
grep -E '^(theorem|lemma) ' "$OUT_DIR/ptatg_perron_closure_nanoda_2_out.txt" | awk '{print $2}' | sed -E 's/\.\{[^}]*\}?$//' | sort > "$OUT_DIR/ptatg_perron_closure_returned_2.txt"
diff -u <(sort ptatg_perron_closure_names.txt) "$OUT_DIR/ptatg_perron_closure_returned_1.txt"
diff -u <(sort ptatg_perron_closure_names.txt) "$OUT_DIR/ptatg_perron_closure_returned_2.txt"
diff -u "$OUT_DIR/ptatg_perron_closure_nanoda_1_out.txt" "$OUT_DIR/ptatg_perron_closure_nanoda_2_out.txt"
echo "PASS BOTH NANODA BINARIES"

OUT1_SHA=$(sha256sum "$OUT_DIR/ptatg_perron_closure_nanoda_1_out.txt" | awk '{print $1}')
OUT2_SHA=$(sha256sum "$OUT_DIR/ptatg_perron_closure_nanoda_2_out.txt" | awk '{print $1}')

python3 - <<PY
import json, datetime, hashlib
from pathlib import Path
names = open("ptatg_perron_closure_names.txt").read().split()
rep = {
    "schema_version": "1.0.0",
    "generated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "human_authors": ["Carmen Casu", "Lino Philipp Casu"],
    "scope": "Within B1-B14 x PTATG I-XXXVIII x A11-DIRECT (eliminates hEM, hlog, hcontour, h_littlewood)",
    "toolchain": "Lean 4.35.0",
    "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "module_count": 1,
    "modules": {"PTATGPerronClosure.lean": hashlib.sha256(Path("PTATGPerronClosure.lean").read_bytes()).hexdigest()},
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
Path("$OUT_DIR/PTATG_PERRON_CLOSURE_NANODA_REPORT.json").write_text(json.dumps(rep, indent=2) + "\n")
print(f"WROTE PTATG_PERRON_CLOSURE_NANODA_REPORT.json (1 module, {len(names)} theorems, identical={rep['nanoda_stdout_identical']})")
PY
