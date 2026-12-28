#!/bin/bash
set -euo pipefail
repo=$(realpath "$1")
pkg=$(realpath "$2")
fresh=$(realpath "$3")
export LEAN_PATH="$(echo "$pkg"/*/.lake/build/lib/lean|tr ' ' :)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
for i in {32..36};do
 d="$repo/docs/ssz-v$i"
 cp "$d"/*.lean .
 cat "$d/kernel.jsonl" >>decls
done
python3 - <<'PY'
import json
with open('names','w') as f:
 for l in open('decls'):
  r=json.loads(l)
  if r['kind']=='theorem':print(r['name'],file=f)
PY
mods=()
sha256sum *.lean
lean --version
sha256sum "$(which leanexport)" "$(which leanchecker)" "$(which nanoda_bin)" "$fresh"
for f in *.lean;do
 m=${f%.lean}
 echo "$m"
 lean -DwarningAsError=true -o "$m.olean" "$f"
 leanchecker "$m"
 mods+=("$m")
done
leanexport "${mods[@]}" -- $(cat names) >proofs
sha256sum proofs
python3 - <<'PY'
import json,os
json.dump(dict(export_file_path=os.path.abspath('proofs'),permitted_axioms=['Classical.choice','Quot.sound','propext'],unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,pp_declars=open('names').read().split(),pp_to_stdout=True),open('config.json','w'))
PY
for bin in nanoda_bin "$fresh";do
 "$bin" config.json >out
 grep -E '^(theorem|lemma) ' out|awk '{print $2}'|sort >returned
 diff -u <(sort names) returned
 echo "PASS $bin"
 cat returned
done
