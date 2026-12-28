"""Integrity checks for the finite arithmetic transfer and SSZ controls."""
from pathlib import Path
import json
from hashlib import sha256

root = Path(__file__).resolve().parents[1]
folder = root/'data/v37'
cp = json.loads((folder/'RECOVERY_CHECKPOINT.json').read_text())
for name,expected in cp['sha256'].items():
    assert sha256((folder/name).read_bytes()).hexdigest()==expected,name
patches=json.loads((folder/'patch-tests.json').read_text())
assert len(patches)==9
for row in patches:
    patch=root/'data/v37-master/patches'/(row['name']+'.patch')
    assert row['patch_roundtrip'] and sha256(patch.read_bytes()).hexdigest()==row['patch_sha256']
comparison=(root/'openai-math-comparison.html').read_text()
assert '51 and 69 days' in comparison and 'FORMULABLOCK' not in comparison
assert cp['beweise'] in (root/'ptatg-scale.html').read_text()
assert cp['beweise'] in comparison
records=[json.loads(line) for line in (root/'data/proof-atlas/kernel-exports/scale_transfer.jsonl').read_text().splitlines() if line.startswith('{')]
assert {r['name'] for r in records}=={'PTATG.ScaleTransfer.'+n for n in ('tilt','localized_step','shell_transfer','log_barrier')}
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in records)
print('Scale transfer integrity OK',len(records),'declarations,',len(cp['sha256']),'files')
