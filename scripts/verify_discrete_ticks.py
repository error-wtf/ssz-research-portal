"""Pass the pinned beweise checkout. Set LEAN_PATH to compiled Mathlib."""
import hashlib, json, os, subprocess as sp, sys, tempfile
from pathlib import Path
from datetime import datetime, timezone

root=Path(__file__).resolve().parents[1]
repo=Path(sys.argv[1]).resolve()
atlas=root/'data/proof-atlas'
inputs=atlas/'evidence/discrete-ticks/inputs.json'
pins=json.loads(inputs.read_text())
exporter=root/'scripts/export_kernel_deps.lean'
source=repo/pins['source']
prior=atlas/'evidence/discrete-ticks/export.jsonl'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def parse(text):
    return {r['name']:r for r in map(json.loads,text.splitlines())}

assert sp.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()==pins['revision']
assert sha(exporter)==pins['exporter'] and sha(source)==pins['sourceSHA']
assert sp.check_output(['lean','--version'],text=True).strip()==pins['lean']
with tempfile.TemporaryDirectory() as tmp:
    target=Path(tmp)/source.name
    target.write_bytes(source.read_bytes())
    sp.run(['lean','-DwarningAsError=true','-o',target.stem+'.olean',target.name],
           check=True,cwd=tmp,stdout=sp.PIPE)
    text=sp.check_output(['lean','--run',exporter,target.stem],text=True,cwd=tmp,
                         env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH']))
records=parse('\n'.join(l for l in text.splitlines() if l.startswith('{')))
assert records==parse(prior.read_text())
private=parse((atlas/'kernel-exports/discrete_ticks_private.jsonl').read_text())
assert len(private)==2 and all(records[n]==r and r['isPrivate'] for n,r in private.items())
checks={}
for name,kind in pins['names'].items():
    r=records[name]
    assert r['module']==source.stem and r['elaboratedType']
    assert r['kind']==('theorem' if kind=='lemma' else kind)
    assert set(r['axioms'])<=set(pins['allow'])
    checks[name]=dict(kind=kind,axioms=r['axioms'],proofDeps=len(r['proofDeps']))
assert len(checks)==19
print(json.dumps(dict(checkedAt=datetime.now(timezone.utc).isoformat(),
    inputSHA=sha(inputs),exportSHA=sha(prior),matches=checks,
    scope='Fresh Lean compilation and export comparison. No Nanoda replay.'),indent=2))
