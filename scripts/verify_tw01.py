"""Pass the pinned beweise checkout. Set LEAN_PATH to compiled Mathlib."""
import hashlib, json, os, subprocess as sp, sys, tempfile
from pathlib import Path
from datetime import datetime, timezone

root=Path(__file__).resolve().parents[1]
repo=Path(sys.argv[1]).resolve()
atlas=root/'data/proof-atlas'
inputs=atlas/'evidence/tw01/inputs.json'
pins=json.loads(inputs.read_text())
exporter=root/'scripts/export_kernel_deps.lean'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def records(text):
    return {r['name']:r for r in map(json.loads,filter(lambda line:line.startswith('{'),text.splitlines()))}

assert sp.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()==pins['revision']
assert sha(exporter)==pins['exporter']
assert sp.check_output(['lean','--version'],text=True).strip()==pins['lean']
prior=atlas/'kernel-exports/twisted_lattice.jsonl'
expected=records(prior.read_text())
for file,digest in pins['sources'].items():
    for row in expected.values():
        if row['module']==Path(file).stem:
            assert row.pop('sourceSha256')==digest
with tempfile.TemporaryDirectory() as tmp:
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'])
    for file,digest in pins['sources'].items():
        target=Path(tmp)/Path(file).name
        target.write_bytes((repo/file).read_bytes())
        assert sha(target)==digest
        sp.run(['lean','-DwarningAsError=true','-o',target.stem+'.olean',target.name],
               check=True,cwd=tmp,env=env,stdout=sys.stderr)
        sp.run(["leanchecker",target.stem],check=True,cwd=tmp,env=env,stdout=sys.stderr)
    raw=sp.check_output(['lean','--run',exporter,'RationalTwistedLattice'],
                        text=True,cwd=tmp,env=env)
actual=records(raw)
checks={}
for name,(module,kind) in pins['names'].items():
    r=actual[name]
    assert r['module']==module and r['kind']==kind and r['elaboratedType']
    assert set(r['axioms'])<=set(pins['allow'])
    assert r==expected[name],(name,[k for k in r if r[k]!=expected[name].get(k)])
    checks[name]=dict(kind=kind,axioms=r['axioms'],proofDeps=len(r['proofDeps']))
assert len(checks)==10
print(json.dumps(dict(checkedAt=datetime.now(timezone.utc).isoformat(),
    inputSHA=sha(inputs),exportSHA=sha(prior),matches=checks,
    scope='Fresh Lean compilation and export comparison. Includes leanchecker for all four input modules. No new Nanoda replay.'),indent=2))
