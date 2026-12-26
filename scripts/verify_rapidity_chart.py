"""Fresh process validation. Pass pinned beweise checkout, set LEAN_PATH to pinned bau and Mathlib."""
import hashlib, json, math, sys, tempfile, subprocess
from pathlib import Path
from datetime import datetime, timezone
root=Path(__file__).resolve().parents[1]
a=root/'data/proof-atlas'
out=a/'evidence/rapidity-chart'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((out/'inputs.json').read_text())
repo=Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()==pins['revision']
receipt=repo/'forschung/belege/quittung.json'
assert sha(receipt)==pins['receipt']
q=json.loads(receipt.read_text())
row=next(m for m in q['module'] if m['modul']=='CarmenCore.RapidityChart')
src=repo/row['pfad']
assert sha(src)==pins['sha']==row['source_sha256']
assert row['status']=='STRENG_NANODA' and row['nanoda']==row['theoreme']
assert all(q['negativkontrollen'].values())
assert subprocess.check_output(['lean','--version'],text=True).strip()==q['lean']
export=root/'scripts/export_kernel_deps.lean'
assert sha(export)==pins['exporter']
with tempfile.TemporaryDirectory() as t:
    import os, shutil
    deps=next(Path(d)/'CarmenCore' for d in os.environ['LEAN_PATH'].split(os.pathsep)
              if (Path(d)/'CarmenCore/RelativePhase.olean').exists())
    file=Path(t)/'CarmenCore'/src.name
    file.parent.mkdir()
    for obj in deps.glob('*.olean'):
        if obj.stem!=src.stem:
            shutil.copyfile(obj,file.parent/obj.name)
    file.write_bytes(src.read_bytes())
    log=subprocess.check_output(['lean','-DwarningAsError=true','-o','CarmenCore/RapidityChart.olean','CarmenCore/RapidityChart.lean'],cwd=t,text=True)
    assert 'sorryAx' not in log
    import os
    result=subprocess.check_output(['lean','--run',str(export),'CarmenCore.RapidityChart'],cwd=t,text=True,env=dict(os.environ,LEAN_PATH=t+os.pathsep+os.environ['LEAN_PATH']))
def parse(s):
    return {r['name']:r for r in (json.loads(l) for l in s.splitlines() if l.startswith('{'))}
raw=parse(result)
prior=parse((a/'kernel-exports/rapidity_chart.jsonl').read_text())
checks={}
for name in pins['names']:
    rec=raw[name]
    assert rec==prior[name] and set(rec['axioms'])<=set(pins['allow'])
    checks[name]={'kind':rec['kind'],'axioms':rec['axioms'],'proofDeps':len(rec['proofDeps'])}
assert sha(a/'kernel-exports/rapidity_chart.jsonl')==pins['exportSha256']
assert raw==prior and len(checks)==43
print(json.dumps(dict(toolchain=q['lean'],inputSHA=sha(out/'inputs.json'),
    utc=datetime.now(timezone.utc).isoformat(),matches=checks,
    exportConstants=len(raw),nanodaModuleCount=row['nanoda'],
    negativeControls=q['negativkontrollen']),indent=2))
