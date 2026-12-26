"""Reproduce the two V25 units using the build directory of the pinned strict replay.
Usage: set LEAN_PATH to its bau plus pinned libraries, then pass the beweise checkout.
"""
import hashlib, json, os, subprocess as sp, sys, tempfile
from pathlib import Path
from datetime import datetime, timezone

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'data/proof-atlas/evidence/v25-optics'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main(repo):
    pins=json.loads((OUT/'inputs.json').read_text())
    assert sp.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()==pins['revision']
    receipt=repo/'forschung/belege/quittung.json'
    assert sha(receipt)==pins['receipt']
    q=json.loads(receipt.read_text())
    assert q['status']=='ABGESCHLOSSEN' and all(q['negativkontrollen'].values())
    assert sp.check_output(['lean','--version'],text=True).strip()==q['lean']
    exporter=ROOT/'scripts/export_kernel_deps.lean'
    assert sha(exporter)==pins['exporter']
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'])
        for mod, unit in pins['modules'].items():
            src=repo/unit['file']
            assert sha(src)==unit['sha256']
            (folder/src.name).write_bytes(src.read_bytes())
            code=sp.check_output(['lean','-DwarningAsError=true','-o',mod+'.olean',src.name],cwd=tmp,env=env,text=True)
            assert 'sorryAx' not in code
        raw=sp.check_output(['lean','--run',str(exporter),*pins['modules']],cwd=tmp,env=env,text=True)
        assert raw.strip().splitlines()[-1].startswith('KERNEL_EXPORT_END ')
        records={r['name']:r for r in (json.loads(s) for s in raw.splitlines() if s.startswith('{'))}
        selected=[]
        for mod, unit in pins['modules'].items():
            row=next(m for m in q['module'] if m['modul']==mod)
            assert row['source_sha256']==unit['sha256'] and row['status']=='STRENG_NANODA'
            assert row['nanoda']==row['theoreme']
            base=repo/'forschung'/q['belegverzeichnis']
            key=row['id'].replace('/','__').replace('.','_')
            types=base/'typen'/(key+'.json')
            log=base/'logs'/(key+'.nano.log')
            assert sha(types)==row['typen_sha256'] and sha(log)==row['nanoda_log_sha256']
            typed={s['name']:s for s in json.loads(types.read_text())}
            for name in unit['names']:
                r=records[name]
                assert r['module']==mod and not r['isPrivate'] and not r['isInternal']
                assert set(r['axioms'])<=set(pins['allow'])
                if r['kind']=='theorem':
                    assert set(r['axioms'])==set(typed[name]['axioms'])
                    assert 'theorem '+name+' ' in log.read_text()
                selected.append(r)
        output=ROOT/'data/proof-atlas/kernel-exports/v25_optics.jsonl'
        data=''.join(json.dumps(r,sort_keys=True,ensure_ascii=False)+'\n' for r in selected)
        if output.exists():
            assert output.read_text()==data
        else:
            output.write_text(data)
        print(json.dumps(dict(count=len(selected),toolchain=q['lean'],exportSha256=sha(output),
            utc=datetime.now(timezone.utc).isoformat(),inputsSha256=sha(OUT/'inputs.json'),
            checks='strict compilation, name, kind, whitelist, theorem axiom sets, receipt and Nanoda logs',
            negativeControls=q['negativkontrollen'],runner='Codex coordinator'),ensure_ascii=False,indent=2))
if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
