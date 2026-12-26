"""Fresh process validation. Pass pinned beweise checkout, set LEAN_PATH to pinned Mathlib."""
import hashlib, json, math, sys, tempfile, subprocess
from pathlib import Path
from datetime import datetime, timezone
root=Path(__file__).resolve().parents[1]
a=root/'data/proof-atlas'
out=a/'evidence/ring-timing'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((out/'inputs.json').read_text())
repo=Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()==pins['revision']
receipt=repo/'forschung/belege/quittung.json'
assert sha(receipt)==pins['receipt']
q=json.loads(receipt.read_text())
row=next(m for m in q['module'] if m['modul']=='SagnacFactorization')
src=repo/row['pfad']
assert sha(src)==pins['sha']==row['source_sha256']
assert row['status']=='STRENG_NANODA' and row['nanoda']==row['theoreme']
assert all(q['negativkontrollen'].values())
assert subprocess.check_output(['lean','--version'],text=True).strip()==q['lean']
export=root/'scripts/export_kernel_deps.lean'
assert sha(export)==pins['exporter']
with tempfile.TemporaryDirectory() as t:
    file=Path(t)/src.name
    file.write_bytes(src.read_bytes())
    log=subprocess.check_output(['lean','-DwarningAsError=true','-o','SagnacFactorization.olean',file.name],cwd=t,text=True)
    assert 'sorryAx' not in log
    import os
    result=subprocess.check_output(['lean','--run',str(export),'SagnacFactorization'],cwd=t,text=True,env=dict(os.environ,LEAN_PATH=t+os.pathsep+os.environ['LEAN_PATH']))
def parse(s):
    return {r['name']:r for r in (json.loads(l) for l in s.splitlines() if l.startswith('{'))}
raw=parse(result)
prior=parse((a/'kernel-exports/sagnac_factorization.jsonl').read_text())
checks={}
for name in pins['names']:
    rec=raw[name]
    assert rec==prior[name] and set(rec['axioms'])<=set(pins['allow'])
    checks[name]={'kind':rec['kind'],'axioms':rec['axioms'],'proofDeps':len(rec['proofDeps'])}
samples=[]
for b in pins['beta']:
    L,c=pins['L'],pins['c']
    v=b*c; T=L/c; P=L/(c-v); M=L/(c+v); D=math.sqrt(1-b*b); g=1/D
    eta=math.atanh(b); r=math.sqrt(P/M)
    assert D>0
    x,y=D*P,D*M
    pairs=[(c*P-v*P,L),(c*M+v*M,L),(T*c,L),(g*D,1),(eta,math.log(r)),(1-b*b,(1-b)*(1+b)),(P,T/(1-b)),(M,T/(1+b)),(math.sqrt(P*M)/T,g),((P+M)/(2*T),g*g),(math.exp(eta),r),(math.exp(-eta),1/r),(math.cosh(eta),g),(math.sinh(eta),b*g),(math.tanh(eta),b),(P,T*g*r),(M,T*g/r),(P*M,T*T*g*g),(x*y,T*T),(x+y,2*T*g),(x-y,2*T*b*g),(c*(x+y)/2,L*g)]
    err=max(abs(l-r)/max(1,abs(r)) for l,r in pairs)
    assert err<pins['tol']
    if b: assert abs(P*M-T*T)>pins['tol']
    samples.append(dict(beta=b,Tplus=P,Tminus=M,eta=eta,gamma=g,maxScaledError=err,checks=len(pairs)))
assert 1-1**2==0 and 1-(-1)**2==0
print(json.dumps(dict(toolchain=q['lean'],inputSHA=sha(out/'inputs.json'),runner='Codex coordinator, local fresh Lean build',utc=datetime.now(timezone.utc).isoformat(),matches=checks,samples=samples,negativeControls=q['negativkontrollen']),indent=2))
