"""Run under Python 3 with a beweise checkout argument. Writes JSON to stdout."""
from datetime import datetime, timezone
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib, json, re, sys

base = Path(sys.argv[1]) / 'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure'
sources = [base / (n+'.lean') for n in ('ClockSelectionNoGo','DualEulerReconstruction','SagnacTraversalVariance')]
results = {}
for src in sources[:2]:
    for kind,name in re.findall(r'^(?:noncomputable )?(theorem|def) (\w+)',src.read_text(),re.M):
        results[name] = dict(kind=kind, module=src.stem, checks=0, failures=[], maxScaledError=D(0))
assert len(results)==30
getcontext().prec=80
tol=D('1e-60')
lams=tuple(map(D,('-8','-0.1','0','0.001','1','20')))
etas=tuple(map(D,('-20','-2','-1','-0.001','0','0.001','0.5','1','4','20')))
tail=tuple(map(D,(8,20,50,100)))
times=tuple(map(F,('1/10000','1/4','1','2','4','97','10000')))
profiles=[[(1,0)],[(1,'-1/4'),(7,'-1/4')],[(1,'-3/5'),(1,'3/5')],
          [(1,'-9999/10000'),(1,'9999/10000')],[(3,'1/3'),(5,'-1/2'),(1,'2/3')],
          [(1,'9/10'),(1000,0),(2,'-4/5'),(11,'1/3')]]
speeds=tuple(map(F,('1/100','1','3','299792458')))
inputs=dict(lambdaGrid=lams,etaGrid=etas,tail=tail,timeGrid=times,segments=profiles,
            speeds=speeds,decimalDigits=getcontext().prec,tolerance=tol)

def check(name,inputs,actual,expected=True):
    row=results[name]
    row['checks']+=1
    if isinstance(actual,D):
        error=abs(actual-expected)/max(D(1),abs(expected))
        row['maxScaledError']=max(error,row['maxScaledError'])
        ok=error<=tol
    else:
        ok=actual==expected
    if not ok:
        row['failures'].append(dict(inputs=inputs,actual=actual,expected=expected))

def sech(x):
    return 2/(x.exp()+(-x).exp())

def clock(lam,x):
    p=x.exp()
    m=(-x).exp()
    return sech(x)*(-lam*((p-m)/(p+m))**4).exp()

for lam in lams:
    check('Dlam_at_zero',lam,clock(lam,D(0)),D(1))
    if lam>0:
        check('Dlam_ne_sech',lam,clock(lam,D(1))!=sech(D(1)))
    if lam>=0:
        for x in tail:
            check('Dlam_tendsto_zero',(lam,x),0<clock(lam,x)<=2*(-x).exp())
    for x in etas:
        args=(lam,x)
        v=clock(lam,x)
        # Reconstruct from the positive ratio and its rational circle coordinates.
        q=x.exp()
        b=(q*q-1)/(q*q+1)
        check('Dlam',args,v,2*q/(1+q*q)*(-lam*b**4).exp())
        if lam==0:
            check('Dlam_zero_param',x,v,sech(x))
        check('Dlam_pos',args,v>0)
        check('Dlam_even',args,clock(lam,-x),v)
        if lam>=0:
            check('Dlam_le_sech',args,v<=sech(x))
        if lam>0 and x:
            check('Dlam_strictly_lt_sech',args,v<sech(x))

def dec(f):
    return D(f.numerator)/D(f.denominator)

def dual(a,b,t):
    # All callers have positive a,b. Negative t uses Lean's sqrt of a negative number.
    s=a+b
    beta=(a-b)/s
    rel=2*dec(a*b).sqrt()/dec(s)
    summary=dec(max(F(0),2*t/s)).sqrt()
    return s,beta,rel,summary,2*a*b/s,rel**2-summary**2

for a,b in product(times,repeat=2):
    args=(a,b)
    s,beta,rel,_,harm,_=dual(a,b,F(1))
    q=dec(a/b).sqrt()
    z=(dec(beta),rel)
    check('sumS',args,s,(a/b+1)*b)
    check('betaD',args,beta,1-2*b/s)
    check('dRel',args,rel,2*q/(q*q+1))
    check('tHarm',args,harm,2/(1/a+1/b))
    check('zRel',args,max(abs(z[0]-(q*q-1)/(q*q+1)),abs(z[1]-2*q/(q*q+1))),D(0))
    check('betaD_sq_add_dRel_sq',args,dec(beta**2)+rel**2,D(1))
    check('zRel_normSq',args,z[0]*z[0]+z[1]*z[1],D(1))
    for t in (F(-1),F(0),harm/2,harm,2*harm,F(1)):
        args=(a,b,t)
        _,_,_,ds,_,defect=dual(a,b,t)
        zs=(dec(beta),ds)
        ts=max(t,F(0))
        check('dSum',args,ds,dec(ts/(s/2)).sqrt())
        check('defectV',args,defect,dec(1-beta**2-2*ts/s))
        check('zSum',args,max(abs(zs[0]-dec(2*a/s-1)),abs(zs[1]-dec(ts/(s/2)).sqrt())),D(0))
        check('betaD_sq_add_dSum_sq',args,dec(beta**2)+ds**2,1-defect)
        check('zSum_normSq',args,zs[0]**2+zs[1]**2,1-defect)
        if t>0:
            check('dSum_sq',args,ds**2,dec(2*t/s))
            check('defectV_eq_harmonic_diff',args,defect,dec(2*(harm-t)/s))
            check('dRel_eq_dSum_iff_tHarm_eq',args,abs(rel-ds)<tol,harm==t)
            check('zRel_eq_zSum_iff_tHarm_eq',args,max(abs(z[0]-zs[0]),abs(z[1]-zs[1]))<tol,harm==t)

counter=dual(F(1),F(1),F(2))[-1]
check('defectV_neg_counterexample',(1,1,2),counter,D(-1))
check('defectV_neg_counterexample',(1,1,2),counter<0)
for idx,profile in enumerate(profiles):
    seg=[(F(l),F(b)) for l,b in profile]
    mass=sum(l/(1-b*b) for l,b in seg)
    for c in speeds:
        p=sum(l/(c*(1-b)) for l,b in seg)
        m=sum(l/(c*(1+b)) for l,b in seg)
        t=sum(l for l,b in seg)/c
        s,beta,rel,ds,_,v=dual(p,m,t)
        var=sum(l*(b-beta)**2/(1-b*b) for l,b in seg)/mass
        # Compare both floating formula and exact rational squared quantities.
        exact=4*p*m/s**2-2*t/s
        args=(idx,c)
        check('seg_defectV_eq_normalized_variance',args,v,dec(var))
        check('seg_defectV_eq_normalized_variance',args,exact,var)
        check('seg_defectV_nonneg',args,exact>=0)
        check('seg_defectV_lt_one',args,exact<1)
        check('seg_dSum_le_dRel',args,2*t/s<=4*p*m/s**2 and ds<=rel+tol)

negative={
    'negative lambda exceeds sech':clock(D(-1),D(1))>sech(D(1)),
    'zero eta prevents strict inequality':clock(D(1),D(0))==sech(D(0)),
    'zero lambda prevents strict inequality':clock(D(0),D(1))==sech(D(1)),
    'bare times need not have nonnegative defect':counter<0,
    'negative reference time violates raw square rule':dual(F(1),F(1),F(-1))[3]**2!=D(-1),
    'zero reference time permits unit defect':dual(F(1),F(1),F(0))[-1]==1,
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.now(timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256={p.name:sha(p) for p in sources},scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Rational and decimal sample checks. Finite tail bounds do not establish convergence. No empirical claim.',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
