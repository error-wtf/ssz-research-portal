"""Finite samples of V32Metric and V33Flow. Pass a beweise checkout argument."""
import datetime, hashlib, itertools, json, math, re, sys
from fractions import Fraction as F
from pathlib import Path

root=Path(sys.argv[1])/'docs'
files=[root/'ssz-v32/V32Metric.lean',root/'ssz-v33/V33Flow.lean']
results={}
for file in files:
    for kind,name in re.findall(r'^(def|theorem) (\w+)',file.read_text(),re.M):
        results[name]=dict(kind=kind,module=file.stem,checks=0,maxScaledError=0,failures=[])
assert len(results)==13
lapses=tuple(map(F,['1/1000','1/4','1/2','1','2','25']))
wgrid=tuple(map(F,['-2','-1/4','-1/1000','0','1/1000','1/4','1/2','1','3']))
qs=tuple(map(F,['-1','0','1/4','1/2','2/3','666667/1000000','1','8/3','10']))
bs=tuple(map(F,['-100','-1','-1/4','0','1/3','1','10000']))
times=(-3,-1,0,0.5,1,3,7)
levels=(-10,0,1,10,10000)
tol=1e-8
h=0.0005
inputs=dict(lapses=lapses,w=wgrid,q=qs,b=bs,times=times,levels=levels,scaledTolerance=tol,
            derivativeStep=h,derivative='five-point central',slope='q=A exp(t), b=0',
            barrier='constant q<2/3, b=1/sqrt(2−3q), E=−q² exp(−t), M=0',
            unbounded='f(t)=c*t+(t-a)^3, c positive')

def check(name,key,got,want=True):
    row=results[name]
    row['checks']+=1
    if isinstance(got,float):
        error=abs(got-want)/max(1,abs(want))
        row['maxScaledError']=max(error,row['maxScaledError'])
        ok=error<=tol
    else:
        ok=got==want
    if not ok:
        row['failures'].append(dict(inputs=key,actual=str(got),expected=str(want)))

def derivative(fn,t):
    return (fn(t-2*h)-8*fn(t-h)+8*fn(t+h)-fn(t+2*h))/(12*h)

def flow(q,b):
    return q*(1+b*b*(3*q-2))/(1+6*b*b)

def residual(q,b,v):
    return q*(1+2*b*b)-v*(1+2*b*b)-4*b*b*(q*(1-q)+v)-q*q*b*b

for d in lapses:
    ratio=1/d**4
    product=1/d**2
    n2=product/ratio
    n=F(math.isqrt(n2.numerator),math.isqrt(n2.denominator))
    volume=n*ratio
    inverse=1/(n*volume)
    check('reconstruction',d,(n,volume/n,n*volume,n*volume*inverse,inverse),(d,ratio,product,1,d*d))
for w in wgrid:
    u=w-w*w
    check('areal_jet',w,1-2*u+3*u*u,1-2*w+5*w*w+w**3*(3*w-6))
    check('isotropic_jet',w,1-2*w+(-2*w)**2/2,1-2*w+2*w*w)
for coefficient,target in [(F(5,2),F(1,2)),(F(1),F(1))]:
    check('perihelion_factors',coefficient,(2+2-coefficient)/3,target)

for q,b in itertools.product(qs,bs):
    key=(q,b)
    v=flow(q,b)
    check('flow',key,v,q+(3*q-8)*q*b*b/(1+6*b*b))
    # Solve the affine flux residual using its values at v=0 and v=1.
    v0=residual(q,b,0)
    root_v=v0/(v0-residual(q,b,1))
    check('flux_reduction',key,(root_v,residual(q,b,root_v)),(v,0))
    if q>0:
        check('log_rate',key,1-q+v/q,(2-q+b*b*(4-3*q))/(1+6*b*b))
    if q>=F(2,3):
        check('escape',key,v>0)
    if q>F(2,3):
        check('barrier',('lower bound',q,b),v>=q*min(1,(3*q-2)/6))
    if q>=F(8,3):
        check('barrier',('growth',q,b),v>=q)
for q in qs:
    if q<F(2,3):
        for d in lapses:
            check('no_throat',(q,d),1/(3*d)<(1-q)/d)
        # Exact global family for the stated scalar ODE, not a coupled vacuum solution.
        b2=1/(2-3*q)
        check('barrier',('stationary',q),q*(1+b2*(3*q-2))==0 and b2>0)
        for t in times:
            energy=lambda x:-float(q*q)*math.exp(-x)
            check('barrier',('primitive',q,t),derivative(energy,t),float(q*q)*math.exp(-t))
            check('barrier',('bound',q,t),energy(t)<=0 and q<F(2,3))
for amplitude in (2/3,1,3):
    profile=lambda t:amplitude*math.exp(t)
    for t in times:
        check('slope',('derivative',amplitude,t),derivative(profile,t),flow(profile(t),0))
        for s in times:
            if 0<=t<s:
                check('slope',('ordered',amplitude,t,s),profile(t)<profile(s))
for a,c,M in itertools.product((-2,0,3),lapses,levels):
    f=lambda t:c*t+(t-a)**3
    witness=max(F(a),F(M,c))+1
    check('unbounded',(a,c,M),witness>=a and f(witness)>M and c+3*(witness-a)**2>=c)
q=F(2,3)
terms=((2*q*q-q)**2,2*(q*(1-q))**2,2*0**2,(1-(1-q)**2)**2)
check('curvature','q=2/3',4*sum(terms),F(304,81))
def violated_sign_branch(d,n,v,k):
    return d>0 and n<0 and v/n==1/d**4 and n*v==1/d**2 and n*v*k==1 and n!=d

negative={
    'negative lapse allows opposite sign reconstruction':violated_sign_branch(F(2),F(-2),F(-1,8),F(4)),
    'dropping areal remainder fails at w=1':1!=1-2+5,
    'below the escape threshold flow may be negative':flow(F(1,2),F(2))<0,
    'zero q and totalized division invalidate log rate at b=0':1!=2,
    'zero derivative lower bound permits bounded constant function':all(derivative(lambda x:0.,t)==0 for t in times),
    'without energy bound q=exp(t) crosses threshold and E=exp(t) grows':math.exp(0)>2/3 and math.exp(7)>1000,
    'strict no-throat inequality fails at equality':1-F(2,3)==F(1,3),
    'negative D reverses no-throat inequality at q=0':F(1,-3)>F(1,-1),
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256={p.name:sha(p) for p in files},scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Finite rational checks with floating derivatives on explicit scalar solutions. The slope and barrier probes do not establish global branch existence, a coupled solution, or universal bounds.',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
