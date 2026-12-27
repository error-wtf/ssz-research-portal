"""Finite samples of public V34/V35 statements. Supply a beweise checkout argument."""
import datetime, hashlib, itertools, json, math, re, sys
from fractions import Fraction as Q
from pathlib import Path

root=Path(sys.argv[1])/'docs'
files=[root/'ssz-v34/V34Orbit.lean',root/'ssz-v35/V35Polynomial.lean',root/'ssz-v35/V35Stability.lean']
results={}
for file in files:
    for kind,name in re.findall(r'^(def|theorem) (\w+)',file.read_text(),re.M):
        results[name]=dict(kind=kind,module=file.stem,checks=0,maxScaledError=0,failures=[])
assert len(results)==24
qs=tuple(map(Q,['-1','0','1/20','1/5','1/4','1/3','2/5','499/1000','1/2','3/5','333/500']))
ts=tuple(map(Q,['0','1/100','1/3','1','2','100']))
positive=tuple(map(Q,['1/1000','1/2','1','3','100']))
tol=1e-8
starts=((30,0.005),(100,0.0025))
inputs=dict(qs=qs,ts=ts,positive=positive,scaledTolerance=tol,rootGrid='q=k/1000 for 1<=k<=499',
            branchSettings=starts,coordinate='log b',outerB=1e-6,
            inner='q=2/3-1/(9b²)',derivativeStep='1/1000000, central directional difference')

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

def rate(q,t):
    return (1+t*(3*q-2))/(1+6*t)

def H(q):
    return 2*(1-q)*(1-2*q)

def S(q,t):
    return H(q)-rate(q,t)

def P(q):
    return 192*q**5-732*q**4+1008*q**3-640*q**2+190*q-21

def drift(q):
    return 4*(1-q)/(8-3*q)*P(q)

def correction(q,z):
    return (576*q**4-1872*q**3-144*q*q*z+2080*q*q+237*q*z-937*q+12*z*z-76*z+148)/(8-3*q)

def ds(q,t):
    f=rate(q,t)
    return ((8*q-6)-3*t/(1+6*t))*q*f+2*t*(8-3*q)*(1-q+f)/(1+6*t)**2

for q in qs:
    check('H',q,H(q),2-6*q+4*q*q)
    check('iscoP',q,P(q),((((192*q-732)*q+1008)*q-640)*q+190)*q-21)
    check('drift',q,drift(q),4*(q-1)*P(q)/(3*q-8))
    if q<Q(1,2):
        for r in (*positive,Q(0),Q(-1)):
            j=r*r*q/(1-2*q)
            check('circular_momentum',(q,r),((1-2*q)*j, j),(r*r*q,r*r*(1/(1-2*q)-1)/2))
    boundary=(1-H(q))/(6*H(q)-3*q+2)
    for t in (*ts,boundary) if q<Q(1,2) and boundary>=0 else ts:
        key=(q,t)
        f=rate(q,t)
        z=S(q,t)
        check('numerator',key,1+t*(3*q-2),1-2*t+3*q*t)
        check('rate',key,f,1+(3*q-8)*t/(1+6*t))
        check('F',key,f*(1+6*t),1-2*t+3*q*t)
        check('stability',key,z,((1-6*q+4*q*q)+t*(14-39*q+24*q*q))/(1+6*t))
        check('affine_identity',key,ds(q,t),drift(q)+correction(q,z)*z)
        if z:
            check('correction',key,correction(q,z),(ds(q,t)-drift(q))/z)
        if q<Q(1,2):
            check('isco_stability_function',key,2*(1-q)-f/(1-2*q),z/(1-2*q))
            check('isco_boundary_rational',key,z==0,t==(-1+6*q-4*q*q)/(14-39*q+24*q*q))
            if z==0:
                check('isco_crossing_polynomial',key,ds(q,t),4*(q-1)/(3*q-8)*P(q))
        # Affine trajectories realize the prescribed first derivatives at u=0.
        h=Q(1,10**6)
        dx=h*q*f
        dt=h*2*t*(1-q+f)
        central=(S(q+dx,t+dt)-S(q-dx,t-dt))/(2*h)
        check('stability_derivative',key,float(central),float(drift(q)+correction(q,z)*z))

for d,r in itertools.product(positive,repeat=2):
    check('photon_orbital_frequency',(d,r),d/r,1/(r/d))
    for f in positive:
        check('photon_instability',(d,r,f),-4*d*f/r**2<0)
    for f in (*positive,Q(0),Q(-1)):
        check('photon_lyapunov_ratio',(d,r,f),(-d**4/2*(-4*(f/2)/r**2))/(d**2/r)**2,f)

grid=[Q(i,1000) for i in range(1,500)]
brackets=[(a,b) for a,b in zip(grid,grid[1:]) if P(a)*P(b)<0]
check('isco_polynomial_unique_root','sign brackets',len(brackets),1)
lo,hi=brackets[0]
for _ in range(48):
    mid=(lo+hi)/2
    if P(mid)<0: lo=mid
    else: hi=mid
check('isco_polynomial_unique_root','refined bracket',P(lo)<0<P(hi) and hi-lo<Q(1,10**15))
for q in grid:
    check('drift_sign',q,(q<lo and drift(q)<0) or (q>hi and drift(q)>0))

def rhs(x,q):
    f=rate(q,math.exp(2*x))
    return q*f/(1-q+f)

def branch(start,step):
    x=math.log(start)
    q=2/3-1/(9*start**2)
    path=[]
    while x>=math.log(1e-6):
        path.append((x,q))
        h=-step
        a=rhs(x,q)
        b=rhs(x+h/2,q+h*a/2)
        c=rhs(x+h/2,q+h*b/2)
        d=rhs(x+h,q+h*c)
        q+=h*(a+2*b+2*c+d)/6
        x+=h
    path.reverse()
    signs=[S(q,math.exp(2*x)) for x,q in path]
    photons=[i for i in range(len(path)-1) if path[i][1]<=0.5<path[i+1][1]]
    check('critical_flow_positive',start,all(0<q<2/3 and rate(q,math.exp(2*x))>0 for x,q in path))
    check('critical_flow_strict_mono',start,all(a[1]<b[1] for a,b in zip(path,path[1:])))
    check('photon_unique',start,len(photons),1)
    p=photons[0]
    crossings=[i for i in range(p) if signs[i]*signs[i+1]<0]
    check('isco_exists_unique',start,len(crossings)==1 and signs[0]>0>signs[p])
    j=crossings[0]
    check('unique_on_branch',start,j<p and path[j+1][1]<lo and signs[j]>0>signs[j+1])
    return dict(start=start,step=step,points=len(path),photonB=[math.exp(path[k][0]) for k in (p,p+1)],
                iscoQ=[path[k][1] for k in (j,j+1)])

sampled=[branch(*s) for s in starts]
for key,name in [('photonB','photon_unique'),('iscoQ','unique_on_branch')]:
    check(name,'grid overlap',max(row[key][0] for row in sampled)<min(row[key][1] for row in sampled))
negative={
    'range alone does not ensure positive flow':rate(Q(1,4),Q(1))<0,
    'stationary point with zero q derivative has zero curvature':-4*1*0/1**2==0,
    'photon threshold has no massive orbit at positive radius':1-2*Q(1,2)==0 and Q(1,2)!=0,
    'drift alone omits the correction away from a root':ds(Q(1,4),Q(1))!=drift(Q(1,4)),
    'zero lapse invalidates normalized Lyapunov ratio':0**2==0 and rate(Q(1,2),Q(1))!=0,
    'incorrectly dropping factor two in squared Lyapunov ratio':rate(Q(1,2),Q(1))/2!=rate(Q(1,2),Q(1)),
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256={p.name:sha(p) for p in files},scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Exact rational identities, directional differences and two finite RK4 grids. Sign samples do not certify uniqueness, global existence or asymptotic assumptions.',
    polynomialBracket=[str(lo),str(hi)],branches=sampled,results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
