"""Numerical probes for the multidimensional controller and the 11 closure fields.
Pass a beweise checkout. JSON goes to stdout. Requires only the standard library.
"""
import cmath, datetime, hashlib, itertools, json, math, re, sys
from fractions import Fraction as F
from pathlib import Path

root=Path(sys.argv[1])/'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure'
sources=[root/(m+'.lean') for m in ['MultidimensionalEulerController','EulerClosureGate','EulerSagnacController','SagnacTraversalVariance']]
results={}
for file in sources[:2]:
    for kind,name in re.findall(r'^(?:noncomputable )?(def|theorem|structure) (\w+)',file.read_text(),re.M):
        results[name]=dict(kind=kind,module=file.stem,checks=0,maxScaledError=0,failures=[])
assert len(results)==11
gate=sources[1].read_text()
fields=re.findall(r'^  (\w+) :',gate.split('theorem eulerMathematicalClosure_holds')[0],re.M)
bindings=re.findall(r'^  (\w+) :=',gate.split('theorem eulerMathematicalClosure_holds')[1],re.M)
assert len(fields)==11 and fields==bindings
counts={name:0 for name in fields}
angles=(-2*math.pi,-math.pi/2,-0.2,0,math.pi/4,math.pi/2,math.pi,2*math.pi,7.25)
scales=(-7,-1,0,0.01,1,3,299792458)
betas=(-2,-1,-0.999999,-0.6,0,0.25,0.6,0.999999,1,2)
vectors=((0,0,0),(0.5,-0.5,0.5),(0,0,-0.999999),(0.1,0.2,-0.3),(-0.75,0.5,0.1))
times=(0.1,1,2,4,50)
etas=(-6,-2,-math.log(2),-0.01,0,0.01,math.log(2),3,6)
radii=(-1,0,0.01,1,3)
profiles=[[(1,0)],[(1,'-2/3'),(5,'-2/3')],[(1,'3/5'),(1,'-3/5')],
          [(1,'-9999/10000'),(1,'9999/10000')],[(1,'1/3'),(7,'-1/4'),(2,'2/3')]]
atomic=profiles+[[(2,'1/4'),(3,'1/4'),(0,'-1/2')]]
speeds=(F(1,100),F(1),F(3),F(299792458))
h=0.0005
tol=1e-11
dtol=1e-9
inputs=dict(angles=angles,scales=scales,betas=betas,vectors=vectors,times=times,etas=etas,
            radii=radii,finiteProfiles=profiles,atomicMeasures=atomic,speeds=speeds,
            derivativeStep=h,scaledTolerance=tol,scaledDerivativeTolerance=dtol)

def check(name,key,got,want=True,limit=tol):
    row=results[name]
    row['checks']+=1
    if isinstance(got,(float,complex)):
        error=abs(got-want)/max(1,abs(want))
        row['maxScaledError']=max(error,row['maxScaledError'])
        ok=error<=limit
    else:
        ok=got==want
    if not ok:
        row['failures'].append(dict(inputs=key,actual=str(got),expected=str(want)))

def probe(field,key,got,want=True,limit=tol):
    counts[field]+=1
    check('eulerMathematicalClosure_holds',(field,key),got,want,limit)

def rate(b):
    return math.sqrt(max(0,1-b*b))

def lift(v):
    return (*v,math.sqrt(1-math.fsum(x*x for x in v)))

def velocity(c,b,a):
    return (c*b*math.cos(a),c*b*math.sin(a))

for b in betas:
    check('factorD',b,rate(b),math.sqrt(max(0,(1-b)*(1+b))))
for c,b,a in itertools.product(scales,betas,angles):
    key=(c,b,a)
    x,y=velocity(c,b,a)
    expected=c*b*cmath.exp(1j*a)
    check('vx',key,x,expected.real)
    check('vy',key,y,expected.imag)
    check('speed_sq_rotation_invariant',key,x*x+y*y,(c*b)**2)
    if c and abs(b)<1:
        check('sphere_invariant_2d',key,x*x/c**2+y*y/c**2+rate(b)**2,1)
for c,a,b in itertools.product(scales,angles,angles):
    check('direction_singular_at_zero',(c,a,b),velocity(c,0,a),velocity(c,0,b))
for v in vectors:
    p=lift(v)
    check('openBallEquivUpperHemisphere',v,p[:3]==v and p[3]>0)
    check('openBallEquivUpperHemisphere',v,math.hypot(*p),1)
    for c in scales:
        if c:
            t=math.fsum((c*x)**2 for x in v)/c**2
            check('sphere_invariant_3d',(v,c),t+math.sqrt(1-t)**2,1)
# Independently construct upper hemisphere inputs by normalizing four-vectors.
for v in vectors:
    p=(*v,0.4)
    p=tuple(x/math.hypot(*p) for x in p)
    check('openBallEquivUpperHemisphere',p,math.dist(lift(p[:3]),p),0)
for label,val,target in [('D',rate(3/5),4/5),('inverse',1/rate(3/5),5/4),('sum',2/(1-(3/5)**2),25/8)]:
    check('preset_relativistic',label,val,target)

def cayley(q):
    return (q+1j)/(q-1j)

def angle(t):
    return 2*math.atan(math.exp(-t))

def derivative(f,x):
    return (f(x-2*h)-8*f(x-h)+8*f(x+h)-f(x+2*h))/(12*h)

for a,b in itertools.product(times,repeat=2):
    q=math.sqrt(a/b)
    scale=math.sqrt(a*b)
    z=complex((a-b)/(a+b),2*scale/(a+b))
    probe('unitCircle',(a,b),abs(z)**2,1)
    probe('cayleyRoundTrip',(a,b),z,cayley(q))
    probe('cayleyRoundTrip',(a,b),1j*(cayley(q)+1)/(cayley(q)-1),q)
    probe('timesRoundTrip',(a,b),scale*q,a)
    probe('timesRoundTrip',(a,b),scale/q,b)
for t in etas:
    probe('eulerAngleBridge',t,cmath.exp(1j*angle(t)),cayley(math.exp(t)))
    probe('eulerAngleBridge',t,math.log(1/math.tan(angle(t)/2)),t)
    d=1/math.cosh(t)
    for label,fun,target in [('beta',math.tanh,d*d),('D',lambda x:1/math.cosh(x),-math.tanh(t)*d),('theta',angle,-d)]:
        probe('differentialController',(t,label),derivative(fun,t),target,dtol)
    for label,fun in [('circle',lambda x:math.tanh(x)**2+1/math.cosh(x)**2),('cone',lambda x:math.exp(x)*math.exp(-x))]:
        probe('invariantConservation',(t,label),derivative(fun,t),0,dtol)

J=((0,-1),(1,0))
K=((0,-1),(-1,0))
def square(A):
    return tuple(tuple(sum(A[i][k]*A[k][j] for k in range(2)) for j in range(2)) for i in range(2))

def det(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]

probe('circleHyperbolaSeparation','J²',square(J),((-1,0),(0,-1)))
probe('circleHyperbolaSeparation','K²',square(K),((1,0),(0,1)))
probe('circleHyperbolaSeparation','similar matrices must have equal determinants',det(J)!=det(K))
phi=(1+math.sqrt(5))/2
def spiral(r,a):
    return r*cmath.exp((2*math.log(phi)/math.pi+1j)*a)
for r,a in itertools.product(radii,angles):
    probe('goldenSpiralClosure',(r,a),spiral(r,a+math.pi/2),1j*phi*spiral(r,a))
    if r>0:
        for b in angles:
            if b>a:
                probe('goldenSpiralClosure',(r,a,b),abs(spiral(r,b))>abs(spiral(r,a)))
probe('goldenSpiralClosure','beta',(phi*phi-1)/(phi*phi+1),1/math.sqrt(5))
probe('goldenSpiralClosure','D',2*phi/(phi*phi+1),2/math.sqrt(5))

def traversal(profile,c):
    p=sum(l/(c*(1-b)) for l,b in profile)
    m=sum(l/(c*(1+b)) for l,b in profile)
    return (p-m)/(p+m),4*p*m/(p+m)**2,2*p*m/(p+m)

for c in speeds:
    for b in [F(-3,5),F(1,10),F(9999,10000)]:
        v,d2,harm=traversal([(1,b),(1,-b)],c)
        probe('traversalVariance',(b,c),(v,d2,harm,harm>2/c),(0,1,2/c/(1-b*b),True))
    for label,samples in [('traversalVarianceFinite',profiles),('traversalVarianceIntegral',atomic)]:
        for j,sample in enumerate(samples):
            profile=[(F(l),F(b)) for l,b in sample]
            v,d2,harm=traversal(profile,c)
            rest=sum(l for l,b in profile)/c
            var=sum(l*(b-v)**2/(1-b*b) for l,b in profile)/c
            probe(label,(j,c),harm-rest,var)
            probe(label,(j,c),harm==rest,all(l==0 or b==v for l,b in profile))
for field in fields:
    check('EulerMathematicalClosure',field,field in bindings and counts[field]>0)

negative={
    'zero c makes normalized 2D sum fail using totalized division':rate(0.6)**2!=1,
    'superluminal input breaks sphere identity':2**2+rate(2)**2!=1,
    'equator lacks positive height':lift((1,0,0))[3]==0,
    'lower hemisphere changes under projection and lift':lift((0,0,0))!=(0,0,0,-1),
    'zero radius collapses the spiral':spiral(0,1)==spiral(0,2),
    'zero segment beta excludes strict delay':traversal([(1,F(0)),(1,F(0))],F(1))[2]==2,
    'null mass allows almost everywhere equality without pointwise equality':traversal([(2,F(1,4)),(0,F(-1,2))],F(1))[2]==2 and F(1,4)!=F(-1,2),
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256={p.name:sha(p) for p in sources},scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Closure structure checked for field coverage and theorem bindings. Numerical probes include atomic measures only. Finite tests cannot establish universal statements.',
    results=results,fieldChecks=counts,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
