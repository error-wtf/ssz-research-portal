"""Finite EulerSagnacController checks. Supply the beweise checkout; JSON goes to stdout."""
import cmath, datetime, hashlib, itertools, json, math, re, sys
from pathlib import Path

src=Path(sys.argv[1])/'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerSagnacController.lean'
decls=re.findall(r'^(?:noncomputable )?(def|theorem) (\w+)',src.read_text(),re.M)
results={n:dict(kind=k,module=src.stem,checks=0,maxScaledError=0,failures=[]) for k,n in decls}
assert len(results)==55
pi=math.pi
phi=(1+math.sqrt(5))/2
times=(0.001,0.125,0.5,1,3,4,19,100)
ratios=(-1000,-4,-1,-0.125,0,0.001,0.25,1,phi,2,5,1000)
etas=(-7,-2,-math.log(2),-0.01,0,0.01,math.log(phi),math.log(2),3,7)
betas=(-0.999,-0.9,-0.6,-0.25,0,0.25,0.6,0.9,0.999)
angles=(0.001,pi/8,pi/4,pi/2,2,5*pi/6,pi-0.001)
curve=(-2*pi,-pi,-1,-0.1,0,pi/2,pi,2*pi,4*pi)
radii=(-1,0,0.01,1,3)
vectors=((0,0),(1,0),(0,1),(-1,4),(2,-3))
tol=1e-11
dtol=1e-8
h=0.0005
inputs=dict(times=times,ratios=ratios,etas=etas,betas=betas,angles=angles,curve=curve,
            radii=radii,vectors=vectors,scaledTolerance=tol,scaledDerivativeTolerance=dtol,
            derivative='5-point central, h=0.0005 in eta, h=0.0005*(1-abs(b)) in beta')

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

def cayley(q):
    return (q+1j)/(q-1j)

def inverse(z):
    return 1j*(z+1)/(z-1)

def theta(t):
    return 2*math.atan(math.exp(-t))

def undo(a):
    return math.log(1/math.tan(a/2))

def compose(a,b):
    return 2*math.atan(math.tan(a/2)*math.tan(b/2))

def sech(x):
    return 1/math.cosh(x)

def derivative(f,x,step=h):
    return (f(x-2*step)-8*f(x-step)+8*f(x+step)-f(x+2*step))/(12*step)

for a,b in itertools.product(times,repeat=2):
    key=(a,b)
    q=math.sqrt(a/b)
    scale=math.sqrt(a*b)
    beta=(a-b)/(a+b)
    d=2*scale/(a+b)
    z=complex(beta,d)
    t=(math.log(a)-math.log(b))/2
    check('beta',key,beta,math.tanh(t))
    check('clockD',key,d,sech(t))
    check('ratioQ',key,q,math.exp(t))
    check('scaleT',key,scale,math.exp((math.log(a)+math.log(b))/2))
    check('eulerZ',key,z,cmath.rect(1,theta(t)))
    check('beta_sq_add_clockD_sq',key,beta**2+d**2,1)
    check('ratioQ_pos',key,q>0)
    check('scaleT_pos',key,scale>0)
    check('beta_eq_ratioQ',key,beta,(q*q-1)/(q*q+1))
    check('clockD_eq_ratioQ',key,d,2*q/(q*q+1))
    check('scale_mul_ratioQ',key,scale*q,a)
    check('scale_div_ratioQ',key,scale/q,b)
    check('eulerZ_eq_cayleyZ',key,z,cayley(q))
    check('timesEquivScaleRatio',('left',a,b),math.dist((scale*q,scale/q),(a,b)),0)
    check('timesEquivScaleRatio',('right',a,b),math.dist((math.sqrt((a*b)*(a/b)),math.sqrt((a*b)/(a/b))),(a,b)),0)

for q in ratios:
    z=cayley(q)
    check('cayleyZ',q,z,complex(q*q-1,2*q)/(q*q+1))
    check('invCayley_cayleyZ',q,inverse(z),q)
    check('cayleyZ_norm_eq_one',q,abs(z),1)
    if q>0:
        check('cayleyZ_im_pos',q,z.imag>0)
        check('rapidity',q,math.log(q),-math.log(1/q))
        check('ratioEquivRapidity',('left',q),math.exp(math.log(q)),q)
for z in (0,-1,1j,-1j,3+4j,-2+5j,0.02-0.7j):
    check('invCayley',str(z),inverse(z),1j+2j/(z-1))

for t in etas:
    a=theta(t)
    cot=1/math.tan(a/2)
    d=sech(t)
    check('eulerAngle',t,a,math.atan2(d,math.tanh(t)))
    check('eulerAngle_mem_Ioo',t,0<a<pi)
    check('cos_eulerAngle',t,math.cos(a),math.tanh(t))
    check('sin_eulerAngle',t,math.sin(a),d)
    check('exp_I_eulerAngle',t,cmath.exp(1j*a),cayley(math.exp(t)))
    check('eulerAngle_neg',t,theta(-t),pi-a)
    check('cot_half_eulerAngle',t,cot,math.exp(t))
    check('log_cot_half_eulerAngle',t,math.log(cot),t)
    check('ratioEquivRapidity',('right',t),math.log(math.exp(t)),t)
    check('rapidityEquivEulerAngle',('left',t),undo(a),t)
    check('complex_cos_I_mul',t,cmath.cos(1j*t),math.cosh(t))
    check('complex_sin_I_mul',t,cmath.sin(1j*t),1j*math.sinh(t))
    for label,fun,target in [('beta_rapidity',math.tanh,d*d),('clockD_rapidity',sech,-math.tanh(t)*d),
            ('eulerAngle_rapidity',theta,-d),('circle_invariant',lambda x:math.tanh(x)**2+sech(x)**2,0),
            ('lightcone_invariant',lambda x:math.exp(x)*math.exp(-x),0)]:
        check('hasDerivAt_'+label,t,derivative(fun,t),target,dtol)
for b in betas:
    d=math.sqrt(1-b*b)
    for label,fun,target in [('eulerAngle',math.acos,-1/d),
            ('rapidity',lambda x:math.log((1+x)/(1-x))/2,1/(1-b*b)),
            ('clockD',lambda x:math.sqrt(1-x*x),-b/d)]:
        check('hasDerivAt_'+label+'_beta',b,derivative(fun,b,h*(1-abs(b))),target,dtol)
for a in angles:
    check('rapidityEquivEulerAngle',('right',a),theta(undo(a)),a)
    check('eulerComp_identity',a,compose(a,pi/2),a)
    check('eulerComp_inverse',a,compose(a,pi-a),pi/2)
    for b in angles:
        check('eulerComp',(a,b),compose(a,b),theta(undo(a)+undo(b)))
check('eulerComp_ne_add',pi/2,abs(compose(pi/2,pi/2)-pi)>1)

J=((0,-1),(1,0))
K=((0,-1),(-1,0))
def mv(A,u):
    return tuple(sum(x*y for x,y in zip(row,u)) for row in A)

def det(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]

for x,y in vectors:
    u=(x,y)
    check('genJ',u,mv(J,u),(-y,x))
    check('genK',u,mv(K,u),(-y,-x))
    check('genJ_sq',u,mv(J,mv(J,u)),(-x,-y))
    check('genK_sq',u,mv(K,mv(K,u)),u)
check('genJ_not_similar_genK','similarity preserves determinant',det(J)!=det(K))

def spiral(r,a):
    return r*cmath.exp((2*math.log(phi)/pi+1j)*a)
for r,a in itertools.product(radii,curve):
    check('goldenSpiral',(r,a),spiral(r,a),cmath.rect(r*phi**(2*a/pi),a))
    check('goldenSpiral_quarter',(r,a),spiral(r,a+pi/2),1j*phi*spiral(r,a))
    if r>0:
        check('goldenSpiral_norm',(r,a),abs(spiral(r,a)),r*math.exp(2*math.log(phi)/pi*a))
        for b in curve:
            if b>a:
                check('goldenSpiral_injective',(r,a,b),abs(spiral(r,b))>abs(spiral(r,a)))
for a in curve:
    check('unit_circle_proj_not_injective',(a,a+2*pi),cmath.exp(1j*a),cmath.exp(1j*(a+2*pi)))
check('golden_step_one','beta',(phi*phi-1)/(phi*phi+1),1/math.sqrt(5))
check('golden_step_one','D',2*phi/(phi*phi+1),2/math.sqrt(5))
negative={
    'zero ratio violates open half circle':cayley(0).imag==0,
    'negative ratio lies below the real axis':cayley(-1).imag<0,
    'zero radius collapses the spiral':spiral(0,1)==spiral(0,2),
    'endpoint beta has no finite inverse slope':1-1**2==0,
    'swapping times changes recovered beta sign':(4-1)/(4+1)!= (1-4)/(1+4),
    'ordinary angle addition fails at identity':abs(compose(pi/2,pi/2)-pi)>1,
    'wrong inverse Cayley sign reverses ratio':abs(-inverse(cayley(2))-2)>1,
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256=sha(src),scriptSha256=sha(Path(__file__)),inputs=inputs,
    scope='Numerical probes only. Five-point derivatives and sampled injectivity are not universal proofs.',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
