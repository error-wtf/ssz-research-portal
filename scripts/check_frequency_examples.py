"""Finite samples of reciprocal-frequency identities. Pass the beweise checkout argument."""
import datetime, hashlib, itertools, json, math, re, sys
from fractions import Fraction as F
from pathlib import Path

src=Path(sys.argv[1])/'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DynamicReciprocalFrequencyReconstruction.lean'
decls=re.findall(r'^(?:noncomputable )?(def|structure|theorem) (\w+)',src.read_text(),re.M)
results={n:dict(kind=k,module=src.stem,checks=0,maxScaledError=0,failures=[]) for k,n in decls}
assert len(results)==59
ratios=tuple(map(F,['1/100','1/4','1/2','2/3','1','7/6','2','8','100']))
reference=tuple(map(F,['1/1000','1','10','1000000']))
counts=(0,1,2,4,9,10,101,1000000)
times=(-3,-1,-0.5,0,0.5,1,2)
scales=(-2,0,1,3)
intervals=((-2,2),(0,1),(1,0),(0,0),(-3,-0.5))
profiles={
    'zero':(lambda t:0,lambda t:0),
    'constant':(lambda t:math.log(2),lambda t:0),
    'linear':(lambda t:t,lambda t:1),
    'quadratic':(lambda t:0.25*t*t-0.5,lambda t:0.5*t),
    'sine':(lambda t:math.sin(2*t),lambda t:2*math.cos(2*t)),
}
tol=1e-10
dtol=1e-8
h=0.0005
steps=1024
inputs=dict(ratios=ratios,reference=reference,counts=counts,times=times,scales=scales,intervals=intervals,
            rapidities=['0','log(2)','t','t²/4−1/2','sin(2t)'],scaledTolerance=tol,
            derivative='five-point central',derivativeStep=h,scaledDerivativeTolerance=dtol,simpsonN=steps)

def check(name,key,got,want=True,limit=tol):
    row=results[name]
    row['checks']+=1
    if isinstance(got,float):
        error=abs(got-want)/max(1,abs(want))
        row['maxScaledError']=max(error,row['maxScaledError'])
        ok=error<=limit
    else:
        ok=got==want
    if not ok:
        row['failures'].append(dict(inputs=key,actual=str(got),expected=str(want)))

def valid(p,m,f):
    return min(p,m,f)>0 and p*m==f*f

def recover(p,m):
    r=math.sqrt(p*m)
    return (p-m)/(p+m),(p+m)/(2*r),2*r/(p+m),math.log(p/m)/2

def sech(x):
    return 1/math.cosh(x)

def derivative(fn,t):
    return (fn(t-2*h)-8*fn(t-h)+8*fn(t+h)-fn(t+2*h))/(12*h)

def integral(fn,a,b):
    return (b-a)/(3*steps)*math.fsum((1 if j in (0,steps) else 4 if j%2 else 2)*
                                      fn(a+(b-a)*j/steps) for j in range(steps+1))

for u,f in itertools.product(ratios,reference):
    key=(u,f)
    p,m=f*u,f/u
    b,g,d,eta=recover(p,m)
    check('RecipDoppler',key,valid(p,m,f))
    check('ofRatio',key,(p/f,f/m,p*m),(u,u,f*f))
    check('betaRec',key,b,1-2*m/(p+m))
    check('gammaRec',key,g,float((u+1/u)/2))
    check('dRec',key,d,float(2/(u+1/u)))
    check('rapidityRec',key,eta,(math.log(p)-math.log(m))/2)
    check('fSum_pos',key,p+m>0)
    check('sqrt_fPlus_fMinus',key,math.sqrt(p*m),float(f))
    check('betaRec_lt_one',key,b<1)
    check('neg_one_lt_betaRec',key,b>-1)
    check('betaRec_mem_Ioo',key,-1<b<1)
    check('betaRec_mem_Icc',key,-1<=b<=1)
    check('gammaRec_eq_div',key,g,float((p+m)/(2*f)))
    check('dRec_eq_div',key,d,float(2*f/(p+m)))
    check('gammaRec_pos',key,g>0)
    check('dRec_pos',key,d>0)
    check('dRec_eq_inv_gammaRec',key,d,1/g)
    check('betaRec_sq_add_dRec_sq',key,float(b*b)+d*d,1)
    check('one_le_gammaRec',key,(p+m)**2>=4*p*m and g>=1)
    check('ratio_eq',key,(1+b)/(1-b),p/m)
    check('artanh_betaRec',key,math.atanh(b),eta)
    check('betaRec_eq_tanh_rapidity',key,math.tanh(eta),float(b))
    check('dRec_eq_sqrt_one_sub_betaRec_sq',key,d,math.sqrt(1-b*b))
    check('gammaRec_eq_cosh_rapidity',key,g,math.cosh(eta))
    check('betaRec_ofRatio',key,b,(u*u-1)/(u*u+1))
    check('gammaRec_ofRatio',key,g,float((u*u+1)/(2*u)))
    check('rapidityRec_ofRatio',key,eta,math.log(u))

for n,m in itertools.product(counts,repeat=2):
    phase=math.sqrt(n*m)
    check('tickPhase',(n,m),phase,math.sqrt(n)*math.sqrt(m))
    if n*m:
        check('tickD_pos',(n,m),2*phase/(n+m)>0)
    for f in reference:
        key=(n,m,f)
        mean=(n+m)/(2*f)
        proper=phase/f
        check('tickMeanTime',key,mean,(n/f+m/f)/2)
        check('tickProperTime',key,proper,math.sqrt((n/f)*(m/f)))
        check('tickPhase_eq_f0_mul_tickProperTime',key,float(f)*proper,phase)
        if not n*m:
            continue
        u=math.sqrt(n/m)
        p,q=f*u,f/u
        b,g,d,eta=recover(p,q)
        check('ofTicks',key,p/q,n/m)
        check('ofTicks',key,p*q,float(f*f))
        check('betaRec_ofTicks',key,b,(n-m)/(n+m))
        check('dRec_ofTicks',key,d,2*phase/(n+m))
        check('gammaRec_ofTicks',key,g,(n+m)/(2*phase))
        check('tickProperTime_eq_meanTime_div_tickGamma',key,proper,float(mean)/((n+m)/(2*phase)))
        check('gammaRec_mul_tickProperTime_eq_tickMeanTime',key,g*proper,float(mean))

for x in (*times,-10,10):
    check('sech',x,sech(x),2/(math.exp(x)+math.exp(-x)))
    check('sech_sq_eq_one_sub_tanh_sq',x,sech(x)**2,1-math.tanh(x)**2)

def run_profile(name,eta,rate,f):
    def pair(t):
        return f*math.exp(eta(t)),f*math.exp(-eta(t))
    def state(t):
        return recover(*pair(t))
    for t in times:
        key=(name,f,t)
        p,m=pair(t)
        x=eta(t)
        dp=p*rate(t)
        dm=-m*rate(t)
        b,g,d,r=state(t)
        check('DynRecipDoppler',key,min(p,m,f)>0)
        check('DynRecipDoppler',key,p*m,f*f)
        check('atTime',key,max(abs(p/f-math.exp(x)),abs(f/m-math.exp(x))),0)
        check('betaDyn',key,b,math.tanh(x))
        check('gammaDyn',key,g,math.cosh(x))
        check('dDyn',key,d,sech(x))
        check('rapidityDyn',key,r,x)
        check('betaDyn_eq_tanh_rapidityDyn',key,b,math.tanh(r))
        check('gammaDyn_eq_cosh_rapidityDyn',key,g,math.cosh(r))
        check('dDyn_eq_inv_gammaDyn',key,d,1/g)
        rate_beta=2*(m*dp-p*dm)/(p+m)**2
        rate_eta=(dp/p-dm/m)/2
        rate_chain=sech(r)**2*rate_eta
        db=derivative(lambda u:state(u)[0],t)
        check('hasDerivAt_betaDyn',key,db,rate_beta,dtol)
        check('hasDerivAt_rapidityDyn',key,derivative(lambda u:state(u)[3],t),rate_eta,dtol)
        check('hasDerivAt_tanh_chain',key,derivative(lambda u:math.tanh(eta(u)),t),sech(x)**2*rate(t),dtol)
        check('hasDerivAt_betaDyn_sech',key,db,rate_chain,dtol)
        for c in scales:
            accel=derivative(lambda u:c*state(u)[0],t)
            check('hasDerivAt_coordAccel',(*key,c),accel,c*rate_beta,dtol)
            check('hasDerivAt_coordAccel_sech',(*key,c),accel,c*rate_chain,dtol)
        check('properTimeIntegrand',key,d,math.sqrt(1-b*b))
        check('properTimeIntegrand_eq',key,d,2*f/(p+m))
        check('properTimeIntegrand_eq_inv_gammaDyn',key,d,1/g)
    for a,b in intervals:
        key=(name,f,a,b)
        value=integral(lambda u:state(u)[2],a,b)
        check('integral_properTime_eq',key,value,integral(lambda u:2*f/sum(pair(u)),a,b))
        if name=='linear':
            check('integral_properTime_eq',key,value,math.atan(math.sinh(b))-math.atan(math.sinh(a)))
        if name in ('zero','constant'):
            check('integral_properTime_eq',key,value,(b-a)*sech(eta(a)))

for name,(eta,rate) in profiles.items():
    for f in reference:
        run_profile(name,eta,rate,float(f))
negative={
    'wrong frequency product violates the structure':not valid(4,1,1),
    'negative frequencies violate positivity even with correct product':not valid(-4,-1,2),
    'nonpositive reference rejected':not valid(4,1,-2),
    'independent fixed reference cannot replace wrong product':recover(4,1)[2]!=2/5,
    'one zero count breaks strict range':(4-0)/(4+0)==1,
    'zero reference breaks phase identity under totalized division':math.sqrt(4*1)!=0*0,
    'sign reversal changes rapidity':recover(4,1)[3]>0>recover(1,4)[3],
    'wrong sign in logarithmic derivative fails at eta=t=0':(1+(-1))/2!=1,
    'changing reference loses fixed product across time':not valid(2*math.exp(1),2*math.exp(-1),1),
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256=sha(src),scriptSha256=sha(Path(__file__)),dependencySha256=sha(src.with_name('DiscreteSagnacTicks.lean')),
    inputs=inputs,scope='Exact rational static probes supplemented by floating point checks. Dynamic samples use fixed reference frequencies, five smooth rapidity profiles, finite differences and oriented Simpson quadrature. No universal or empirical proof.',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
