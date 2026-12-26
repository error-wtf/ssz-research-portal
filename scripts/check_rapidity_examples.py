"""Independent fixed-grid checks. python3 -IB check_rapidity_examples.py ../beweise > examples.json"""
from fractions import Fraction as F
import math, json, hashlib, sys, re
from pathlib import Path
from datetime import datetime, timezone
from itertools import product
root=Path(__file__).parent
rows=root.parent/'data/proof-atlas/evidence/rapidity-chart/inputs.json'
module=Path(sys.argv[1])/'forschung/ssz/carmen-core/CarmenCore/RapidityChart.lean'
transfer=module.with_name('RelativePhase.lean')
names={n.split('.')[-1] for n in json.loads(rows.read_bytes())['names']}
source_names=set(re.findall(r'^(?:theorem|def) (chart\w+)',module.read_text(),re.M))
assert names==source_names and len(names)==43,(names^source_names,len(names))
B=list(map(F,['-999/1000','-4/5','-3/5','-1/4','-1/10000','0','1/10000','1/4','3/5','4/5','999/1000']))
X=B+list(map(F,[-3,-1,1,3]))
H=list(map(F,['1/1000','1/4','1','4','1000']))
N=[0,1,2,3,7,16]
V=[(F(x),F(y)) for x,y in [(0,0),(1,1),(1,-1),(3,-2),(-2,5)]]
inputs=dict(interior=B,extended=X,positive=H,indices=N,vectors=V,derivative='five-point stencil, h=(1-|b|)/1000',scaled_error='abs(lhs-rhs)/max(1,abs(lhs),abs(rhs))',limits={'fraction':0,'float':1e-10,'derivative':1e-8},negativeControls=['ratio at +1','inverse at -1','empty series','zero denominator transfer','wrong transfer scale','negative ratio'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={p.name:sha(p) for p in (rows,module,transfer,Path(__file__))}
out={n:dict(checks=0,maxScaledError=0,failures=[]) for n in sorted(names)}
def check(n,params,a,b,t='fraction'):
    r=out[n]
    err=float(abs(a-b)/max(1,abs(a),abs(b)))
    if err>r['maxScaledError']:r.update(maxScaledError=err,worst=str(params))
    if not math.isfinite(err) or err>inputs['limits'][t]:r['failures'].append(dict(input=str(params),observed=str(a),expected=str(b)))
    r['checks']+=1
def div(a,b):return F(a)/b if b else F(0)
def log(x):return math.log(abs(x)) if x else 0.
def R(b):return div(1+b,1-b)
def J(r):return div(r-1,r+1)
def E(b):return div(1,1-b*b)
def O(b):return div(b,1-b*b)
def A(b):return (log(1+b)-log(1-b))/2
def I(b):return A(b)/float(b) if b else 1.
def M(u,v):return u[0]*v[0]-u[1]*v[1]
def T(b,d,u):return div(u[0]+b*u[1],d),div(u[1]+b*u[0],d)
def S(b,n):return sum((b**(2*k)/F(2*k+1) for k in range(n)),F())
for b in X:
    check('chartRatio',b,R(b),2*div(1,1-b)-1 if b!=1 else 0)
    check('chartInverse',b,J(b),1-2*div(1,1+b) if b!=-1 else 0)
    check('chartEven',b,E(b),div(1,(1-b)*(1+b)))
    check('chartOdd',b,O(b),b*E(b))
    check('chart_even_reverse',b,E(-b),E(b))
    check('chart_odd_reverse',b,O(-b),-O(b))
    alt=math.atanh(float(b)) if abs(b)<1 else math.atanh(float(1/b)) if abs(b)>1 else math.copysign(math.log(2)/2,b)
    for n,u,v in [('chartEta',A(b),alt),('chartIsotropic',I(b),alt/float(b) if b else 1.),('chart_eta_reverse',A(-b),-A(b)),('chart_isotropic_reverse',I(-b),I(b)),('chart_beta_isotropic',float(b)*I(b),A(b))]:
        check(n,b,u,v,'float')
    for n in N:
        g=sum(b**(2*k) for k in range(n))
        h=F(0)
        for k in reversed(range(n)):h=h*b*b+F(1,2*k+1)
        for key,x,y in [('chartSeries',S(b,n),h),('chartGeom',g,n if abs(b)==1 else div(1-b**(2*n),1-b*b)),('chart_series_reverse',S(-b,n),S(b,n)),('chart_geom_finite_remainder',(1-b*b)*g,1-b**(2*n)),('chart_coeff_inverse',(2*n+1)*(b/(2*n+1)),b),('chart_coeff_roundtrip',((2*n+1)*b)/(2*n+1),b)]:
            check(key,(b,n),x,y)
for n in N[1:]:check('chart_series_zero',n,S(F(),n),1)
check('chart_eta_zero',0,A(0),0)
check('chart_isotropic_zero',0,I(0),1)
for b in B:
    for key,u,v in [('chart_ratio_positive',R(b)>0,True),('chart_inverse_ratio',J(R(b)),b),('chart_ratio_reverse',R(-b)*R(b),1),('chart_reconstruct_beta',O(b)/E(b),b),('chart_norm_hyperbola',E(b)**2-O(b)**2,E(b)),('chart_directed_plus',E(b)+O(b),1/(1-b)),('chart_directed_minus',E(b)-O(b),1/(1+b))]:
        check(key,b,u,v)
    if b:
        check('chart_even_noninjective',b,b!=-b and E(-b)==E(b),True)
        check('chart_isotropic_noninjective',b,b!=-b and I(-b)==I(b),True)
    check('chart_eta_exp_ratio',b,math.exp(2*A(b)),float(R(b)),'float')
    h=(1-abs(b))/1000
    for key,f in [('chart_eta_derivative',A),('chart_beta_isotropic_derivative',lambda x:float(x)*I(x))]:
        slope=(f(b-2*h)-8*f(b-h)+8*f(b+h)-f(b+2*h))/(12*float(h))
        check(key,b,slope,float(E(b)),'derivative')
    for a in B:check('chart_ratio_composition',(a,b),R((a+b)/(1+a*b)),R(a)*R(b))
for p,m in product(X,repeat=2):
    a,d=(p+m)/2,(p-m)/2
    for key,x,y in [('chartPlus',a,m+(p-m)/2),('chartMinus',d,p-a),('chart_pair_product',a*a-d*d,p*m),('chart_pair_inverse',a+d,p),('chart_pair_inverse',a-d,m)]:check(key,(p,m),x,y)
for p in H:
    check('chart_inverse_sublight',p,abs(J(p))<1,True)
    check('chart_ratio_inverse',p,R(J(p)),p)
    for m in H:
        b=(p-m)/(p+m)
        check('chart_measured_inverse',(p,m),J(p/m),b)
        for sign,expected in [(-1,p),(1,m)]:check('chart_reconstruct_common_scale',(p,m,sign),(2*p*m/(p+m))/(1+sign*b),expected)
for u,v in product(V,repeat=2):
    Q=lambda x:x[0]**2-x[1]**2
    check('chartMinkowski',(u,v),M(u,v),(Q((u[0]+v[0],u[1]+v[1]))-Q(u)-Q(v))/2)
    for b in map(F,['0','3/5','-3/5','4/5','-4/5']):
        for sign in (-1,1):
            d=sign*F(math.isqrt(int(25-25*b*b)),5)
            assert d*d==1-b*b and d
            check('chart_pair_invariant',(u,v,b,d),M(T(b,d,u),T(b,d,v)),M(u,v))
negative=[R(1)==0,J(-1)==0,S(F(),0)!=1,T(1,0,(1,0))==(0,0),M(T(F(3,5),1,(1,0)),T(F(3,5),1,(1,0)))!=1,abs(J(-2))>1]
ok=all(negative) and all(v['checks'] and not v['failures'] for v in out.values())
print(json.dumps(dict(ok=ok,checkedAt=datetime.now(timezone.utc).isoformat(),python=sys.version.split()[0],pins=pins,inputs=inputs,negative=negative,scope='Numerical and rational spot checks, not a universal proof or empirical validation.',results=out),default=str,indent=2))
sys.exit(int(not ok))
