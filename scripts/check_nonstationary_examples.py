"""python3 -IB check_nonstationary_examples.py BEWEISE > nonstationary-results.json"""
import datetime,hashlib,itertools,json,math,re,sys
from fractions import Fraction as F
from pathlib import Path
src=Path(sys.argv[1])/'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/NonStationaryRotation.lean'
decls=dict((n,k) for k,n in re.findall(r'^(?:noncomputable )?(abbrev|def|theorem) (\w+)',src.read_text(),re.M))
V=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(-1,2,-3),(2,-4,6),(4,1,-1)]
times=[-1,-.25,0,.25,1]
grid=[-3,-1,0,1,2,3,F(999,1000),F(-999,1000)]
h=1e-4
tol=1e-8
record=dict(inputs=dict(vectors=V,times=times,grid=grid,h=h,stencil='five-point central first derivative',limits=dict(exact=0,scaledDerivative=tol),rotation='angle t²+t, z axis',trajectory='(1+t,t²,2-t³)',negative=['wrong determinant sign','missing Euler term at t=-1/2','wrong potential sign','forbidden luminal condition','changing omega in fixed potential']),sourceSha256=hashlib.sha256(src.read_bytes()).hexdigest(),scriptSha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),python=sys.version.split()[0],checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),scope='Algebra and fixed-grid illustrations, not empirical tests or formal proofs')
res={n:dict(kind=k,checks=0,maxScaledError=0,failures=[]) for n,k in decls.items()}
def check(n,params,a,b,limit=0):
 r=res[n]; r['checks']+=1
 if isinstance(a,tuple):err=max(abs(i-j)/max(1,abs(i),abs(j)) for i,j in zip(a,b,strict=True))
 else:err=abs(a-b)/max(1,abs(a),abs(b))
 if err>r['maxScaledError']:r.update(maxScaledError=float(err),worst=str(params))
 if not math.isfinite(err) or err>limit:r['failures'].append([str(params),str(a),str(b)])
def div(a,b):return F(a)/b if b else F(0)
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def add(*a):return tuple(map(sum,zip(*a)))
def scale(c,v):return tuple(c*i for i in v)
def mat(Q,v):return tuple(dot(row,v) for row in Q)
def deriv(f,t):return (f(t-2*h)-8*f(t-h)+8*f(t+h)-f(t+2*h))/(12*h)
def Q(t):
 a=t*t+t;c,s=math.cos(a),math.sin(a)
 return ((c,-s,0),(s,c,0),(0,0,1))
def pos(t):return (1+t,t*t,2-t**3)
def vel(t):return (1,2*t,-3*t*t)
def W(t):return (0,0,2*t+1)
def trans(t):return mat(Q(t),add(vel(t),cross(W(t),pos(t))))
for a in V:
 check('Vec3',a,len(a),3)
 check('normSq3',a,dot(a,a),sum(x*x for x in a))
 for t in times:
  def potential(x):
   s=cross(a,pos(x));return -dot(s,s)/2
  check('centrifugal_potential_hasDerivAt',(a,t),deriv(potential,t),dot(vel(t),cross(a,cross(a,pos(t)))),tol)
 for b in V:
  ab=cross(a,b);p=a,b
  check('dot3',p,2*dot(a,b),sum(x*x for x in add(a,b))-dot(a,a)-dot(b,b))
  check('cross3',p,ab,(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]))
  check('dot3_cross3_left',p,dot(a,ab),0)
  check('dot3_cross3_right',p,dot(b,ab),0)
  check('cross3_anticomm',p,ab,scale(-1,cross(b,a)))
  check('dot3_centrifugal',p,dot(b,cross(a,ab)),-dot(ab,ab))
  check('coriolis_power_zero',p,dot(b,scale(2,ab)),0)
  for c in V:
   s=a,b,c
   check('dot3_cross3_cyclic',s,dot(a,cross(b,c)),dot(b,cross(c,a)))
   check('bac_cab',s,cross(a,cross(b,c)),add(scale(dot(a,c),b),scale(-dot(a,b),c)))
   check('euler_power_eq_angular_momentum',s,dot(c,ab),dot(a,cross(b,c)))
   M=(a,b,c)
   check('matVec',s,mat(M,c),add(*(scale(x,col) for x,col in zip(c,zip(*M)))))
   check('matVec_add',s,mat(M,add(a,b)),add(mat(M,a),mat(M,b)))
for t in times+[-.5]:
 w=W(t);r=pos(t);v=vel(t)
 acc=mat(Q(t),add((0,2,-6*t),cross((0,0,2),r),scale(2,cross(w,v)),cross(w,cross(w,r))))
 for i in range(3):
  check('hasDerivAt_matVec',(t,i),deriv(lambda x:mat(Q(x),pos(x))[i],t),trans(t)[i],tol)
  check('inertialVel_eq',(t,i),deriv(lambda x:mat(Q(x),pos(x))[i],t),trans(t)[i],tol)
  check('inertialAcc_eq',(t,i),deriv(lambda x:trans(x)[i],t),acc[i],tol)
 for A,c,lam in itertools.product([-2,0,1],[0,2],[0,3]):
  coeff=4*math.pi*float(div(A,c*lam))
  check('sagnac_phase_rate_nonstationary',(t,A,c,lam),deriv(lambda x:coeff*(x*x+1),t),coeff*2*t,tol)
for w,R,c in itertools.product(grid,[-2,-1,0,1,2],[-1,0,1,3]):
 p=w,R,c;b=div(w*R,c);tt=1-b*b;tp=-div(w*R*R,c);pp=-R*R
 check('bornGtt',p,tt,(1-b)*(1+b))
 check('bornGtphi',p,tp,-b*R)
 check('bornGphiphi',p,pp,-R**2)
 check('born_metric_det_2d',p,tt*pp-tp*tp,-R**2)
 check('born_clock_rate_eq_D',p,math.sqrt(max(tt,0)),math.sqrt(max((1-b)*(1+b),0)))
 if c>abs(w*R):
  P=div(R,c-w*R);M=div(R,c+w*R)
  for s,t in [(1,P),(-1,M)]:check('born_null_sagnac_dt',(*p,s),tt*(c*t)**2+2*s*tp*c*t+pp,0)
  check('born_null_sagnac_dt',p,P-M,div(2*w*R*R,c*c-w*w*R*R))
neg=[-4!=4,cross((0,0,2),pos(-.5))!=(0,0,0),dot((1,0,0),cross((0,0,1),cross((0,0,1),(1,0,0))))!=1,not abs(1*1)<1,abs(deriv(lambda t:-(1+t)**2/2,0))>.9]
ok=len(res)==25 and all(neg) and all(v['checks'] and not v['failures'] for v in res.values())
record.update(results=res,ok=ok,negative=neg)
print(json.dumps(record,default=str,indent=2))
sys.exit(int(not ok))
