"""Exact polynomial bounds and independent Fourier quadrature."""
import sympy as s, mpmath as mp, json
from math import factorial
z,w,y,x=s.symbols('z w y x',real=True)
def D(p):return s.factor(2*z*s.diff(p,z))
def pos(p):
 n,d=s.fraction(s.cancel(p))
 if d.subs(z,8)<0:n,d=-n,-d
 for a in [n,d]:
  c=s.Poly(a.subs(z,8+y),y).all_coeffs()
  assert min(c)>=0 and c[-1]>0,(a,c)
p=2*z-s.Rational(5,2)-4*z/(2*z-3)
pos(p-z);pos(D(p)-4*z);pos(8*z-D(D(p)))
h=3/(2*z-3)
b=s.Integer(1)
for j in range(4):
 pos(19-h);pos(19+h)
 assert sum(abs(c)*s.Rational(1,24)**(j-i) for (i,),c in s.Poly(b,w).terms())<=10
 b=s.expand(2*w*(s.diff(b,w)-b))
 h=D(h)
assert sum(s.Rational(1,factorial(i)) for i in range(8))>s.Rational(27,10)
rho=s.Rational(3,2)**10*s.Rational(10,27)**40
B=1600*8**3*2**10*s.Rational(10,27)**24/(1-rho)
assert B<s.Rational(1,20)
assert B+3*B**2+2*B**3<s.Rational(1,10)
# Full Schur check for comparison family. P<=20, T>=27t.
f=10*x*(1-x)**2
q=27*x-4+s.diff(f,x)
for a in [q,q+f*(27*x-4-10*f)/4]:
 assert s.Poly(a).count_roots(0,1)==0 and a.subs(x,0)>0
assert 38-s.Rational(4,19)>27
mp.mp.dps=85
beta=mp.mpf(1)/4
c=mp.exp(-mp.mpf(1)/40)/mp.cosh(beta/20)
alpha=20*mp.pi+1j*beta
def theta(t):return mp.exp(-10*t*t)*(1+c*mp.cosh(t))
def FT(a):return mp.sqrt(mp.pi/10)*mp.exp(-a*a/40)*(1+c*mp.exp(mp.mpf(1)/40)*mp.cos(a/20))
def integral(a):return mp.quad(lambda t:2*theta(t)*mp.cos(a*t),[0,1,2,3,4,5,mp.inf])
res=abs(integral(alpha))
control=abs(integral(20*mp.pi))
assert res<mp.mpf('1e-72') and control>mp.mpf('1e-49')
assert abs(control-abs(FT(20*mp.pi)))<mp.mpf('1e-72')
data=dict(majorant=str(B),upper=float(B),complex_zero_residual=str(res),real_control=str(control),beta='1/4',dps=mp.mp.dps)
print(data)
with open('certificates/global_v3.json','w') as o:json.dump(data,o,indent=2)
