import json
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sympy as s
x=s.Symbol('x')
r=json.loads(Path('checkpoints/v2/research-audit/reports/agent_d_arb_audit.json').read_text())['true_T_compact_certificates']
assert r['m27_M40']['covered'] and r['m500_M40']['status']=='CONTRADICTION_FOUND'
d=json.loads(Path('certificates/compact_A10.json').read_text())
assert len(d)==3
def bernstein(p,l,h,n=0):
 assert n<16
 a=s.Poly(p.subs(x,l+(h-l)*x),x)
 b=[sum(a.nth(j)*comb(i,j)/comb(a.degree(),j) for j in range(i+1)) for i in range(a.degree()+1)]
 if min(b)>0:return [str(l),str(h),str(min(b))]
 return [bernstein(p,l,(l+h)/2,n+1),bernstein(p,(l+h)/2,h,n+1)]
out=[]
for t,(a,b,m) in zip(d,[(0,3,22),(3,4,27),(4,8,40)]):
 l,h=s.Rational(a,8),s.Rational(b,8)
 assert t['tau']==[str(l),str(h)] and t['M']==m
 end=F(0)
 for u,v,_ in t['P_boxes']:
  assert F(u)==end<F(v)
  end=F(v)
 assert end==F(b,16)
 for i,z in enumerate([0,s.Rational(1,4)]):
  f=10*x-20*x**2+10*x**3
  p=(1+z*f)*(27*x-4)+10-40*x+30*x*x-m*z*f*f/2
  assert s.expand(p-s.sympify(t['tests'][i]['poly']))==0
  out.append(bernstein(p,l,h))
Path('certificates/Bernstein.json').write_text(json.dumps(out,indent=2))
print('6 endpoint polynomials positive, 3 contiguous P covers')
