"""Direct Arb enclosure using one polynomial per derivative. No suite imports."""
from flint import arb as B,ctx
import json
ctx.prec=192
pi=B.pi()
assert pi>3 and pi*B(1).exp()<10 and pi*B('1.25').exp()<20
polys=[[B(-3),B(2)]]
for j in range(4):
 p=polys[-1]
 polys.append([(B('2.5')+2*i)*a-2*prev for i,(a,prev) in enumerate(zip(p+[B(0)],[B(0)]+p))])
# n>=6, powers up to 12, successive majorant ratio < 1/2
assert (B(7)/6)**12*(-B(39)).exp()<B('0.5')
tails=[B(0,(40*sum(abs(a)*10**i for i,a in enumerate(p))*6**12*(-B(108)).exp()).upper()) for p in polys]
def box(l,h):
 t=B((l+h)/2,(h-l)/2)
 e=pi*(2*t).exp()
 g=pi*(B('2.5')*t).exp()
 d=tails.copy()
 for n in range(1,6):
  v=n*n*e
  c=n*n*g*(-v).exp()
  for j,p in enumerate(polys):
   y=p[-1]
   for a in reversed(p[:-1]):y=y*v+a
   d[j]=d[j]+c*y
 if not d[0]>0:return
 a,b,c,f=[u/d[0] for u in d[1:]]
 P=a*a-b
 if not P>0:return
 Q=-2*a**3+3*a*b-c
 H=6*a**4-12*a*a*b+3*b*b+4*a*c-f
 D=-2*a-Q/P-27*t
 DP=2*P-H/P+(Q/P)**2-27
 return P,DP if h<=1/256 else D
rows=[]
def check(l,h,M,depth=0):
 v=box(l,h)
 if v and v[0]<M and v[1]>0:
  rows.append([l,h,M,str(v[0].lower()),str(v[0].upper()),str(v[1].lower())])
  return
 assert depth<22,(l,h,v)
 mid=(l+h)/2
 check(l,mid,M,depth+1)
 check(mid,h,M,depth+1)
for l,h,M in [(0,1/256,22),(1/256,3/16,22),(3/16,1/4,27),(1/4,1/2,40)]:check(l,h,M)
assert rows[0][0]==0 and rows[-1][1]==.5 and all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
print(len(rows),max(float(t.rad()) for t in tails))
with open('certificates/profile_v3.json','w') as f:json.dump(dict(tails=list(map(str,tails)),rows=rows),f)
