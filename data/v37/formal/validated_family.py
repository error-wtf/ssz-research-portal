"""Rigorous finite-IVP enclosure. Requires python-flint. Run without -O."""
import json, flint
from flint import arb as A, arb_series as Series, ctx
from fractions import Fraction
if not __debug__:
    raise RuntimeError("Assertions are proof obligations")
ctx.prec = 160
ORDER = 10
ctx.cap = ORDER+1
H = A(1)/256
ZERO = A(0)

def change(x,y,p,L2):
    k = (y*2).exp()*L2*x**3
    return (k*p**3*(3*x*p-8))/(1+6*k*x*p**2)

def jet(x,y,p,L2):
    Y,P = [y],[p]
    for j in range(ORDER):
        der = change(Series([x,1],j+1),Series(Y,j+1),Series(P,j+1),L2)
        Y.append(-P[j]/(j+1))
        P.append(der[j]/(j+1))
    return Y,P

def evaluate(poly,h):
    r = poly[-1]
    for a in reversed(poly[:-1]):
        r = r*h + a
    return r

def step(x,y,p,L2):
    d = ZERO.union(H)
    X = x+d
    # Validated full-step tube by strict first-exit test.
    Y,P = y+A(0,2*H), p+A(0,4*H)
    assert P>0 and (1+6*L2*(2*Y).exp()*X**4*P**2)>0
    assert Y.contains_interior(y-d*P)
    assert P.contains_interior(p+d*change(X,Y,P,L2))
    ys,ps = jet(x,y,p,L2)
    ry,rp = jet(X,Y,P,L2)
    ys[-1],ps[-1] = ry[-1],rp[-1]
    def state(h):
        w = x+h
        v,u = evaluate(ys,h),evaluate(ps,h)
        q = w*u
        t = L2*(2*v).exp()*w**4*u**2
        F = (1+t*(3*q-2))/(1+6*t)
        S = 2*(1-q)*(1-2*q)-F
        return (q-A(1)/2, -S, q, F, w, v, u)
    return state

def isolate(state,i,L2):
    D = ZERO.union(H)
    broad = state(D)
    assert all(v.is_finite() for v in broad)
    if not broad[i].contains(0):
        return None
    _,_,q,F,w,y,p = broad
    dp = change(w,y,p,L2)
    dq = p+w*dp
    t = L2*(2*y).exp()*w**4*p**2
    dt = L2*(2*y).exp()*w**3*p*(4*p+2*w*dp-2*w*p**2)
    dF = (3*dq*t*(1+6*t)+(3*q-8)*dt)/(1+6*t)**2
    slope = (dq, (6-8*q)*dq + dF)[i]
    assert slope>0 or slope<0, (i,slope,w)
    a,b = ZERO,H
    fa,fb = state(a)[i],state(b)[i]
    if (fa>0 and fb>0) or (fa<0 and fb<0):
        return None
    assert fa<0 and fb>0, (fa,fb)
    for _ in range(32):
        m = (a+b)/2
        val = state(m)[i]
        if val<0:
            a = m
        elif val>0:
            b = m
        else:
            break
    _,_,q,F,w,y,p = state(a.union(b))
    assert w.rad()<A(1)/10**8
    if i:
        assert q>0 and q<A(1)/2
    else:
        assert F>0
    out = {'w': str(w), 'R_over_mu': str((-y).exp()/w)}
    if not i:
        out.update(impact_over_mu=str((-2*y).exp()/w), Lambda_over_Omega=str(F.sqrt()))
    return out

def run(L,steps=384):
    L2=L*L
    y,p=ZERO,A(1)
    first=[None,None]
    assert steps*H==A(3)/2
    for j in range(steps):
        s=step(j*H,y,p,L2)
        for i in range(2):
            if first[i] is None:
                first[i]=isolate(s,i,L2)
        *_,y,p = s(H)
        assert p>0
    return {'light':first[0],'marginal':first[1],'y_end':str(y),'p_end':str(p)}

if __name__=='__main__':
    # Limit branch is elementary, including the ring on a mesh boundary.
    u = (3-A(5).sqrt())/4
    data = {'0': {'light': {'w': str(A(1)/2),
                           'R_over_mu': str(2*(A(1)/2).exp()),
                           'impact_over_mu': str(2*A(1).exp()),
                           'Lambda_over_Omega': str(A(1))},
                  'marginal': {'w': str(u),'R_over_mu': str(u.exp()/u)},
                  'y_end':str(-A(3)/2),'p_end':str(A(1))}}
    for value in ['2.7124744254','0.1','0.5','1','2','3','4','5','10']:
        rational=Fraction(value)
        data[value]=run(A(rational.numerator)/rational.denominator)
        print(value,data[value],flush=True)
    print(flint.__version__)
    with open('validated_family.json','w') as f:
        json.dump(data,f,indent=2)
