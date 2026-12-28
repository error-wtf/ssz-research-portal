"""Static M1 tests. Python 3, SymPy and SciPy. Units G=c=ell=K=1."""
import json
from math import exp, log, pi, sqrt
from scipy.integrate import solve_ivp
import sympy as s
import numpy as np

def star(rc,method,r0):
    # rest-density polytrope, n=1. Enthalpy h=log(1+2 rho0).
    # The hydrostatic first integral is h+y=h_c (central gauge).
    hc=log(1+2*rc)
    c=4*pi*(rc+4*rc**2)/3
    def rhs(x,z):
        y,q=z
        r=exp(x)
        rho0=max(0.,(exp(hc-y)-1)/2)
        b2=(exp(y)*q/r)**2
        src=4*pi*r*r*exp(-2*y)*(rho0+4*rho0**2)
        return q,(src-q*(1+b2*(3*q-2)))/(1+6*b2)
    def surface(x,z):
        return z[0]-hc
    sol=solve_ivp(rhs,(log(r0),28.),(c*r0*r0/2,c*r0*r0),events=surface,
                  method=method,rtol=2e-11,atol=2e-14,max_step=.08)
    assert sol.success and len(sol.t_events[0])==1
    y,q=sol.y[:,-1]
    assert 0<q<1e-8
    R=exp(sol.t_events[0][0]-hc)
    # y_inf=y+q+O(b²q), mu=lim r*q*exp(-y_inf)
    return R,exp(28-y-q)*q,sol.y_events[0][0][1].item()

def algebra():
    w,x,t=s.symbols('w x t')
    # Revert w=u exp(-u), then evaluate lapse squared.
    u=w+w**2+3*w**3/2
    assert s.series(u*s.exp(-u),w,0,4).removeO()==w
    assert s.series(s.exp(-2*u),w,0,4).removeO()==1-2*w-w**3/3
    # Invariant impact expansion. z=x sin(t)=u/n(u); n is the optical index.
    for n,expected in [(s.exp(2*w),4*x+4*s.pi*x**2+48*x**3),
                       ((1+w/2)**3/(1-w/2),4*x+15*s.pi*x**2/4+128*x**3/3)]:
        a=s.Integer(0)
        for _ in range(3):
            a=s.series(x*n.subs(w,a),x,0,4).removeO()
        f=1/(1-w*s.diff(n,w)/n)
        g=s.series(f.subs(w,a)-1,x,0,4).removeO()
        assert s.expand(2*s.integrate(g.subs(x,x*s.sin(t)),(t,0,s.pi/2))-expected)==0
    M,O,d,K=s.symbols('M O d K', positive=True)
    G4=M**2*O**2/2
    Z=M**2/(2*G4)*(K+3*(M**2*O*d)**2/G4)
    assert s.simplify(Z-K/O**2-6*M**2*(d/O)**2)==0
    assert s.simplify(Z.subs(K,-7*M**2*d**2))<0

if __name__=='__main__':
    algebra()
    rows=[]
    for rc in (.001,.01,.1,.3,1.,3.,10.):
        a,b=star(rc,'DOP853',1e-6),star(rc,'Radau',1e-7)
        np.testing.assert_allclose(a,b,rtol=1e-6,atol=1e-10)
        rows.append(dict(rest_density=rc,R=a[0],mu=a[1],q_surface=a[2],
                         max_relative_difference=float(max(abs(np.array(a)/b-1)))))
    print(json.dumps(rows,indent=2))
