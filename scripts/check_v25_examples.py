"""Run with the beweise checkout as argument. Requires mpmath."""
import sys
from pathlib import Path
from mpmath import mp as m
import json,re,hashlib
m.dps=65
base=Path(sys.argv[1])
records={}
for module in ['SagnacAberration','InverseScattering']:
 raw=(base/f'forschung/ssz/phasemodelle/v25/{module}.lean').read_bytes()
 ns=re.search('namespace (.*)',raw.decode())[1]
 for kind,name in re.findall(r'^(theorem|noncomputable def) (\w+)',raw.decode(),re.M):
  records[name]=dict(name=ns+'.'+name,kind=kind,module=module,source_sha256=hashlib.sha256(raw).hexdigest(),examples=[])
def test(name,arg,inputs,lhs,rhs):
 r=records[name];r['argument']=arg
 residual=max(abs(a-b)/max(1,abs(b)) for a,b in zip(lhs,rhs,strict=True))
 if residual>m.mpf('1e-45'):raise ValueError((name,residual))
 show=lambda arr:[m.nstr(i,22) for i in arr]
 r['examples'].append(dict(inputs=inputs,observed=show(lhs),expected=show(rhs),max_scaled_error=m.nstr(residual,5)))
for l,c,v in [(3,7,-6),(5,5,0),(2,5,3),(10,100,99)]:
 p=m.mpf(l)/(c-v);n=m.mpf(l)/(c+v)
 test('ring_speed','Die beiden Kehrwerte haben den gemeinsamen Nenner c²−v². Die Summe ist proportional zu c, die Differenz zu v. Stationärer Ring erforderlich.',dict(L=l,c=c,v=v),[(p-n)/(p+n)],[m.mpf(v)/c])
for a,b in [(1,4),(1,1),(4,1),(1000,3)]:
 p,n=map(m.mpf,(a,b));s=p+n;d=p-n;r=d/s;D=2*m.sqrt(p*n)/s;q=m.sqrt(p/n);i=dict(p=a,m=b)
 assert abs(r)<1
 test('physical_range','Der Abstand 1−|β| ist zweimal die kleinere Zeit geteilt durch die Summe. Bei verschwindender kleinerer Zeit entfällt die strikte Schranke.',i,[1-abs(r)],[2*min(p,n)/s])
 test('measured_circle','Die Differenz der Quadrate von Summe und Differenz ist 4pm. Normkontrolle durch die komplexe Länge.',i,[abs(m.mpc(r,D))],[1])
 test('isotropic_ratio','Numerische Quadratur von I = ∫₀¹ 1/(1−β²u²) du. Für β=0 gilt I=1. Das Integral ergibt sonst atanh(β)/β.',i,[m.exp(r*m.quad(lambda u:1/(1-r*r*u*u),[0,1]))],[q])
 test('ratio_circle','Einsetzen von q²=p/m und positive Wurzel. Gegenprobe über den doppelten Winkel 2 arctan(q).',i,[(q*q-1)/(q*q+1),2*q/(q*q+1)],[-m.cos(2*m.atan(q)),m.sin(2*m.atan(q))])
 h=m.atanh(r);t=3;x=-2
 T=t*m.cosh(h)-x*m.sinh(h);X=x*m.cosh(h)-t*m.sinh(h)
 test('passive_cone','Die Matrix des passiven Boosts hat negative sinh-Terme. Addition und Subtraktion ergeben Faktoren 1/q und q. Ihr Produkt erhält die Minkowski-Norm.',dict(i,t=t,x=x),[T+X,T-X,T*T-X*X],[(t+x)/q,(t-x)*q,t*t-x*x])
 for xyz in [(1,0,0),(-1,0,0),(0,1,0),(2,-3,6)]:
  x,y,z=[m.mpf(w)/m.norm(xyz) for w in xyz]
  den=s-x*d
  assert den>0
  u=[(s*x-d)/den,2*m.sqrt(p*n)*y/den,2*m.sqrt(p*n)*z/den]
  k=m.cosh(h)-x*m.sinh(h)
  test('aberration','d=p(1−x)+m(1+x)>0. Direkter Boost des Nullvektors (1,x,y,z) und Division durch seine Zeitkomponente prüfen alle drei Komponenten und die Norm.',dict(i,direction_before_normalization=xyz),u+[m.norm(u)],[(x*m.cosh(h)-m.sinh(h))/k,y/k,z/k,1])
 for c in [-3,8]:
  test('flat_clock','Auswertung der flachen Diagonalform auf (c,cβ,0,0), mit umgekehrtem Vorzeichen und Division durch c². Der Satz verlangt c≠0, physikalisch c>0.',dict(i,c=c),[(c*c-(c*r)**2)/c**2],[D**2])
 test('clock_factor','Die positive Wurzel der Kreisgleichung ist der Kehrwert des Lorentzfaktors. Unabhängige Kontrolle mit cosh(atanh β).',i,[D],[1/m.cosh(h)])
phi=(1+m.sqrt(5))/2
for b in (1,9):
 p=b*phi**2
 test('golden_times','Aus φ²=φ+1 folgt (φ²−1)/(φ²+1)=φ/(φ+2)=1/√5. Nur bei vorgegebenem Verhältnis.',dict(m=b,p='m*φ²'),[(p-b)/(p+b)],[1/m.sqrt(5)])
z=m.exp(m.pi/2*(2*m.log(phi)/m.pi+1j))
test('golden_step','Die Vierteldrehung hat Phase i und Radius exp(log φ). Der Vergleich prüft Real- und Imaginärteil. Es gibt keine freien Parameter.',{},[z.real,z.imag],[0,phi])
for K,E,v in [(3,1,'.01'),(5,2,'1.2'),(1,9,'3.14')]:
 t=m.mpf(v);i=dict(kappa=K,E=E,theta=v);k=m.mpf(K)/(2*E)
 f=lambda u:k*m.cos(u/2)/m.sin(u/2)
 test('impact','Die Definition ist eine skalierte Kotangente. Rückrechnung mit atan2 auf dem physikalischen Ast (0,π) prüft den Halbwinkel und die Normierung.',i,[2*m.atan2(k,f(t))],[t])
 test('impact_derivative','Ableitung der Kotangente liefert −csc², die innere Ableitung 1/2. Numerische Differentiation mit erhöhter Präzision. In Lean ist die Division durch null totalisiert, E=0 bleibt physikalisch ausgeschlossen.',i,[m.diff(f,t)],[-k/(2*m.sin(t/2)**2)])
 test('rutherford','Das Verhältnis der Ableitungen von Streufläche πb² und Raumwinkel 2π(1−cos θ) liefert den Querschnitt. Betrag wegen fallendem Ast.',i,[abs(m.diff(lambda u:m.pi*f(u)**2,t)/m.diff(lambda u:2*m.pi*(1-m.cos(u)),t))],[(k/2)**2/m.sin(t/2)**4])
 for a in (0,2):
  b=lambda u:3+a*m.exp(-u);sigma=b(t)*a*m.exp(-t)/m.sin(t)
  test('inverse_slope','Auf fallendem Ast ersetzt −u den Betrag. Produktregel für b². Test mit b=3+a exp(−θ), einschließlich der Nullsteigung. Der Integrationsanker bleibt unbestimmt.',dict(theta=v,a=a),[m.diff(lambda u:b(u)**2,t)],[-2*m.sin(t)*sigma])
for A,B,w in [(2,5,3),(-7,1,9),(9,0,4)]:
 test('conformal_ambiguity','Kürzen des gemeinsamen positiven Faktors erhält den Quotienten. Für A=0 gilt die Gleichheit nur kraft totalisierter Division. Das ist keine physikalische Rekonstruktion.',dict(A=A,B=B,w=w),[m.mpf(w*B)/(w*A)],[m.mpf(B)/A])
assert len(records)==16 and all(r['examples'] for r in records.values())
out=dict(reviewer='Codex browser agent',scope='Mathematische Argumentkontrolle und numerische Beispiele. Keine zusätzliche Kernelprüfung.',precision_digits=65,scaled_tolerance='1e-45',error_definition='max |observed-expected| / max(1, |expected|)',status='PASS',items=list(records.values()))
sys.stdout.write(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
