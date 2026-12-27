"""Reproduce the fixed small budget grid. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as F
import hashlib, itertools, json, math, re, sys
from pathlib import Path

root = Path(sys.argv[1]) / 'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure'
modules = ['CanonicalDiophantineBudget', 'SagnacDiophantineClosure', 'RationalLorentzGroup']
files = [root/(name+'.lean') for name in modules]
exclude = {'fixed_budget_not_closed','betaOfRatio_mul'}
results = {}
for src in files:
    for kind,name in re.findall(r'^(?:private )?(theorem|lemma|def|abbrev) (\w+)',src.read_text(),re.M):
        if name not in exclude:
            assert name not in results
            results[name] = dict(kind=kind, module=src.stem, checks=0, failures=[], maxScaledError=0)
assert len(results)==29

def check(name,args,observed,expected=True):
    row=results[name]
    row['checks']+=1
    if observed!=expected:
        row['failures'].append(dict(inputs=args,observed=str(observed),expected=str(expected)))

grid = tuple(range(13))
signed = tuple(range(-5,6))
scales = tuple(range(1,33))
# Fixed teaching examples given by the prime multiplicities of m, including the empty product.
examples = {1:{},2:{2:1},3:{3:1},4:{2:2},5:{5:1},6:{2:1,3:1},7:{7:1},8:{2:3},
            9:{3:2},10:{2:1,5:1},12:{2:2,3:1},15:{3:1,5:1},16:{2:4},18:{2:1,3:2},
            20:{2:2,5:1},24:{2:3,3:1},30:{2:1,3:1,5:1}}
ratios = tuple(map(F,['1/100000','1/4','1/3','3/5','1','7/4','3','11','100000']))
eps = tuple(map(F,['3','1/5','1/400000','1/1000000000']))
orders=tuple(range(1,13))
powers=tuple(range(-24,25))
inputs=dict(naturalGrid=grid,integerGrid=signed,scales=scales,examples=examples,
            ratios=ratios,epsilon=eps,orders=orders,powers=powers)

def budget(a,b):
    s=a+b
    h=math.gcd(s,2)
    return s//h,2*a*b//h,s*s//h

def relation(m,a,b):
    return 2*a*b==m*(a+b)

def divisors(n):
    return {i for i in range(1,n+1) if n%i==0}

def exact(m):
    return {d for d in divisors(m*m) if d%2==m%2==(m*m//d)%2}

def solutions(m):
    return {(a,b) for a,b in itertools.product(range(1,m*m+m+1),repeat=2) if relation(m,a,b)}

for a,b in itertools.product(grid,repeat=2):
    key=(a,b)
    s=a+b
    h=math.gcd(s,2)
    k,m,n=budget(a,b)
    check('kMin',key,k,s if s%2 else s//2)
    check('mMin',key,m,2*a*b if s%2 else a*b)
    check('nMin',key,n,k*a+k*b)
    check('gcd_two_dvd_two_mul',key,(2*a*b)%h,0)
    check('gcd_two_pos',key,h>0)
    coprime=math.gcd(a,b)==1
    if coprime:
        check('coprime_add_mul',key,math.gcd(s,a*b),1)
        check('gcd_add_two_mul',key,math.gcd(s,2*a*b),h)
    if a*b:
        check('canonical_diophantine_holds',key,k>0 and m>0 and relation(m,k*a,k*b) and k*s==n)
        if coprime:
            for j in scales:
                candidate=F(2*(j*a)*(j*b),j*s)
                check('diophantine_scale_iff_dvd_kMin',(a,b,j),candidate.denominator==1,j%k==0)
            check('diophantine_scale_iff_dvd_kMin',key,min(j for j in scales if (2*j*a*b)%s==0),k)

for m,a,b in itertools.product(signed,repeat=3):
    check('diophantine_iff_factorized',(m,a,b),relation(m,a,b),(2*a-m)*(2*b-m)==m*m)

for m,canonical in [(0,{})]+list(examples.items()):
    sol=solutions(m)
    div=exact(m)
    paired={(d,e) for d in divisors(m*m) for e in divisors(m*m) if d*e==m*m and d%2==e%2==m%2}
    reconstructed={((d+m)//2,(e+m)//2) for d,e in paired}
    check('diophantineSolutions',m,sol,reconstructed)
    check('exactDivisors',m,div,{d for d,e in paired})
    for a in range(m+2):
        check('divisorOfSol',(m,a),max(0,2*a-m),2*a-min(m,2*a))
    if m==0:
        continue
    assert math.prod(p**e for p,e in canonical.items())==m
    for a,b in sol:
        check('diophantine_factors_pos',(m,a,b),2*a>m and 2*b>m)
        check('divisorOfSol',(m,a,b),max(0,2*a-m),m*m//(2*b-m))
    for a,b in sol | set(itertools.product([0,1,m,m*m+m,m*m+m+1],repeat=2)):
        check('mem_diophantineSolutions_iff',(m,a,b),(a,b) in sol,a>0 and b>0 and relation(m,a,b))
    check('card_diophantine_eq_card_exactDivisors',m,len(sol),len(div))
    if m%2:
        check('exactDivisors_odd',m,div,divisors(m*m))
        check('card_diophantine_odd',m,len(sol),math.prod(2*e+1 for e in canonical.values()))
    else:
        s=canonical[2]
        odd=m//2**s
        check('card_exactDivisors_two_pow_mul_odd',(s,odd),len(div),(2*s-1)*len(divisors(odd*odd)))
        check('card_diophantine_even',m,len(sol),(2*s-1)*math.prod(2*e+1 for p,e in canonical.items() if p!=2))

def beta(r):
    return (r-1)/(r+1)

for r in ratios:
    check('PosRat',r,r.numerator>0 and r.denominator>0)
    check('PosRat',r,1/r>0 and (1/r)*r==1)
    check('betaOfRatio',r,beta(r),F(r.numerator-r.denominator,r.numerator+r.denominator))
    for e in eps:
        den=math.floor(1/e)+1
        candidate=F(math.ceil(r*den),den)
        check('posRat_dense',(r,e),candidate>0 and abs(candidate-r)<e)
    for n in orders:
        check('posRat_eq_one_of_isOfFinOrder',(r,n),r**n==1,r==1)
    # A finite cyclic orbit must repeat. Test the first thirteen powers.
    orbit={r**n for n in range(13)}
    check('posRat_finite_subgroup_trivial',r,len(orbit)<13,r==1)
for size in range(1,5):
    for group in itertools.combinations(ratios,size):
        closed=1 in group and all(1/r in group for r in group) and all(a*b in group for a,b in itertools.product(group,repeat=2))
        check('posRat_finite_subgroup_trivial',group,closed,group==(F(1),))
sol6=solutions(6)
check('fixed_diophantine_not_closed',6,(4,12) in sol6 and F(4,12)**2 not in {F(a,b) for a,b in sol6})

# Coordinates (u,v) denote u+v sqrt(5). Nonzero v certifies irrationality using irrational sqrt(5).
def mul(pair,other):
    a,b=pair
    c,d=other
    return (a*c+5*b*d,a*d+b*c)

def phi_power(n):
    base=(F(1 if n>=0 else -1,2),F(1,2))
    value=(1,0)
    for _ in range(abs(n)):
        value=mul(value,base)
    return value

prev,current=0,1
for n in powers:
    if n>=0:
        check('goldenRatio_pow_eq_fib',n,phi_power(n+1),(prev+F(current,2),F(current,2)))
        prev,current=current,prev+current
    if n>=1:
        check('goldenRatio_pow_nat_irrational',n,phi_power(n)[1]!=0)
    if n!=0:
        check('goldenRatio_zpow_even_irrational',n,phi_power(2*n)[1]!=0)

negative={
    'without coprimality scale need not be minimal':budget(2,2)[0]>1 and relation(2,2,2),
    'zero scale would admit a degenerate solution':relation(0,0,0) and budget(0,0)==(0,0,0),
    'nonpositive m loses strict factor positivity':relation(0,0,1) and not 2*0>0,
    'without parity the divisor count is wrong':len(divisors(36))!=len(sol6),
    'negative ratio has nontrivial finite order':F(-1)**2==1 and F(-1)!=1,
    'zeroth golden power is rational':phi_power(0)==(1,0),
}
ok=all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print(json.dumps(dict(ok=ok,checkedAt=datetime.now(timezone.utc).isoformat(),python=sys.version.split()[0],
    sourceSha256={p.name:sha(p) for p in files},scriptSha256=sha(Path(__file__)),inputs=inputs,
    excluded=sorted(exclude), scope='Exact finite tests. Density and subgroup properties sampled only. Irrationality checks use the known irrationality of sqrt(5).',
    results=results,negative=negative),default=str,indent=2))
sys.exit(int(not ok))
