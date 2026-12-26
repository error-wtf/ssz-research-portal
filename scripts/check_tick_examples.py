"""Run with the beweise checkout as sole argument. Writes JSON on stdout."""
import datetime, hashlib, itertools, json, math, re, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from pathlib import Path

src = Path(sys.argv[1]) / 'forschung/abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DiscreteSagnacTicks.lean'
decls = dict((name, kind) for kind, name in re.findall(
    r'^(?:(?:noncomputable|private) )?(def|lemma|theorem) (\w+)', src.read_text(), re.M))
assert len(decls) == 19
getcontext().prec = 72
grid = (0, 1, 2, 3, 4, 6, 9, 15, 16, 25, 30, 97, 10**12+1)
scales = tuple(map(D, ('1e-20', '0.125', '1', '3.2', '1e20')))
budgets = (*range(2, 41), 97, 256)
targets = tuple(map(F, ('-999999999/1000000000', '-0.63', '-1/3', '0', '1/8', '0.71', '999999999/1000000000')))
epsilons = tuple(map(F, ('2', '1/20', '1/10000', '1/10000000000')))
tolerance = D('1e-60')
inputs = dict(grid=grid, scales=scales, budgets=budgets, targets=targets,
              epsilons=epsilons, decimalPrecision=getcontext().prec, scaledTolerance=tolerance)
results = {k:dict(kind=v, checks=0, failures=[], maxScaledError=D(0)) for k,v in decls.items()}

def check(key, args, got, expected):
    rec = results[key]
    rec['checks'] += 1
    if isinstance(got, D):
        error = abs(got-expected) / max(D(1), abs(expected))
        rec['maxScaledError'] = max(rec['maxScaledError'], error)
        ok = error <= tolerance
    else:
        ok = got == expected
    if not ok:
        rec['failures'].append(dict(inputs=args, got=got, expected=expected))

def beta(a,b):
    return F(a-b,a+b) if a+b else F(0)

def dec(q):
    return D(q.numerator)/D(q.denominator)

def rates(a,b):
    # Lean uses total division: its value at a zero denominator is zero.
    s, t = a+b, 2*(a*b).sqrt()
    return (t/s if s else D(0), s/t if t else D(0))

for a,b in itertools.product(grid, repeat=2):
    args = (a,b)
    v = beta(a,b)
    d,gamma = rates(D(a),D(b))
    check('tickBeta', args, v, 2*F(a,a+b)-1 if a+b else F(0))
    check('tickD', args, d, dec(1-v*v).sqrt() if a+b else D(0))
    # Compare gamma against the arithmetic mean of the square-root ratios.
    check('tickGamma', args, gamma, ((D(a)/b).sqrt()+(D(b)/a).sqrt())/2 if a*b else D(0))
    if a:
        check('add_pos_cast', args, D(a)+D(b)>0, True)
    if a*b:
        check('mul_pos_cast', args, D(a)*D(b)>0, True)
        check('tick_unit_circle', args, dec(v)**2 + d*d, D(1))
        check('abs_tickBeta_lt_one', args, abs(v)<1, True)
        check('tickD_mul_tickGamma', args, d*gamma, D(1))
        gcd = math.gcd(a,b)
        p,q = a//gcd, b//gcd
        reduced_d = rates(D(p),D(q))[0]
        check('canonical_gcd_reduction', args,
              p>0 and q>0 and math.gcd(p,q)==1 and beta(p,q)==v and abs(reduced_d-d)<=tolerance, True)
    for tau in scales:
        pt,mt = tau*a,tau*b
        dt,gt = rates(pt,mt)
        check('tickBeta_indep_tau', (a,b,tau), beta(F(pt),F(mt)), v)
        check('tickD_indep_tau', (a,b,tau), dt, d)
        check('tickGamma_indep_tau', (a,b,tau), gt, gamma)
    for factor in grid[1:]:
        if a%factor==b%factor==0:
            check('tickBeta_div_factor', (a,b,factor), beta(a//factor,b//factor), v)
            check('tickD_div_factor', (a,b,factor), rates(D(a//factor),D(b//factor))[0], d)

for n in budgets:
    ticks = [beta(k,n-k) for k in range(1,n)]
    check('fixed_budget_level_count', n, (len(ticks),len(set(ticks))), (n-1,n-1))
    # k=0 is allowed by the actual step theorem, even though no physical pair starts there.
    for k in range(n-1):
        check('fixed_budget_step', (n,k), beta(k+1,n-k-1)-beta(k,n-k), F(2,n))
    check('fixed_budget_max_beta', n, (ticks[-1],max(ticks)), (1-F(2,n),)*2)
    check('fixed_budget_rest_iff_even', n, 0 in ticks, n%2==0)

for x,eps in itertools.product(targets,epsilons):
    # Independent grid construction: round k near N(1+x)/2 and clamp to strictly positive counts.
    n = math.floor(2/eps)+2
    k = max(1,min(n-1,round(n*(1+x)/2)))
    check('tickBeta_dense_in_open_unit_interval', (x,eps,n,k), 0<k<n and abs(beta(k,n-k)-x)<eps, True)

negative = {
    'zero pair breaks the circle': dec(beta(0,0))**2 + rates(D(0),D(0))[0]**2 != 1,
    'one zero count breaks strict range': abs(beta(4,0)) == 1,
    'zero time scale loses beta': beta(0,0) != beta(4,1),
    'negative time scale flips D and gamma': rates(D(-4),D(-1)) == (D('-0.8'),D('-1.25')),
    'flooring by a nonfactor loses beta': beta(5//2,2//2) != beta(5,2),
    'one fixed budget fails density': min(abs(beta(k,5-k)) for k in range(1,5)) > F(1,10),
}
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
print(json.dumps(dict(checkedAt=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    sourceSha256=sha(src), scriptSha256=sha(Path(__file__)), python=sys.version.split()[0],
    inputs=inputs, scope='Exact rational and decimal sample checks with total division. Density sampled by rounding. No empirical claim.',
    results=results, negative=negative, ok=ok), default=str, indent=2))
sys.exit(int(not ok))
