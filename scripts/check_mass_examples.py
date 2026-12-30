"""Finite tests of the six public V36Mass theorems. Pass the beweise checkout."""
from datetime import datetime, timezone
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

source = Path(sys.argv[1]) / 'docs/ssz-v36/V36Mass.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '3f0911feac305c52e0ffe38899f81e6cb22dabf45ed3251c2f186c429a76bd7f':
    raise ValueError('V36Mass.lean differs from the reviewed source')

names = ('shift_response', 'cubic_unique', 'flux', 'bounds', 'zero_length', 'first_variation')
results = {n: dict(kind='theorem', module='V36Mass', checks=0,
                   maxScaledError=0, failures=[]) for n in names}
signed = tuple(map(Q, ['-2', '-1', '-1/2', '0', '1/8', '1/2', '1', '2']))
ratios = tuple(map(Q, ['1/100', '1/4', '1/2', '3/4', '99/100', '1']))
lengths = tuple(map(Q, ['0', '1/4', '1', '8', '32', '100']))
precision, tolerance, h = 82, D('1e-42'), D('1e-24')
inputs = dict(signed=signed, ratios=ratios, lengths=lengths, decimalPrecision=precision,
              scaledTolerance=tolerance, centralStep=h, fractionChecks='exact')


def check(name, key, got, want=True):
    row = results[name]
    row['checks'] += 1
    if isinstance(got, D):
        error = abs(got-want)/max(1, abs(want))
        row['maxScaledError'] = max(row['maxScaledError'], float(error))
        passed = error <= tolerance
    else:
        passed = got == want
    if not passed:
        row['failures'].append(dict(inputs=key, actual=str(got), expected=str(want)))


def decimal(q):
    return D(q.numerator)/q.denominator


def derivative(f, x=D(0)):
    return (f(x+h)-f(x-h))/(2*h)


def cubic(a, p):
    return p + a*p**3


for a, p, r in product([a for a in signed if a >= 0], signed, signed):
    delta = cubic(a,p)-cubic(a,r)
    check('cubic_unique', (a,p,r), delta == 0, p == r)
    check('cubic_unique', (a,p,r), abs(delta) >= abs(p-r))
check('cubic_unique', 'default', cubic(Q(1,2),1)-cubic(Q(1,2),Q(1,2)), Q(15,16))

for a, p in product(signed, repeat=2):
    P = cubic(2*a,p)
    check('flux', (a,p), -p*(P-p)/2, -a*p**4)
check('flux', 'default', cubic(Q(1),1), Q(2))

with localcontext() as ctx:
    ctx.prec = precision
    for K,U,W in product(map(decimal,signed), repeat=3):
        def energy(x):
            return K*(4*x).exp()+U*(-2*x).exp()+W*(2*x).exp()
        check('shift_response', (K,U,W), derivative(energy), 4*K-2*U+2*W)
    check('shift_response', 'default', derivative(lambda x:
          (4*x).exp()+(-2*x).exp()+(2*x).exp()/2), D(3))

    # These are admissible comparison profiles for bounds, not asserted M1 solutions.
    for k,W in product(ratios,lengths):
        c = k*(1-k)/2
        P = 1/(1+c*W)
        p = k*P
        check('bounds', (k,W), 0 < p <= P <= 1)
        check('bounds', (k,W), P >= 1/(1+W/Q(8)))
        check('bounds', (k,W), P == 1/(1+W/Q(8)), W == 0 or k == Q(1,2))
        a,b,x = map(decimal,(k,c,W))
        def y(t):
            return -t if b == 0 else -a*(1+b*t).ln()/b
        check('bounds', (k,W), -x <= y(x) <= 0)
        check('bounds', (k,W), derivative(y,x), -decimal(p))
        check('bounds', (k,W), derivative(lambda t: 1/(1+b*t),x), decimal(-p*(P-p)/2))
    check('bounds', 'default', 1/(1+Q(1,4)*Q(3,4)*8/2), Q(4,7))

    for w in map(decimal,signed):
        f = (-2*w).exp()*w**4
        check('zero_length', w, derivative(lambda t: -t,w), D(-1))
        check('zero_length', w, derivative(lambda t: D(1),w), -D(0)**2*f)
        check('zero_length', w, cubic(D(0)*f,D(1)), D(1))
        # Differentiate a family with freely chosen p'(0), a'(0) before checking -u.
        for u,v in product(map(decimal,signed), repeat=2):
            def P_t(t):
                return cubic(2*t*(f+v*t+t*t),1+u*t+t*t)
            r = derivative(P_t)
            check('first_variation', (w,u,v), 2*f-r, -u)
    check('first_variation', 'default', 2*D(-2).exp()-D('0.125'),
          2/D(2).exp()-D('0.125'))

    negative = {
        'shift_response: omitting W=1 changes derivative': derivative(lambda t:(2*t).exp()) != 0,
        'cubic_unique: a=-1 gives distinct preimages 0 and 1': cubic(-1,0)==cubic(-1,1),
        'flux: broken cubic relation p=1,P=1,a=1': -1 != -1*(1-1)/2,
        'bounds: k=2 violates p<=P and P<=1 at W=1/4': 1/(1-Q(1,4)) > 1,
        'bounds: replacing 8 by 9 fails for k=1/2 at W=8': Q(1,2) < 1/(1+Q(8,9)),
        'zero_length: L=1 and w=1 contradict constant flux': -D(-2).exp() != 0,
        'first_variation: p(0)=2 at w=1 changes the coefficient':
            abs(derivative(lambda t:cubic(2*t*D(-2).exp(),D(2)))-2*D(-2).exp()) > 1,
    }
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact rational and finite decimal samples only. No interval '
                            'certification, general existence theorem or empirical validation.'),
                 default=str, indent=2))
sys.exit(int(not ok))
