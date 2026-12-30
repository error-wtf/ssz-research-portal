"""Finite exact checks for family heights. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/RationalFamilyHeight.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '8bbd7a9fe30fa0fd85a07281c21cae49617deb28666384f3074fe897b15d9168':
    raise ValueError('RationalFamilyHeight.lean differs from the reviewed source')

names = ('HeightLe', 'HeightLe.mono', 'heightLe_one', 'HeightLe.mul',
         'heightLe_prod', 'HeightLe.pow', 'familyHeight', 'optMultiplier',
         'optMultiplier_eq_prod', 'optMultiplier_ne_zero', 'padicValRat_optMultiplier',
         'padicAbsRat_optMultiplier_mul_eq_one', 'log_abs_optMultiplier_eq_familyHeight',
         'heightLe_iff_familyHeight_le')
results = {n: dict(kind='def' if i in (0, 6, 7) else 'theorem', module='RationalFamilyHeight',
                   checks=0, maxScaledError=0, failures=[]) for i, n in enumerate(names)}

def check(i, key, got, want=True):
    row = results[names[i]]
    row['checks'] += 1
    if got != want:
        row['failures'].append(dict(inputs=key, actual=got, expected=want))


def val(p, q):
    # Count divisibility by successive powers. Mathlib returns zero at q = 0 or p ≤ 1.
    def order(n):
        exponent = 0
        while n % (p**(exponent+1)) == 0:
            exponent += 1
        return exponent
    if not q or p <= 1:
        return 0
    return order(q.numerator) - order(q.denominator)


def local(p, q):
    # Extract the two maximal p-power divisors directly, without valuation calls.
    def part(n):
        remainder = abs(n)
        while p > 1 and remainder % p == 0:
            remainder //= p
        return abs(n)//remainder
    return Q(part(q.denominator), part(q.numerator)) if q else Q(0)


# Families are 1 off P, all witness multipliers have prime support in P.
# Work with exp(alpha) and exp(c), so no floating logarithms are needed.
P = (2, 3, 5, 7)
one = (Q(1),)*len(P)
zero = (0,)*len(P)


def height_arg(y):
    return prod(Q(p)**(-val(p, x)) for p, x in zip(P, y, strict=True))


def optimal(y):
    return prod(local(p, x) if x else Q(1) for p, x in zip(P, y, strict=True))


def valid(y, H, A, e, C):
    if not H or abs(H) > A or min(e) < 0:
        return False
    # Since e ≥ 0, the full support gives the largest finite sum.
    return (all(local(p, H*x) <= Q(p)**k for p, x, k in zip(P, y, e, strict=True))
            and A*prod(Q(p)**k for p, k in zip(P, e)) <= C)


def witness(y, H):
    e = tuple(max(0, -val(p, H*x)) for p, x in zip(P, y))
    return y, H, abs(H), e, abs(H)*prod(Q(p)**k for p, k in zip(P, e))


def combine(ws):
    return (tuple(prod(w[0][i] for w in ws) for i in range(len(P))),
            prod(w[1] for w in ws), prod(w[2] for w in ws),
            tuple(sum(w[3][i] for w in ws) for i in range(len(P))),
            prod(w[4] for w in ws))


grid = tuple(map(Q, ('0', '1', '-2', '1/3', '5/2', '-3/5')))
multipliers = tuple(map(Q, ('1', '-2', '1/3', '5/2', '-7/5')))
inputs = dict(primes=P, grid=grid, multipliers=multipliers, outside='constant 1',
              arithmetic='exact rational, real costs and heights represented by exp')
check(2, 'unit', valid(one, 1, 1, zero, 1))
sample = []
for y0 in product(grid, repeat=3):
    y = y0+(Q(1),)
    h, H = height_arg(y), optimal(y)
    terms = [Q(p)**(-val(p, x)) for p, x in zip(P, y) if val(p, x)]
    check(6, y, h, prod(terms, start=Q(1)))
    check(7, y, H, h)
    check(8, y, H, prod(terms, start=Q(1)))
    check(9, y, H != 0)
    for p, x in zip(P, y):
        check(10, (p, y), val(p, H), -val(p, x))
        if all(y):
            check(11, (p, y), local(p, H*x), 1)
    check(12, y, abs(H), h)
    costs = []
    for M in multipliers+(H,):
        w = witness(y, M)
        costs.append(w[4])
        check(0, w, valid(*w))
        check(1, w, valid(*w[:4], w[4]*2))
        if y0[0] == y0[1] == y0[2] and M in multipliers[:2]:
            sample.append(w)
        for k in range(4):
            check(5, (w, k), valid(tuple(x**k for x in y), M**k, abs(M)**k,
                                     tuple(k*t for t in w[3]), w[4]**k))
    if all(y):
        for C in (h/2, h, h*2, Q(1)):
            # Finite search includes the optimal candidate. This is a sample, not
            # a proof of the lower bound over arbitrary witnesses.
            check(13, (y, C), min(costs) <= C, h <= C)
for pair in product(sample, repeat=2):
    check(3, pair, valid(*combine(pair)))
for k in range(4):
    for ws in product(sample, repeat=k):
        check(4, ws, valid(*combine(ws)))

z = (Q(0),)+one[1:]
t = (Q(2),)+one[1:]
negative = {
    'zero multiplier excluded': not valid(one, 0, 1, zero, 1),
    'archimedean bound necessary': not valid(one, 2, 1, zero, 1),
    'negative error excluded': not valid(t, 1, 1, (-1, 0, 0, 0), 1),
    'local deficit needs compensation': not valid(one, Q(1, 2), 1, zero, 1),
    'budget can fail at the full set': not valid(one, 1, 1, (1, 1, 0, 0), 3),
    'height may be negative': height_arg(t) < 1,
    'opposite exponent fails normalization': local(2, t[0]/optimal(t)) != 1,
    'zero component prevents normalization': local(2, z[0]*optimal(z)) != 1,
    'zero component breaks lower bound': valid(z, Q(1, 2), Q(1, 2), zero, Q(1, 2))
                                           and height_arg(z) > Q(1, 2),
}

# Exact plot values. A pair (r, s) denotes log(r) + s.
m = a = 2
Y = (Q(1, 2), 1, 1, 1)
Z = (1, Q(1, 3), 1, 1)
wy, wz = witness(Y, 1), witness(Z, 1)
wm = combine([wy]*m)
y = (Q(2)**a, Q(1, 3), 1, 1)
H, h = optimal(y), height_arg(y)
terms = [Q(p)**(-val(p, x)) for p, x in zip(P, y) if val(p, x)]


def logarg(r, s=0):
    return r, s


examples = [
    (logarg(wm[2]), wm[3][0], logarg(wm[4])),
    (logarg(wy[4]), logarg(wy[4], m), m),
    (len(P[:m]), logarg(1), logarg(prod(local(p, 1) for p in P[:m]))),
    (logarg(wm[4]), logarg(wz[4]), logarg(combine([wm, wz])[4])),
    (m, logarg(wy[4]), logarg(wm[4])),
    (m, local(2, Y[0]**m), logarg(wm[4])),
    (logarg(terms[0]), logarg(terms[1]), logarg(h)),
    (local(2, y[0]), local(3, y[1]), H),
    (len(terms), prod(terms), H),
    (0, H, int(H != 0)),
    (val(2, y[0]), val(2, H), val(2, y[0])+val(2, H)),
    (local(2, y[0]), local(2, H), local(2, H*y[0])),
    (H, logarg(abs(H)), logarg(h)),
    (logarg(h), 0, int(valid(y, H, h, zero, 1))),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logNotation'] = 'A pair (r, s) in a plot triple represents log(r) + s.'
v = Q(3, 4)
for i, expected in enumerate([
    ((1, 0), 2, (4, 0)), ((2, 0), (2, 2), 2), (2, (1, 0), (1, 0)),
    ((4, 0), (3, 0), (12, 0)), (2, (2, 0), (4, 0)), (2, 4, (4, 0)),
    ((Q(1, 4), 0), (3, 0), (v, 0)), (Q(1, 4), 3, v), (2, v, v),
    (0, v, 1), (2, -2, 0), (Q(1, 4), 4, 1), (v, (v, 0), (v, 0)), ((v, 0), 0, 1),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite-support examples with sampled witnesses. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
