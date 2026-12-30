"""Finite exact checks for local integrality. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, permutations
from math import prod
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/RationalProductFormula.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '0326ef44b2e5bdbe205ad1ad1472b620cb733188bcca75ebd52398a6fb268d66':
    raise ValueError('RationalProductFormula.lean differs from the reviewed source')

names = ('IsPIntegral', 'isPIntegral_zero', 'isPIntegral_one', 'isPIntegral_natCast',
         'isPIntegral_intCast', 'IsPIntegral.neg', 'IsPIntegral.add', 'IsPIntegral.sub',
         'IsPIntegral.mul', 'isPIntegral_sum', 'isPIntegral_prod', 'isPIntegral_det',
         'padicValRat_det_nonneg_of_isPIntegral')
results = {n: dict(kind='def' if i == 0 else 'theorem', module='RationalProductFormula',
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


def integral(p, x):
    return not x or val(p, x) >= 0


def det(M):
    if not M:
        return Q(1)
    return sum((-1)**j * x * det(tuple(row[:j]+row[j+1:] for row in M[1:]))
               for j, x in enumerate(M[0]))


def leibniz(M):
    total = Q(0)
    for perm in permutations(range(len(M))):
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        total += (-1)**inv * prod(M[i][j] for i, j in enumerate(perm))
    return total


def check_matrix(p, M):
    if not all(integral(p, x) for row in M for x in row):
        raise ValueError('matrix hypotheses false')
    d = det(M)
    check(11, (p, M), (d, integral(p, d)), (leibniz(M), True))
    if d:
        check(12, (p, M), val(p, d) >= 0 and d.denominator % p != 0)


primes = (2, 3, 5, 7)
bases = (0, 1, 4, 6, 9) + primes
grid = tuple(sorted({Q(n, d) for n in range(-8, 9) for d in range(1, 9)}))
inputs = dict(primes=primes, bases=bases, rationals=grid, integers=[-40, 40],
              lengths=[0, 1, 2, 3, 4], dimensions=[0, 1, 2, 3], arithmetic='exact rational')

for p in bases:
    check(1, p, integral(p, Q(0)))
    check(2, p, integral(p, Q(1)))
    for q in grid:
        # In a reduced fraction the base cannot divide numerator and denominator.
        check(0, (p, q), integral(p, q), p <= 1 or q.denominator % p != 0)
        if integral(p, q):
            check(5, (p, q), integral(p, -q))
    if p not in primes:
        continue
    for n in range(-40, 41):
        check(4, (p, n), integral(p, Q(n)))
        if n >= 0:
            check(3, (p, n), integral(p, Q(n)))
    good = [q for q in grid if q.denominator % p]
    for a, b in product(good, repeat=2):
        check(6, (p, a, b), integral(p, a+b))
        check(7, (p, a, b), integral(p, a-b))
        check(8, (p, a, b), integral(p, a*b))
    t = Q(1, p+1)
    entries = (Q(0), Q(1), -t, t, p*t)
    for k in range(5):
        for xs in product(entries, repeat=k):
            check(9, (p, xs), integral(p, sum(xs, Q(0))))
            check(10, (p, xs), integral(p, prod(xs, start=Q(1))))
    check_matrix(p, ())
    for x in entries:
        check_matrix(p, ((x,),))
    for a, b, c, d in product(entries, repeat=4):
        check_matrix(p, ((a, b), (c, d)))
        check_matrix(p, ((a, b, t), (c, d, 0), (1, -t, p)))

bad = Q(1, 2)
negative = {
    'a denominator divisible by p can fail': not integral(2, bad),
    'integral does not imply integral inverse': integral(2, 2) and not integral(2, bad),
    'test after reducing fractions': integral(2, Q(2, 6)) and 6 % 2 == 0,
    'addition needs both hypotheses': not integral(2, 1+bad),
    'subtraction needs both hypotheses': not integral(2, 1-bad),
    'product with a nonintegral factor can fail': not integral(2, 3*bad),
    'composite base fails closure': integral(4, bad) and not integral(4, bad*bad),
    'missing entry hypothesis can break determinant': not integral(2, det(((bad, 0), (0, 1)))),
    'integral determinant does not force integral entries': integral(2, det(((bad, 0), (0, 2)))),
    'integral entries need not imply nonsingularity': det(((1, 1), (1, 1))) == 0,
}

q, u, v = Q(1, 12), Q(4, 3), Q(2, 3)
xs = (v,)*4
M = ((u, v), (1, 1))
N = ((u, -v), (1, 1))
examples = [
    (-2, val(2, q), int(integral(2, q))),
    (3, 0, int(integral(3, 0))),
    (3, val(3, 1), int(integral(3, 1))),
    (4, val(2, 4), int(integral(2, 4))),
    (-4, val(2, -4), int(integral(2, -4))),
    (u, -u, val(2, -u)),
    (val(2, u), val(2, v), val(2, u+v)),
    (val(2, u), val(2, v), val(2, u-v)),
    (val(2, u), val(2, v), val(2, u*v)),
    (len(xs), sum(xs), val(2, sum(xs))),
    (len(xs), prod(xs), val(2, prod(xs))),
    (M[0][0]*M[1][1], M[0][1]*M[1][0], det(M)),
    (det(N), val(2, det(N)), int(integral(2, det(N)))),
]
inputs['examples'] = dict(zip(names, examples))
for i, expected in enumerate([
    (-2, -2, 0), (3, 0, 1), (3, 0, 1), (4, 2, 1), (-4, 2, 1),
    (Q(4, 3), Q(-4, 3), 2), (2, 1, 1), (2, 1, 1), (2, 1, 3),
    (4, Q(8, 3), 3), (4, Q(16, 81), 4), (Q(4, 3), Q(2, 3), Q(2, 3)), (2, 1, 1),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite local integrality and determinant checks. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
