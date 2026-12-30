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

names = ('familyHeight_one', 'familyHeight_mul', 'familyHeight_inv', 'familyHeight_div',
         'familyHeight_pow', 'familyHeight_const', 'negExampleFamily',
         'familyHeight_neg_example', 'familyHeight_can_be_negative')
results = {n: dict(kind='def' if i == 6 else 'theorem', module='RationalFamilyHeight',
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


# All height equalities are checked after exponentiating both sides.
# Nonconstant families are 1 outside P. Constants have all prime factors in P.
P = (2, 3, 5, 7)
one = (Q(1),)*len(P)
grid = tuple(map(Q, ('0', '1', '-2', '1/3', '5/2', '-3/5')))
inputs = dict(primes=P, grid=grid, exponents=list(range(6)),
              arithmetic='exact rational, real heights represented by exp')


def height_arg(y):
    return prod(Q(p)**(-val(p, x)) for p, x in zip(P, y, strict=True))


def inverse(y):
    return tuple(1/x if x else Q(0) for x in y)


def multiply(y, z):
    return tuple(x*t for x, t in zip(y, z, strict=True))


def power(y, k):
    return tuple(x**k for x in y)


def example(p):
    return Q(8 if p == 2 else 9 if p == 3 else 1)


check(0, one, height_arg(one), 1)
families = [row+(Q(1),) for row in product(grid, repeat=3)]
for y in families:
    h = height_arg(y)
    check(2, y, height_arg(inverse(y)), 1/h)
    for k in inputs['exponents']:
        check(4, (y, k), height_arg(power(y, k)), h**k)

nonzero = [row for row in families if all(row)]
for y, z in product(nonzero, repeat=2):
    a, b = height_arg(y), height_arg(z)
    check(1, (y, z), height_arg(multiply(y, z)), a*b)
    check(3, (y, z), height_arg(multiply(y, inverse(z))), a/b)

for n, d in product(range(-10, 11), range(1, 11)):
    if n:
        q = Q(n, d)
        check(5, q, height_arg((q,)*len(P)), 1/abs(q))

for p in P+(11, 13, 17, 19, 23, 29, 31):
    check(6, p, example(p), {2: 8, 3: 9}.get(p, 1))
E = tuple(map(example, P))
support = {p for p, x in zip(P, E) if val(p, x)}
H = prod(local(p, x) for p, x in zip(P, E))
h = height_arg(E)
check(7, E, (h, H, h < 1), (Q(1, 72), Q(1, 72), True))
check(8, E, (all(E), sorted(support), h < 1), (True, [2, 3], True))

zero = (Q(0),)+one[1:]
two = (Q(2),)+one[1:]
negative = {
    'zero component destroys additivity':
        height_arg(multiply(zero, two)) != height_arg(zero)*height_arg(two),
    'zero denominator destroys subtraction':
        height_arg(multiply(two, inverse(zero))) != height_arg(two)/height_arg(zero),
    'inverse may change the height': height_arg(inverse(two)) != height_arg(two),
    'zeroth power need not preserve height': height_arg(power(E, 0)) != h,
    'constant height is not log absolute value': height_arg((Q(-2),)*len(P)) != 2,
    'dropping the 3 branch changes the example': height_arg((Q(8),)+one[1:]) != h,
    'adding instead of multiplying prime powers fails': H != Q(1, 8+9),
    'a positive multiplier need not have nonnegative log': H > 0 and h < 1,
}

i = a = m = 2
p = P[i-1]
Y = (Q(2)**a,)+one[1:]
Z = (Q(1), Q(1, 3))+one[2:]
X = inverse(two)
q = -Q(2)**a/3
partial = E[:i]+one[i:]
examples = [
    (p, val(p, 1), height_arg(one)),
    (height_arg(Y), height_arg(Z), height_arg(multiply(Y, Z))),
    (height_arg(Y), height_arg(inverse(Y)), height_arg(Y)*height_arg(inverse(Y))),
    (height_arg(Y), height_arg(Z), height_arg(multiply(Y, inverse(Z)))),
    (m, height_arg(X), height_arg(power(X, m))),
    (q, abs(q), height_arg((q,)*len(P))),
    (p, example(p), val(p, example(p))),
    (local(p, example(p)), height_arg(partial), prod(local(r, example(r)) for r in P[:i])),
    (m, height_arg(power(E, m)), int(height_arg(power(E, m)) < 1)),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logColumnsOneBased'] = [[3], [1, 2, 3], [1, 2, 3], [1, 2, 3], [2, 3],
                               [2, 3], [], [1, 2], [2]]
for j, expected in enumerate([
    (3, 0, 1), (Q(1, 4), 3, Q(3, 4)), (Q(1, 4), 4, 1), (Q(1, 4), 3, Q(1, 12)),
    (2, 2, 4), (Q(-4, 3), Q(4, 3), Q(3, 4)), (3, 9, 2),
    (Q(1, 9), Q(1, 72), Q(1, 72)), (2, Q(1, 5184), 1),
]):
    check(j, 'plot defaults', examples[j], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite-support examples via positive log arguments. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
