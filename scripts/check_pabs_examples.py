"""Finite exact checks for local absolute values. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/RationalProductFormula.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '0326ef44b2e5bdbe205ad1ad1472b620cb733188bcca75ebd52398a6fb268d66':
    raise ValueError('RationalProductFormula.lean differs from the reviewed source')

names = ('padicAbsRat', 'padicAbsRat_zero', 'padicAbsRat_of_ne_zero',
         'padicAbsRat_pos', 'padicAbsRat_nonneg', 'padicAbsRat_one',
         'padicAbsRat_mul', 'padicAbsRat_inv', 'padicAbsRat_pow', 'padicAbsRat_zpow',
         'padicValRat_zpow_eq', 'padicAbsRat_prime_zpow', 'log_padicAbsRat_eq')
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


def local(p, q):
    # Extract the two maximal p-power divisors directly, without valuation calls.
    def part(n):
        remainder = abs(n)
        while p > 1 and remainder % p == 0:
            remainder //= p
        return abs(n)//remainder
    return Q(part(q.denominator), part(q.numerator)) if q else Q(0)


def power(q, k):
    # Lean uses total inversion with 0⁻¹ = 0 and 0⁰ = 1.
    return Q(0) if not q and k < 0 else Q(q)**k


def log_normal_form(p, x):
    # On a positive p-power, log x = e log p. Retain the residual to detect nonpowers.
    if x <= 0 or p <= 1:
        raise ValueError('expected positive x and p > 1')
    e = 0
    while x >= p:
        x /= p
        e += 1
    while x < 1:
        x *= p
        e -= 1
    return e, x


primes = (2, 3, 5, 7)
bases = (0, 1, 4, 6, 9) + primes
grid = tuple(sorted({Q(n, d) for n in range(-10, 11) for d in range(1, 9)}))
powers = tuple(range(-5, 6))
inputs = dict(primes=primes, bases=bases, rationals=grid, exponents=powers,
              arithmetic='exact rational and exact log coefficients')

for p in bases:
    check(1, p, local(p, 0), 0)
    check(5, p, local(p, 1), 1)
    for q in grid:
        a = local(p, q)
        v = val(p, q)
        check(0, (p, q), a, power(p, -v) if q else 0)
        check(4, (p, q), a >= 0)
        if q:
            check(2, (p, q), a, power(p, -v))
        if p not in primes:
            continue
        if q:
            check(3, (p, q), a > 0)
            check(12, (p, q), log_normal_form(p, a), (-v, 1))
        for r in grid:
            check(6, (p, q, r), local(p, q*r), a*local(p, r))
        check(7, (p, q), local(p, power(q, -1)), power(a, -1))
        for k in powers:
            x = power(q, k)
            if k >= 0:
                check(8, (p, q, k), local(p, x), power(a, k))
            check(9, (p, q, k), local(p, x), power(a, k))
            if q:
                check(10, (p, q, k), val(p, x), k*v)

for p, r, k in product(primes, primes, powers):
    check(11, (p, r, k), local(p, power(r, k)), power(p, -k) if p == r else 1)

negative = {
    'zero needs a separate branch': local(2, 0) != power(2, -val(2, 0)),
    'zero is not strictly positive': not local(3, 0) > 0,
    'valuation sign matters': local(3, 9) != power(3, val(3, 9)),
    'denominator may enlarge the norm': local(5, Q(1, 25)) > 1,
    'composite base breaks multiplicativity': local(4, 2*2) != local(4, 2)**2,
    'zero to the zeroth power is not zero': local(2, power(0, 0)) != 0,
    'negative exponents require inversion': local(2, power(2, -3)) != local(2, 2)**3,
    'different primes give units': local(3, power(5, 2)) != power(3, -2),
    'log sign matters': log_normal_form(2, local(2, 4)) != (val(2, 4), 1),
}

a, b = -2, 1
q, r = power(2, a), power(2, b)
h = Q(1, 2)
examples = [
    (4, abs(4), local(2, 4)),
    (3, local(3, 0), local(3, 1)),
    (a, q, local(2, q)),
    (b, 0, local(2, -3*r)),
    (0, local(2, 4), local(2, -4)),
    (3, val(3, 1), local(3, 1)),
    (local(2, r), local(2, q), local(2, r*q)),
    (local(2, q), local(2, 1/q), local(2, q)*local(2, 1/q)),
    (3, local(2, 2), local(2, 2**3)),
    (a, local(2, 2), local(2, power(2, a))),
    (a, val(2, 4), val(2, power(4, a))),
    (a, local(2, q), local(2, power(3, a))),
    (a, log_normal_form(2, local(2, q)), (-a, 1)),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logNotation'] = '(e, residual) denotes e log 2 + log residual for the plot default'
for i, expected in enumerate([
    (4, 4, h**2), (3, 0, 1), (-2, h**2, 4), (1, 0, h), (0, h**2, h**2),
    (3, 0, 1), (h, 4, 2), (4, h**2, 1), (3, h, h**3), (-2, h, 4),
    (-2, 2, -4), (-2, 4, 1), (-2, (2, 1), (2, 1)),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite local norms and symbolic log coefficients. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
