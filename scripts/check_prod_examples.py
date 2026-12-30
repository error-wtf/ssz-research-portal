"""Finite exact checks for the rational product formula. Pass the pinned beweise checkout."""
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

names = ('log_nat_eq_sum_padicValNat', 'padicValRat_eq_num_sub_den',
         'log_abs_rat_eq_sum_padicValRat', 'primeFinset', 'mem_primeFinset',
         'finite_support_padicValRat', 'log_abs_rat_eq_finsum_padicValRat',
         'rational_product_formula_finset', 'rational_product_formula_finsum')
results = {n: dict(kind='def' if i == 3 else 'theorem', module='RationalProductFormula',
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


def factors(n):
    if n < 1:
        raise ValueError('factorization needs a positive integer')
    result = {}
    p = 2
    while n > 1:
        while n % p == 0:
            n //= p
            result[p] = result.get(p, 0) + 1
        p += 1
    return result


def prime_finset(S):
    return {n for n in S if n > 1 and not any(n % d == 0 for d in range(2, n))}


def log_argument(q, P):
    # Represent a sum of real logarithms by the exact positive argument of its log.
    x = Q(1)
    for p in P:
        x *= Q(p)**val(p, q)
    return x


def balance(q, P):
    x = abs(q)
    for p in P:
        x *= local(p, q)
    return x


primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
grid = tuple(sorted({Q(n, d) for n in range(-32, 33) for d in range(1, 21)}))
universe = (0, 1, 2, 3, 4, 5, 6, 7, 9, 11)
inputs = dict(primes=primes, rationals=grid, naturals=[1, 64], subsetUniverse=universe,
              arithmetic='exact rational, log sums encoded by positive arguments')

for flags in product((False, True), repeat=len(universe)):
    S = {n for n, keep in zip(universe, flags) if keep}
    T = prime_finset(S)
    check(3, sorted(S), sorted(T), sorted(S.intersection(primes)))
    for p in primes:
        check(4, (sorted(S), p), p in T, p in S)

for n in range(1, 65):
    support = set(factors(n))
    for P in (support, set(primes)):
        check(0, (n, sorted(P)), log_argument(n, P), n)

for q in grid:
    # Every prime divisor is ≤ the nonzero integer it divides.
    if max(abs(q.numerator), q.denominator) > primes[-1]:
        raise ValueError('increase prime coverage')
    support = {p for p in primes if val(p, q)}
    numerator = factors(abs(q.numerator)) if q else {}
    denominator = factors(q.denominator)
    check(5, q, sorted(support), sorted(numerator.keys() | denominator.keys()))
    if not q:
        continue
    for p in primes:
        check(1, (p, q), val(p, q), numerator.get(p, 0)-denominator.get(p, 0))
    for P in (support, support | {67, 71}, set(primes)):
        check(2, (q, sorted(P)), log_argument(q, P), abs(q))
        check(7, (q, sorted(P)), balance(q, P), 1)
    check(6, q, log_argument(q, support), abs(q))
    local_support = {p for p in primes if local(p, q) != 1}
    check(8, q, (sorted(local_support), balance(q, local_support)), (sorted(support), 1))

negative = {
    'missing prime loses multiplicity': log_argument(12, {2}) != 12,
    'extra composite double counts': log_argument(12, {2, 3, 4}) != 12,
    'denominator must subtract': val(3, Q(2, 9)) != 2,
    'absolute value is needed': log_argument(-6, {2, 3}) != -6,
    'one and composites are removed': prime_finset({1, 2, 4}) != {1, 2, 4},
    'cancellation reduces support': val(3, Q(12, 15)) == 0,
    'omitting numerator breaks product': balance(Q(2, 3), {3}) != 1,
    'omitting denominator breaks product': balance(Q(2, 3), {2}) != 1,
    'zero cannot give a unit product': balance(Q(0), set()) != 1,
}

S = set(range(1, 7))
T = prime_finset(S)
x, y, z, w = Q(-3, 4), Q(4, 3), Q(1, 12), Q(5, 9)
P = {2, 3, 5}
W = {p for p in primes if val(p, -w)}
examples = [
    (log_argument(12, {2}), log_argument(12, {3}), log_argument(12, {2, 3})),
    (val(2, abs(x.numerator)), val(2, x.denominator), val(2, x)),
    (log_argument(-y, {2}), log_argument(-y, {3}), log_argument(-y, P)),
    (len(S), len(T), len(S-T)),
    (5, int(5 in S), int(5 in T)),
    (val(2, z), val(3, z), sum(val(p, z) != 0 for p in primes)),
    (log_argument(w, {3}), log_argument(w, {5}), log_argument(w, W)),
    (abs(y), balance(y, P)/abs(y), balance(y, P)),
    (abs(-w), balance(-w, W)/abs(-w), balance(-w, W)),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logArgumentRows'] = [names[i] for i in (0, 2, 6, 7, 8)]
for i, expected in enumerate([
    (4, 3, 12), (0, 2, -2), (4, Q(1, 3), Q(4, 3)), (6, 3, 3), (5, 1, 1),
    (-2, -1, 2), (Q(1, 9), 5, Q(5, 9)), (Q(4, 3), Q(3, 4), 1), (Q(5, 9), Q(9, 5), 1),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite local norms and positive log arguments. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
