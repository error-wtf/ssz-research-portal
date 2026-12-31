"""Finite exact checks for scalar cancellation. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/ScalarGainCancellation.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != 'b10f1fe5aa5bf3a088bb7e10d32a1eaac0cad6a705b11c6e3f3a66c8fc08223e':
    raise ValueError('ScalarGainCancellation.lean differs from the reviewed source')

names = ('scaledLift', 'scaledClearer', 'volumeZ_id', 'volumeZ_smul_id',
         'volumeZ_scaledLift_at', 'volumeZ_ratio_scaledLift', 'padicValRat_ratio_scaledLift',
         'scaled_b_volume_eq', 'scaled_minimal_clearer_isPIntegral', 'scaled_minimal_delta_eq',
         'scaled_cancellation_exact', 'scaled_any_clearer_index_ge',
         'scaled_cancellation_lower_bound', 'general_scalar_rescaling_invariant')
results = {n: dict(kind='def' if i < 2 else 'theorem', module='ScalarGainCancellation',
                   checks=0, maxScaledError=0, failures=[]) for i, n in enumerate(names)}

def check(i, key, got, want=True):
    row = results[names[i]]
    row['checks'] += 1
    if got != want:
        row['failures'].append(dict(inputs=key, actual=got, expected=want))


def tr(A):
    return tuple(zip(*A))


def dot(v, w):
    return sum((x*y for x, y in zip(v, w, strict=True)), Q(0))


def mv(A, v):
    return tuple(dot(row, v) for row in A)


def mul(A, B):
    return tuple(mv(tr(B), row) for row in A)


def gram(A):
    return mul(tr(A), A)


def det(A):
    if not A:
        return Q(1)
    if len(A) == 1:
        return Q(A[0][0])
    if len(A) > 2:
        return sum((-1)**j*x*det(tuple(row[:j]+row[j+1:] for row in A[1:]))
                   for j, x in enumerate(A[0]))
    (a, b), (c, d) = A
    return Q(a*d-b*c)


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


def integral(B, p):
    return all(x.denominator % p for row in B for x in row)


def diag(x, y):
    return ((x, 0), (0, y))


def volume(T):
    return det(gram(T))


def smul(t, M):
    return tuple(tuple(t*x for x in row) for row in M)


def identity(d):
    return tuple(tuple(Q(i == j) for j in range(d)) for i in range(d))


def scaled(d, p0, k, p):
    return smul(Q(p0)**(-k if p == p0 else 0), identity(d))


def clearer(d, p0, k, p):
    return smul(Q(p0)**(k if p == p0 else 0), identity(d))


def invariant(p, A, B, C):
    return 2*val(p, det(C))-val(p, volume(A)/volume(B))


primes = (2, 3, 5, 7)
dims = (0, 1, 2, 3)
exps = (0, 1, 2, 4)
scalars = tuple(map(Q, ('0', '1', '-2', '1/3', '-5/2')))
inputs = dict(primes=primes, dimensions=dims, exponents=exps, scalars=scalars,
              arithmetic='exact rational, real log bounds checked after exponentiating')
for d in dims:
    I = identity(d)
    check(2, d, volume(I), 1)
    for t in scalars:
        check(3, (d, t), volume(smul(t, I)), t**(2*d))
    for p0, k in product(primes, exps):
        key = (d, p0, k)
        L = scaled(d, p0, k, p0)
        check(4, key, volume(L), Q(p0)**(-2*k*d))
        height = delta = Q(1)
        for p in primes:
            A = scaled(d, p0, k, p)
            C = clearer(d, p0, k, p)
            den = p0**k if p == p0 else 1
            check(0, key+(p,), smul(den, A), I)
            check(1, key+(p,), C, smul(den, I))
            ratio = volume(I)/volume(A)
            check(5, key+(p,), ratio, den**(2*d))
            check(6, key+(p,), val(p, ratio), 2*k*d if p == p0 else 0)
            height *= Q(p)**(-val(p, ratio))
            delta *= Q(p)**val(p, det(C))
            cleared = mul(mul(A, I), C)
            check(8, key+(p,), (cleared, integral(cleared, p)), (I, True))
        check(7, key, height, Q(p0)**(-2*k*d))
        check(9, key, delta, p0**(k*d))
        check(10, key, delta**2*height, 1)
        # Non-diagonal clearers, including p-local fractions and both determinant signs.
        for j, sign in product(range(3), (-1, 1)):
            U = tuple(tuple(sign*p0**j if i == r == 0 else Q(1, p0+1) if r > i else I[i][r]
                            for r in range(d)) for i in range(d))
            C = smul(p0**k, U[::-1])
            if not det(C) or not integral(mul(L, C), p0):
                raise ValueError('clearer hypotheses failed')
            idx = val(p0, det(C))
            check(11, (key, C), idx >= k*d)
            check(12, (key, C), Q(p0)**(2*idx)*height >= 1)

I = identity(2)
bases = (I, diag(2, Q(1, 3)), ((1, 2), (3, 1)))
lifts = bases + (((1, 0), (0, 1), (2, -1)),)
inputs.update(bases=bases, lifts=lifts)
for p, A, B, C, t in product(primes, lifts, lifts, bases, scalars[1:]):
    check(13, (p, A, B, C, t), invariant(p, A, smul(t, B), smul(1/t, C)), invariant(p, A, B, C))

negative = {
    'a missing Gram square changes volume': volume(smul(2, I)) != 2**2,
    'empty matrix has unit determinant': det(()) != 0,
    'ordinary identity fails to clear at p0': not integral(scaled(2, 2, 1, 2), 2),
    'singular clearer can be integral with zero valuation': integral(smul(0, I), 2)
                                                               and val(2, det(smul(0, I))) < 2,
    'nonintegral output can violate index bound': val(2, det(I)) < 2,
    'unweighted index fails cancellation': 2**2 * Q(2)**-4 != 1,
    'larger index need not cancel exactly': 2**6 * Q(2)**-4 > 1,
    'scaling lift alone changes invariant': invariant(2, I, smul(2, I), I) != invariant(2, I, I, I),
}

d, k, t, s = 2, 1, Q(2), 1
A, B = (scaled(d, 2, k, p) for p in (2, 3))
C, F = (clearer(d, 2, k, p) for p in (2, 3))
r, u = volume(I)/volume(A), volume(I)/volume(B)
v, w = val(2, r), val(3, u)
idx = val(2, det(C))
h = Q(2)**(-v)*Q(3)**(-w)
delta = Q(2)**idx
extra = diag(2**(k+s), 2)
j = val(2, det(extra))
X, Y = smul(t, I), smul(1/t, C)
examples = [
    (A[0][0], B[0][0], A[0][1]),
    (C[0][0], F[0][0], C[0][1]),
    (d, det(I), volume(I)),
    (t, gram(X)[0][0], volume(X)),
    (A[0][0], det(A), volume(A)),
    (volume(A), r, u),
    (k, v, w),
    (v, Q(2)**v*Q(3)**w, h),
    (A[0][0], C[0][0], mul(A, C)[0][0]),
    (k, idx, delta),
    (delta**2, h, delta**2*h),
    (k*d, j, j-k*d),
    (2**(2*j), h, 2**(2*j)*h),
    (2*val(2, det(Y)), val(2, volume(I)/volume(X)), invariant(2, I, X, Y)),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logColumnsOneBased'] = [[], [], [], [], [], [], [], [2, 3], [], [3], [1, 2, 3],
                               [], [1, 2, 3], []]
half, small = Q(1, 2), Q(1, 16)
for i, expected in enumerate([
    (half, 1, 0), (2, 1, 0), (2, 1, 1), (2, 4, 16), (half, Q(1, 4), small),
    (small, 16, 1), (1, 4, 0), (4, 16, small), (half, 2, 1), (1, 2, 4),
    (16, small, 1), (2, 3, 1), (64, small, 4), (0, -4, 4),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite scalar and nonscalar clearer examples. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
