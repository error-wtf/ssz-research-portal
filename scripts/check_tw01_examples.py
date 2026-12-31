"""Finite exact checks for twisted lattices. Pass the pinned beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/RationalTwistedLattice.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '7c917d9951e49865f9746dd73ae630c02fd26cefd81be2d259e2605e1700637e':
    raise ValueError('RationalTwistedLattice.lean differs from the reviewed source')

names = ('blockScale', 'det_blockScale', 'blockLift', 'blockLift_eq_mul_blockScale',
         'det_block_gram_eq', 'det_gram_reindex_eq', 'isPIntegral_gramMat_entries',
         'det_gram_fromCols_ratio', 'local_gram_valuation_ge', 'log_det_gram_lower_bound')
results = {n: dict(kind='def' if i in (0, 2) else 'theorem', module='RationalTwistedLattice',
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
    (a, b), (c, d) = A
    return Q(a*d-b*c)


def changed(G, W):
    return det(mul(mul(tr(W), G), W))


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


def scale(C, g, k):
    return tuple(row+(0,)*k for row in C)+tuple(
        (0,)*len(C)+tuple(g if i == j else 0 for j in range(k)) for i in range(k))


def lift(T, W, C, g):
    n = len(C)
    Y = tuple(row[:n] for row in W)
    U = tuple(row[n:] for row in W)
    return tuple(a+tuple(g*x for x in b)
                 for a, b in zip(mul(mul(T, Y), C), mul(T, U), strict=True))


def integral(B, p):
    return all(x.denominator % p for row in B for x in row)


def diag(x, y):
    return ((x, 0), (0, y))


def volume(T):
    return det(gram(T))


def bound(p, C, g, k, ratio):
    return -2*val(p, det(C))-2*k*val(p, g)+val(p, ratio)


I = diag(1, 1)
singular = ((1, 2), (2, 4))
half = Q(1, 2)
bases = (I, singular, ((0, 1), (-1, 2)), ((half, 1), (0, 3)))
lifts = bases + (((1, 0), (1, 1), (0, 1)), ((1, 2),))
blocks = ((), ((0,),), ((-2,),), ((half,),), I, singular, ((1, 2), (3, 5)))
primes = (2, 3, 5)
gammas = (Q(0), Q(-2), Q(1, 3), Q(1))
inputs = dict(bases=bases, lifts=lifts, blocks=blocks, primes=primes, gammas=gammas,
              arithmetic='exact rational, real log bounds checked after exponentiating')

for C, g in product(blocks, gammas):
    n, k = len(C), 2-len(C)
    S = scale(C, g, k)
    for i, j in product(range(2), repeat=2):
        check(0, (C, g, i, j), S[i][j], C[i][j] if max(i, j) < n else g if i == j else 0)
    check(1, (C, g), det(S), det(C)*g**k)
    for W, T in product(bases, lifts):
        B = lift(T, W, C, g)
        A = mul(T, W)
        for i, row in enumerate(A):
            for j in range(2):
                check(2, (T, W, C, g, i, j), B[i][j],
                      dot(row[:n], tr(C)[j]) if j < n else g*row[j])
        check(3, (T, W, C, g), B, mul(A, S))
        check(4, (T, W, C, g), volume(B), det(C)**2*g**(2*k)*changed(gram(T), W))
        for p in primes:
            if integral(B, p):
                check(6, (B, p), integral(gram(B), p))
                if det(W) and det(C) and g and volume(T):
                    ratio = volume(I)/volume(T)
                    gap = val(p, changed(gram(I), W))-bound(p, C, g, k, ratio)
                    check(8, (T, W, C, g, p), (gap >= 0, gap), (True, val(p, volume(B))))

for W, G in product(bases, bases + (diag(-1, 2),)):
    check(5, (W, G), changed(G, W), changed(G, tuple(row[::-1] for row in W)))
for T, V, W in product(lifts, lifts, bases):
    if det(W) and volume(V):
        check(7, (T, V, W), changed(gram(T), W)/changed(gram(V), W), volume(T)/volume(V))

# For p = 2,3 vary the local lifts and clear their denominators. Elsewhere
# T_p = I, C_p = 1 and gamma_p = 1. All global data use only those two primes.
inputs['globalExponents'] = [-1, 0, 1]
for a, b, u, v, slack in product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (0, 1)):
    W = diag(Q(2)**a, Q(3)**b)
    R = diag(Q(3)**u, Q(2)**v)
    target = changed(gram(R), W)
    lower = Q(1)
    for p in (2, 3):
        T = diag(Q(p)**u, Q(p)**v)
        c = max(0, -u-val(p, W[0][0]))
        j = -v-val(p, W[1][1])
        C, g = ((Q(p)**c,),), Q(p)**j
        ratio = volume(R)/volume(T)
        B = lift(T, W, C, g)
        check(8, (p, R, W, T, C, g), integral(B, p) and val(p, target) >= bound(p, C, g, 1, ratio))
        lower *= Q(p)**(-2*(c+slack)-2*j+val(p, ratio))
    check(9, (R, W, slack), 0 < lower <= target)

t, k = 2, 1
C, W = ((3,),), ((1, 1), (0, 2))
S, B = scale(C, t, 1), lift(I, W, C, t)
M = diag(t, 1)
G = gram(((1, Q(t, 3)), (0, 1)))
d1, d2 = changed(gram(M), W), changed(gram(I), W)
lo = bound(2, ((2**k,),), 1, 1, volume(M)/volume(I))
actual = val(2, changed(gram(M), I))
examples = [
    (S[0][0], S[0][1], S[1][1]),
    (det(C), t, det(S)),
    (B[0][0], B[0][1], B[1][1]),
    (B[0][1], mul(W, S)[0][1], B[0][1]-mul(W, S)[0][1]),
    (volume(W), det(S)**2, volume(B)),
    (det(M), changed(I, M), changed(I, tuple(row[::-1] for row in M))),
    (G[0][0], G[0][1], G[1][1]),
    (d1, d2, d1/d2),
    (lo, actual, actual-lo),
    (Q(2)**lo, volume(M), volume(M)/Q(2)**lo),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logArgumentRows'] = [names[9]]
for i, expected in enumerate([
    (3, 0, 2), (3, 2, 6), (3, 2, 4), (2, 2, 0), (4, 36, 144), (2, 4, 4),
    (1, Q(2, 3), Q(13, 9)), (16, 4, 4), (0, 2, 2), (1, 4, 4),
]):
    check(i, 'plot defaults', examples[i], expected)

negative = {
    'gamma multiplicity cannot be dropped': det(scale((), 2, 2)) != 2,
    'left and right multiplication differ': mul(S, W) != B,
    'Gram determinant needs a square': volume(B) != det(S)*volume(W),
    'nonbijective reindexing fails': changed(I, ((1, 1), (0, 0))) != changed(I, I),
    'nonintegral lift can yield nonintegral Gram': not integral(gram(diag(half, 1)), 2),
    'singular basis destroys denominator': changed(I, singular) == 0,
    'missing local integrality can violate lower bound':
        val(2, volume(diag(half, 1))) < bound(2, ((1,),), 1, 1, Q(1)),
    'understating d can violate global bound':
        integral(lift(I, diag(half, 1), ((2,),), 1), 2) and volume(diag(half, 1)) < 1,
}
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite block lifts and finite-support local families. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
