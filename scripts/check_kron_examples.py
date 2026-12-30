"""Finite exact B1 checks for rational Kronecker products. Pass a beweise checkout."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/ArithmeticTensorVolume.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566':
    raise ValueError('ArithmeticTensorVolume.lean differs from the reviewed source')

names = ('gramMat_kronecker', 'volumeZ_kronecker', 'padicValRat_volumeZ_kronecker',
         'chainIn', 'chainOut', 'card_chainIn', 'chainKron', 'volumeZ_chainKron',
         'padicValRat_volumeZ_chainKron', 'volumeZ_chainKron_pos')
results = {n: dict(kind='def' if i in (3, 4, 6) else 'theorem',
                   module='ArithmeticTensorVolume', checks=0, maxScaledError=0,
                   failures=[]) for i, n in enumerate(names)}


def check(i, key, got, want=True):
    row = results[names[i]]
    row['checks'] += 1
    if got != want:
        row['failures'].append(dict(inputs=key, actual=got, expected=want))


def gram(A):
    cols = list(zip(*A))
    return tuple(tuple(sum(x*y for x, y in zip(u, v)) for v in cols) for u in cols)


def volume(A):
    # Gaussian elimination with exact rational pivots on the full Gram matrix.
    G = [list(map(Q, row)) for row in gram(A)]
    z = Q(1)
    for i, row in enumerate(G):
        if not row[i]:
            # Gram Schur complement is positive semidefinite.
            return Q(0)
        z *= row[i]
        for other in G[i+1:]:
            q = other[i]/row[i]
            for j in range(i+1, len(row)):
                other[j] -= q*row[j]
    return z


def kron(A, B):
    return tuple(tuple(x*y for x in a for y in b) for a in A for b in B)


def chain(factors):
    if not factors:
        return ((1,),)
    return kron(factors[0], chain(factors[1:]))


def indices(dims):
    if not dims:
        return [()]
    return [(x,) + tail for x in range(dims[0]) for tail in indices(dims[1:])]


def tuples(dims):
    return list(product(*(range(d) for d in dims)))


def val(x, p):
    x = Q(x)
    if not x:
        raise ValueError('zero is outside this valuation test')
    def order(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k
    return order(x.numerator)-order(x.denominator)


matrices = (((1,),), ((0,),), ((Q(-1, 2),),), ((2,), (1,)), ((3, 1),),
            ((1, 1), (0, 2)), ((2, 1), (4, 2)), ((1, 0), (0, Q(1, 3)), (0, 1)))
primes = (2, 3, 5)
inputs = dict(matrices=matrices, primes=primes, arithmetic='exact rational',
              chainLengths=[0, 1, 2, 3], indexDimensions=[0, 1, 2, 3])

for A, B in product(matrices + (((),),), repeat=2):
    K = kron(A, B)
    a, b = volume(A), volume(B)
    z = volume(K)
    m, n = len(A[0]), len(B[0])
    check(0, (A, B), gram(K), kron(gram(A), gram(B)))
    check(1, (A, B), z, a**n*b**m)
    if a and b:
        for p in primes:
            check(2, (A, B, p), val(z, p), n*val(a, p)+m*val(b, p))

for size in range(4):
    for dims in product(inputs['indexDimensions'], repeat=size):
        check(3, dims, indices(dims), tuples(dims))
        check(4, dims, indices(dims), tuples(dims))
        check(5, dims, len(indices(dims)), prod(dims))
    for factors in product(matrices, repeat=size):
        d = tuple(len(A[0]) for A in factors)
        m = tuple(len(A) for A in factors)
        K = chain(factors)
        check(3, factors, len(K[0]), len(indices(d)))
        check(4, factors, len(K), len(indices(m)))
        # Check each entry via a flat multi-index product, without recursion.
        for u, row in zip(tuples(m), K, strict=True):
            for v, entry in zip(tuples(d), row, strict=True):
                check(6, (factors, u, v), entry,
                      prod(A[i][j] for A, i, j in zip(factors, u, v)))
        z = volume(K)
        Z = tuple(map(volume, factors))
        weights = [prod(d)//k for k in d]
        check(7, factors, z, prod(t**n for t, n in zip(Z, weights)))
        if all(Z):
            for p in primes:
                check(8, (factors, p), val(z, p),
                      sum(n*val(t, p) for t, n in zip(Z, weights)))
            check(9, factors, z > 0)

def diagonal(t):
    return ((1, 0), (0, t))


def scalar(t):
    return ((t,),)


A, B = ((1, 1), (1, 1)), ((1, 1), (1, 2))
h = Q(1, 2)
examples = [
    (gram(A)[0][1], gram(B)[0][1], gram(kron(A, B))[0][3]),
    (volume(scalar(2))**2, volume(diagonal(1)), volume(kron(scalar(2), diagonal(1)))),
    (4, -2, val(volume(kron(scalar(2), diagonal(h))), 2)),
    (2, 3, len(indices((2, 3)))),
    (4, 6, len(indices((4, 6)))),
    (3, 2, len(indices((2, 2, 2)))),
    tuple(chain(tuple(map(scalar, (2, 3, -1)[:i])))[0][0] for i in range(1, 4)),
    (16, h**4, volume(chain((diagonal(2), diagonal(h))))),
    (8, -4, val(volume(chain((diagonal(4), diagonal(h)))), 2)),
    (volume(scalar(h)), 1, volume(chain((scalar(h), diagonal(1))))),
]
inputs['examples'] = dict(zip(names, examples))
for i, expected in enumerate([(2, 3, 6), (16, 1, 16), (4, -2, 2), (2, 3, 6),
                              (4, 6, 24), (3, 2, 8), (2, 6, -6), (16, Q(1,16), 1),
                              (8, -4, 4), (Q(1,4), 1, Q(1,16))]):
    check(i, 'plot defaults', examples[i], expected)

X, Y = scalar(2), diagonal(3)
z = volume(kron(X, Y))
negative = {
    'factor order affects entries': kron(A, B) != kron(B, A),
    'unweighted volume product fails': z != volume(X)*volume(Y),
    'unweighted valuation sum fails': val(z, 2) != val(volume(X), 2)+val(volume(Y), 2),
    'empty chain has a unit index': indices(()) != [],
    'zero dimension annihilates product': not indices((2, 0)),
    'index count is not additive': len(indices((2, 3))) != 2+3,
    'singular factor destroys positivity': volume(chain((X, A))) == 0,
}
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact rational checks on finite matrix products and chains. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
