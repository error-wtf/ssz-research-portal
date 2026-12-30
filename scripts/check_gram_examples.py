"""Exact finite Gram checks. Pass the pinned beweise checkout as argument."""
from datetime import datetime, timezone
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations
import json
from pathlib import Path
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b1/ArithmeticTensorVolume.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '121bbb30595e09f6f91300c18c198532a4f51f7e4cf0d7529f1a656d1829e566':
    raise ValueError('ArithmeticTensorVolume.lean differs from the reviewed source')

names = ('gramMat', 'volumeZ', 'gramMat_isHermitian', 'gramMat_quadForm_eq',
         'gramMat_posDef_of_injective', 'volumeZ_pos_of_injective',
         'volumeZ_ne_zero_of_injective', 'det_gramMat_basis_change',
         'volume_ratio_eq_Z_ratio')
results = {n: dict(kind='def' if i < 2 else 'theorem', module='ArithmeticTensorVolume',
                   checks=0, maxScaledError=0, failures=[]) for i, n in enumerate(names)}
grid = tuple(map(Q, ('-1', '0', '1/2', '1')))
bases = (((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 2), (0, 1)),
         ((Q(-1, 2), 1), (0, 3)), ((1, 2), (2, 4)), ((0, 0), (0, 0)))
inputs = dict(grid=grid, bases=bases, arithmetic='exact rational',
              additionalCases='empty columns, one row, rectangular lifts, nine player defaults')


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


# For width two, full column rank is tested directly on the row minors of A.
# Cauchy–Binet evaluates the determinant without multiplying A by its transpose.
reference = ((1, 0), (0, 2), (1, 1))
ref_gram = gram(reference)
ref_volume = sum(det(pair)**2 for pair in combinations(reference, 2))
for a, b, c, d in product(grid, repeat=4):
    for A in (((a, b), (c, d)), ((a, b), (c, d), (1, -1))):
        G = gram(A)
        Z = det(G)
        aa = sum(x*x for x, _ in A)
        bb = sum(y*y for _, y in A)
        ab = sum(x*y for x, y in A)
        check(0, A, G, ((aa, ab), (ab, bb)))
        minors = [det(pair) for pair in combinations(A, 2)]
        check(1, A, Z, sum(m*m for m in minors))
        check(2, A, G, tr(G))
        injective = any(minors)
        if injective:
            check(4, A, G[0][0] > 0 and Z > 0)  # Sylvester criterion
            check(5, A, Z > 0)
            check(6, A, Z != 0)
        for v in product(grid, repeat=2):
            form = dot(v, mv(G, v))
            check(3, (A, v), form, sum(x*x for x in mv(A, v)))
            if injective and any(v):
                check(4, (A, v), form > 0)
        for W in bases:
            z1 = changed(G, W)
            check(7, (A, W), z1, det(W)**2 * Z)
            if det(W):
                z2 = changed(ref_gram, W)
                check(8, (A, W), z1 / z2, Z / ref_volume)

check(1, 'two rows, zero columns', det(gram(((), ()))), Q(1))
check(1, 'one row, two columns', det(gram(((1, 2),))), Q(0))
check(5, 'one column', det(gram(((Q(1, 3),), (1,)))), Q(10, 9))

# Recompute the three displayed quantities of each interactive example.
A = ((1, 1), (0, 2))
G = gram(A)
Z = det(G)
H = gram(((1, 1), (Q(1, 2), 1)))
B = ((1, 0), (0, 2))
W = ((-1, 0), (0, 1))
u, v = (1, 1), (-1, 1)
check(0, 'default', (G[0][0], G[0][1], G[1][1]), (1, 1, 5))
check(1, 'default', (G[0][0]*G[1][1], G[0][1]**2, Z), (5, 1, 4))
check(2, 'default', (H[0][1], H[1][0], H[0][1]-H[1][0]), (Q(3, 2), Q(3, 2), 0))
check(3, 'default', (dot(u, mv(G, u)), *(x*x for x in mv(A, u))), (8, 4, 4))
check(4, 'default', (*(x*x for x in mv(A, v)), dot(v, mv(G, v))), (0, 4, 4))
check(5, 'default', (det(B)**2, ref_volume-det(B)**2, det(ref_gram)), (4, 5, 9))
check(6, 'default', (det(B), det(gram(B)), 1/det(gram(B))), (2, 4, Q(1, 4)))
check(7, 'default', (det(W), Z, changed(G, W)), (-1, 4, 4))
I = bases[0]
z1, z2 = changed(gram(I), I), changed(gram(B), I)
check(8, 'default', (z1, z2, z1/z2), (1, 4, Q(1, 4)))

singular = ((1, 1), (0, 0))
negative = {
    'reversing the Gram product changes its entries': gram(tr(A)) != G,
    'dropping off-diagonal terms changes Z': G[0][0]*G[1][1] != Z,
    'corrupting one off-diagonal entry breaks symmetry': ((1, 0), (1, 5)) != tr(((1, 0), (1, 5))),
    'dropping the cross term changes the quadratic form': dot(u, mv(G, u)) != G[0][0]+G[1][1],
    'dependent columns admit a nonzero null vector': any(v) and dot(v, mv(gram(singular), v)) == 0,
    'dependent columns give zero volume': det(gram(singular)) == 0,
    'an unsquared determinant fails under reflection': changed(G, W) != det(W)*Z,
    'a singular common basis destroys the denominator': changed(G, singular) == 0,
    'different basis changes need not preserve the ratio': changed(G, B)/changed(G, I) != Z/Z,
}
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite rational examples with at most two columns. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
