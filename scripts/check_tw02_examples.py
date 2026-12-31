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

names = ('det_gram_snoc_le', 'det_gram_le_sub_mul_norm_sq', 'log_det_gram_upper_bound',
         'covolume_add_index_nonneg', 'volume_height_le_iff_valuation_sum_ge',
         'lower_bound_from_volume_height')
results = {n: dict(kind='theorem', module='RationalTwistedLattice',
                   checks=0, maxScaledError=0, failures=[]) for n in names}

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


I = diag(1, 1)
half = Q(1, 2)
bases = (I, diag(half, 3), ((1, 2), (2, 4)), ((0, 0), (0, 0)), ((1, 1), (0, 2)))
lifts = bases + (((1, 0), (1, 1), (0, 1)), ((1, 2),))
inputs = dict(bases=bases, lifts=lifts, primes=[2, 3], dimensions=[0, 1, 2],
              arithmetic='exact rational, real log bounds checked after exponentiating')

for W, T in product(bases, lifts):
    A = mul(T, W)
    for k in (0, 1):
        left = tuple(row[:k] for row in A)
        u = tr(A)[k]
        extended = tuple(row[:k+1] for row in A)
        check(0, (W, T, k), volume(extended) <= volume(left)*dot(u, u))
    for n in range(3):
        Y = tuple(row[:n] for row in W)
        U = tuple(row[n:] for row in W)
        first = changed(gram(T), Y)
        norms = [dot(u, u) for u in tr(mul(T, U))]
        check(1, (W, T, n), changed(gram(T), W) <= first*prod(norms))
        if det(W) and volume(T):
            for r, s in product((1, 2), repeat=2):
                C = r*first
                short = s*max(norms, default=Q(1))
                check(2, (W, T, n, r, s), 0 < volume(A) <= C*short**(2-n))

# Global Y,U form the columns of W. Local data are identities off {2,3}.
for a, b, u, v, slack in product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (0, 1)):
    W = diag(Q(2)**a, Q(3)**b)
    R = diag(Q(3)**u, Q(2)**v)
    y, z = tr(mul(R, W))
    C, short = dot(y, y), dot(z, z)
    index = denom = ratio_height = Q(1)
    for p in (2, 3):
        T = diag(Q(p)**u, Q(p)**v)
        c = max(0, -u-val(p, W[0][0]))
        g = Q(p)**(-v-val(p, W[1][1]))
        block = ((Q(p)**c,),)
        if not integral(lift(T, W, block, g), p):
            raise ValueError('local integrality failed')
        index *= Q(p)**(c+slack)
        denom *= Q(p)**(-val(p, g**-2))
        ratio_height *= Q(p)**(-val(p, volume(R)/volume(T)))
    check(3, (R, W, slack), C*index**2*short*denom*ratio_height >= 1)

# Signed D is permitted for the equivalence. b,E,h are logs of B,F,H.
args = (half, Q(1), Q(3))
grid = (Q(0), Q(2), Q(-1, 3), Q(3, 2))
inputs.update(arguments=args, grid=grid)
for r, s in product(grid, repeat=2):
    height = Q(2)**(-val(2, r))*Q(3)**(-val(3, s))
    contribution = Q(2)**val(2, r)*Q(3)**val(3, s)
    for D, B, F, H in product(range(-2, 3), args, args, args):
        check(4, (r, s, D, B, F, H), height <= (B*F/H)**D, (H/B/F)**D <= contribution)


def premises(x, cost, vol, b, E, h, D):
    # x = c + 2δ, cost = n' (b_short + b_denom), vol = b_volume
    return (x+cost+vol >= 0, cost <= D*b, vol <= D*(b+E-h), b <= E, D >= 0)


def conclusion(x, cost, vol, b, E, h, D):
    return D*(h-3*E) <= x


negative = {
    'zero column prevents positive determinant': volume(diag(1, 0)) == 0,
    'squared norm cannot be replaced by norm': volume(diag(1, 2)) > 2,
    'omitting the second short column underestimates': volume(diag(2, 2)) > 4,
    'nonintegral local input may give negative covolume sum': volume(diag(half, 1)) < 1,
    'valuation sign matters': Q(2)**(-val(2, 2)) <= 1 < Q(2)**val(2, 2),
}
# Search for a counterexample to the final implication upon dropping each premise.
keys = ('hcov', 'hcomp', 'h_volume', 'hbE', 'hD_nn')
controls = {}
for row in product((-2, -1, 0, 1, 2), repeat=7):
    flags = premises(*row)
    if all(flags):
        check(5, row, conclusion(*row))
    elif flags.count(False) == 1 and not conclusion(*row):
        controls.setdefault(keys[flags.index(False)], row)
inputs['counterexamples'] = controls
for key in keys:
    negative['dropping '+key+' can invalidate the bound'] = key in controls

t, k, a, h = 2, 1, 2, 4
A = ((1, t), (0, 1))
W = ((1, t, 0), (0, 1, t), (0, 0, 1))
bound1 = dot(tr(A)[1], tr(A)[1])
bound2 = prod(dot(z, z) for z in tr(W)[1:])
index_cost = volume(diag(2, 1))*Q(2)**(2*k)
family = Q(2)**(-val(2, volume(diag(2, 1))))
x = 2+2*1
target = 2*(h-3)
check(5, 'conditional example premises', all(premises(x, 2, 2*(2-h), 1, 1, h, 2)))
examples = [
    (volume(A), bound1, bound1-volume(A)),
    (volume(W), bound2, bound2-volume(W)),
    (volume(W), Q(1+t*t)**2, Q(1+t*t)**2/volume(W)),
    (index_cost, family, index_cost*family),
    (Q(2)**(-val(2, 2**a)), 2*(1+1-2), Q(2)**val(2, 2**a)),
    (target, x, x-target),
]
inputs['examples'] = dict(zip(names, examples))
inputs['logColumnsOneBased'] = [[], [], [1, 2, 3], [1, 2, 3], [1, 3], []]
for i, expected in enumerate([
    (1, 5, 4), (1, 25, 24), (1, 25, 25), (16, Q(1, 4), 4), (Q(1, 4), 0, 4), (2, 4, 2),
]):
    check(i, 'plot defaults', examples[i], expected)
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact finite Gram, height and conditional bound checks. '
                            'The general finite-dimensional statements require the Lean proofs.'),
                 default=str, indent=2))
sys.exit(int(not ok))
