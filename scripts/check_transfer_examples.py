"""Finite B14 checks with the Python standard library. Pass a beweise checkout."""
from datetime import datetime, timezone
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

source = Path(sys.argv[1]) / 'docs/rh-green-v11-b14/ScaleTransfer.lean'
digest = sha256(source.read_bytes()).hexdigest()
if digest != '47c278a3d2f3a5d418f1d42b74712cc1183fa9a1059e85065c06478d1f7f9ff0':
    raise ValueError('ScaleTransfer.lean differs from the reviewed B14 source')

names = ('tilt', 'localized_step', 'shell_transfer', 'log_barrier')
results = {n: dict(kind='theorem', module='ScaleTransfer', checks=0,
                   maxScaledError=0, failures=[]) for n in names}
signed = tuple(map(Q, ['-2', '-1', '0', '1/4', '1/2', '1', '2']))
ratios = tuple(map(Q, ['0', '1/4', '1/2', '3/4', '999/1000']))
lengths = (0, 1, 2, 3, 10, 64)
precision, tolerance = 60, D('1e-55')
inputs = dict(signed=signed, ratios=ratios, lengths=lengths, decimalPrecision=precision,
              scaledTolerance=tolerance, barrierMultipliers=[1, 2, 4, 9],
              shellProfiles=['saturated', 'alternating sign', 'half'])


def check(name, key, got, want=True):
    row = results[name]
    row['checks'] += 1
    if isinstance(got, D):
        error = abs(got-want)/max(1, abs(want))
        row['maxScaledError'] = max(row['maxScaledError'], float(error))
        passed = error <= tolerance
    else:
        passed = got == want
    if not passed:
        row['failures'].append(dict(inputs=key, actual=str(got), expected=str(want)))


def decimal(q):
    return D(q.numerator)/q.denominator


def factors(s, d, t, x):
    return decimal(-(s+d)*t).exp() * decimal(-(1-s-d)*(t-x)).exp()


with localcontext() as ctx:
    ctx.prec = precision
    for s, d, t, x in product(signed, repeat=4):
        # Independent exact exponent after cancellation of the t-dependent tilt.
        a = -(s+d)*t
        b = -(1-s-d)*(t-x)
        check('tilt', (s,d,t,x), a+b, -t+(1-s-d)*x)
        check('tilt', (s,d,t,x), factors(s,d,t,x),
              decimal(-d*x).exp()*factors(s,0,t,x))
    check('tilt', 'default', factors(Q(1,2),Q(1,4),1,1), D('-.75').exp())

    for a in (v for v in signed if v > 0):
        threshold = (2/a)**2
        for multiplier in inputs['barrierMultipliers']:
            x = threshold*multiplier
            # Squaring is order-preserving here because a and x are positive.
            check('log_barrier', (a,x), (a*x/2)**2 >= x)
            left = (decimal(a*x)-decimal(x).sqrt()).exp()
            right = decimal(a*x/2).exp()
            check('log_barrier', (a,x), left >= right)
            check('log_barrier', (a,x), left == right, multiplier == 1)

for a, b, r in product(signed, repeat=3):
    check('localized_step', (a,b,r), (a-r*b)**2-a*a, r*r*b*b-2*r*a*b)
for b, r, delta in [(1,Q(1,2),Q(-3,4)),(-1,Q(1,2),Q(5,4)),(1,0,0)]:
    check('localized_step', (1,b,r), (1-r*b)**2-1, delta)

for C, r, m in product([Q(0), Q(1), Q(3,2)], ratios, lengths):
    majorant = [C*r**j for j in range(m)]
    check('shell_transfer', (C,r,m), sum(majorant)*(1-r), C*(1-r**m))
    for label, sequence in zip(inputs['shellProfiles'], (
        majorant, [(-1)**j*v for j,v in enumerate(majorant)], [v/2 for v in majorant]
    )):
        check('shell_transfer', (C,r,m,label), sum(sequence) <= C/(1-r))
check('shell_transfer', 'default', sum(Q(1,2)**j for j in range(3)), Q(7,4))

negative = {
    'tilt: wrong sign of x at s=1/2,d=1/4,t=x=1':
        factors(Q(1,2),Q(1,4),1,1) != D('-.25').exp(),
    'localized_step: dropping the cross term at a=b=1,r=1/2':
        (1-Q(1,2))**2-1 != Q(1,4),
    'shell_transfer: r=1 invalidates a cutoff-independent estimate for E=1':
        sum([1]*64) > sum([1]*3) and 1-Q(1)==0,
    'shell_transfer: C=1,r=1/2,E(0)=3 violates the envelope and the bound':
        3 > 1/(1-Q(1,2)),
    'log_barrier: a=1,x=1 below threshold reverses the inequality':
        (D(1)-D(1).sqrt()).exp() < D('.5').exp(),
}
ok = all(negative.values()) and all(r['checks'] and not r['failures'] for r in results.values())
print(json.dumps(dict(ok=ok, checkedAt=datetime.now(timezone.utc).isoformat(),
                      python=sys.version.split()[0], sourceSha256={source.name:digest},
                      scriptSha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                      inputs=inputs, results=results, negative=negative,
                      scope='Exact rational and finite decimal samples only. No verification '
                            'of the unproved critical subpower estimate or RH.'),
                 default=str, indent=2))
sys.exit(int(not ok))
