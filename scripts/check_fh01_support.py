"""Finite models for the private multiplicative-support lemma."""
import json
from fractions import Fraction
from itertools import product

primes = (2, 3, 5)
cases = 0
for exponents in product(range(-3, 4), repeat=3):
    factors = {p: Fraction(p)**(-v) for p, v in zip(primes, exponents)}
    allowed = {p for p, v in zip(primes, exponents) if v}
    support = {p for p, f in factors.items() if f != 1}
    assert support <= allowed
    if not any(exponents):
        assert not support
    cases += 1
# With exponent zero, using nonzero factors instead of nonunit factors fails.
assert Fraction(2)**0 != 0 and Fraction(2)**0 == 1
print(json.dumps(dict(primes=primes, cases=cases, negativeControl="nonzero vs nonunit", status="passed"), indent=2))
