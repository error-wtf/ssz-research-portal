"""Finite models for the three product instances, independent of Lean."""
from itertools import product
import json

def tuples(*dims):
    return list(product(*map(range, dims)))

def check():
    for d, h in product(range(8), range(1, 6)):
        pairs = tuples(d, h)
        assert len(set(pairs)) == len(pairs) == d*h
    for j, pair in enumerate(tuples(3, 4)):
        assert pair == divmod(j, 4)
        assert (pair == (1, 1)) == (j == 5)
    for r, m in product(range(6), range(1, 5)):
        rows = tuples(*([m]*r))
        zero = sum(bool(t) and t[0] == 0 for t in rows)
        assert len(rows) == m**r
        assert zero == (m**(r-1) if r else 0)
    assert tuples() != tuples(0)
    assert (1, 0) != (1, 1) != (0, 1)
    return dict(inputShapes=40, comparisons=12, outputShapes=24,
                emptyChain=tuples(), zeroDimension=tuples(0), status="passed")

if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
