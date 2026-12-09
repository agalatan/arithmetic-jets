# scripts/verify_order_two.py
"""Exact sign checks for global and eventual nonnegativity in order two."""

from itertools import product
from math import isqrt


def radical_sign(k, u, d):
    """Sign of k + u sqrt(d), computed by rounding down the irrational part."""
    n = u * u * d
    r = isqrt(n)
    if u < 0:
        return -radical_sign(-k, -u, d)
    if k + r == 0:
        return int(r * r < n)
    return 1 if k + r > 0 else -1


def classify(a, b, u, v):
    if b * b + 4 * a < 0:
        return (u == v == 0,) * 2
    t = b * b + 2 * a
    d = t * t - 4 * a * a
    w = a * u + b * v
    z = a * v + b * w
    signs = [radical_sign(2 * y - t * x, x, d) for x, y in ((u, w), (v, z))]
    tail = all(s > 0 or (s == 0 and x >= 0) for s, x in zip(signs, (u, v)))
    return tail and min(u, v) >= 0, tail


def verify_order_two():
    counts = [0, 0, 0]
    for a, b, u, v in product(range(-6, 7), range(-6, 7), range(-3, 4), range(-3, 4)):
        if not a:
            continue  # IsRecList requires nonzero constant coefficient.
        answer = classify(a, b, u, v)
        values = [u, v]
        for _ in range(126):
            values.append(a * values[-2] + b * values[-1])
        # These are finite regression checks. Lean proves the two infinite assertions.
        observed = min(values) >= 0, min(values[64:]) >= 0
        assert answer == observed, (a, b, u, v, answer, observed)
        counts[sum(answer)] += 1
    assert min(counts) > 0
    # Long transients on a double root defeat any fixed-length prefix heuristic.
    n = 10**100
    assert classify(-1, 2, n, n - 1) == (False, False)
    assert classify(-1, 2, -n, 1 - n) == (False, True)
    # The smaller root alone remains, once with each sign.
    assert classify(-2, 3, 1, 1) == (True, True)
    assert classify(-2, 3, -1, -1) == (False, False)
    print(f"Order-two sign decisions checked on {sum(counts)} recurrences and 4 edge cases.")


if __name__ == "__main__":
    verify_order_two()
