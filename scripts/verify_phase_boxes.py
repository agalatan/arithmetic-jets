# scripts/verify_phase_boxes.py
"""Exact Gaussian-rational checks of the finite kernel and dependent phase examples."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


ONE = (1, 0)
I = (0, 1)
Q = (F(3, 5), F(4, 5))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c


def bar(x):
    return x[0], -x[1]


def scale(x, a):
    return a*x[0], a*x[1]


def total(xs):
    a = b = 0
    for x, y in xs:
        a += x
        b += y
    return a, b


@lru_cache(maxsize=4096)
def power(x, n):
    return ONE if not n else mul(x, power(x, n - 1))


def square(x):
    return x[0]**2 + x[1]**2


def box(phases, j):
    values = {ONE}
    for q in phases:
        values = {mul(x, power(q, a)) for x in values for a in range(j+1)}
    return values


def check_kernel():
    phases = (Q, power(Q, 2), bar(Q), I, ONE, Q)
    j = 1
    a = box(phases, j)
    larger = box(phases, j+1)
    assert len(a) < (j+1)**len(phases) and a <= larger
    for q in phases:
        assert {mul(q, x) for x in a} - a <= larger - a
    # Compare independent evaluations of the weighted sum and the pair expansion.
    for t, m, length in [(0, 0, 6), (19, 3, 5)]:
        ns = range(m, m+length)
        weights = [square(total(mul(bar(power(x, t)), power(x, n)) for x in a)) for n in ns]
        for b in (*set(phases), (F(1, 2), 0), (0, 0)):
            direct = total(scale(power(b, n), w) for n, w in zip(ns, weights))
            hits = sum(mul(b, x) in a for x in a)
            parts, resonant, e = [], [], 0
            for x in a:
                for y in a:
                    z = mul(mul(b, x), bar(y))
                    twist = mul(bar(power(x, t)), power(y, t))
                    term = mul(twist, total(power(z, n) for n in ns))
                    parts.append(term)
                    if z == ONE:
                        resonant.append(term)
                    else:
                        gap = square((z[0]-1, z[1]))
                        assert square(term)*gap <= 4
                        e = max(e, 1 + isqrt(gap.denominator // gap.numerator))
            assert total(parts) == direct
            assert total(resonant) == scale(power(b, t), length*hits)
            error = total([direct, scale(total(resonant), -1)])
            assert square(error) <= (2*e*len(a)**2)**2


def verify_phase_boxes():
    check_kernel()
    # Roots 25, 15 ± 20i, -7 ± 24i. Ignoring q² = (q)^2 gives a false negative.
    for n in range(32):
        x, y = power(Q, n)[0], power(power(Q, 2), n)[0]
        value = 3 + 2*x + 2*y
        assert value == 4*(x+F(1, 4))**2 + F(3, 4)
        assert (value * 25**n).denominator == 1
        # The top pair of real modes cancels on odd indices. There the next
        # layer 2 - 2 Re(q^n) touches zero on the circle, with a negative tail.
        raw = 7**n + (-7)**n + 5**n*(2-2*x) - 1
        assert raw.denominator == 1
        if n % 2:
            assert raw == 5**n*square((x-1, power(Q, n)[1])) - 1
    # Free minimum of the preceding quadratic example is -1. Flipping the
    # second harmonic makes this value attainable in the orbit closure.
    assert 3 + 2*power(Q, 3)[0] - 2*power(Q, 6)[0] < 0
    print("Phase products, resonances, translated blocks and dependent signs verified")


if __name__ == "__main__":
    verify_phase_boxes()
