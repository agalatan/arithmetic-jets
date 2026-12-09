"""Finite projective-line models and exact changes of coefficients, no height estimates."""

from fractions import Fraction
from itertools import product
from math import gcd


def verify_empty_pair():
    primes = (2, 3, 5, 7)
    points = [(0, 3), (6, 0), (12, 35), (-35, 12), (30, 45), (9, -49)]
    for a, b in points:
        common = gcd(a, b)
        u, v = a // common, b // common
        for p in primes:
            previous = None
            for k in (1, 2, 3):
                q = p**k
                # Disjoint charts on P¹(Z/q). Solve the primitive section equation.
                chart = [(x, 1) for x in range(q)] + [(1, y) for y in range(0, q, p)]
                solutions = [(x, y) for x, y in chart if (v*x - u*y) % q == 0]
                if v % p:
                    section = (u * pow(v, -1, q) % q, 1)
                else:
                    section = (1, v * pow(u, -1, q) % q)
                assert solutions == [section]
                if previous is not None:
                    assert tuple(c % (q // p) for c in section) == previous
                previous = section
                if k == 1 and common % p == 0:
                    # Without removing the common factor the whole special fibre vanishes.
                    assert all((b*x - a*y) % p == 0 for x, y in chart)

    # Compare affine functions on zero and the coordinate vectors for the prime sum,
    # log discriminant and the formal Ackermann term. No evaluation of that term.
    probes = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for s, d, m in product((1, 2, 7), (1, 3), (1, 2, 5)):
        for logs, discr, ack in probes:
            weight = 1 + Fraction(1, s + 1)
            pair = weight * logs + weight * discr + ack
            polar = m * d * (pair + 4*s)
            # Clear the denominator in the unmarked disc and form expressions.
            disc = (s + 2) * (logs + discr) + (s + 1) * ack
            assert (s + 1) * d * pair == d * disc
            assert (s + 1) * polar == m * d * (disc + 4*s*(s + 1))


if __name__ == "__main__":
    verify_empty_pair()
