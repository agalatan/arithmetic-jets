# scripts/verify_real_sign.py
"""Exact replay of the integral-root cutoff on small split recurrences."""

from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


def coefficients(roots):
    # Multiply the linear factors in ascending coefficient order.
    p = [1]
    for b in roots:
        p = [x - b * y for x, y in zip([0] + p, p + [0])]
    return [-z for z in p[:-1]]


def project(samples, bases, base):
    row = list(samples[:len(bases)])
    scale = 1
    for other in bases:
        if other != base:
            row = [y - other * x for x, y in zip(row, row[1:])]
            scale *= base - other
    return Fraction(row[0], scale)


def verify_real_sign():
    pool = (-3, -2, -1, 1, 2, 3)
    spectra = [r for k in range(1, 7) for r in combinations(pool, k)]
    spectra.extend([(-4, *pool, 4), (13, 14), (-14, 13)])
    cases = vanished = fractional = 0
    for roots in spectra:
        k = len(roots)
        a = coefficients(roots)
        assert all(sum(c * b**j for j, c in enumerate(a)) == b**k for b in roots)
        for init in ([0] * k, [1] * k, [0] * (k - 1) + [1], [(-1)**i * i for i in range(k)]):
            cases += 1
            H = max(map(abs, a + init))
            B = 1 + k * H
            L = isqrt(H)
            blocks = k + B.bit_length() * (18 * k)
            M = L * blocks
            assert (L + 1)**L >= 2 * L**L and 2**blocks > k * B**(18*k)
            assert all(abs(b*c) <= H for b, c in combinations(roots, 2))
            u = list(init)
            for _ in range(4 * k + 6):
                u.append(sum(c * t for c, t in zip(a, u[-k:])))
            # Project on the original roots and independently on each squared spectrum.
            w = {b: project(u, roots, b) for b in roots}
            for r in (0, 1):
                y = u[r::2]
                bases = sorted({b*b for b in roots})
                v = {q: project(y, bases, q) for q in bases}
                for q in bases:
                    assert v[q] == sum(w[b] * b**r for b in roots if b*b == q)
                assert all(t == sum(v[q] * q**n for q in bases) for n, t in enumerate(y))
                v = {q: c for q, c in v.items() if c}
                if not v:
                    vanished += 1
                    assert not any(y)
                    continue
                fractional += any(c.denominator > 1 for c in v.values())
                top = max(v)
                for q in v:
                    if q < top:
                        assert (L + 1) * q <= L * top
                        assert abs(v[q]) <= B**(18*k) * abs(v[top])
                for n in (M, M + 1):
                    tail = sum(abs(c) * q**n for q, c in v.items() if q != top)
                    assert tail < abs(v[top]) * top**n
    assert vanished and fractional
    print(f"Integral roots: {cases} recurrences, {vanished} zero parities, "
          f"{fractional} parities with nonintegral amplitudes")


if __name__ == "__main__":
    verify_real_sign()
