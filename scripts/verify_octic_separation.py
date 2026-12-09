# scripts/verify_octic_separation.py
"""Exact cross-checks for the octic orders, local scalings and diagonal metrics."""

from fractions import Fraction
from math import gcd, isqrt, prod


def verify_octic_separation():
    """Check finite identities independently of the Lean proof of the infinite sums."""
    assert 8**8 * 6**7 == 2**31 * 3**7
    assert 8**8 * 96**7 == 2**59 * 3**7
    assert 8**8 * 486**7 == 2**31 * 3**35
    assert 41458066866407468 * 2**59 - 477677600553109869 * 3**35 == 1
    assert Fraction((-96)**5, 8**8) == -486
    assert Fraction((-96)**3, 8**5) == -27
    for p in range(3, 1024, 2):
        if any(p % k == 0 for k in range(2, isqrt(p) + 1)):
            continue
        assert any(pow(u, 8, p) == 16 % p for u in range(1, p))
    for d, m in [(8, 6), (8, 10), (16, 6), (24, 6), (40, 10), (48, 30)]:
        h, b = d // 2, m // 2
        a = -(2**h) * m
        assert (h + 1)**2 == 1 + d * (h // 2 + 1)
        assert gcd(h + 1, d) == 1
        den = [2**((h + 1) * j // d) for j in range(d)]
        if (d, m) == (8, 6):
            assert den == [1, 1, 2, 2, 4, 8, 8, 16]
        for j in range(d):
            q, r = divmod((h + 1) * j, d)
            assert Fraction(a**j, den[j]**d) == (-b)**j * 2**r
            # The coefficient of the r-th normalized monomial in gamma^j.
            assert Fraction(a**q * den[r], 2**((h // 2 + 1) * j)) == (-b)**q
        ratios = [Fraction(2**j, den[j]**2) for j in range(d)]
        assert prod(ratios) == 1
        for j in range(h):
            assert (ratios[j], ratios[j+h]) == ((2, Fraction(1, 2)) if j % 2 else (1, 1))
        # Compare h-th powers of the weights with 1 and r^h = m exactly.
        right = [ratios[j]**h * m**j for j in range(d)]
        assert right[0] == 1 and min(right[1:]) > m
    print("OK: octic orders, odd-prime scalings, weight pairs and first missing shell")


if __name__ == "__main__":
    verify_octic_separation()
