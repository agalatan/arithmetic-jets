# scripts/verify_sharp_rigidity.py
"""Exact finite checks for the shift commutator and the threshold construction."""

from itertools import product
from math import isqrt, prod


def shift(q, f):
    return [sum(c * f[n + i] for i, c in enumerate(q))
            for n in range(len(f) - len(q) + 1)]


def check_powers(q, f):
    # Compare Q(E)^m applied to n*f with the commutator expansion at every site.
    g = f
    h = [n * z for n, z in enumerate(f)]
    euler = [i * z for i, z in enumerate(q)]
    for m in range(1, 13):
        error = shift(euler, g)
        g, h = shift(q, g), shift(q, h)
        assert h == [n * z + m * error[n] for n, z in enumerate(g)]


def endpoint(bits, length):
    values = []
    primes = [p for p in range(2, isqrt(length) + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    for n in range(length):
        y, modulus = 0, 1
        for p in primes:
            if p*p > n:
                break
            residue = values[n - p*p]
            y += modulus * ((residue - y) * pow(modulus, -1, p) % p)
            modulus *= p
        assert 0 <= y < modulus
        digit = bits[n % len(bits)]
        base = y + (1 + 2 * digit) * modulus
        # Force both choices of the diagonal avoidance step.
        excluded = base if n % 2 else base + 1
        z = base + modulus if base == excluded else base
        assert z != excluded and modulus <= z < 5 * modulus
        assert int(z >= 3 * modulus) == digit
        values.append(z)
    for p in primes:
        for i in range(length - p*p):
            assert (values[i + p*p] - values[i]) % p == 0
    return tuple(values)


def verify_sharp_rigidity():
    for q in [(3,), (0, 1), (-1, 1), (2, -3, 0, 5), (1, 0, -2, 0, 1)]:
        check_powers(q, [(-1)**n * (n**5 + 2**n) for n in range(80)])
    paths = {endpoint(bits, 256) for bits in product(range(2), repeat=5)}
    assert len(paths) == 32
    # The first nonzero site after a zero prefix has the full forced divisor.
    for n in range(1, 257):
        ps = [p for p in range(2, isqrt(n) + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
        m = prod(ps)
        for z in [0, -m, m, m + 1, *[m // p for p in ps]]:
            assert all(z % p == 0 for p in ps) == (z % m == 0)
    print("Sharp square rigidity: shift powers, CRT choices and prefix divisors passed.")


if __name__ == "__main__":
    verify_sharp_rigidity()
