#!/usr/bin/env python3
"""Exact replay for ArithmeticJets/SquareJetModulus.lean (Issue #2).

Agent-ID: claude-64ee

A square-shift jet on the grid {0, ..., Y} is an integer sequence with
f(x + p^(2i)) = f(x) mod p^i for every prime p, every level i and every admissible x.
With L(s) = lcm(1, ..., s) and M_k = L(isqrt(k)) the Lean file proves that M_k is the exact
Newton modulus after a zero prefix of length k. The checks below use integers only.
"""
from __future__ import annotations

import math


def lcm_upto(s: int) -> int:
    r = 1
    for m in range(2, s + 1):
        r = r * m // math.gcd(r, m)
    return r


def primes_upto(n: int) -> list[int]:
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]


def shifts(Y: int) -> list[tuple[int, int, int]]:
    """All (p, i, p^(2i)) with i >= 1 and p^(2i) <= Y."""
    out = []
    for p in primes_upto(math.isqrt(Y)):
        i = 1
        while p ** (2 * i) <= Y:
            out.append((p, i, p ** (2 * i)))
            i += 1
    return out


def first_violation(values: list[int]) -> tuple[int, int, int] | None:
    Y = len(values) - 1
    for p, i, q in shifts(Y):
        for x in range(Y - q + 1):
            if (values[x + q] - values[x]) % p ** i:
                return (p, i, x)
    return None


def verify_square_jet_modulus() -> None:
    # 1. Sufficiency at every level: M_k * binom(x, k) is a jet on a grid much longer than k.
    for k in range(0, 41):
        Y = k + 140
        m = lcm_upto(math.isqrt(k))
        vals = [m * math.comb(x, k) for x in range(Y + 1)]
        assert first_violation(vals) is None, ("witness", k)

    # 2. Sharpness: dividing the multiplier by any prime factor breaks a congruence, already on
    #    the minimal grid {0, ..., k}.
    broken = 0
    for k in range(4, 150):
        m = lcm_upto(math.isqrt(k))
        for p in primes_upto(math.isqrt(k)):
            vals = [(m // p) * math.comb(x, k) for x in range(k + 1)]
            assert first_violation(vals) is not None, ("sharp", k, p)
            broken += 1
    assert broken > 400

    # 3. Independent search for the modulus on the minimal grid. A sequence supported at k is a
    #    jet exactly when its value passes every congruence, so the least positive admissible
    #    value found by direct search must be M_k.
    for k in range(1, 122):
        tests = [(p ** i, q) for p, i, q in shifts(k)]
        c = 1
        while any(c % mod for mod, _ in tests):
            c += 1
        assert c == lcm_upto(math.isqrt(k)), ("search", k, c)

    # 4. The prime-power content used in the proof, and the failure just beyond its range.
    for p in (2, 3, 5, 7):
        for i in range(1, 4 if p < 5 else 3):
            q = p ** (2 * i)
            for s in range(0, 13):
                ls = lcm_upto(s)
                for j in range(1, min((s + 1) ** 2, q + 1)):
                    assert (ls * math.comb(q, j)) % p ** i == 0, ("content", p, i, s, j)
    assert (lcm_upto(1) * math.comb(4, 4)) % 2 != 0          # j = (s + 1)^2 with s = 1, p = 2
    assert (lcm_upto(2) * math.comb(9, 9)) % 3 != 0          # j = (s + 1)^2 with s = 2, p = 3

    # 5. Joint product on the minimal common grid Y = t^2 - 1, using the witnesses. Their sup
    #    norms are M_k * binom(Y, k), so the product dominates prod_j L(j)^(2j+1), strictly
    #    once some binomial factor exceeds one.
    for t in range(2, 9):
        Y = t * t - 1
        lhs = 1
        for j in range(1, t):
            lhs *= lcm_upto(j) ** (2 * j + 1)
        moduli = 1
        norms = 1
        for k in range(1, t * t):
            mk = lcm_upto(math.isqrt(k))
            sup = max(abs(mk * math.comb(x, k)) for x in range(Y + 1))
            assert sup == mk * math.comb(Y, k)
            moduli *= mk
            norms *= sup
        assert moduli == lhs, ("covolume", t)
        assert norms > lhs, ("joint", t)

    print("[Issue #2] Square-shift jet modulus: witness, sharpness, direct search for "
          "k <= 121, prime-power content and joint product checks passed.")


if __name__ == "__main__":
    verify_square_jet_modulus()
