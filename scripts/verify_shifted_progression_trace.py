#!/usr/bin/env python3
"""Standalone numerical & structural certificate for ShiftedProgressionTrace.lean.

Verifies all pillars formalized in ArithmeticJets/ShiftedProgressionTrace.lean:
1. Shifted-progression trace moduli C_{s, j} = prod_p p^{v_p(floor(j / p^s)!)} and
   Legendre split v_p(C_{s, j}) + sum_{k=1}^s floor(j / p^k) = v_p(j!).
2. Rescaled binomial p-integrality: C_{s, j} * binom(b + p^s Y, j) in Z_(p)[Y]
   for primes p, s in {1, 2, 3}, and residues 0 <= b < p^s.
3. Strict separation witness f(x) = 4 * binom(x, 8): satisfies f(x + p^2) == f(x) (mod p)
   for all primes p <= 53, yet C_{1, 8} = 8 does not divide Delta^8 f(0) = 4, and the unique
   degree-<=4 interpolating polynomial for n |-> f(2n) on {0..4} is (1/6) n(n-1)(n-2)(n-3),
   which is not 2-integral.
4. Exponential growth rate log(C_{s, j}) / j -> sum_p log p / (p^s (p - 1)) > 0.
5. Exact (== 1) whole-identifier #print axioms coverage in scripts/AuditAxioms.lean.
"""

from __future__ import annotations

import fractions
import math
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "ShiftedProgressionTrace.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def v_p_fact(n: int, p: int) -> int:
    total = 0
    pk = p
    while pk <= n:
        total += n // pk
        pk *= p
    return total


def trace_modulus(s: int, j: int) -> int:
    res = 1
    for p in primes_up_to(j):
        exp = v_p_fact(j // (p ** s), p)
        res *= p ** exp
    return res


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_add_frac(
    a: list[fractions.Fraction], b: list[fractions.Fraction]
) -> list[fractions.Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else fractions.Fraction(0))
        + (b[i] if i < len(b) else fractions.Fraction(0))
        for i in range(n)
    ]


def poly_mul_frac(
    a: list[fractions.Fraction], b: list[fractions.Fraction]
) -> list[fractions.Fraction]:
    res = [fractions.Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_eval_frac(poly: list[fractions.Fraction], x: int) -> fractions.Fraction:
    acc = fractions.Fraction(0)
    xp = fractions.Fraction(1)
    for c in poly:
        acc += c * xp
        xp *= x
    return acc


def lagrange_interpolate(xs: list[int], ys: list[int]) -> list[fractions.Fraction]:
    res = [fractions.Fraction(0)]
    for k, (xk, yk) in enumerate(zip(xs, ys)):
        basis = [fractions.Fraction(1)]
        denom = fractions.Fraction(1)
        for m, xm in enumerate(xs):
            if m != k:
                basis = poly_mul_frac(basis, [fractions.Fraction(-xm), fractions.Fraction(1)])
                denom *= xk - xm
        scale = fractions.Fraction(yk, 1) / denom
        res = poly_add_frac(res, [c * scale for c in basis])
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def verify_trace_moduli_and_p_integrality() -> None:
    for s in (1, 2, 3):
        for j in range(0, 45):
            c = trace_modulus(s, j)
            for p in primes_up_to(max(j, 7)):
                prefix = sum(j // (p ** k) for k in range(1, s + 1))
                vc = v_p_fact(j // (p ** s), p)
                assert vc + prefix == v_p_fact(j, p)

    # Check C_{s, j} * binom(b + p^s Y, j) has p-integral coefficients for all s in {1, 2, 3}
    # and all residues 0 <= b < p^s (matching the module docstring).
    for p in (2, 3, 5):
        for s in (1, 2, 3):
            step = p ** s
            for b in range(step):
                for j in range(0, 14):
                    poly = [1]
                    for i in range(j):
                        poly = poly_mul(poly, [b - i, step])
                    c = trace_modulus(s, j)
                    fac = math.factorial(j)
                    for coeff in poly:
                        q = fractions.Fraction(c * coeff, fac)
                        assert q.denominator % p != 0, (
                            f"Not {p}-integral for s={s}, b={b}, j={j}: {q}"
                        )


def verify_separation_witness_and_growth() -> None:
    assert trace_modulus(1, 8) == 8
    # Forward difference Delta^8 f(0) for f(x) = 4 * binom(x, 8) is 4
    vals = [4 * math.comb(x, 8) for x in range(9)]
    cur = vals[:]
    for _ in range(8):
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    assert cur == [4]
    assert cur[0] % trace_modulus(1, 8) != 0

    # Compute the unique degree-<=4 Lagrange interpolant of n |-> f(2n) on {0, 1, 2, 3, 4},
    # verify it equals (1/6) n(n-1)(n-2)(n-3), and verify it is not 2-integral.
    nodes = [0, 1, 2, 3, 4]
    even_vals = [4 * math.comb(2 * n, 8) for n in nodes]
    assert even_vals == [0, 0, 0, 0, 4]
    interp = lagrange_interpolate(nodes, even_vals)
    for n, y in zip(nodes, even_vals):
        assert poly_eval_frac(interp, n) == y
    expected_falling = [fractions.Fraction(1, 6)]
    for r in (0, 1, 2, 3):
        expected_falling = poly_mul_frac(
            expected_falling, [fractions.Fraction(-r), fractions.Fraction(1)]
        )
    assert interp == expected_falling == [
        fractions.Fraction(0, 1),
        fractions.Fraction(-1, 1),
        fractions.Fraction(11, 6),
        fractions.Fraction(-1, 1),
        fractions.Fraction(1, 6),
    ]
    assert any(c.denominator % 2 == 0 for c in interp)

    # Congruence f(x + p^2) == f(x) (mod p) for all primes p <= 53 and x <= 40
    for p in primes_up_to(53):
        for x in range(41):
            lhs = 4 * math.comb(x + p * p, 8)
            rhs = 4 * math.comb(x, 8)
            assert (lhs - rhs) % p == 0

    # Asymptotic growth rate check for s = 1, 2
    ps = primes_up_to(5000)
    for s in (1, 2):
        limit = sum(math.log(p) / ((p ** s) * (p - 1)) for p in ps)
        assert limit > 0
        j = 20000
        log_c = sum(v_p_fact(j // (p ** s), p) * math.log(p) for p in primes_up_to(int(j ** 0.5) + 1))
        ratio = log_c / j
        assert abs(ratio - limit) < 0.02, f"s={s}: ratio={ratio}, limit={limit}"


def verify_audit_coverage() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms

    props = check_axioms.discover_propositions([LEAN_FILE])
    assert len(props) == 35, f"Expected 35 propositions, found {len(props)}"
    audit_text = AUDIT_FILE.read_text(encoding="utf-8")
    for _, full_name, _, _ in props:
        pattern = re.compile(rf"(?m)^#print axioms\s+{re.escape(full_name)}\s*$")
        matches = pattern.findall(audit_text)
        assert len(matches) == 1, (
            f"Expected exact == 1 #print axioms for {full_name}, found {len(matches)}"
        )


def main() -> None:
    verify_trace_moduli_and_p_integrality()
    verify_separation_witness_and_growth()
    verify_audit_coverage()
    print(
        "OK: verify_shifted_progression_trace.py passed "
        "(C_{s,j} p-integrality + 4*binom(x,8) separation + growth limit + 35/35 AuditAxioms)."
    )


if __name__ == "__main__":
    main()
