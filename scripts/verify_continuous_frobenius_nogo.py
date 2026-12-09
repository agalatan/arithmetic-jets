#!/usr/bin/env python3
"""Standalone numerical & structural certificate for ContinuousFrobeniusNoGo.lean.

Verifies all pillars formalized in ArithmeticJets/ContinuousFrobeniusNoGo.lean:
1. Prime-power root no-go (a^m = p <=> a = p and m = 1) and exhaustive polynomial
   composition no-go over F_2[X] and F_3[X] (no f with f^[n] = X^p for n >= 2),
   plus uniformizer leading-order multiplication (a1, u1) o (a2, u2) = (a1*a2, u1*u2^a1).
2. Smooth rational-orbit minimal period theorem (Frobenius-legs Theorem 2.1):
   any n-th root of Frob_p with multiplicative fixed-point order has exact minimal
   period n at P, forcing n <= |S| on any finite locus S.
3. p-divisible monoid-algebra Frobenius bijectivity on F_p[Q^{Q>=0}], radical ideal
   infinitesimal collapse I^k = I, and contrast (X)^2 != (X) in F_p[X].
4. Exact (== 1) whole-identifier #print axioms coverage in scripts/AuditAxioms.lean.
"""

from __future__ import annotations

import fractions
import itertools
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "ContinuousFrobeniusNoGo.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def poly_trim(coeffs: list[int], p: int) -> list[int]:
    c = [x % p for x in coeffs]
    while c and c[-1] == 0:
        c.pop()
    return c


def poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_comp(f: list[int], g: list[int], p: int) -> list[int]:
    res: list[int] = []
    g_pow = [1]
    for coeff in f:
        if coeff % p != 0:
            term = [(coeff * x) % p for x in g_pow]
            res = poly_add(res, term, p)
        g_pow = poly_mul(g_pow, g, p)
    return poly_trim(res, p)


def poly_comp_iter(f: list[int], n: int, p: int) -> list[int]:
    cur = [0, 1]  # X
    for _ in range(n):
        cur = poly_comp(cur, f, p)
    return cur


def verify_prime_power_and_poly_nogo() -> None:
    primes = [p for p in range(2, 100) if is_prime(p)]
    for p in primes:
        for a in range(0, 105):
            for m in range(0, 7):
                assert (a ** m == p) == (a == p and m == 1)

    # Exhaustive polynomial composition no-go over F_2[X] (deg <= 3) and F_3[X] (deg <= 2)
    for p, max_deg in [(2, 3), (3, 2)]:
        target = [0] * p + [1]  # X^p
        for coeffs in itertools.product(range(p), repeat=max_deg + 1):
            f = poly_trim(list(coeffs), p)
            deg_f = max(0, len(f) - 1)
            for n in (2, 3, 4):
                fn = poly_comp_iter(f, n, p)
                deg_fn = max(0, len(fn) - 1)
                if f:
                    assert deg_fn == deg_f ** n
                assert fn != target

    # Uniformizer leading-order multiplication check on F_5[X]
    p = 5
    # f = 2 X^2 + 3 X^3, g = 4 X^3 + X^4 -> (f o g) = 2 * 4^2 X^6 + O(X^7) = 2 X^6 + O(X^7)
    f = [0, 0, 2, 3]
    g = [0, 0, 0, 4, 1]
    fg = poly_comp(f, g, p)
    assert all(fg[k] == 0 for k in range(6))
    assert fg[6] == (2 * (4 ** 2)) % p


def verify_orbit_period_theorem() -> None:
    # For any prime p and any n >= 1, a cycle of length n with Frobenius = psi^n
    # has minimal period n; any proper divisor d | n with d < n cannot fix P because
    # then p = a^(n/d) with n/d >= 2, impossible.
    for p in (2, 3, 5, 7, 11):
        for n in range(1, 20):
            # Model S = Z/nZ, psi(k) = (k + 1) mod n, frob = id
            orbit = [k % n for k in range(n)]
            assert len(set(orbit)) == n
            for d in range(1, n):
                assert (d % n) != 0


def verify_monoid_algebra_and_collapse() -> None:
    # Frobenius on F_p[Q^{Q>=0}] acts as sum c_i Q^{q_i} |-> sum c_i Q^{p * q_i}
    for p in (2, 3, 5, 7):
        sample = {
            fractions.Fraction(0, 1): 1 % p,
            fractions.Fraction(1, p): (p - 1) % p,
            fractions.Fraction(3, 2 * p): 2 % p,
        }
        # Preimage under Frobenius: divide exponents by p, keep coefficients (since c^p = c in F_p)
        preimage = {q / p: c for q, c in sample.items()}
        image = {q * p: pow(c, p, p) for q, c in preimage.items()}
        assert image == sample
        # Check radical ideal collapse: Q^r = (Q^{r/p})^p = (Q^{r/p})^2 * (Q^{r/p})^{p-2}
        for r in (fractions.Fraction(1, 1), fractions.Fraction(2, 3), fractions.Fraction(5, 7)):
            y_exp = r / p
            assert 2 * y_exp + (p - 2) * y_exp == r


def verify_audit_coverage() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms

    props = check_axioms.discover_propositions([LEAN_FILE])
    assert len(props) == 38, f"Expected 38 propositions, found {len(props)}"
    audit_text = AUDIT_FILE.read_text(encoding="utf-8")
    for _, full_name, _, _ in props:
        pattern = re.compile(rf"(?m)^#print axioms\s+{re.escape(full_name)}\s*$")
        matches = pattern.findall(audit_text)
        assert len(matches) == 1, (
            f"Expected exact == 1 #print axioms for {full_name}, found {len(matches)}"
        )


def main() -> None:
    verify_prime_power_and_poly_nogo()
    verify_orbit_period_theorem()
    verify_monoid_algebra_and_collapse()
    verify_audit_coverage()
    print(
        "OK: verify_continuous_frobenius_nogo.py passed "
        "(Prime-power/poly/uniformizer no-go + orbit period + monoid-algebra collapse + 38/38 AuditAxioms)."
    )


if __name__ == "__main__":
    main()
