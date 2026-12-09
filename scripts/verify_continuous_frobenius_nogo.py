#!/usr/bin/env python3
"""Standalone numerical & structural certificate for ContinuousFrobeniusNoGo.lean.

Verifies all pillars formalized in ArithmeticJets/ContinuousFrobeniusNoGo.lean:
1. Prime-power root no-go (a^m = p <=> a = p and m = 1) and exhaustive polynomial
   composition no-go over F_2[X] and F_3[X] (no f with f^[n] = X^p for n >= 2),
   plus uniformizer leading-order multiplication (a1, u1) o (a2, u2) = (a1*a2, u1*u2^a1).
2. Abstract pointed-orbit minimal period theorem (Frobenius-legs Theorem 2.1):
   enumerates self-maps psi on finite sets S with multiplicative fixed-point order
   witnesses satisfying localOrder(psi^n) = p for primes p in {2, 3, 5} (verifying
   minimal period n and 0 witnesses for n > |S|), plus the p = 4, n = 2 composite
   counterexample demonstrating p.Prime is essential.
3. p-divisible monoid-algebra Frobenius bijectivity on F_p[Q_{>=0}], genuine
   Cauchy-product factorization f = g * g^(p-1) in I_{>0}^2 for multi-term radical
   ideal elements, and contrast (X)^2 != (X) in F_p[X].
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


def iter_map(psi: tuple[int, ...], k: int, x: int) -> int:
    cur = x
    for _ in range(k):
        cur = psi[cur]
    return cur


def find_root_frobenius_order_witness(
    psi: tuple[int, ...], frob: tuple[int, ...], pt: int, n: int, p: int
) -> dict[int, int] | None:
    """Search for a valid `localOrder` function on fixing iterates `1 <= k <= 3*n`
    satisfying all `RootFrobeniusWitness` axioms (`iter_eq_frob`, `localOrder_pos`,
    `localOrder_iterate_mul`, and `localOrder_frob`).
    """
    if frob[pt] != pt:
        return None
    if tuple(iter_map(psi, n, x) for x in range(len(psi))) != frob:
        return None
    max_k = 3 * max(n, 1)
    fixing = [k for k in range(1, max_k + 1) if iter_map(psi, k, pt) == pt]
    if not fixing or n not in fixing:
        return None
    min_fix = fixing[0]
    for base_ord in range(1, p + 1):
        orders: dict[int, int] = {}
        ok = True
        for k in fixing:
            if k % min_fix != 0:
                ok = False
                break
            orders[k] = base_ord ** (k // min_fix)
        if not ok or orders.get(n) != p:
            continue
        for k in fixing:
            if orders[k] < 1:
                ok = False
                break
            m = 1
            while m * k <= max_k:
                if (m * k) not in orders or orders[m * k] != (orders[k] ** m):
                    ok = False
                    break
                m += 1
            if not ok:
                break
        if ok:
            return orders
    return None


def verify_orbit_period_theorem() -> None:
    # 1. Exhaustively enumerate self-maps psi on S = {0, ..., s-1} (1 <= s <= 4)
    #    and check all RootFrobeniusWitnesses across primes p in {2, 3, 5}, n in 1..5.
    total_valid = 0
    for s in (1, 2, 3, 4):
        all_maps = list(itertools.product(range(s), repeat=s))
        for p in (2, 3, 5):
            for n in (1, 2, 3, 4, 5):
                valid_for_pair = 0
                for psi in all_maps:
                    frob = tuple(iter_map(psi, n, x) for x in range(s))
                    if frob[0] != 0:
                        continue
                    witness = find_root_frobenius_order_witness(psi, frob, 0, n, p)
                    if witness is not None:
                        valid_for_pair += 1
                        total_valid += 1
                        for d in range(1, n):
                            assert iter_map(psi, d, 0) != 0
                        orbit = [iter_map(psi, k, 0) for k in range(n)]
                        assert len(set(orbit)) == n
                if n <= s:
                    assert valid_for_pair > 0, (s, p, n)
                else:
                    assert valid_for_pair == 0, (s, p, n)
    assert total_valid > 100

    # 2. Composite counterexample: p = 4 (not prime), n = 2, S = {0}, psi = id = frob,
    #    localOrder(k) = 2^k satisfies every RootFrobeniusWitness clause (positivity,
    #    multiplicativity, localOrder(2) = 4), yet psi^[1](0) = 0 (minimal period 1 != 2).
    comp_witness = find_root_frobenius_order_witness((0,), (0,), 0, 2, 4)
    assert comp_witness is not None and comp_witness[1] == 2 and comp_witness[2] == 4
    assert iter_map((0,), 1, 0) == 0


def monoid_trim(elem: dict[fractions.Fraction, int], p: int) -> dict[fractions.Fraction, int]:
    return {q: c % p for q, c in elem.items() if c % p != 0}


def monoid_mul(
    a: dict[fractions.Fraction, int], b: dict[fractions.Fraction, int], p: int
) -> dict[fractions.Fraction, int]:
    out: dict[fractions.Fraction, int] = {}
    for qa, ca in a.items():
        for qb, cb in b.items():
            q = qa + qb
            out[q] = (out.get(q, 0) + ca * cb) % p
    return monoid_trim(out, p)


def monoid_pow(
    a: dict[fractions.Fraction, int], k: int, p: int
) -> dict[fractions.Fraction, int]:
    res: dict[fractions.Fraction, int] = {fractions.Fraction(0, 1): 1 % p}
    for _ in range(k):
        res = monoid_mul(res, a, p)
    return res


def is_in_pos_ideal(a: dict[fractions.Fraction, int]) -> bool:
    return all(q > 0 for q in a)


def verify_monoid_algebra_and_collapse() -> None:
    # 1. Frobenius bijectivity and genuine Cauchy-product radical ideal collapse I_{>0}^2 = I_{>0}
    #    in F_p[Q_{>=0}]: every nonzero multi-term f in I_{>0} factors via actual monoid
    #    multiplication as f = g * h with both g = Frob^{-1}(f) and h = g^(p-1) in I_{>0}.
    for p in (2, 3, 5):
        exps = (
            fractions.Fraction(1, p),
            fractions.Fraction(2, 3),
            fractions.Fraction(1, 1),
        )
        for coeffs in itertools.product(range(p), repeat=3):
            f = monoid_trim(dict(zip(exps, coeffs)), p)
            if not f:
                continue
            assert is_in_pos_ideal(f)
            g = monoid_trim({q / p: c for q, c in f.items()}, p)
            assert monoid_pow(g, p, p) == f  # Frobenius(g) == f by Cauchy convolution!
            h = monoid_pow(g, p - 1, p)
            assert is_in_pos_ideal(g) and is_in_pos_ideal(h)
            assert monoid_mul(g, h, p) == f  # f in I_{>0} * I_{>0} = I_{>0}^2

    # 2. Contrast in F_p[X]: X lies in the radical ideal (X), yet X != g * h for all
    #    polynomials g, h in (X) (exhaustively checked up to degree 3 over F_2 and F_3).
    for p in (2, 3):
        ideal_x = [
            poly_trim([0, c1, c2, c3], p)
            for c1, c2, c3 in itertools.product(range(p), repeat=3)
        ]
        for g in ideal_x:
            for h in ideal_x:
                assert poly_mul(g, h, p) != [0, 1]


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
