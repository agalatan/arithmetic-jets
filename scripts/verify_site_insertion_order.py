#!/usr/bin/env python3
"""Standalone certificate verifier for ArithmeticJets/SiteInsertionOrder.lean (Issue #300)."""

from __future__ import annotations

import itertools
import math
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "SiteInsertionOrder.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def prime_factors(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def step_modulus(k: int, h: int) -> int:
    if h == 0:
        return 1
    prod = 1
    for p, e in prime_factors(h).items():
        if e + 1 > k:
            prod *= p ** (e + 1 - k)
    return prod


def total_insert_mod(k: int, n: int) -> int:
    prod = 1
    for p in range(2, n + 1):
        if len(prime_factors(p)) == 1 and next(iter(prime_factors(p))) == p:
            for j in range(k, n + 1):
                exp = n + 1 - min(n + 1, p**j)
                if exp > 0:
                    prod *= p**exp
    return prod


def site_insert_mod(k: int, perm: tuple[int, ...], i: int) -> int:
    m = 1
    for j in range(i):
        m = math.lcm(m, step_modulus(k, abs(perm[i] - perm[j])))
    return m


def ends_inward_profile(beta: float, t: float) -> float:
    if t <= 1.0 / 3.0:
        return (1.0 + 2.0 ** (-beta)) * ((1.0 - t) ** beta) - (1.0 - 2.0 * t) ** beta
    return (1.0 - t) ** beta


def outer_thirds_lower(beta: float, t: float) -> float:
    return (1.0 + 2.0 ** (-beta)) * ((1.0 - t) ** beta) - (2.0 / 3.0 - t) ** beta


def verify_pillar1() -> None:
    # 1. Ultrametric step divisibility for k in {2, 3}
    for k in (2, 3):
        for x in range(-12, 13):
            for y in range(-12, 13):
                for z in range(-12, 13):
                    if len({x, y, z}) == 3:
                        g = math.gcd(step_modulus(k, abs(x - y)), step_modulus(k, abs(x - z)))
                        assert step_modulus(k, abs(y - z)) % g == 0

    # 2. Permutation-invariant total insertion product eq. (996)
    for k, n in ((2, 5), (2, 6), (3, 6)):
        expected = total_insert_mod(k, n)
        for perm in itertools.permutations(range(n + 1)):
            if perm[0] != 0 and n == 6:
                continue  # sample all permutations fixing 0 for N=6, all (N+1)! for N=5
            prod = 1
            for i in range(1, n + 1):
                prod *= site_insert_mod(k, perm, i)
            assert prod == expected, f"Mismatch for k={k}, N={n}, perm={perm}: {prod} != {expected}"
    print("OK: Pillar 1 (ultrametric step divisibility & eq. (996) permutation invariance) verified.")


def verify_pillar2() -> None:
    # Two-outer-thirds profile optimization at t = 1/3 giving (2/3)^beta
    for k in (2, 3, 4, 5):
        beta = 1.0 / k
        target = (2.0 / 3.0) ** beta
        assert abs(ends_inward_profile(beta, 1.0 / 3.0) - target) < 1e-12
        assert abs(outer_thirds_lower(beta, 1.0 / 3.0) - target) < 1e-12
        ts_left = [i / 300.0 for i in range(0, 101)]
        vals_f_left = [ends_inward_profile(beta, t) for t in ts_left]
        vals_g_left = [outer_thirds_lower(beta, t) for t in ts_left]
        assert all(vals_f_left[i] < vals_f_left[i + 1] for i in range(len(ts_left) - 1))
        assert all(vals_g_left[i] > vals_g_left[i + 1] for i in range(len(ts_left) - 1))
        ts_right = [1.0 / 3.0 + (1.0 / 6.0) * (i / 100.0) for i in range(0, 101)]
        vals_f_right = [ends_inward_profile(beta, t) for t in ts_right]
        assert all(vals_f_right[i] > vals_f_right[i + 1] for i in range(len(ts_right) - 1))
        assert max(vals_f_left + vals_f_right) <= target + 1e-12
        assert min(vals_g_left) >= target - 1e-12
    print("OK: Pillar 2 ((2/3)^beta profile optimization & outer-thirds minimax) verified.")


def verify_pillar3() -> None:
    # Exact box-counting sandwich for k=2, N=4, H in {2, 4}
    k, n = 2, 4
    tot = total_insert_mod(k, n)
    for h in (2, 4):
        count = 0
        for vals in itertools.product(range(-h, h + 1), repeat=n):
            f = (0,) + vals
            ok = True
            for i in range(n + 1):
                for j in range(i + 1, n + 1):
                    if (f[i] - f[j]) % step_modulus(k, j - i) != 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                count += 1
        assert (h + 1) ** n <= count * tot
        for perm in ((0, 1, 2, 3, 4), (0, 4, 2, 1, 3), (0, 4, 1, 3, 2)):
            upper = 1
            for i in range(1, n + 1):
                upper *= 2 * h // site_insert_mod(k, perm, i) + 1
            assert count <= upper
    print("OK: Pillar 3 (value-lattice box-counting sandwich) verified.")


def verify_audit_coverage() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms

    decls = check_axioms.discover_propositions([LEAN_FILE])
    assert len(decls) == 23, f"Expected 23 propositions, found {len(decls)}"
    audit_text = AUDIT_FILE.read_text(encoding="utf-8")
    for _kind, name, _path, _line in decls:
        needle = f"#print axioms {name}"
        hits = audit_text.count(needle)
        assert hits == 1, f"Expected exactly 1 '{needle}' in AuditAxioms.lean, found {hits}"
    print(f"OK: AuditAxioms.lean has exact 1-to-1 coverage for all {len(decls)} SiteInsertionOrder propositions.")


def main() -> None:
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    verify_audit_coverage()


if __name__ == "__main__":
    main()
