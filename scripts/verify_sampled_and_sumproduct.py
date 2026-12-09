#!/usr/bin/env python3
"""Standalone executable verification for ArithmeticJets/SampledGrowth.lean
and ArithmeticJets/ErdosSzemerediAndDedekind.lean."""

from __future__ import annotations

import itertools
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(n: int) -> list[int]:
    return [p for p in range(2, n + 1) if is_prime(p)]


def nat_log(b: int, n: int) -> int:
    if b <= 1 or n == 0:
        return 0
    e = 0
    cur = 1
    while cur * b <= n:
        cur *= b
        e += 1
    return e


def lcm_up_to(n: int) -> int:
    res = 1
    for k in range(1, n + 1):
        res = math.lcm(res, k)
    return res


def first_cong_modulus(a: int, d: int) -> int:
    prod = 1
    for p in primes_up_to(d):
        if p**a <= d:
            prod *= p
    return prod


def mahler_mod1(a: int, d: int) -> int:
    prod = 1
    for p in primes_up_to(d):
        exp = max(0, (nat_log(p, d) + 1) - a)
        prod *= p**exp
    return prod


def even_jet_modulus(d: int) -> int:
    prod = 1
    for p in primes_up_to(d):
        prod *= p ** (nat_log(p, d) // 2)
    return prod


def fwd_diff_iter(vals: list[int], k: int, x0: int = 0) -> int:
    total = 0
    for j in range(k + 1):
        sign = -1 if (k - j) % 2 == 1 else 1
        total += sign * math.comb(k, j) * vals[x0 + j]
    return total


def verify_sampled_growth() -> None:
    print("=== Section 1: SampledGrowth moduli, zero-prefix minima, & sparse Mahler series ===")

    # 1. Exact modulus identities & Frobenius binomial periodicity
    for d in range(0, 121):
        assert mahler_mod1(1, d) == lcm_up_to(d), f"mahlerMod1(1, {d}) mismatch"
    for d in range(0, 201):
        assert even_jet_modulus(d) == lcm_up_to(math.isqrt(d)), f"evenJetModulus({d}) mismatch"
    for j in range(0, 51):
        assert even_jet_modulus(j * j) == lcm_up_to(j), f"evenJetModulus({j}^2) mismatch"
    for a in (1, 2, 3, 4):
        for d in range(0, 81):
            assert mahler_mod1(a, d) % first_cong_modulus(a, d) == 0

    test_primes = primes_up_to(31)
    for a in (1, 2, 3):
        for d in range(1, 26):
            fc = first_cong_modulus(a, d)
            for u in range(-8, 9):
                lhs = (u % fc == 0)
                rhs = all(
                    (u * (math.comb(x + p**a, d) - math.comb(x, d))) % p == 0
                    for p in test_primes
                    for x in range(0, 32)
                )
                assert lhs == rhs, f"firstCongModulus_dvd_iff failed at a={a}, d={d}, u={u}"
    print("  mahlerMod1_one_eq_lcmUpTo, evenJetModulus_sq_eq_lcmUpTo, & firstCongModulus_dvd_iff: OK")

    # 2. Zero-prefix binomial extremal theorem & t^8 weighted LCM product recovery
    for n in range(1, 9):
        for Y in range(n, 14):
            M = mahler_mod1(2, n)
            target = M * math.comb(Y, n)
            for q in (-3, -2, -1, 1, 2, 3):
                vals = [q * M * math.comb(x, n) for x in range(Y + 1)]
                assert all(vals[x] == 0 for x in range(n))
                assert fwd_diff_iter(vals, n, 0) == q * M
                sup_norm = max(abs(v) for v in vals)
                assert sup_norm >= target
                assert (sup_norm == target) == (q in (-1, 1))

    for t in (1, 2, 3, 4):
        Y = t**8
        lhs_prod = 1
        rhs_prod = 1
        for j in range(1, t):
            binom_val = math.comb(Y, j * j)
            Aj = even_jet_modulus(j * j) * binom_val
            assert Aj % binom_val == 0
            lhs_prod *= (Aj // binom_val) ** (2 * j + 1)
            rhs_prod *= lcm_up_to(j) ** (2 * j + 1)
        assert lhs_prod == rhs_prod
    print("  zero_prefix_eq_min_iff & even_square_minima_recover_weighted_lcm (t = 1..4): OK")

    # 3. Constructive sparse Mahler series, mod-p periodicity, gap differences, & 2^4 injectivity
    a = 2
    X = [2, 5, 11, 23]

    def eval_sparse(signs: tuple[int, ...], x: int) -> int:
        total = 0
        for r in range(min(x, len(X))):
            total += signs[r] * mahler_mod1(a, X[r] + 1) * math.comb(x, X[r] + 1)
        return total

    seen_tables: set[tuple[int, ...]] = set()
    for bits in itertools.product((-1, 1), repeat=len(X)):
        table = tuple(eval_sparse(bits, x) for x in range(45))
        assert table[0] == 0
        seen_tables.add(table)
        # Stage-r truncation invariance & sup-norm upper bound
        for r in range(len(X)):
            Xr = X[r]
            bound = sum(mahler_mod1(a, X[s] + 1) * math.comb(Xr, X[s] + 1) for s in range(r))
            for x in range(Xr + 1):
                stage_val = sum(
                    bits[s] * mahler_mod1(a, X[s] + 1) * math.comb(x, X[s] + 1) for s in range(r)
                )
                assert table[x] == stage_val
            assert max(abs(table[x]) for x in range(Xr + 1)) <= bound
        # Mod-p periodicity p | f(x + p^2) - f(x)
        for p in (2, 3, 5):
            for x in range(45 - p * p):
                assert (table[x + p * p] - table[x]) % p == 0
        # Exact gap forward difference at X_r + 1
        for r in range(len(X)):
            deg = X[r] + 1
            diff0 = fwd_diff_iter(list(table), deg, 0)
            expected = bits[r] * mahler_mod1(a, deg)
            assert diff0 == expected and diff0 != 0
    assert len(seen_tables) == 2 ** len(X)
    print("  sparseJet stage truncation, mod-p^2 periodicity, gap Δ^(X_r+1), & 16-sign injectivity: OK")


def verify_erdos_szemeredi_and_dedekind() -> None:
    print("=== Section 2: ErdosSzemeredi h-fold lattice walk & Dedekind Grassmann bounds ===")

    # 1. Erdos-Szemeredi (k, j) combinatorics & exponent inequalities
    for A in ({0, 1, 2, 3, 5}, {0, 1, 2, 4, 8}, {-2, 0, 1, 3}):
        A_prime = A - {0}
        assert 0 not in A_prime
        for h in (2, 3, 4):
            N = len(A_prime) ** (h - 1)
            sums_k = {t: {sum(tup) for tup in itertools.product(A_prime, repeat=t)} for t in range(1, h + 1)}
            prods_j = {
                t: {math.prod(tup) for tup in itertools.product(A_prime, repeat=t)} for t in range(1, h + 1)
            }
            assert len(sums_k[1]) == len(A_prime) and len(prods_j[1]) == len(A_prime)
            for k in range(1, h):
                add_step = {a + s for a in A_prime for s in sums_k[k]}
                mul_step = {a * p for a in A_prime for p in prods_j[k]}
                assert add_step == sums_k[k + 1]
                assert mul_step == prods_j[k + 1]
                assert 0 not in prods_j[k]
                assert len(sums_k[k]) <= N and len(prods_j[k]) <= N

    for h in range(2, 26):
        assert (h - 1) ** 2 + 1 <= h**2
        for n in range(0, 26):
            n_prime = (h - 1) ** 2 * (n + 1)
            assert (n_prime + 1) ** 2 <= (h**4) * ((n + 1) ** 2)
            assert h - 1.0 / (n + 1) <= h - ((h - 1) ** 2) / (n_prime + 1.0)
    print("  manyTerms_of_threeSets combinatorics & exponent bounds (h=2..25, n=0..25): OK")

    # 2. Grassmann fixed-subspace inequality on S_3 and D_4, plus Q(i)/Q residue at s = 1
    # S_3 permutation action on Q^3 and 2D standard representation {(x0, x1, x2) : sum = 0}
    # Basis of 2D zero-sum subspace: e1 = (1, -1, 0), e2 = (0, 1, -1)
    # In this basis:
    #   (0 1): e1 -> (-1, 1, 0) = -e1; e2 -> (1, 0, -1) = e1 + e2
    #   (0 2): e1 -> (0, -1, 1) = -e2; e2 -> (-1, 1, 0) = -e1
    s3_mats = {
        "id": ((1, 0), (0, 1)),
        "01": ((-1, 1), (0, 1)),
        "02": ((0, -1), (-1, 0)),
        "12": ((1, 0), (1, -1)),
        "012": ((0, -1), (1, -1)),
        "021": ((-1, 1), (-1, 0)),
    }

    def fixed_dim_2d(sub_keys: list[str]) -> int:
        # Rank of stacked (M - I) over Q (exact integer determinant / row check)
        rows: list[tuple[int, int]] = []
        for key in sub_keys:
            m = s3_mats[key]
            rows.append((m[0][0] - 1, m[0][1]))
            rows.append((m[1][0], m[1][1] - 1))
        if all(r == (0, 0) for r in rows):
            return 2
        for i in range(len(rows)):
            for j in range(i + 1, len(rows)):
                if rows[i][0] * rows[j][1] - rows[i][1] * rows[j][0] != 0:
                    return 0
        return 1

    # Non-disjoint S_3 subgroups H1 = <01>, H2 = <02>: H1 cap H2 = {id}, H1 join H2 = S_3
    d_h1 = fixed_dim_2d(["id", "01"])
    d_h2 = fixed_dim_2d(["id", "02"])
    d_inf = fixed_dim_2d(["id"])
    d_sup = fixed_dim_2d(list(s3_mats.keys()))
    assert (d_h1, d_h2, d_inf, d_sup) == (1, 1, 2, 0)
    assert d_h1 + d_h2 <= d_inf + d_sup

    # Klein four-group V_4 on all 4 1D characters: strict inequality 0 + 0 < 1 + 0 on chi_{11}
    for c1, c2 in itertools.product((1, -1), repeat=2):
        chars = {(0, 0): 1, (1, 0): c1, (0, 1): c2, (1, 1): c1 * c2}
        f_h1 = 1 if chars[(1, 0)] == 1 else 0
        f_h2 = 1 if chars[(0, 1)] == 1 else 0
        f_inf = 1
        f_sup = 1 if all(v == 1 for v in chars.values()) else 0
        assert f_h1 + f_h2 <= f_inf + f_sup
        if (c1, c2) == (-1, -1):
            assert f_h1 + f_h2 == 0 and f_inf + f_sup == 1

    # Dirichlet class number residue ratio for K = Q(i) over k = Q: g(1) = L(1, chi_{-4}) = pi / 4
    # Res_{s=1} zeta_{Q(i)} = (2^0 * (2*pi)^1 * 1 * 1) / (4 * sqrt(|-4|)) = 2*pi / 8 = pi / 4
    res_Q = (2**1 * (2 * math.pi) ** 0 * 1.0 * 1) / (2 * math.sqrt(1.0))
    res_Qi = (2**0 * (2 * math.pi) ** 1 * 1.0 * 1) / (4 * math.sqrt(4.0))
    leibniz_L1 = math.pi / 4.0
    assert abs((res_Qi / res_Q) - leibniz_L1) < 1e-15
    print("  grassmann_fixed_finrank_le (S_3, V_4) & entire_quotient_eval_one (Q(i)/Q = pi/4): OK")


def main() -> None:
    verify_sampled_growth()
    verify_erdos_szemeredi_and_dedekind()
    print("\nAll Track 6 SampledGrowth and ErdosSzemerediAndDedekind checks passed.")


if __name__ == "__main__":
    main()
