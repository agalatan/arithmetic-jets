#!/usr/bin/env python3
"""Standalone numerical & structural certificate for MultiPointVandermondeJets.lean.

Verifies all three pillars formalized in ArithmeticJets/MultiPointVandermondeJets.lean:
1. Exact n-point monomial subring index [Z^n : Z[x]] = prod_{i < k} |x_k - x_i| = |det V(x)|
   verified via exact integer Hermite Normal Form determinants across n = 1..5.
2. Binomial Vandermonde determinant det(binom(x_k, j)) * prod_{j < n} j! = det V(x),
   superfactorial divisibility, relative index [ev_x(Int_{n-1}(Z)) : Z[x]] = prod j!,
   absolute index [Z^n : ev_x(Int_{n-1}(Z))], and consecutive-interval surjectivity.
3. Multi-point Wronskian annihilation on deg < n, Jacobi bialternant identity
   multiWronskian(x, t^j) = det(V(x)) * h_{j-n}(x), 3-point specialization (0, a, c),
   and Int_d(Z) multi-Wronskian GCD divisibility lower bounds.
4. Exact (== 1) whole-identifier #print axioms coverage in scripts/AuditAxioms.lean.
"""

from __future__ import annotations

import itertools
import math
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "MultiPointVandermondeJets.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def int_binom(z: int, j: int) -> int:
    if j == 0:
        return 1
    num = 1
    for i in range(j):
        num *= z - i
    fac = math.factorial(j)
    assert num % fac == 0
    return num // fac


def exact_det(mat: list[list[int]]) -> int:
    """Exact Bareiss integer determinant for an n x n integer matrix."""
    n = len(mat)
    if n == 0:
        return 1
    M = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_row = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            M[k], M[swap_row] = M[swap_row], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[i][j] * pivot - M[i][k] * M[k][j]
                assert num % prev_pivot == 0
                M[i][j] = num // prev_pivot
            M[i][k] = 0
        prev_pivot = pivot
    return sign * M[n - 1][n - 1]


def vandermonde(x: list[int]) -> list[list[int]]:
    n = len(x)
    return [[x[i] ** j for j in range(n)] for i in range(n)]


def binom_vandermonde(x: list[int]) -> list[list[int]]:
    n = len(x)
    return [[int_binom(x[i], j) for j in range(n)] for i in range(n)]


def superfactorial(n: int) -> int:
    res = 1
    for j in range(n):
        res *= math.factorial(j)
    return res


def vandermonde_product(x: list[int]) -> int:
    n = len(x)
    res = 1
    for i in range(n):
        for k in range(i + 1, n):
            res *= x[k] - x[i]
    return res


def complete_homogeneous_sym(x: list[int], d: int) -> int:
    m = len(x)
    if d == 0:
        return 1
    total = 0
    for comb in itertools.combinations_with_replacement(range(m), d):
        term = 1
        for idx in comb:
            term *= x[idx]
        total += term
    return total


def multi_wronskian(x: list[int], f) -> int:
    m = len(x)
    mat = [[x[i] ** j if j < m - 1 else f(x[i]) for j in range(m)] for i in range(m)]
    return exact_det(mat)


def binom_multi_wronskian(x: list[int], f) -> int:
    m = len(x)
    mat = [
        [int_binom(x[i], j) if j < m - 1 else f(x[i]) for j in range(m)]
        for i in range(m)
    ]
    return exact_det(mat)


def verify_pillar1_and_pillar2() -> None:
    tuples = [
        [7],
        [0, 1],
        [-3, 2],
        [0, 1, 2],
        [2, 0, 1],
        [-5, -4, -3],
        [1, 2, 4],
        [0, 2, 5, 11],
        [3, 1, 4, 2],
        [-2, 0, 3, 7, 13],
        [-1, 0, 1, 2, 3],
        [4, 2, 0, 3, 1],
    ]
    for x in tuples:
        n = len(x)
        V = vandermonde(x)
        detV = exact_det(V)
        prod_diff = vandermonde_product(x)
        assert detV == prod_diff, f"Vandermonde mismatch for {x}: {detV} != {prod_diff}"

        # Pillar 1: Newton evaluation matrix is lower-triangular with |det| = |det V(x)|
        newton_mat = []
        for j in range(n):
            row = []
            for k in range(n):
                val = 1
                for i in range(j):
                    val *= x[k] - x[i]
                row.append(val)
            newton_mat.append(row)
        for j in range(n):
            for k in range(j):
                assert newton_mat[j][k] == 0
        diag_prod = 1
        for j in range(n):
            diag_prod *= abs(newton_mat[j][j])
        assert diag_prod == abs(detV)

        # Pillar 2: Binomial Vandermonde determinant & superfactorial divisibility
        B = binom_vandermonde(x)
        detB = exact_det(B)
        sf = superfactorial(n)
        assert detB * sf == detV, f"Binom Vandermonde mismatch for {x}"
        assert detV % sf == 0

        # Index [Z^n : ev_x(Int_{n-1}(Z))] = |det V(x)| / sf == |det B|
        idx_int = abs(detV) // sf
        assert idx_int == abs(detB)

        # Consecutive-interval surjectivity: idx_int == 1 iff sorted(x) is consecutive
        sx = sorted(x)
        is_consec = all(sx[i + 1] - sx[i] == 1 for i in range(n - 1))
        assert (idx_int == 1) == is_consec, (
            f"Consecutive-interval mismatch for {x}: idx={idx_int}, consec={is_consec}"
        )


def verify_pillar3() -> None:
    # 1. Degree < n annihilation & Jacobi bialternant identity across n = 0..4 (1..5 points)
    configs = [
        [5],
        [-2, 3],
        [0, 2, 7],
        [-3, 1, 4, 9],
        [-2, 0, 1, 3, 6],
    ]
    for x in configs:
        n = len(x) - 1
        detV = exact_det(vandermonde(x))
        for r in range(n):
            assert multi_wronskian(x, lambda t, r=r: t ** r) == 0
        for j in range(n, n + 6):
            lhs = multi_wronskian(x, lambda t, j=j: t ** j)
            rhs = detV * complete_homogeneous_sym(x, j - n)
            assert lhs == rhs, f"Jacobi bialternant failed for x={x}, j={j}: {lhs} != {rhs}"

    # 2. Three-point specialization at (0, a, c)
    for a, c in [(1, 2), (2, 5), (-3, 7), (4, 11)]:
        for f in [lambda t: t ** 3 + 2 * t + 5, lambda t: t ** 4 - 3 * t]:
            mw = multi_wronskian([0, a, c], f)
            w = c * f(a) - a * f(c)
            assert mw == (c - a) * f(0) - w
            if f(0) == 0:
                assert mw == -w

    # 3. Superfactorial scaling & Int_d(Z) multi-Wronskian GCD divisibility lower bounds
    for x in [[0, 2, 7], [-3, 1, 4, 9], [1, 1, 4, 9], [-2, 0, 3, 7, 13]]:
        n = len(x) - 1
        sf_n = superfactorial(n)
        detV = abs(exact_det(vandermonde(x)))
        for d in range(n, n + 5):
            lcm_fac = 1
            mw_gcd = 0
            bw_gcd = 0
            for j in range(n, d + 1):
                lcm_fac = math.lcm(lcm_fac, math.factorial(j))
                mw_j = multi_wronskian(x, lambda t, j=j: int_binom(t, j))
                bw_j = binom_multi_wronskian(x, lambda t, j=j: int_binom(t, j))
                assert mw_j == sf_n * bw_j
                mw_gcd = math.gcd(mw_gcd, abs(mw_j))
                bw_gcd = math.gcd(bw_gcd, abs(bw_j))
            lb_mw = 0 if detV == 0 else detV // math.gcd(detV, lcm_fac)
            lb_bw = 0 if detV == 0 else detV // math.gcd(detV, sf_n * lcm_fac)
            if detV == 0:
                assert mw_gcd == 0 and bw_gcd == 0
            else:
                assert mw_gcd % lb_mw == 0, f"mw_gcd {mw_gcd} not div by {lb_mw}"
                assert bw_gcd % lb_bw == 0, f"bw_gcd {bw_gcd} not div by {lb_bw}"


def verify_audit_coverage() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms

    props = check_axioms.discover_propositions([LEAN_FILE])
    assert len(props) == 57, f"Expected 57 propositions, found {len(props)}"
    audit_text = AUDIT_FILE.read_text(encoding="utf-8")
    for _, full_name, _, _ in props:
        pattern = re.compile(rf"(?m)^#print axioms\s+{re.escape(full_name)}\s*$")
        matches = pattern.findall(audit_text)
        assert len(matches) == 1, (
            f"Expected exact == 1 #print axioms for {full_name}, found {len(matches)}"
        )


def main() -> None:
    verify_pillar1_and_pillar2()
    verify_pillar3()
    verify_audit_coverage()
    print(
        "OK: verify_multipoint_vandermonde_jets.py passed "
        "(Pillars 1-3 numerical certificates + 57/57 AuditAxioms.lean coverage)."
    )


if __name__ == "__main__":
    main()
