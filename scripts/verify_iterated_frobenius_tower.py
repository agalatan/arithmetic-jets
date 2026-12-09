#!/usr/bin/env python3
"""Standalone executable verification for ArithmeticJets/IteratedFrobeniusTower.lean (Issue #271).

Exercises using only the Python standard library (`math`, `pathlib`, `sys`):
1. Exact p-adic multiplicity-stripping law for iterated Buium p-derivations `(buiumDeriv p)^[r]`:
   - `p^(k + 1) | (x^p - y^p)` for all primes `p` (including `p = 2`) when `k = v_p(x - y) >= 1`;
   - congruence `buiumDeriv p x - buiumDeriv p y == (x - y) // p (mod p^k)` and exact valuation
     drop `v_p((buiumDeriv p)^[r](x) - (buiumDeriv p)^[r](y)) = v_p(x - y) - r` for `0 <= r <= k`;
   - coprime valuation preservation `q^e | ((buiumDeriv p)^[r](x) - (buiumDeriv p)^[r](y))` for
     `q != p` and exact local GCD `gcd(n, buiumDeriv p n) = |n| // p` when `p | n`, `n != 0`.
2. Iterated Frobenius-Wronskian GCD tower (`Frobenius-gcd` Theorem 1.1):
   - local p-adic valuation `v_p(W((buiumDeriv p)^[r], a, c)) = v_p(abc) - r` and full coprime
     divisibility `q^(v_q(abc)) | W((buiumDeriv p)^[r], a, c)` across primitive triples `a + b = c`;
   - exact Finset GCD identity `gcd_{(p, r), 1 <= r <= min(m, v_p(abc))} |W| = stripMult(m, abc)`
     for `m = 1..6`, specializing at `m = 1` to `abc // rad(abc)` and reaching `1` iff
     `max_{p | abc} v_p(abc) <= m`;
   - negative sharpness checks (non-coprime triples, `r > v_p(abc)` where valuation no longer drops
     monotonically, and `p` not dividing `n` in `gcd(n, buiumDeriv p n)`).
3. Coordinatewise Frobenius subring tower `A_m(0, a, c) <= Z^3` (`Arithmetic-disks` Section 3):
   - exact 3x3 integer lattice / Hermite normal form determinant verification confirming that the
     4-generator lattice `span_Z{(1,1,1), (0,AB,0), (0,0,BC), (0,AC,AC)}` equals
     `congruenceTripleSubring(A, B, C)` of additive index `A * B * C` for pairwise coprime `A,B,C`;
   - inductive subring closure verification confirming `A_m(0, a, c) = congruenceTripleSubring(
     stripMult(m, a), stripMult(m, b), stripMult(m, c))` of index `stripMult(m, abc)`, matching
     the `m`-th iterated Frobenius-Wronskian GCD for every `m >= 1`.
4. Source hygiene (`<= 100` chars/line, `0` forbidden tokens) and required exact `== 1`
   whole-identifier `#print axioms` registration in `scripts/AuditAxioms.lean`.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

TOWER_LEAN = ROOT / "ArithmeticJets" / "IteratedFrobeniusTower.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def factorize(n: int) -> dict[int, int]:
    assert n >= 1
    out: dict[int, int] = {}
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out[d] = out.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


def vp(p: int, n: int) -> int:
    assert p >= 2 and n != 0
    m = abs(n)
    k = 0
    while m % p == 0:
        m //= p
        k += 1
    return k


def rad(n: int) -> int:
    out = 1
    for p in factorize(n):
        out *= p
    return out


def strip_mult(m: int, n: int) -> int:
    assert m >= 0 and n >= 1
    out = 1
    for p, e in factorize(n).items():
        if e > m:
            out *= p ** (e - m)
    return out


def buium_deriv(p: int, x: int) -> int:
    num = x - (x**p)
    assert num % p == 0
    return num // p


def iter_buium(p: int, r: int, x: int) -> int:
    cur = x
    for _ in range(r):
        cur = buium_deriv(p, cur)
    return cur


def wronskian_iter(p: int, r: int, a: int, c: int) -> int:
    return c * iter_buium(p, r, a) - a * iter_buium(p, r, c)


def hnf_3x3(rows: list[tuple[int, int, int]]) -> tuple[tuple[int, int, int], ...]:
    """Row-Hermite normal form of a full-rank Z-submodule of Z^3 (returns 3 upper-triangular rows)."""
    mat = [list(r) for r in rows if any(r)]
    pivots: list[list[int]] = []
    for col in range(3):
        while True:
            nonzero = [i for i in range(len(mat)) if mat[i][col] != 0]
            if not nonzero:
                break
            for i in nonzero:
                if mat[i][col] < 0:
                    mat[i] = [-v for v in mat[i]]
            if len(nonzero) == 1:
                idx = nonzero[0]
                piv = mat.pop(idx)
                pivots.append(piv)
                break
            nonzero.sort(key=lambda i: mat[i][col])
            i0 = nonzero[0]
            for i in nonzero[1:]:
                q = mat[i][col] // mat[i0][col]
                mat[i] = [mat[i][j] - q * mat[i0][j] for j in range(3)]
    assert len(pivots) == 3, f"Expected rank 3 lattice, got {pivots}"
    for r in range(1, 3):
        diag = pivots[r][r]
        assert diag > 0
        for up in range(r):
            q = pivots[up][r] // diag
            pivots[up] = [pivots[up][j] - q * pivots[r][j] for j in range(3)]
    return tuple(tuple(row) for row in pivots)


def verify_multiplicity_stripping() -> None:
    primes = (2, 3, 5, 7)
    for p in primes:
        assert iter_buium(p, 4, 0) == 0
        for y in (-12, -3, 0, 1, 5, 14):
            for k in (1, 2, 3):
                for mult in (-3, -1, 1, 5):
                    if mult % p == 0:
                        continue
                    x = y + (p**k) * mult
                    assert (x**p - y**p) % (p ** (k + 1)) == 0
                    d1 = buium_deriv(p, x) - buium_deriv(p, y)
                    assert (d1 - (x - y) // p) % (p**k) == 0
                    for r in range(k + 1):
                        dr = iter_buium(p, r, x) - iter_buium(p, r, y)
                        assert dr != 0
                        assert vp(p, dr) == k - r
                        for q in primes:
                            if q != p and (x - y) % q == 0:
                                eq = vp(q, x - y)
                                assert dr % (q**eq) == 0

        for n in (-72, -24, -18, -2, 2, 4, 6, 8, 12, 18, 24, 50, 72, 108):
            if n % p == 0:
                assert math.gcd(abs(n), abs(buium_deriv(p, n))) == abs(n) // p
            else:
                # Negative sharpness: when p does not divide n, n divides buiumDeriv p n so gcd = |n| != |n| // p
                assert buium_deriv(p, n) % n == 0
                assert math.gcd(abs(n), abs(buium_deriv(p, n))) == abs(n)

    # Negative check: for r > v_p(x - y), valuation need not equal 0 (e.g. p = 2, x = 3, y = 1:
    # v_2(3 - 1) = 1, r = 1 gives buium_deriv(2, 3) - buium_deriv(2, 1) = -3 - 0 = -3 (v_2 = 0),
    # and r = 2 gives buium_deriv(2, -3) - 0 = (-3 - 9) // 2 = -6, which JUMPS back up to v_2 = 1!)
    assert vp(2, 3 - 1) == 1
    assert vp(2, iter_buium(2, 1, 3) - iter_buium(2, 1, 1)) == 0
    assert vp(2, iter_buium(2, 2, 3) - iter_buium(2, 2, 1)) == 1
    print("  Iterated Buium multiplicity-stripping law (including p = 2) & r > k counterexample: OK")


def verify_wronskian_gcd_tower() -> None:
    triples = [
        (1, 1),
        (1, 8),
        (1, 80),
        (1, 242),
        (2, 25),
        (3, 125),
        (4, 27),
        (5, 27),
        (8, 9),
        (9, 16),
        (16, 9),
        (27, 5),
        (32, 49),
        (72, 125),
    ]
    for a, b in triples:
        c = a + b
        assert math.gcd(a, b) == 1
        abc = a * b * c
        fac = factorize(abc)
        assert strip_mult(0, abc) == abc
        assert strip_mult(1, abc) == abc // rad(abc)
        max_e = max(fac.values())
        for m in range(1, max_e + 2):
            g = 0
            for p, ep in fac.items():
                for r in range(1, min(m, ep) + 1):
                    w = wronskian_iter(p, r, a, c)
                    assert w != 0
                    assert vp(p, w) == ep - r
                    for q, eq in fac.items():
                        if q != p:
                            assert w % (q**eq) == 0
                    g = math.gcd(g, abs(w))
            expected = strip_mult(m, abc)
            assert g == expected, f"Failed at {(a, b, c)}, m={m}: got {g}, expected {expected}"
            assert (g == 1) == (max_e <= m)

    # Negative check: non-coprime triple (4, 4, 8) violates local drop formula
    # abc = 128 = 2^7, but W(buium_deriv(2), 4, 8) = 8 * (-6) - 4 * (-28) = 64 = 2^6 is ok at r=1?
    # Check (6, 12, 18): abc = 1296 = 2^4 * 3^4, W(buium_deriv(2), 6, 18) = 18*(-15) - 6*(-153) = 648 = 2^3 * 3^4,
    # Check (4, 12, 16): abc = 768 = 2^8 * 3, p = 2, r = 1:
    # buium(2, 4) = -6, buium(2, 16) = -120, W = 16*(-6) - 4*(-120) = 384 = 2^7 * 3;
    # try (2, 2, 4): abc = 16 = 2^4, buium(2, 2) = -1, buium(2, 4) = -6, W = 4*(-1) - 2*(-6) = 8 = 2^3;
    # try (3, 3, 6): abc = 54 = 2 * 3^3, p = 3, r = 1: buium(3, 3) = -8, buium(3, 6) = -70,
    # W = 6*(-8) - 3*(-70) = 162 = 2 * 3^4 -> v_3(W) = 4 != 3 - 1 = 2!
    # Negative check 1: non-coprime triple (3, 3, 6) violates local drop formula
    w_nc = wronskian_iter(3, 1, 3, 6)
    assert w_nc == 162 and vp(3, w_nc) == 4 != vp(3, 3 * 3 * 6) - 1

    # Negative check 2: top-slice-only r = min(m, v_p(abc)) WITHOUT cumulative r in [1, min(m, v_p)]
    # picks up extraneous prime 7 at (a, b, c) = (5, 4, 9), m = 2 (abc = 180 = 2^2 * 3^2 * 5),
    # whereas including r = 1 gives W(buiumDeriv 2, 5, 9) = 180 // 2 = 90 and kills 7!
    top_549 = math.gcd(
        math.gcd(abs(wronskian_iter(2, 2, 5, 9)), abs(wronskian_iter(3, 2, 5, 9))),
        abs(wronskian_iter(5, 1, 5, 9)),
    )
    assert top_549 == 7 and strip_mult(2, 5 * 4 * 9) == 1
    assert wronskian_iter(2, 1, 5, 9) == (5 * 4 * 9) // 2 == 90 and math.gcd(top_549, 90) == 1
    print(
        f"  Iterated Frobenius-Wronskian GCD tower ({len(triples)} triples) "
        f"& 2 sharpness witnesses ((3,3,6) & (5,4,9) m=2): OK"
    )


def verify_subring_tower_and_index() -> None:
    # Verify HNF equality & determinant (= additive index in Z^3) of 4-generator span vs congruence lattice
    coprime_triples = [
        (1, 1, 1),
        (1, 8, 9),
        (2, 3, 5),
        (4, 9, 25),
        (8, 9, 17),
        (9, 16, 25),
        (12, 25, 49),
    ]
    for A, B, C in coprime_triples:
        assert math.gcd(A, B) == 1 and math.gcd(A, C) == 1 and math.gcd(B, C) == 1
        gen4 = [(1, 1, 1), (0, A * B, 0), (0, 0, B * C), (0, A * C, A * C)]
        hnf4 = hnf_3x3(gen4)
        det4 = hnf4[0][0] * hnf4[1][1] * hnf4[2][2]
        assert det4 == A * B * C, f"Expected index {A*B*C}, got {det4}"
        # Exhaustively sample congruence vectors in [-2*ABC, 2*ABC] and confirm membership in span(hnf4)
        r0, r1, r2 = hnf4
        for u_a in (-2, -1, 0, 1, 2):
            for u_c in (-2, -1, 0, 1, 2):
                u = A * u_a
                v = C * u_c
                if (v - u) % B == 0:
                    for w0 in (-1, 0, 2):
                        vec = [w0, w0 + u, w0 + v]
                        assert vec[0] % r0[0] == 0
                        q0 = vec[0] // r0[0]
                        vec = [vec[j] - q0 * r0[j] for j in range(3)]
                        assert vec[1] % r1[1] == 0
                        q1 = vec[1] // r1[1]
                        vec = [vec[j] - q1 * r1[j] for j in range(3)]
                        assert vec[2] % r2[2] == 0

    # Verify full recursive Frobenius subring tower A_m(0, a, c) for m = 0, 1, 2, 3
    tower_triples = [(1, 8), (4, 27), (5, 27), (8, 9), (9, 16), (32, 49), (72, 125)]
    for a, b in tower_triples:
        c = a + b
        primes_pool = sorted(set(factorize(a * b * c).keys()) | {2, 3, 5, 7})
        # A_0 generated as a subring by (1, 1, 1) and x = (0, a, c): powers 1, x, x^2, x^3 span over Z
        x = (0, a, c)
        cur_basis = list(
            hnf_3x3(
                [
                    (1, 1, 1),
                    x,
                    (0, a * a, c * c),
                    (0, a**3, c**3),
                ]
            )
        )
        for m in range(4):
            Am, Bm, Cm = strip_mult(m, a), strip_mult(m, b), strip_mult(m, c)
            expected_hnf = hnf_3x3(
                [(1, 1, 1), (0, Am * Bm, 0), (0, 0, Bm * Cm), (0, Am * Cm, Am * Cm)]
            )
            assert tuple(cur_basis) == expected_hnf, (
                f"Subring mismatch at {(a, b, c)}, m={m}: {cur_basis} vs {expected_hnf}"
            )
            idx = cur_basis[0][0] * cur_basis[1][1] * cur_basis[2][2]
            assert idx == strip_mult(m, a * b * c)

            # Build A_{m+1}: close cur_basis under coordBuium p (for primes_pool) and pairwise products
            candidates = list(cur_basis)
            for p in primes_pool:
                for w in cur_basis:
                    candidates.append(
                        (buium_deriv(p, w[0]), buium_deriv(p, w[1]), buium_deriv(p, w[2]))
                    )
            base_snap = list(hnf_3x3(candidates))
            prod_candidates = list(base_snap)
            for u in base_snap:
                for v in base_snap:
                    prod_candidates.append((u[0] * v[0], u[1] * v[1], u[2] * v[2]))
            cur_basis = list(hnf_3x3(prod_candidates))

    print("  Frobenius subring tower A_m(0, a, c) HNF & index = stripMult(m, abc) bridge: OK")


def verify_lean_sources() -> None:
    assert TOWER_LEAN.is_file(), f"Missing {TOWER_LEAN}"
    assert AUDIT_LEAN.is_file(), f"Missing required {AUDIT_LEAN}"

    raw = TOWER_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{TOWER_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {TOWER_LEAN.name}:{line_no}"
            )

    props = check_axioms.discover_propositions([TOWER_LEAN])
    assert len(props) >= 20, f"Expected >= 20 propositions in {TOWER_LEAN.name}, got {len(props)}"

    clean_audit = check_axioms.strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))
    print_axioms_counts: dict[str, int] = {}
    for raw_line in clean_audit.splitlines():
        s = raw_line.strip()
        if s.startswith("#print axioms "):
            target = s[len("#print axioms ") :].strip()
            print_axioms_counts[target] = print_axioms_counts.get(target, 0) + 1

    expected_qnames = [qname for _, qname, _, _ in props]
    assert len(set(expected_qnames)) == len(props), (
        "Duplicate proposition names in IteratedFrobeniusTower"
    )
    for qname in expected_qnames:
        cnt = print_axioms_counts.get(qname, 0)
        assert cnt == 1, (
            f"Expected exactly 1 `#print axioms {qname}` line in scripts/AuditAxioms.lean, got {cnt}"
        )
    print(f"  AuditAxioms exact 1-to-1 coverage ({len(props)}/{len(props)} propositions): OK")


def main() -> int:
    print("=== Track 18A: IteratedFrobeniusTower ===")
    verify_multiplicity_stripping()
    verify_wronskian_gcd_tower()
    verify_subring_tower_and_index()
    verify_lean_sources()
    print("\nAll Track 18A IteratedFrobeniusTower checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
