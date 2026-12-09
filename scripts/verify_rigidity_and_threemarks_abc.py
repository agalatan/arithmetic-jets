#!/usr/bin/env python3
"""Standalone executable verification for FiniteRigidityBootstrap.lean & ThreeMarksAbcEquivalence.lean."""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

BOOTSTRAP_LEAN = ROOT / "ArithmeticJets" / "FiniteRigidityBootstrap.lean"
THREEMARKS_LEAN = ROOT / "ArithmeticJets" / "ThreeMarksAbcEquivalence.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def sieve_primes(limit: int) -> list[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, int(math.isqrt(limit)) + 1):
        if is_p[p]:
            for mult in range(p * p, limit + 1, p):
                is_p[mult] = False
    return [p for p, ok in enumerate(is_p) if ok]


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_eval(p: list[int], x: int) -> int:
    return sum(c * (x**i) for i, c in enumerate(p))


def hasse_deriv_eval_one(p: list[int], r: int) -> int:
    return sum(math.comb(i, r) * c for i, c in enumerate(p) if i >= r)


def fwd_diff_iter(seq: list[int], r: int, x: int) -> int:
    return sum(((-1) ** (r - k)) * math.comb(r, k) * seq[x + k] for k in range(r + 1))


def hankel_det_fraction(seq: list[int], x0: int, m: int) -> Fraction:
    mat = [[Fraction(seq[x0 + i + j]) for j in range(m)] for i in range(m)]
    det = Fraction(1)
    for col in range(m):
        piv = next((row for row in range(col, m) if mat[row][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        det *= mat[col][col]
        inv = Fraction(1) / mat[col][col]
        for row in range(col + 1, m):
            factor = mat[row][col] * inv
            for k in range(col, m):
                mat[row][k] -= factor * mat[col][k]
    return det


def verify_finite_rigidity_bootstrap() -> None:
    primes = sieve_primes(6500)

    # 1. Pigeonhole recurrence construction (pigeonhole_int_recurrence)
    f_quad = [3 * n * n - 5 * n + 7 for n in range(40)]
    l_deg, m_pts, a_box = 4, 2, 100
    h_max = max(abs(f_quad[n]) for n in range(m_pts + l_deg + 1))
    assert (2 * (l_deg + 1) * a_box * h_max + 1) ** m_pts < (a_box + 1) ** (l_deg + 1)
    seen: dict[tuple[int, ...], tuple[int, ...]] = {}
    q_found: list[int] | None = None
    for c in itertools.product(range(a_box + 1), repeat=l_deg + 1):
        sig = tuple(
            sum(c[j] * f_quad[x + j] for j in range(l_deg + 1)) for x in range(m_pts)
        )
        if sig in seen:
            c_prev = seen[sig]
            q_found = [c[j] - c_prev[j] for j in range(l_deg + 1)]
            while len(q_found) > 1 and q_found[-1] == 0:
                q_found.pop()
            break
        seen[sig] = c
    assert q_found is not None and any(v != 0 for v in q_found)
    assert len(q_found) - 1 <= l_deg
    assert sum(abs(v) for v in q_found) <= (l_deg + 1) * a_box
    for x in range(m_pts):
        assert sum(q_found[j] * f_quad[x + j] for j in range(len(q_found))) == 0

    # 2. Monic (X - 1)^r stripping & Hasse-derivative bad-prime bound
    for r_true, b_poly in [(0, [5, -2, 1]), (1, [3, 4]), (3, [-7, 2, -1, 3]), (5, [11, -6])]:
        assert poly_eval(b_poly, 1) != 0
        q_poly = b_poly[:]
        for _ in range(r_true):
            q_poly = poly_mul(q_poly, [-1, 1])
        # Strip (X - 1) iteratively
        r_chk = 0
        cur = q_poly[:]
        while poly_eval(cur, 1) == 0:
            # Divide by (X - 1)
            quot = [0] * (len(cur) - 1)
            acc = 0
            for idx in range(len(cur) - 1, 0, -1):
                acc += cur[idx]
                quot[idx - 1] = acc
            cur = quot
            r_chk += 1
        assert r_chk == r_true and cur == b_poly
        b1 = poly_eval(cur, 1)
        assert hasse_deriv_eval_one(q_poly, r_chk) == b1
        if r_chk > 0:
            # Negative check: under-stripping leaves Hasse derivative 0
            assert hasse_deriv_eval_one(q_poly, r_chk - 1) == 0
        deg_q = len(q_poly) - 1
        l1_q = sum(abs(c) for c in q_poly)
        assert 0 < abs(b1) <= (2**deg_q) * l1_q

    # 3. Primorial lower bound 2^(P // 6) < primorial P & bad-prime split
    for p_cut in (5184, 5500, 6200):
        log_prim = sum(math.log(p) for p in primes if p <= p_cut)
        assert log_prim > (p_cut // 6) * math.log(2) + 100.0
    p_small = 40
    prim_small = math.prod(p for p in primes if p <= p_small)
    for z_val in (30030, -4620, 1, 97):
        good_prod = math.prod(p for p in primes if p <= p_small and z_val % p != 0)
        assert prim_small <= abs(z_val) * good_prod

    # 4. Newton rational polynomial recovery & non-polynomial factorial-growth counterexample
    r_poly = 3
    newton_coeffs = [
        Fraction(fwd_diff_iter(f_quad, j, 0), math.factorial(j)) for j in range(r_poly)
    ]
    for n in range(30):
        val = Fraction(0)
        for j in range(r_poly):
            fall = Fraction(1)
            for i in range(j):
                fall *= n - i
            val += newton_coeffs[j] * fall
        assert val == f_quad[n]
    for x0 in range(15):
        assert hankel_det_fraction(f_quad, x0, r_poly + 1) == 0

    # Negative check 1: omitting `|f(n)| <= H` breaks pigeonhole_int_recurrence
    # (L = 0, M = A = 1, H = 0, f === 1 satisfies (2*1*1*0 + 1)^1 = 1 < 2 = (1 + 1)^1,
    # yet no nonzero constant Q = c0 != 0 has c0 * f(0) = c0 = 0).
    assert (2 * (0 + 1) * 1 * 0 + 1) ** 1 < (1 + 1) ** (0 + 1)
    assert all(c0 * 1 != 0 for c0 in (-1, 1))

    # Negative check 2: g(n) = sum_{m=0}^n m! * C(n, m) has p | g(n + p^k) - g(n) for all primes p,
    # yet fails subexponential growth and has non-vanishing forward differences Delta^r g(0) = r!
    g_nonpoly = [
        sum(math.factorial(m) * math.comb(n, m) for m in range(n + 1)) for n in range(100)
    ]
    for p in (2, 3, 5, 7):
        for k_exp in (1, 2):
            step = p**k_exp
            assert step < len(g_nonpoly), f"step={step} must be < len(g_nonpoly)={len(g_nonpoly)}"
            comparisons = 0
            for n in range(len(g_nonpoly) - step):
                assert (g_nonpoly[n + step] - g_nonpoly[n]) % p == 0
                comparisons += 1
            assert comparisons >= 51
    for r_ord in range(1, 7):
        assert fwd_diff_iter(g_nonpoly, r_ord, 0) == math.factorial(r_ord) != 0
    print("  FiniteRigidityBootstrap (pigeonhole, Hasse bad-prime bound, primorial, & negative witness): OK")


def three_mark_exponents(r: int, choice: tuple[bool, ...], m: int) -> tuple[int, int, int]:
    n = 2 * r + 1
    if m < 3:
        if m == 0:
            return (n, 0, 0)
        if m == 1:
            return (0, n, 0)
        return (0, 0, n)
    j = (m - 3) // 3
    s = (m - 3) % 3
    d = j + 1
    ch = choice[j]
    if s == 0:
        return (d, n - d, 0) if ch else (n - d, d, 0)
    if s == 1:
        return (0, d, n - d) if ch else (0, n - d, d)
    return (n - d, 0, d) if ch else (d, 0, n - d)


def prime_factorization(num: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    cur = num
    while d * d <= cur:
        if cur % d == 0:
            cnt = 0
            while cur % d == 0:
                cur //= d
                cnt += 1
            out[d] = cnt
        d += 1
    if cur > 1:
        out[cur] = 1
    return out


def verify_three_marks_abc_equivalence() -> None:
    triples = [(1, 2), (2, 27), (5, 27), (8, 81), (16, 625), (9, 16)]

    # Negative check on primitivity: non-coprime (4, 6) has Veronese gcd = 2^n > 1
    n_test = 3
    ver_nonprim = [(4 ** (n_test - k)) * (6**k) for k in range(n_test + 1)]
    assert math.gcd(*ver_nonprim) == 2**n_test > 1

    checked_configs = 0
    for r in range(5):
        n = 2 * r + 1
        q = 3 * r + 3
        c_n = math.comb(2 * r + 2, 2)
        assert c_n == (q - n - 1) * n
        for choice in itertools.product((False, True), repeat=r):
            checked_configs += 1
            for a, b in triples:
                assert math.gcd(a, b) == 1
                c = a + b
                ver = [(a ** (n - k)) * (b**k) for k in range(n + 1)]
                assert math.gcd(*ver) == 1
                assert max(ver) == max(a**n, b**n) == (max(a, b) ** n)

                evals: list[int] = []
                for m in range(q):
                    ex, ey, ez = three_mark_exponents(r, choice, m)
                    assert ex + ey + ez == n
                    val_direct = (a**ex) * (b**ey) * (c**ez)
                    val_hyper = sum(
                        (0 if k < ey else math.comb(ez, k - ey)) * ver[k]
                        for k in range(n + 1)
                    )
                    assert val_direct == val_hyper
                    evals.append(val_direct)

                abc_fac = prime_factorization(a * b * c)
                rad_abc = math.prod(abc_fac.keys())
                form_facs = [prime_factorization(v) for v in evals]

                # Check local flag cost at all primes dividing abc + an outside prime 101
                flag_sum = 0.0
                for p in list(abc_fac.keys()) + [101]:
                    vals = sorted((ff.get(p, 0) for ff in form_facs), reverse=True)
                    loc_cost = sum(min(max(0, n - i), vals[i]) for i in range(q))
                    if p in abc_fac:
                        assert loc_cost == c_n
                        # When r >= 1 (n >= 3) and multiplicity e > 1, componentwise Cartan
                        # truncation sum min(n, vals[i]) strictly exceeds flag cost C_n
                        if r >= 1 and abc_fac[p] > 1:
                            cartan_cost = sum(min(n, vals[i]) for i in range(q))
                            assert cartan_cost > loc_cost
                        flag_sum += loc_cost * math.log(p)
                    else:
                        assert loc_cost == 0

                assert abs(flag_sum - c_n * math.log(rad_abc)) < 1e-10
                lhs_h = (q - n - 1) * math.log(max(ver))
                assert abs(lhs_h - c_n * math.log(max(a, b))) < 1e-10
                assert math.log(max(a, b)) <= math.log(c) <= math.log(max(a, b)) + math.log(2) + 1e-12

                # Two-sided constant equivalence check (threeMarks_flag_ineq_at_const_iff_max_abc)
                eps = 0.1
                k_exact = max(a, b) / (rad_abc ** (1.0 + eps))
                for k_try, expect in ((1.05 * k_exact, True), (0.5 * k_exact, False)):
                    c_add = c_n * math.log(k_try)
                    flag_ok = lhs_h <= (1.0 + eps) * flag_sum + c_add + (1e-11 if expect else -1e-11)
                    abc_ok = max(a, b) <= k_try * (rad_abc ** (1.0 + eps)) + (1e-11 if expect else -1e-11)
                    assert flag_ok == expect and abc_ok == expect
    assert checked_configs == 1 + 2 + 4 + 8 + 16
    # Verify non-existence of a dimension-independent additive constant C across r:
    # at (a, b, c) = (1, 242, 243), rad(abc) = 2 * 3 * 11 = 66, eps = 0.1,
    # log(242) - 1.1 * log(66) > 0 scales linearly in binom(2*r + 2, 2).
    deficit_unit = math.log(242.0) - 1.1 * math.log(66.0)
    assert deficit_unit > 0.87
    c_mins = [math.comb(2 * r + 2, 2) * deficit_unit for r in range(5)]
    assert all(c_mins[r] < c_mins[r + 1] for r in range(4))
    print(f"  ThreeMarksAbcEquivalence (all {checked_configs} arrangements across r=0..4, two-sided abc): OK")


def verify_lean_sources() -> None:
    assert BOOTSTRAP_LEAN.is_file(), f"Missing {BOOTSTRAP_LEAN}"
    assert THREEMARKS_LEAN.is_file(), f"Missing {THREEMARKS_LEAN}"
    assert AUDIT_LEAN.is_file(), f"Missing required {AUDIT_LEAN}"

    for path in (BOOTSTRAP_LEAN, THREEMARKS_LEAN):
        raw = path.read_text(encoding="utf-8")
        for line_no, line in enumerate(raw.splitlines(), 1):
            assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
                f"{path.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
            )
        clean = check_forbidden.strip_comments_and_strings(raw)
        for line_no, code_line in enumerate(clean.splitlines(), 1):
            for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
                assert pattern.search(code_line) is None, (
                    f"Forbidden token `{label}` in {path.name}:{line_no}"
                )

    props_b = check_axioms.discover_propositions([BOOTSTRAP_LEAN])
    props_t = check_axioms.discover_propositions([THREEMARKS_LEAN])
    assert len(props_b) == 25, f"Expected 25 propositions in {BOOTSTRAP_LEAN.name}, got {len(props_b)}"
    assert len(props_t) == 22, f"Expected 22 propositions in {THREEMARKS_LEAN.name}, got {len(props_t)}"

    clean_audit = check_axioms.strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))
    print_axioms_counts: dict[str, int] = {}
    for raw_line in clean_audit.splitlines():
        s = raw_line.strip()
        if s.startswith("#print axioms "):
            target = s[len("#print axioms ") :].strip()
            print_axioms_counts[target] = print_axioms_counts.get(target, 0) + 1

    expected_qnames = [qname for _, qname, _, _ in props_b + props_t]
    assert len(set(expected_qnames)) == 47, "Expected 47 distinct proposition names"
    for qname in expected_qnames:
        cnt = print_axioms_counts.get(qname, 0)
        assert cnt == 1, (
            f"Expected exactly 1 `#print axioms {qname}` line in scripts/AuditAxioms.lean, got {cnt}"
        )
    print("  AuditAxioms exact 1-to-1 coverage (47/47 propositions): OK")


def main() -> int:
    print("=== Track 12: FiniteRigidityBootstrap & ThreeMarksAbcEquivalence ===")
    verify_finite_rigidity_bootstrap()
    verify_three_marks_abc_equivalence()
    verify_lean_sources()
    print("\nAll Track 12 checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
