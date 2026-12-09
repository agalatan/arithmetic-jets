#!/usr/bin/env python3
"""Standalone verification gate for ArithmeticJets.LogarithmicJetSmithDefects (Track 19B / #289).

Verifies:
1. Source hygiene (<= 100 chars/line, 0 forbidden tokens) and exact 1-to-1 (`== 1`) whole-identifier
   `#print axioms` coverage for all 113 propositions in `scripts/AuditAxioms.lean`.
2. Part I (Jet-extensions Theorem 6.3): Two-flag Grassmann supermodularity, sub-diagonal vanishing,
   row/column/2D telescoping sums, exact defect sum, simultaneous two-flag basis construction on
   coupled Q-subspaces (n = 1..3), and polynomial logarithmic jet Smith-reduced Vandermonde
   determinants (plus characteristic-p vanishing witness when distinct natural orders collide mod p).
3. Part II (Jet-extensions Theorem 6.2 & §6.2): Curve Wronskian capacity-defect balance, finite-cover
   ramification pullback (branched on S and off S), exhaustive greedy contact bounds across all
   sorted weight tuples m_0 <= ... <= m_n <= 4 (n = 1..3), genuine two-flag polynomial attainment,
   and unsorted m counterexample showing `Monotone m` is essential.
4. Part III (Jet-extensions Theorem 6.4 & §6.3): Two-point rational normal curve forms, binomial-
   Vandermonde Taylor-wedge superfactorial identity across all binom(n + 1, r) subsets (n = 1..5),
   all 20 ordered 3x3 minors (and 120 distinct triples) of the even-dimension n = 2, q = 6 witness
   from pairs (0, 1) and (2, 4), and the Browkin-Brzezinski four-line plane curve identity,
   exceptional cubic membership, Q-linear independence, exact 3x3 polynomial Wronskian
   18 * N^3 * t^(4N - 3) * (t^N - 1) (N = 1..8), and collinear [t^N : -t^N : 1] contrast.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "LogarithmicJetSmithDefects.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"
NAMESPACE = "ArithmeticJets.LogarithmicJetSmithDefects"
EXPECTED_PROP_COUNT = 113


# --- Exact Fraction Linear Algebra & Polynomial Helpers ---


def rref_rank(rows: list[list[Fraction]], ncols: int) -> tuple[int, list[list[Fraction]]]:
    """Return (rank, rref_nonzero_rows) over Q."""
    mat = [ [Fraction(x) for x in r] for r in rows ]
    piv_row = 0
    for col in range(ncols):
        if piv_row >= len(mat):
            break
        sel = None
        for r in range(piv_row, len(mat)):
            if mat[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        mat[piv_row], mat[sel] = mat[sel], mat[piv_row]
        piv = mat[piv_row][col]
        mat[piv_row] = [x / piv for x in mat[piv_row]]
        for r in range(len(mat)):
            if r != piv_row and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[piv_row][c] for c in range(ncols)]
        piv_row += 1
    basis = [r for r in mat[:piv_row]]
    return piv_row, basis


def subspace_basis(vecs: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    _, basis = rref_rank(vecs, dim)
    return basis


def subspace_sum(b1: list[list[Fraction]], b2: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    return subspace_basis(b1 + b2, dim)


def subspace_nullspace(rows: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    rank, rref = rref_rank(rows, ncols)
    piv_cols = []
    for r in range(rank):
        for c in range(ncols):
            if rref[r][c] == 1:
                piv_cols.append(c)
                break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    null_basis = []
    for fc in free_cols:
        v = [Fraction(0)] * ncols
        v[fc] = Fraction(1)
        for r_idx, pc in enumerate(piv_cols):
            v[pc] = -rref[r_idx][fc]
        null_basis.append(v)
    return null_basis


def subspace_inter(
    b1: list[list[Fraction]], b2: list[list[Fraction]], dim: int
) -> list[list[Fraction]]:
    if not b1 or not b2:
        return []
    # Solve sum_i alpha_i b1[i] - sum_j beta_j b2[j] = 0
    k1, k2 = len(b1), len(b2)
    eqs = []
    for coord in range(dim):
        row = [b1[i][coord] for i in range(k1)] + [-b2[j][coord] for j in range(k2)]
        eqs.append(row)
    ns = subspace_nullspace(eqs, k1 + k2)
    vecs = []
    for sol in ns:
        v = [sum(sol[i] * b1[i][c] for i in range(k1)) for c in range(dim)]
        vecs.append(v)
    return subspace_basis(vecs, dim)


def in_subspace(vec: list[Fraction], basis: list[list[Fraction]], dim: int) -> bool:
    r0 = len(subspace_basis(basis, dim))
    r1 = len(subspace_basis(basis + [vec], dim))
    return r1 == r0


def det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1)
    a = [[Fraction(x) for x in row] for row in mat]
    sign = Fraction(1)
    for col in range(n):
        sel = None
        for r in range(col, n):
            if a[r][col] != 0:
                sel = r
                break
        if sel is None:
            return Fraction(0)
        if sel != col:
            a[col], a[sel] = a[sel], a[col]
            sign = -sign
        piv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / piv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    prod = sign
    for i in range(n):
        prod *= a[i][i]
    return prod


# Polynomials represented as lists of Fraction coefficients [c_0, c_1, ...]
def poly_trim(p: list[Fraction]) -> list[Fraction]:
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    m = max(len(p), len(q))
    out = [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(m)]
    return poly_trim(out)


def poly_sub(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    return poly_add(p, [-x for x in q])


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    if not p or not q:
        return []
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return poly_trim(out)


def poly_pow(p: list[Fraction], e: int) -> list[Fraction]:
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_deriv(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return []
    return poly_trim([Fraction(i) * p[i] for i in range(1, len(p))])


def poly_log_deriv(p: list[Fraction]) -> list[Fraction]:
    dp = poly_deriv(p)
    if not dp:
        return []
    return poly_trim([Fraction(0)] + dp)


def poly_shift_down(p: list[Fraction], k: int) -> list[Fraction]:
    for i in range(min(k, len(p))):
        assert p[i] == 0, f"expected X^{k} divisibility on {p}"
    return poly_trim(p[k:])


def poly_ord_zero(p: list[Fraction]) -> int:
    assert p, "zero polynomial has infinite order"
    for i, c in enumerate(p):
        if c != 0:
            return i
    raise AssertionError("unreachable")


def poly_det_3x3(m: list[list[list[Fraction]]]) -> list[Fraction]:
    t0 = poly_mul(m[0][0], poly_sub(poly_mul(m[1][1], m[2][2]), poly_mul(m[1][2], m[2][1])))
    t1 = poly_mul(m[0][1], poly_sub(poly_mul(m[1][0], m[2][2]), poly_mul(m[1][2], m[2][0])))
    t2 = poly_mul(m[0][2], poly_sub(poly_mul(m[1][0], m[2][1]), poly_mul(m[1][1], m[2][0])))
    return poly_add(poly_sub(t0, t1), t2)


# --- Verification Sections ---


def verify_source_and_audit_axioms() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_forbidden

    raw = LEAN_FILE.read_text(encoding="utf-8")
    lines = raw.splitlines()
    for idx, line in enumerate(lines, 1):
        assert len(line) <= 100, f"{LEAN_FILE}:{idx} exceeds 100 chars ({len(line)})"
    stripped = check_forbidden.strip_comments_and_strings(raw)
    for label, pat in check_forbidden.FORBIDDEN_PATTERNS:
        m = pat.search(stripped)
        assert m is None, f"Forbidden token `{label}` found in {LEAN_FILE}"

    decls = re.findall(r"^(?:private\s+)?(theorem|lemma)\s+([A-Za-z0-9_'.]+)", raw, re.M)
    names = [name for _, name in decls]
    assert len(names) == EXPECTED_PROP_COUNT, (
        f"expected {EXPECTED_PROP_COUNT} propositions, found {len(names)}"
    )
    assert len(set(names)) == len(names), "duplicate proposition names found"

    audit_src = AUDIT_FILE.read_text(encoding="utf-8")
    for name in names:
        fq = f"{NAMESPACE}.{name}"
        pat = re.compile(
            rf"^#print\s+axioms\s+{re.escape(fq)}(?![A-Za-z0-9_'.])",
            re.M,
        )
        matches = pat.findall(audit_src)
        assert len(matches) == 1, (
            f"expected exactly 1 `#print axioms {fq}` in AuditAxioms.lean, found {len(matches)}"
        )


def verify_part1_two_flags_and_log_jets() -> None:
    # Build coupled non-monomial decreasing subspace flags H'_m <= F_m <= Q^d
    # Test case 1: d = 3 (n = 2), L = 5 with off-diagonal basis coupling
    e0 = [Fraction(1), Fraction(1), Fraction(0)]
    e1 = [Fraction(0), Fraction(1), Fraction(2)]
    e2 = [Fraction(1), Fraction(-1), Fraction(1)]
    # Orders in F: e0 -> 0, e1 -> 2, e2 -> 4
    def make_flag(vec_orders: list[tuple[list[Fraction], int]], L: int, d: int):
        flag = []
        for r in range(L + 2):
            gens = [v for v, ord_v in vec_orders if ord_v >= r]
            flag.append(subspace_basis(gens, d))
        return flag

    test_configs = [
        (
            2,
            4,
            [([Fraction(1), Fraction(1)], 0), ([Fraction(0), Fraction(1)], 3)],
            [([Fraction(1), Fraction(1)], 0), ([Fraction(0), Fraction(1)], 1)],
        ),
        (
            3,
            5,
            [(e0, 0), (e1, 2), (e2, 4)],
            [([e0[i] + e1[i] for i in range(3)], 0), ([e1[i] + e2[i] for i in range(3)], 1), (e2, 3)],
        ),
        (
            4,
            6,
            [
                ([Fraction(1), Fraction(0), Fraction(1), Fraction(0)], 0),
                ([Fraction(0), Fraction(1), Fraction(1), Fraction(1)], 1),
                ([Fraction(0), Fraction(0), Fraction(1), Fraction(-1)], 3),
                ([Fraction(0), Fraction(0), Fraction(0), Fraction(1)], 5),
            ],
            [
                ([Fraction(1), Fraction(0), Fraction(1), Fraction(0)], 0),
                ([Fraction(0), Fraction(1), Fraction(2), Fraction(0)], 0),
                ([Fraction(0), Fraction(0), Fraction(1), Fraction(0)], 2),
                ([Fraction(0), Fraction(0), Fraction(0), Fraction(1)], 4),
            ],
        ),
    ]

    for d, L, f_spec, h_spec in test_configs:
        F = make_flag(f_spec, L, d)
        H = make_flag(h_spec, L, d)
        assert len(F[0]) == d and len(H[0]) == d
        assert len(F[L]) == 0 and len(H[L]) == 0
        for r in range(L + 1):
            for v in H[r]:
                assert in_subspace(v, F[r], d), f"H_{r} not inside F_{r}"

        inter_dim = [[len(subspace_inter(F[a], H[m], d)) for m in range(L + 2)] for a in range(L + 2)]
        nu = [[0] * (L + 1) for _ in range(L + 1)]
        sim_vecs: list[tuple[list[Fraction], int, int]] = []

        for a in range(L):
            for m in range(L):
                # Grassmann supermodularity
                assert inter_dim[a + 1][m] + inter_dim[a][m + 1] <= inter_dim[a][m] + inter_dim[a + 1][m + 1]
                val = inter_dim[a][m] + inter_dim[a + 1][m + 1] - inter_dim[a + 1][m] - inter_dim[a][m + 1]
                nu[a][m] = val
                s_am = subspace_inter(F[a], H[m], d)
                n_am = subspace_sum(
                    subspace_inter(F[a + 1], H[m], d),
                    subspace_inter(F[a], H[m + 1], d),
                    d,
                )
                assert val == len(s_am) - len(n_am)
                if a < m:
                    assert val == 0
                # Pick an explicit complement basis of C_{a, m} inside S_{a, m} over N_{a, m}
                cur = list(n_am)
                added = 0
                for cand in s_am:
                    if not in_subspace(cand, cur, d):
                        cur.append(cand)
                        sim_vecs.append((cand, a, m))
                        added += 1
                assert added == val

        # Check row/col/2D tail/total sums and defect sum
        for a in range(L):
            assert sum(nu[a][m] for m in range(L)) == len(F[a]) - len(F[a + 1])
        for m in range(L):
            assert sum(nu[a][m] for a in range(L)) == len(H[m]) - len(H[m + 1])
        for a0 in range(L + 1):
            for m0 in range(L + 1):
                tail = sum(nu[a][m] for a in range(a0, L) for m in range(m0, L))
                assert tail == inter_dim[a0][m0]
        assert sum(nu[a][m] for a in range(L) for m in range(L)) == d
        defect_nu = sum((a - m) * nu[a][m] for a in range(L) for m in range(L))
        defect_layers = sum(len(F[r]) - len(H[r]) for r in range(1, L))
        assert defect_nu == defect_layers

        # Verify simultaneous basis spans every F_a cap H'_m
        assert len(sim_vecs) == d
        assert len(subspace_basis([v for v, _, _ in sim_vecs], d)) == d
        for a0 in range(L + 1):
            for m0 in range(L + 1):
                sub = [v for v, a_i, m_i in sim_vecs if a_i >= a0 and m_i >= m0]
                target = subspace_inter(F[a0], H[m0], d)
                assert len(subspace_basis(sub, d)) == len(target)
                for v in sub:
                    assert in_subspace(v, target, d)

    # Local logarithmic jet matrix & Smith reduction check
    f_family = [
        [Fraction(3), Fraction(-2), Fraction(1)],  # a_0 = 0, c_0 = 3
        [Fraction(0), Fraction(0), Fraction(5), Fraction(1)],  # a_1 = 2, c_1 = 5
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-2), Fraction(7)],  # a_2 = 4, c_2 = -2
    ]
    a_ords = [0, 2, 4]
    m_wts = [0, 1, 3]
    c_leads = [Fraction(3), Fraction(5), Fraction(-2)]
    n_plus_1 = 3
    j_mat = []
    r_mat = []
    for j in range(n_plus_1):
        j_row = []
        r_row = []
        for i in range(n_plus_1):
            cur = f_family[i]
            for _ in range(j):
                cur = poly_log_deriv(cur)
            j_entry = poly_shift_down(cur, m_wts[i])
            r_entry = poly_shift_down(cur, a_ords[i])
            # Verify J(j, i) == R(j, i) * X^(a_i - m_i)
            x_pow = [Fraction(0)] * (a_ords[i] - m_wts[i]) + [Fraction(1)]
            assert j_entry == poly_mul(r_entry, x_pow)
            j_row.append(j_entry)
            r_row.append(r_entry)
        j_mat.append(j_row)
        r_mat.append(r_row)

    det_j = poly_det_3x3(j_mat)
    det_r = poly_det_3x3(r_mat)
    exp_sum = sum(a_ords[i] - m_wts[i] for i in range(n_plus_1))
    assert det_j == poly_mul(det_r, [Fraction(0)] * exp_sum + [Fraction(1)])

    r_at_0 = [[r_mat[j][i][0] if r_mat[j][i] else Fraction(0) for i in range(n_plus_1)] for j in range(n_plus_1)]
    vand_det = Fraction(1)
    for i in range(n_plus_1):
        for k in range(i + 1, n_plus_1):
            vand_det *= Fraction(a_ords[k] - a_ords[i])
    expected_det0 = math.prod(c_leads) * vand_det
    assert det_fraction(r_at_0) == expected_det0 and expected_det0 != 0
    assert det_r[0] == expected_det0

    # Characteristic-p collision check: construct actual 2x2 reducedLogJetMatrix at X=0
    # for f_0(X) = 1 (a_0 = 0), f_1(X) = X^p (a_1 = p), p in {2, 3, 5}.
    for p in (2, 3, 5):
        f_p = [
            [Fraction(1)],
            [Fraction(0)] * p + [Fraction(1)],
        ]
        a_p = [0, p]
        r_p_at_0 = []
        for j in range(2):
            row = []
            for i in range(2):
                cur = f_p[i]
                for _ in range(j):
                    cur = poly_log_deriv(cur)
                r_entry = poly_shift_down(cur, a_p[i])
                row.append(r_entry[0] if r_entry else Fraction(0))
            r_p_at_0.append(row)
        assert r_p_at_0 == [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(p)]]
        det_q = det_fraction(r_p_at_0)
        assert det_q == Fraction(p) and det_q != 0
        assert int(det_q) % p == 0


def greedy_order(m: tuple[int, ...]) -> tuple[int, ...]:
    b = [m[0]]
    for i in range(1, len(m)):
        b.append(max(m[i], b[-1] + 1))
    return tuple(b)


def verify_part2_defect_ledger_and_greedy() -> None:
    # 1. Curve Wronskian ledger & base-change law check
    # Model Browkin-Brzezinski N = 2 (n = 2, q = 4, g = 0, h = 6, |S| = 4) + an off-S branched cover of degree d_cov = 2
    n, q, g, h, card_s = 2, 4, 0, 6, 4
    c_n = math.comb(n + 1, 2)
    deg_delta = 0
    assert (q - n - 1) * h + deg_delta == c_n * (2 * g - 2 + card_s)

    # Test local point pullback both on S (stretched filtration) and off S (scaled orders)
    base_dim_f = [3, 2, 2, 1, 0, 0]
    base_dim_h = [3, 1, 1, 0, 0, 0]
    L = 4
    base_on_def = sum(base_dim_f[r] - base_dim_h[r] for r in range(1, L))
    for e in (1, 2, 3, 5):
        stretched_def = sum(
            base_dim_f[(r + e - 1) // e] - base_dim_h[(r + e - 1) // e]
            for r in range(1, e * L)
        )
        assert stretched_def == e * base_on_def

    base_a = (0, 2, 5)
    base_off_def = sum(base_a[i] - i for i in range(3))
    for e in (1, 2, 3, 4):
        scaled_off_def = sum(e * base_a[i] - i for i in range(3))
        assert scaled_off_def == e * base_off_def + math.comb(3, 2) * (e - 1)

    # 2. Exhaustive greedy contact bound & polynomial attainment across sorted tuples
    for n_dim in (1, 2, 3):
        size = n_dim + 1
        for m in itertools.combinations_with_replacement(range(5), size):
            b = greedy_order(m)
            r_b = sum(1 for x in m if x > 0)
            greedy_def = sum(b[i] - m[i] for i in range(size))
            assert greedy_def >= math.comb(size - r_b, 2)

            # Test against shifted strictly increasing orders a_i >= b_i >= m_i
            for shift in ((0,) * size, tuple(i % 2 for i in range(size)), tuple(range(size))):
                a = tuple(b[i] + sum(shift[: i + 1]) for i in range(size))
                assert all(a[i] < a[i + 1] for i in range(size - 1))
                assert all(m[i] <= a[i] for i in range(size))
                assert all(b[i] <= a[i] for i in range(size))
                assert sum(a[i] - m[i] for i in range(size)) >= greedy_def

            # Build actual attainment polynomials in Q[X]
            max_deg = b[-1]
            dim_poly = max_deg + 1
            f_vecs = []
            mon_vecs = []
            for i in range(size):
                fv = [Fraction(0)] * dim_poly
                fv[m[i]] += Fraction(1)
                if b[i] != m[i]:
                    fv[b[i]] += Fraction(1)
                f_vecs.append(fv)

                mv = [Fraction(0)] * dim_poly
                mv[b[i]] = Fraction(1)
                mon_vecs.append(mv)

            span_f = subspace_basis(f_vecs, dim_poly)
            span_mon = subspace_basis(mon_vecs, dim_poly)
            assert len(span_f) == size
            assert span_f == span_mon

            # Compute actual two-flag defect of (F_r, H'_r) inside V = span(f_vecs)
            L_bound = max_deg + 2
            two_flag_def = 0
            for r in range(1, L_bound):
                x_r_space = []
                for deg in range(r, dim_poly):
                    unit = [Fraction(0)] * dim_poly
                    unit[deg] = Fraction(1)
                    x_r_space.append(unit)
                f_r = subspace_inter(span_f, x_r_space, dim_poly)
                h_r = subspace_basis([f_vecs[i] for i in range(size) if m[i] >= r], dim_poly)
                assert len(f_r) == sum(1 for i in range(size) if b[i] >= r)
                assert len(h_r) == sum(1 for i in range(size) if m[i] >= r)
                two_flag_def += len(f_r) - len(h_r)
            assert two_flag_def == greedy_def

    # Negative check: unsorted m = (2, 0) gives b = (2, 3), f_0 = X^2, f_1 = 1 + X^3,
    # whose span has vanishing orders {0, 2} != {2, 3}, showing `Monotone m` is essential!
    m_unsorted = (2, 0)
    b_unsorted = greedy_order(m_unsorted)
    assert b_unsorted == (2, 3)
    f0_u = [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    f1_u = [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
    mon2_u = [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    mon3_u = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    assert subspace_basis([f0_u, f1_u], 4) != subspace_basis([mon2_u, mon3_u], 4)


def two_point_poly(n: int, a: Fraction, b: Fraction, j: int) -> list[Fraction]:
    p1 = poly_pow([-a, Fraction(1)], j)
    p2 = poly_pow([-b, Fraction(1)], n - j)
    return poly_mul(p1, p2)


def verify_part3_extremal_rnc_and_browkin_brzezinski() -> None:
    # 1. Single-pair basis & Binomial-Vandermonde Taylor-wedge determinant across n = 1..5
    for n in range(1, 6):
        forms = [two_point_poly(n, Fraction(1), Fraction(4), j) for j in range(n + 1)]
        mat_single = [
            [forms[j][d] if d < len(forms[j]) else Fraction(0) for d in range(n + 1)]
            for j in range(n + 1)
        ]
        assert det_fraction(mat_single) != 0

        for r in range(1, n + 2):
            superfac = Fraction(math.prod(math.factorial(l) for l in range(r)))
            for j_tuple in itertools.combinations(range(n + 1), r):
                b_mat = [
                    [Fraction(math.comb(n - j_u, l)) for l in range(r)]
                    for j_u in j_tuple
                ]
                det_b = det_fraction(b_mat)
                xs = [Fraction(n - j_u) for j_u in j_tuple]
                vand = Fraction(1)
                for u1 in range(r):
                    for u2 in range(u1 + 1, r):
                        vand *= xs[u2] - xs[u1]
                assert det_b * superfac == vand
                assert det_b != 0

                eps = Fraction(3, 7)
                t_mat = [
                    [((-eps) ** l) * Fraction(math.comb(n - j_u, l)) for l in range(r)]
                    for j_u in j_tuple
                ]
                assert det_fraction(t_mat) == ((-eps) ** math.comb(r, 2)) * det_b

    # 2. Capacity optimality across n = 1..10, k = 2..6
    for n in range(1, 11):
        for k in range(2, 7):
            q = k * (n + 1)
            card_s = 2 * k
            cap = (q - n - 1) * n
            rhs = math.comb(n + 1, 2) * (card_s - 2)
            assert cap == rhs and cap > 0

    # 3. Explicit even-dimension n = 2, k = 2 (q = 6 forms from (0, 1) and (2, 4)) 20-minor check
    six_forms = [
        two_point_poly(2, Fraction(0), Fraction(1), 0),
        two_point_poly(2, Fraction(0), Fraction(1), 1),
        two_point_poly(2, Fraction(0), Fraction(1), 2),
        two_point_poly(2, Fraction(2), Fraction(4), 0),
        two_point_poly(2, Fraction(2), Fraction(4), 1),
        two_point_poly(2, Fraction(2), Fraction(4), 2),
    ]
    coeffs_6 = [[f[d] if d < len(f) else Fraction(0) for d in range(3)] for f in six_forms]
    ordered_count = 0
    for i0, i1, i2 in itertools.combinations(range(6), 3):
        d = det_fraction([coeffs_6[i0], coeffs_6[i1], coeffs_6[i2]])
        assert d <= -1, f"expected det <= -1 for {(i0, i1, i2)}, got {d}"
        ordered_count += 1
    assert ordered_count == 20

    perm_count = 0
    for i0, i1, i2 in itertools.permutations(range(6), 3):
        d = det_fraction([coeffs_6[i0], coeffs_6[i1], coeffs_6[i2]])
        assert d != 0
        perm_count += 1
    assert perm_count == 120

    # 4. Browkin-Brzezinski four-line plane curve (N = 1..8)
    for N in range(1, 9):
        t_N = [Fraction(0)] * N + [Fraction(1)]
        one = [Fraction(1)]
        x0 = [-c for c in poly_pow(t_N, 3)]
        x1 = poly_mul([Fraction(3)], poly_mul(t_N, poly_sub(t_N, one)))
        x2 = one
        x_sum = poly_add(poly_add(x0, x1), x2)
        assert x_sum == poly_pow(poly_sub(one, t_N), 3)

        # Exceptional cubic X_1^3 = 27 X_0 X_2 (X_0 + X_1 + X_2)
        lhs_cub = poly_pow(x1, 3)
        rhs_cub = poly_mul([Fraction(27)], poly_mul(x0, poly_mul(x2, x_sum)))
        assert lhs_cub == rhs_cub

        # Linear independence of (x0, x1, x2) vs collinear (t^N, -t^N, 1)
        deg_pad = 3 * N + 1
        pad = lambda p: [p[i] if i < len(p) else Fraction(0) for i in range(deg_pad)]
        assert len(subspace_basis([pad(x0), pad(x1), pad(x2)], deg_pad)) == 3
        col0 = t_N
        col1 = [-c for c in t_N]
        assert len(subspace_basis([pad(col0), pad(col1), pad(one)], deg_pad)) == 2

        # Exact 3x3 polynomial Wronskian = 18 * N^3 * t^(4N - 3) * (t^N - 1)
        coords = [x0, x1, x2]
        w_mat = []
        for j in range(3):
            row = []
            for p in coords:
                cur = p
                for _ in range(j):
                    cur = poly_deriv(cur)
                row.append(cur)
            w_mat.append(row)
        w_det = poly_det_3x3(w_mat)
        expected_w = poly_mul(
            [Fraction(0)] * (4 * N - 3) + [Fraction(18 * (N ** 3))],
            poly_sub(t_N, one),
        )
        assert w_det == expected_w
        assert poly_ord_zero(w_det) == 4 * N - 3

        # Capacity 3N == binom(3, 2) * (N + 2 - 2) > N
        cap_bb = (4 - 2 - 1) * (3 * N)
        assert cap_bb == 3 * N == math.comb(3, 2) * ((N + 2) - 2)
        assert cap_bb > N


def main() -> int:
    verify_source_and_audit_axioms()
    verify_part1_two_flags_and_log_jets()
    verify_part2_defect_ledger_and_greedy()
    verify_part3_extremal_rnc_and_browkin_brzezinski()
    print(
        f"LogarithmicJetSmithDefects verified: {EXPECTED_PROP_COUNT}/{EXPECTED_PROP_COUNT} "
        "AuditAxioms declarations, coupled two-flag simultaneous bases & log-jet Smith "
        "Vandermonde determinants, exhaustive greedy contact polynomial attainment (n=1..3), "
        "binomial-Vandermonde Taylor minors (n=1..5) + all 20 P^2 6-form minors, and "
        "Browkin-Brzezinski Wronskians (N=1..8)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
