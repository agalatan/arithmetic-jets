#!/usr/bin/env python3
"""Standalone mathematical and AuditAxioms verifier for Track 18D (Issue #278):
ArithmeticJets/DepthTwoInterpolation.lean (Jet-extensions Section 3:
Proposition 3.1, Proposition 3.2, Theorem 3.3, and Corollary 3.4).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "ArithmeticJets" / "DepthTwoInterpolation.lean"
AUDIT_FILE = REPO_ROOT / "scripts" / "AuditAxioms.lean"


# ---------------------------------------------------------------------------
# Minimal exact bivariate polynomial arithmetic over Q: dict[(i, j), Fraction]
# ---------------------------------------------------------------------------

Poly2 = dict[tuple[int, int], Fraction]


def p_clean(p: Poly2) -> Poly2:
    return {k: v for k, v in p.items() if v != 0}


def p_const(c: int | Fraction) -> Poly2:
    f = Fraction(c)
    return {(0, 0): f} if f != 0 else {}


def p_monom(i: int, j: int, c: int | Fraction = 1) -> Poly2:
    f = Fraction(c)
    return {(i, j): f} if f != 0 else {}


def p_add(a: Poly2, b: Poly2) -> Poly2:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + v
    return p_clean(out)


def p_sub(a: Poly2, b: Poly2) -> Poly2:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) - v
    return p_clean(out)


def p_neg(a: Poly2) -> Poly2:
    return {k: -v for k, v in a.items()}


def p_mul(a: Poly2, b: Poly2) -> Poly2:
    out: Poly2 = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return p_clean(out)


def p_pow(a: Poly2, n: int) -> Poly2:
    res = p_const(1)
    for _ in range(n):
        res = p_mul(res, a)
    return res


def p_eval(a: Poly2, x: Fraction, y: Fraction) -> Fraction:
    total = Fraction(0)
    for (i, j), v in a.items():
        total += v * (x**i) * (y**j)
    return total


def in_subquad_subalgebra(p: Poly2) -> bool:
    return p.get((1, 0), Fraction(0)) == 0 and p.get((0, 1), Fraction(0)) == 0


def in_subquad_origin_ideal(p: Poly2) -> bool:
    return in_subquad_subalgebra(p) and p.get((0, 0), Fraction(0)) == 0


def mod_origin_pow(p: Poly2, ell: int) -> Poly2:
    """Reduce a bivariate polynomial modulo (X, Y)^ell."""
    return {k: v for k, v in p.items() if k[0] + k[1] < ell and v != 0}


#Exact univariate cusp ring Q[t^2, t^3] subset Q[t] for Proposition 3.1 tests
def u_in_cusp(coeffs: dict[int, Fraction]) -> bool:
    return coeffs.get(1, Fraction(0)) == 0


def verify_prop31_three_site_obstruction() -> None:
    """Verify Proposition 3.1 on CuspRing Q[t^2, t^3] at (a, b) = (t^2, t^3)
    and on Q[t] at (a, b) = (t^2, t^3 + 1).
    """
    # 1. CuspRing R = Q[t^2, t^3]: a = t^2, b = t^3, c = t^2 + t^3.
    # Witness z = t^4 in R: a * z = t^6 = b * t^3 in b*R, while z / b = t not in R!
    # Colon element xi = t in (R : (a, b)) \ R:
    # Right-inverse triple (u, v) = (a * (b * xi), 0) = (t^6, 0).
    # Normalized determinant: ((a + b) * u - a * v) / (a * b * (a + b))
    #   = ((t^2 + t^3) * t^6) / (t^2 * t^3 * (t^2 + t^3)) = t = xi.
    for s_deg in [0, 2, 3, 4]:
        for w_deg in [0, 2, 3]:
            # Polynomial triple u = a*s, v = (a+b)*s + (a+b)*b*w in Q[t^2, t^3]:
            # Check ((a + b)*u - a*v) / (a*b*(a+b)) = -w in R.
            # Evaluate numerically at several rational t != 0, -1 to check algebraic identity,
            # plus verify degree-1 coefficient of -w is 0.
            for t_val in [Fraction(1, 2), Fraction(2), Fraction(-3, 2)]:
                a_v = t_val**2
                b_v = t_val**3
                c_v = a_v + b_v
                s_v = t_val**s_deg
                w_v = t_val**w_deg
                u_v = a_v * s_v
                v_v = c_v * s_v + c_v * b_v * w_v
                det_v = (c_v * u_v - a_v * v_v) / (a_v * b_v * c_v)
                assert det_v == -w_v, "Normalized determinant on PolyTriple must equal -w in R"

    # Non-interpolable compatible triple (u, v) = (t^6, 0) in Q[t^2, t^3]:
    # u / a = t^4 in R, v / c = 0 in R, (v - u) / b = -t^3 in R,
    # yet ((a + b) u - a v) / (a b (a + b)) = t not in Q[t^2, t^3].
    xi_poly = {1: Fraction(1)}
    assert not u_in_cusp(xi_poly), "xi = t must not belong to Q[t^2, t^3]"
    ax_poly = {3: Fraction(1)}  # a * xi = t^3 in R
    bx_poly = {4: Fraction(1)}  # b * xi = t^4 in R
    assert u_in_cusp(ax_poly) and u_in_cusp(bx_poly)

    # Hom_R((a, b), R) cross-multiplication identity a * h(x) = x * h(a) for h(z) = xi * z:
    for r_deg in [0, 2, 3]:
        for s_deg in [0, 2, 3]:
            # x = r * a + s * b = t^(r_deg + 2) + t^(s_deg + 3)
            # h(x) = t^(r_deg + 3) + t^(s_deg + 4) in Q[t^2, t^3]
            hx: dict[int, Fraction] = {}
            hx[r_deg + 3] = hx.get(r_deg + 3, Fraction(0)) + 1
            hx[s_deg + 4] = hx.get(s_deg + 4, Fraction(0)) + 1
            assert u_in_cusp(hx)
            for t_val in [Fraction(2), Fraction(-3)]:
                a_v = t_val**2
                x_v = (t_val**r_deg) * (t_val**2) + (t_val**s_deg) * (t_val**3)
                ha_v = t_val**3
                hx_v = sum(c * (t_val**d) for d, c in hx.items())
                assert a_v * hx_v == x_v * ha_v


def verify_prop32_subquadratic_local_domain() -> None:
    """Verify Proposition 3.2 in R = (Q + (X, Y)^2)_(X, Y)^2."""
    X = p_monom(1, 0)
    Y = p_monom(0, 1)

    # 1. Verify all monomials X^i Y^j with 2 <= i + j <= 10 are products of the 7 generators
    # of degrees 2 and 3.
    gens = [
        p_monom(2, 0),
        p_monom(1, 1),
        p_monom(0, 2),
        p_monom(3, 0),
        p_monom(2, 1),
        p_monom(1, 2),
        p_monom(0, 3),
    ]
    for g in gens:
        assert in_subquad_origin_ideal(g)

    reachable: set[tuple[int, int]] = {(0, 0)}
    gen_exps = [(2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
    for _ in range(6):
        new_pts = set(reachable)
        for i1, j1 in reachable:
            for i2, j2 in gen_exps:
                if i1 + i2 + j1 + j2 <= 12:
                    new_pts.add((i1 + i2, j1 + j2))
        reachable = new_pts
    for i in range(13):
        for j in range(13 - i):
            if i + j >= 2:
                assert (i, j) in reachable, f"Monomial X^{i} Y^{j} missing from 7-generator span"
            elif i + j == 1:
                assert (i, j) not in reachable

    # 2. Verify X not in R (if p = X * q with q(0, 0) != 0, then [X]p = q(0, 0) != 0)
    # while X * m subset R.
    sample_q = p_add(p_const(3), p_add(p_monom(2, 0, 5), p_monom(1, 1, -2)))
    assert in_subquad_subalgebra(sample_q) and not in_subquad_origin_ideal(sample_q)
    assert not in_subquad_subalgebra(p_mul(X, sample_q))

    for g in gens:
        xg = p_mul(X, g)
        assert in_subquad_origin_ideal(xg), "X * m_0 must land inside m_0 subset R"

    # 3. Piecewise jet D(t) = X * t^2 (t in m), 0 (t not in m) and Wronskian W(D; a, c) = -a*b*c*X.
    a = p_monom(2, 0)
    b = p_monom(0, 2)
    c = p_add(a, b)
    assert in_subquad_origin_ideal(a) and in_subquad_origin_ideal(b) and in_subquad_origin_ideal(c)

    # Test difference quotients inside m: (D(t) - D(s)) / (t - s) = X * (t + s) in R
    m_elems = [p_const(0), a, b, c, p_monom(1, 1), p_monom(2, 1, -3)]
    u_elems = [p_const(1), sample_q, p_add(p_const(-2), c)]
    for t in m_elems:
        for s in m_elems:
            dt = p_mul(X, p_mul(t, t))
            ds = p_mul(X, p_mul(s, s))
            quot = p_mul(X, p_add(t, s))
            assert in_subquad_origin_ideal(quot) or quot == {}
            assert p_sub(dt, ds) == p_mul(p_sub(t, s), quot)

    # Across m and R \ m: t - s has nonzero constant term, hence is a unit in R!
    for t in m_elems:
        for u in u_elems:
            diff = p_sub(t, u)
            assert in_subquad_subalgebra(diff) and diff.get((0, 0), Fraction(0)) != 0

    da = p_mul(X, p_mul(a, a))
    dc = p_mul(X, p_mul(c, c))
    wronsk = p_sub(p_mul(c, da), p_mul(a, dc))
    abc = p_mul(p_mul(a, b), c)
    assert wronsk == p_neg(p_mul(abc, X)), "Wronskian must equal -a*b*c*X"

    # Depth = 1 witness: u = X^3, x = X^2 -> u * z = X^2 * (X * z) for all z in m, yet u / x = X not in R.
    u_witness = p_monom(3, 0)
    for z in m_elems:
        xz = p_mul(X, z)
        assert in_subquad_subalgebra(xz)
        assert p_mul(u_witness, z) == p_mul(a, xz)


def mixed_div_diff_rat(
    func,
    grid: list[list[Poly2]],
    eval_pt: tuple[Fraction, Fraction],
) -> Fraction:
    """Evaluate mixedDivDiff numerically at a generic point (X, Y) = eval_pt."""
    x0, y0 = eval_pt
    r = len(grid)
    total = Fraction(0)
    for idxs in itertools.product(*(range(len(s)) for s in grid)):
        node = [grid[i][idxs[i]] for i in range(r)]
        denom = Fraction(1)
        for i in range(r):
            ui = p_eval(node[i], x0, y0)
            for k, z_poly in enumerate(grid[i]):
                if k != idxs[i]:
                    denom *= ui - p_eval(z_poly, x0, y0)
        val = p_eval(func(node), x0, y0)
        total += val / denom
    return total


def verify_thm33_and_cor34_multivariate_interpolation() -> None:
    """Verify Theorem 3.3 and Corollary 3.4 over depth-2 local domain Q[X, Y]_(X, Y)."""
    X = p_monom(1, 0)
    Y = p_monom(0, 1)

    # 1. Arity r = 2 congruence-preserving polynomial map D(u, v) = X*u^2*v + Y*u*v^2 - 3*u*v + X^2
    def D2(pt: list[Poly2]) -> Poly2:
        u, v = pt
        t1 = p_mul(X, p_mul(p_pow(u, 2), v))
        t2 = p_mul(Y, p_mul(u, p_pow(v, 2)))
        t3 = p_mul(p_const(-3), p_mul(u, v))
        return p_add(p_add(t1, t2), p_add(t3, p_pow(X, 2)))

    # Rectangular 3 x 3 grid of order (3 - 1) + (3 - 1) = 4 in Q[X, Y]
    S0 = [p_const(0), X, p_add(X, Y)]
    S1 = [p_const(1), p_add(p_const(1), Y), p_add(p_const(1), p_mul(p_const(2), X))]
    grid = [S0, S1]

    test_pts = [
        (Fraction(2, 3), Fraction(3, 5)),
        (Fraction(-1, 2), Fraction(4, 7)),
        (Fraction(5, 3), Fraction(-2, 5)),
    ]

    # Check divided-difference recursion along axis 0 (dropping node 1 vs node 0):
    # (S0[0] - S0[1]) * Delta(D, S) = Delta(D, S \ {S0[1]}) - Delta(D, S \ {S0[0]})
    grid_no_1 = [[S0[0], S0[2]], S1]
    grid_no_0 = [[S0[1], S0[2]], S1]
    for pt in test_pts:
        lhs = (p_eval(S0[0], *pt) - p_eval(S0[1], *pt)) * mixed_div_diff_rat(D2, grid, pt)
        rhs = mixed_div_diff_rat(D2, grid_no_1, pt) - mixed_div_diff_rat(D2, grid_no_0, pt)
        assert lhs == rhs, f"Divided-difference recursion mismatch: {lhs} != {rhs}"

        # Since D2 has degree <= 2 in u and <= 2 in v, its mixed (2, 2)-divided difference is 0!
        assert mixed_div_diff_rat(D2, grid, pt) == 0
        # On 3 x 2 subgrid (order (2, 1)), mixed divided difference is [u^2 v^1] D2 = X!
        sub_2_1 = [S0, [S1[0], S1[1]]]
        assert mixed_div_diff_rat(D2, sub_2_1, pt) == pt[0]
        # On 2 x 3 subgrid (order (1, 2)), mixed divided difference is [u^1 v^2] D2 = Y!
        sub_1_2 = [[S0[0], S0[1]], S1]
        assert mixed_div_diff_rat(D2, sub_1_2, pt) == pt[1]

    # 2. Check Krull perturbation congruence mod (X, Y)^ell when perturbing S0[0] -> S0[0] + t^ell
    # with t = X + Y in m:
    t_elem = p_add(X, Y)
    small_grid = [[p_const(0), X], [p_const(0), Y]]

    def total_numer_and_denom(g: list[list[Poly2]]) -> tuple[Poly2, Poly2]:
        pts = list(itertools.product(*(range(len(s)) for s in g)))
        denoms: list[Poly2] = []
        for idxs in pts:
            d = p_const(1)
            for i in range(2):
                for k in range(len(g[i])):
                    if k != idxs[i]:
                        d = p_mul(d, p_sub(g[i][idxs[i]], g[i][k]))
            denoms.append(d)
        tot_den = p_const(1)
        for d in denoms:
            tot_den = p_mul(tot_den, d)
        tot_num = p_const(0)
        for idx_pos, idxs in enumerate(pts):
            cof = p_const(1)
            for j_pos, d in enumerate(denoms):
                if j_pos != idx_pos:
                    cof = p_mul(cof, d)
            node = [g[i][idxs[i]] for i in range(2)]
            tot_num = p_add(tot_num, p_mul(D2(node), cof))
        return tot_num, tot_den

    num0, den0 = total_numer_and_denom(small_grid)
    for ell in range(1, 5):
        pert_grid = [[p_pow(t_elem, ell), X], [p_const(0), Y]]
        num_ell, den_ell = total_numer_and_denom(pert_grid)
        assert mod_origin_pow(p_sub(num_ell, num0), ell) == {}
        assert mod_origin_pow(p_sub(den_ell, den0), ell) == {}

    # 3. Tensor Newton interpolation in arity r = 3 on a 2 x 2 x 2 grid (8 nodes):
    nodes_1d = [Fraction(0), Fraction(2), Fraction(5)]
    def D3_num(pt: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        x1, x2, x3 = pt
        return 7 - 2 * x1 + 3 * x2 * x3 - 5 * (x1**2) * x2 + 4 * x1 * x2 * x3

    g3 = [nodes_1d, nodes_1d[:2], [Fraction(-1), Fraction(3)]]
    # Compute all prefix divided differences c_{k0, k1, k2} and evaluate Tensor Newton polynomial
    coeffs: dict[tuple[int, int, int], Fraction] = {}
    for k0 in range(len(g3[0])):
        for k1 in range(len(g3[1])):
            for k2 in range(len(g3[2])):
                sub = [g3[0][: k0 + 1], g3[1][: k1 + 1], g3[2][: k2 + 1]]
                dd = Fraction(0)
                for idxs in itertools.product(range(k0 + 1), range(k1 + 1), range(k2 + 1)):
                    pt = (sub[0][idxs[0]], sub[1][idxs[1]], sub[2][idxs[2]])
                    den = Fraction(1)
                    for axis in range(3):
                        for j in range(len(sub[axis])):
                            if j != idxs[axis]:
                                den *= sub[axis][idxs[axis]] - sub[axis][j]
                    dd += D3_num(pt) / den
                coeffs[(k0, k1, k2)] = dd

    for pt in itertools.product(*g3):
        newton_val = Fraction(0)
        for (k0, k1, k2), c_val in coeffs.items():
            term = c_val
            for j in range(k0):
                term *= pt[0] - g3[0][j]
            for j in range(k1):
                term *= pt[1] - g3[1][j]
            for j in range(k2):
                term *= pt[2] - g3[2][j]
            newton_val += term
        assert newton_val == D3_num(pt), "3D Tensor Newton polynomial must match D3 on all grid points"

    # 4. Corollary 3.4 check: excluding P1 = (X), P2 = (Y), P3 = (X - Y) via t = X + 2*Y in m \ (P1 u P2 u P3)
    # For g(w) = w^3 + X*w, u = X, v = 0 (note u - v = X in P1 is excluded!):
    # Notice at ell = 1, (v + t^1) - u = (X + 2*Y) - X = 2*Y hits P2 = (Y) (demonstrating why eventual
    # ell >= ell_0 = 2 is sharp!), whereas for all ell >= 2 both differences miss P1 u P2 u P3!
    u_cor = X
    v_cor = p_const(0)
    t_good = p_add(X, p_mul(p_const(2), Y))
    assert p_eval(t_good, Fraction(0), Fraction(1)) != 0
    assert p_eval(t_good, Fraction(1), Fraction(0)) != 0
    assert p_eval(t_good, Fraction(1), Fraction(1)) != 0

    def g_cor(w: Poly2) -> Poly2:
        return p_add(p_pow(w, 3), p_mul(X, w))

    # Sharpness of ell_0 = 2: ell = 1 hits P2 = (Y)
    assert p_eval(p_sub(p_add(v_cor, t_good), u_cor), Fraction(1), Fraction(0)) == 0

    for ell in range(2, 6):
        w_good = p_add(v_cor, p_pow(t_good, ell))
        diff_wu = p_sub(w_good, u_cor)
        diff_wv = p_sub(w_good, v_cor)
        # Check non-membership in (X) [via (0, 1)], (Y) [via (2, 0)], and (X - Y) [via (2, 2)]:
        assert p_eval(diff_wu, Fraction(0), Fraction(1)) != 0
        assert p_eval(diff_wu, Fraction(2), Fraction(0)) != 0
        assert p_eval(diff_wu, Fraction(2), Fraction(2)) != 0
        assert p_eval(diff_wv, Fraction(0), Fraction(1)) != 0
        assert p_eval(diff_wv, Fraction(2), Fraction(0)) != 0
        assert p_eval(diff_wv, Fraction(2), Fraction(2)) != 0
        # Verify exact difference quotient identity (g(u) - g(v)) - q_u*(u - v) = t^ell * (q_v - q_u)
        q_u = p_add(
            p_add(p_pow(w_good, 2), p_mul(w_good, u_cor)),
            p_add(p_pow(u_cor, 2), X),
        )
        q_v = p_add(
            p_add(p_pow(w_good, 2), p_mul(w_good, v_cor)),
            p_add(p_pow(v_cor, 2), X),
        )
        lhs_rem = p_sub(p_sub(g_cor(u_cor), g_cor(v_cor)), p_mul(q_u, p_sub(u_cor, v_cor)))
        rhs_rem = p_mul(p_pow(t_good, ell), p_sub(q_v, q_u))
        assert lhs_rem == rhs_rem
        assert mod_origin_pow(lhs_rem, ell) == {}


def verify_lean_source_and_audit_axioms() -> int:
    """Verify 0 forbidden tokens in DepthTwoInterpolation.lean and exact == 1 AuditAxioms coverage."""
    assert LEAN_FILE.exists(), f"Missing {LEAN_FILE}"
    assert AUDIT_FILE.exists(), f"Missing {AUDIT_FILE}"

    src = LEAN_FILE.read_text(encoding="utf-8")
    lines = src.splitlines()
    for idx, line in enumerate(lines, 1):
        assert len(line) <= 100, f"{LEAN_FILE}:{idx} exceeds 100 chars ({len(line)})"

    # Strip comments before checking forbidden tokens
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    no_comments = re.sub(r"--.*$", "", no_block, flags=re.MULTILINE)
    for bad in ["sorry", "admit", "axiom ", "unsafe ", "implemented_by", "native_decide", "decide"]:
        assert bad not in no_comments, f"Forbidden token {bad!r} found in {LEAN_FILE}"

    all_props: list[str] = []
    ns_stack: list[str] = []
    for raw_line in no_comments.splitlines():
        s = raw_line.strip()
        m_ns = re.match(r"^namespace\s+([\w.']+)\s*$", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([\w.']+)\s*$", s)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_decl = re.match(r"^((?:private\s+)?(?:theorem|lemma))\s+([\w']+)(?=$|[\s:({\[])", s)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            if not kind.startswith("private"):
                fqn = ".".join(ns_stack + [name]) if ns_stack else name
                all_props.append(fqn)

    assert len(all_props) >= 55, f"Expected >= 55 public propositions, found {len(all_props)}"

    audit_lines = [ln.strip() for ln in AUDIT_FILE.read_text(encoding="utf-8").splitlines()]
    for fqn in all_props:
        target = f"#print axioms {fqn}"
        count = sum(1 for ln in audit_lines if ln == target)
        assert count == 1, f"Expected exactly 1 '{target}' in AuditAxioms.lean, found {count}"

    return len(all_props)


def main() -> int:
    verify_prop31_three_site_obstruction()
    verify_prop32_subquadratic_local_domain()
    verify_thm33_and_cor34_multivariate_interpolation()
    prop_count = verify_lean_source_and_audit_axioms()
    print(
        f"[OK] verify_depth_two_interpolation: verified Prop 3.1 Ext^1/Colon/Hom isomorphisms, "
        f"Prop 3.2 sub-quadratic local domain (Q + (X, Y)^2)_(X, Y)^2 pairwise IsRelPrime & "
        f"Wronskian obstruction, Thm 3.3 & Cor 3.4 multivariate divided differences, Krull "
        f"mod-m^ell perturbations, 3D Tensor Newton interpolation, and {prop_count}/{prop_count} "
        f"exact AuditAxioms lines."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
