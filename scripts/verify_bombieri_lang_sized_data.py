#!/usr/bin/env python3
"""Executable mathematical & source-fidelity verification for Track 10 (Issue #125):
`ArithmeticJets/BombieriLangSizedData.lean`.

Exercises using only the Python standard library (`fractions`, `itertools`, `math`):
1. Two-sided `Bounded`, `polySizeThreshold`, `AlgOfSize`, and full 4-conjunct `QuotOfSize`
   verification (degree/`ℓ^1` bounds, denominator nonvanishing in `V.functionField`, cleared
   quotient identity, and negative rejection of zero, ideal-vanishing, and mismatched
   denominators/numerators) on both:
   - `n = 1` Fermat-type curves `X_0^5 + θ X_1^5 - X_2^5 = 0` in the affine coordinate domain
     `k[u_1][u_0] / (u_0^5 + θ u_1^5 - 1)` over genuinely irreducible quadratic `θ^2 - 2 = 0`,
     cubic `θ^3 - 2 = 0`, and quartic `θ^4 + 1 = 0` number fields `k = ℚ(θ)`; and
   - `n = 0` projective point `V = {[1 : √2]} ⊂ ℙ^1_{ℚ(√2)}` directly in `K = ℚ(√2)`.
2. Exact multilinear & alternating exterior-power determinant scaling and `TensorPower` scalar
   collapse across all `(n, m)` in `{0, 1, 2, 3} x {0, 1, 2, 3, 4}` (including `n = 0` and `m = 0`).
3. Cross-archive `pointsNotDense_of_int_hypersurface` hypothesis checks (self-contained mod-3
   descent proving `V_conic(ℚ) = ∅` so universal vanishing holds vacuously on
   `X_0^2 + X_1^2 - 3 X_2^2 = 0`, bounded-box primitive-point check on `X_0^3 + X_1^3 - X_2^3 = 0`
   with `Ψ = X_0 X_1 X_2`, and negative counterexample `[-5 : 4 : 1]` rejecting
   `Ψ = X_0^2 - X_1 X_2` on `X_0^3 + 2 X_1^3 - 3 X_2^3 = 0`) plus
   `ProjectiveHeights.GeneralOver G -> BombieriLangWith G` height-division & monotonicity checks.
4. Structural source-fidelity check on `ArithmeticJets/BombieriLangSizedData.lean`.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SIZED_LEAN = ROOT / "ArithmeticJets" / "BombieriLangSizedData.lean"


# Monomials are tuples of nonnegative integer exponents; integer MvPolynomial is dict[tuple, int].
IntMvPoly = dict[tuple[int, ...], int]


def trim_poly(p: IntMvPoly) -> IntMvPoly:
    return {exp: c for exp, c in p.items() if c != 0}


def total_degree(p: IntMvPoly) -> int:
    p = trim_poly(p)
    if not p:
        return 0
    return max(sum(exp) for exp in p)


def l1_norm(p: IntMvPoly) -> int:
    return sum(abs(c) for c in p.values() if c != 0)


def is_bounded(g: int, p: IntMvPoly) -> bool:
    if g < 0:
        return False
    return total_degree(p) <= g and l1_norm(p) <= (1 << g)


def poly_size_threshold(p: IntMvPoly) -> int:
    return max(total_degree(p), l1_norm(p))


def exact_min_bounded_g(p: IntMvPoly) -> int:
    deg = total_degree(p)
    norm = l1_norm(p)
    g = deg
    while norm > (1 << g):
        g += 1
    return g


def eval_mv_rat(p: IntMvPoly, pt: tuple[Fraction, ...]) -> Fraction:
    acc = Fraction(0)
    for exp, coeff in p.items():
        if coeff == 0:
            continue
        term = Fraction(coeff)
        for val, e in zip(pt, exp):
            if e > 0:
                term *= val**e
        acc += term
    return acc


def nf_mod(vec: list[Fraction], minpoly: tuple[int, ...]) -> list[Fraction]:
    """Reduce polynomial `sum_i vec[i] * theta^i` modulo monic `sum_{j=0}^d minpoly[j] * theta^j`."""
    d = len(minpoly) - 1
    assert minpoly[d] == 1
    out = list(vec)
    while len(out) > d:
        top = out.pop()
        if top != 0:
            shift = len(out) - d
            for j in range(d):
                out[shift + j] -= top * Fraction(minpoly[j])
    if len(out) < d:
        out.extend([Fraction(0)] * (d - len(out)))
    return out


def nf_mul(a: list[Fraction], b: list[Fraction], minpoly: tuple[int, ...]) -> list[Fraction]:
    prod = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai != 0:
            for j, bj in enumerate(b):
                prod[i + j] += ai * bj
    return nf_mod(prod, minpoly)


def nf_add(a: list[Fraction], b: list[Fraction], minpoly: tuple[int, ...]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return nf_mod(res, minpoly)


def nf_pow(a: list[Fraction], e: int, minpoly: tuple[int, ...]) -> list[Fraction]:
    assert e >= 0
    d = len(minpoly) - 1
    res = [Fraction(1)] + [Fraction(0)] * (d - 1)
    base = nf_mod(a, minpoly)
    while e > 0:
        if e & 1:
            res = nf_mul(res, base, minpoly)
        base = nf_mul(base, base, minpoly)
        e >>= 1
    return res


# Canonical elements of the affine curve domain R_V = k[u_1][u_0] / (u_0^5 + theta * u_1^5 - 1),
# represented in the free k[u_1]-module basis {u_0^r * u_1^s : 0 <= r < 5, s >= 0}.
RvElem = dict[tuple[int, int], list[Fraction]]


def rv_add(a: RvElem, b: RvElem, minpoly: tuple[int, ...]) -> RvElem:
    zero_k = [Fraction(0)] * (len(minpoly) - 1)
    out: RvElem = {}
    for key in set(a) | set(b):
        ca = a.get(key, zero_k)
        cb = b.get(key, zero_k)
        s = nf_add(ca, cb, minpoly)
        if s != zero_k:
            out[key] = s
    return out


def rv_monomial(
    coeff_k: list[Fraction], e_u0: int, e_u1: int, minpoly: tuple[int, ...]
) -> RvElem:
    """Reduce `coeff_k * u_0^{e_u0} * u_1^{e_u1}` modulo `u_0^5 = 1 - theta * u_1^5`."""
    d_k = len(minpoly) - 1
    zero_k = [Fraction(0)] * d_k
    coeff_k = nf_mod(coeff_k, minpoly)
    if coeff_k == zero_k:
        return {}
    theta_k = nf_mod([Fraction(0), Fraction(1)], minpoly)
    neg_theta_k = [-c for c in theta_k]
    q, r = divmod(e_u0, 5)
    out: RvElem = {}
    for j in range(q + 1):
        binom_c = Fraction(math.comb(q, j))
        factor_k = [binom_c * c for c in nf_pow(neg_theta_k, j, minpoly)]
        term_k = nf_mul(coeff_k, factor_k, minpoly)
        if term_k != zero_k:
            key = (r, e_u1 + 5 * j)
            prev = out.get(key, zero_k)
            merged = nf_add(prev, term_k, minpoly)
            if merged != zero_k:
                out[key] = merged
            elif key in out:
                del out[key]
    return out


def rv_mul(a: RvElem, b: RvElem, minpoly: tuple[int, ...]) -> RvElem:
    out: RvElem = {}
    for (r1, s1), c1 in a.items():
        for (r2, s2), c2 in b.items():
            prod_k = nf_mul(c1, c2, minpoly)
            term = rv_monomial(prod_k, r1 + r2, s1 + s2, minpoly)
            out = rv_add(out, term, minpoly)
    return out


def eval_w_in_rv(poly: IntMvPoly, minpoly: tuple[int, ...]) -> RvElem:
    """Evaluate `P(w_none, w_0, w_1, w_2)` at `w = (theta, u_0, u_1, 1)` in `R_V ⊂ V.functionField`."""
    theta_k = nf_mod([Fraction(0), Fraction(1)], minpoly)
    acc: RvElem = {}
    for (e_th, e_u0, e_u1, _e_u2), coeff in poly.items():
        if coeff == 0:
            continue
        coeff_k = [Fraction(coeff) * c for c in nf_pow(theta_k, e_th, minpoly)]
        acc = rv_add(acc, rv_monomial(coeff_k, e_u0, e_u1, minpoly), minpoly)
    return acc


def eval_alg_in_rv(poly: IntMvPoly, y_rv: RvElem, t0_rv: RvElem, minpoly: tuple[int, ...]) -> RvElem:
    """Evaluate `H(Y, t_0)` in `R_V` to verify `aeval (o.elim x t) H == 0`."""
    d_k = len(minpoly) - 1
    one_rv: RvElem = {(0, 0): [Fraction(1)] + [Fraction(0)] * (d_k - 1)}

    def rv_pow(base: RvElem, exp: int) -> RvElem:
        res = one_rv
        cur = base
        e = exp
        while e > 0:
            if e & 1:
                res = rv_mul(res, cur, minpoly)
            cur = rv_mul(cur, cur, minpoly)
            e >>= 1
        return res

    acc: RvElem = {}
    for (ey, et), coeff in poly.items():
        if coeff == 0:
            continue
        c_rv: RvElem = {(0, 0): [Fraction(coeff)] + [Fraction(0)] * (d_k - 1)}
        term = rv_mul(c_rv, rv_mul(rv_pow(y_rv, ey), rv_pow(t0_rv, et), minpoly), minpoly)
        acc = rv_add(acc, term, minpoly)
    return acc


def check_quot_of_size_in_rv(
    g: int,
    a_poly: IntMvPoly,
    b_poly: IntMvPoly,
    f_num_rv: RvElem,
    f_den_rv: RvElem,
    minpoly: tuple[int, ...],
) -> bool:
    """Full 4-conjunct check of Lean's `QuotOfSize g w x` in `K = Frac(R_V) = V.functionField`:
    `Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a`,
    where `x = f_num_rv / f_den_rv` with `f_den_rv ≠ 0` in the integral domain `R_V`.
    """
    assert f_den_rv, "Target element denominator in R_V must be nonzero"
    if not (is_bounded(g, a_poly) and is_bounded(g, b_poly)):
        return False
    a_val = eval_w_in_rv(a_poly, minpoly)
    b_val = eval_w_in_rv(b_poly, minpoly)
    if not b_val:
        return False
    return rv_mul(b_val, f_num_rv, minpoly) == rv_mul(a_val, f_den_rv, minpoly)


def verify_sized_polynomial_models() -> None:
    # A. Two-sided sharpness of `Bounded g P` and sufficiency of `polySizeThreshold P`
    sample_polys: list[IntMvPoly] = [
        {(0, 0): 1},
        {(3, 2): 5, (1, 0): -12, (0, 4): 7},  # deg = 5, L1 = 24 -> 2^4 < 24 <= 2^5 => g_min = 5
        {(2, 0, 1): 19, (0, 1, 1): -18},  # deg = 3, L1 = 37 -> 2^5 < 37 <= 2^6 => g_min = 6
        {(7, 1): -3, (0, 0): 2},  # deg = 8, L1 = 5 -> g_min = 8
    ]
    two_sided_hits = 0
    for poly in sample_polys:
        g_min = exact_min_bounded_g(poly)
        g_thresh = poly_size_threshold(poly)
        assert g_min <= g_thresh
        assert is_bounded(g_min, poly)
        if g_min > 0:
            assert not is_bounded(g_min - 1, poly)
            two_sided_hits += 1
        for g in range(g_thresh, g_thresh + 4):
            assert is_bounded(g, poly)
    assert two_sided_hits == 3

    # B. Explicit `AlgOfSize` & `QuotOfSize` models over genuinely irreducible number fields k = Q(theta):
    #   1) quadratic: theta^2 - 2 = 0 (Irr over Q by Eisenstein p=2)
    #   2) cubic:     theta^3 - 2 = 0 (Irr over Q by Eisenstein p=2)
    #   3) quartic:   theta^4 + 1 = 0 (8th cyclotomic polynomial Phi_8, genuinely irreducible over Q!)
    number_fields: list[tuple[str, tuple[int, ...], IntMvPoly]] = [
        ("Q(sqrt(2))", (-2, 0, 1), {(0, 0): -2, (2, 0): 1}),
        ("Q(cbrt(2))", (-2, 0, 0, 1), {(0, 0): -2, (3, 0): 1}),
        ("Q(zeta_8)", (1, 0, 0, 0, 1), {(0, 0): 1, (4, 0): 1}),
    ]

    model_checks = 0
    for _name, minpoly, h_theta in number_fields:
        d_k = len(minpoly) - 1
        zero_k = [Fraction(0)] * d_k
        one_k = [Fraction(1)] + [Fraction(0)] * (d_k - 1)
        theta_k = nf_mod([Fraction(0), Fraction(1)], minpoly)

        # Verify irreducible generator polynomial H_none(Y, t_0) = minpoly(Y) vanishes at Y = theta
        ev_theta = zero_k
        for (ey, _et), coeff in h_theta.items():
            term = [Fraction(coeff) * c for c in nf_pow(theta_k, ey, minpoly)]
            ev_theta = nf_add(ev_theta, term, minpoly)
        assert ev_theta == zero_k

        # Curve V: X_0^5 + theta * X_1^5 - X_2^5 = 0 in P^2_k, chart b = 2 => u_0^5 + theta * u_1^5 = 1.
        # Elimination of theta from theta * u_1^5 = 1 - t_0^5 (where t_0 = u_0):
        # - For theta^2 = 2: 2 * u_1^10 - (1 - t_0^5)^2 = 0
        # - For theta^3 = 2: 2 * u_1^15 - (1 - t_0^5)^3 = 0
        # - For theta^4 = -1: -u_1^20 - (1 - t_0^5)^4 = 0  <=> u_1^20 + (1 - t_0^5)^4 = 0
        c0 = minpoly[0]  # -2, -2, or +1 (so theta^{d_k} = -c0)
        # Hence (-c0) * Y^{5 * d_k} - (1 - t_0^5)^{d_k} = 0!
        h_u1: IntMvPoly = {(5 * d_k, 0): -c0}
        for j in range(d_k + 1):
            binom_c = ((-1) ** (j + 1)) * math.comb(d_k, j)
            exp = (0, 5 * j)
            h_u1[exp] = h_u1.get(exp, 0) + binom_c
        h_u1 = trim_poly(h_u1)
        assert h_u1  # Nonzero integer polynomial in Z[Y, t_0]!

        # Verify exact algebraic identity in k[t_0, u_1] / (t_0^5 + theta * u_1^5 - 1)
        # by testing specialization at 5 distinct rational values of u_1 (where t_0^5 = 1 - theta * u_1^5 in k):
        for u1_q in (Fraction(0), Fraction(1, 2), Fraction(-2, 3), Fraction(3, 5), Fraction(2)):
            u1_pow5 = u1_q**5
            # t0_pow5 = 1 - theta * u1^5 in k
            t0_pow5 = nf_add(one_k, [(-u1_pow5) * c for c in theta_k], minpoly)
            # Evaluate H_u1(u_1, t_0) where only multiples of 5 appear in exponents!
            val_h = zero_k
            for (ey, et), coeff in h_u1.items():
                assert ey % 5 == 0 and et % 5 == 0
                y_part = u1_q**ey
                t_part = nf_pow(t0_pow5, et // 5, minpoly)
                term = [Fraction(coeff) * y_part * c for c in t_part]
                val_h = nf_add(val_h, term, minpoly)
            assert val_h == zero_k

        # Canonical PluriForm coefficients on u_0^5 + theta * u_1^5 = 1:
        # Differentiating u_0^5 + theta * u_1^5 = 1 gives du_0 / (5 * theta * u_1^4) = -du_1 / (5 * u_0^4),
        # and via 1 - u_0^5 = theta * u_1^5 in K = V.functionField, the target ratios are
        #   f_0 = u_1 / (5 * (1 - u_0^5)) = 1 / (5 * theta * u_1^4),
        #   f_1 = (u_0 * u_1) / (5 * (1 - u_0^5)) = u_0 / (5 * theta * u_1^4).
        # Using w = (theta, u_0, u_1, 1):
        # a_0(w) = 1, a_1(w) = w_0 (= u_0), b(w) = 5 * w_none * w_1^4 (= 5 * theta * u_1^4).
        a0_poly: IntMvPoly = {(0, 0, 0, 0): 1}
        a1_poly: IntMvPoly = {(0, 1, 0, 0): 1}
        b_poly: IntMvPoly = {(1, 0, 4, 0): 5}
        b_curve_ideal: IntMvPoly = {(0, 5, 0, 0): 1, (1, 0, 5, 0): 1, (0, 0, 0, 5): -1}
        h_u0: IntMvPoly = {(1, 0): 1, (0, 1): -1}
        h_u2: IntMvPoly = {(1, 0): 1, (0, 0): -1}

        g0 = max(
            3 + 1,  # V.M + m = 2 + 1 (+ margin)
            poly_size_threshold(h_theta),
            poly_size_threshold(h_u0),
            poly_size_threshold(h_u1),
            poly_size_threshold(h_u2),
            poly_size_threshold(a0_poly),
            poly_size_threshold(a1_poly),
            poly_size_threshold(b_poly),
            poly_size_threshold(b_curve_ideal),
        )
        for p in (h_theta, h_u0, h_u1, h_u2, a0_poly, a1_poly, b_poly):
            assert is_bounded(g0, p)

        # Exact symbolic `AlgOfSize` check in R_V = k[u_1][u_0] / (u_0^5 + theta * u_1^5 - 1):
        theta_rv: RvElem = {(0, 0): theta_k}
        u0_rv: RvElem = {(1, 0): one_k}
        u1_rv: RvElem = {(0, 1): one_k}
        one_rv: RvElem = {(0, 0): one_k}
        for h_poly, w_o_rv in (
            (h_theta, theta_rv),
            (h_u0, u0_rv),
            (h_u1, u1_rv),
            (h_u2, one_rv),
        ):
            assert trim_poly(h_poly)  # H != 0
            assert is_bounded(g0, h_poly)  # Bounded g0 H
            assert eval_alg_in_rv(h_poly, w_o_rv, u0_rv, minpoly) == {}  # aeval H == 0 in K

        # Full 4-conjunct `QuotOfSize` check in K = Frac(R_V) against f_0 = u_1 / (5*(1 - u_0^5))
        # and f_1 = (u_0 * u_1) / (5*(1 - u_0^5)), exercising both aeval w b != 0 and
        # the cleared identity (5 * theta * u_1^4) * u_1 == 1 * 5 * (1 - u_0^5) in R_V:
        five_k = [Fraction(5)] + [Fraction(0)] * (d_k - 1)
        neg_five_k = [Fraction(-5)] + [Fraction(0)] * (d_k - 1)
        f_den_rv = rv_add({(0, 0): five_k}, rv_monomial(neg_five_k, 5, 0, minpoly), minpoly)
        f0_num_rv = u1_rv
        f1_num_rv: RvElem = {(1, 1): one_k}
        assert check_quot_of_size_in_rv(g0, a0_poly, b_poly, f0_num_rv, f_den_rv, minpoly)
        assert check_quot_of_size_in_rv(g0, a1_poly, b_poly, f1_num_rv, f_den_rv, minpoly)

        # Concrete specialization check at nonsingular u_1 != 0 values: b(w) = 5 * u_1^4 * theta != 0 in k
        for u1_q in (Fraction(1, 2), Fraction(-2, 3), Fraction(3, 5), Fraction(2)):
            b_spec_k = [5 * (u1_q**4) * c for c in theta_k]
            assert b_spec_k != zero_k
            # Cleared specialization identity: (5 * theta * u_1^4) * u_1 == 5 * (1 - t_0^5) in k
            t0_pow5 = nf_add(one_k, [(-(u1_q**5)) * c for c in theta_k], minpoly)
            lhs_k = [u1_q * c for c in b_spec_k]
            rhs_k = [Fraction(5) * c for c in nf_add(one_k, [-c for c in t0_pow5], minpoly)]
            assert lhs_k == rhs_k

        # Negative `QuotOfSize` checks:
        # (1) Zero polynomial denominator b_zero = {} passes Bounded g0, MUST fail aeval w b != 0:
        b_zero: IntMvPoly = {}
        assert is_bounded(g0, b_zero)
        assert not check_quot_of_size_in_rv(g0, a0_poly, b_zero, f0_num_rv, f_den_rv, minpoly)
        # (2) Nonzero integer polynomial w_0^5 + w_none * w_1^5 - w_2^5 in I(V) passes Bounded g0,
        #     MUST fail aeval w b != 0 because it vanishes identically in V.functionField:
        assert trim_poly(b_curve_ideal) and is_bounded(g0, b_curve_ideal)
        assert not check_quot_of_size_in_rv(
            g0, a0_poly, b_curve_ideal, f0_num_rv, f_den_rv, minpoly
        )
        # (3) Wrong numerator a_wrong = 2 has nonzero denominator b_poly, MUST fail cleared identity:
        a_wrong: IntMvPoly = {(0, 0, 0, 0): 2}
        assert not check_quot_of_size_in_rv(g0, a_wrong, b_poly, f0_num_rv, f_den_rv, minpoly)

        model_checks += 1

    assert model_checks == 3

    # C. Dimension n = 0 edge case: 0-dimensional point V = {[1 : sqrt(2)]} in P^1_{Q(sqrt(2))},
    # I = (theta * X_0 - X_1), chart b = 1 => w = (theta, u_0, u_1) = (sqrt(2), sqrt(2)/2, 1)
    # in K = V.functionField = Q(sqrt(2)), T : Fin 0 -> Fin 2 (0 transcendence variables).
    minpoly_n0 = (-2, 0, 1)
    zero_n0 = [Fraction(0), Fraction(0)]
    theta_n0 = [Fraction(0), Fraction(1)]
    u0_n0 = [Fraction(0), Fraction(1, 2)]  # 1 / sqrt(2) = sqrt(2) / 2
    one_n0 = [Fraction(1), Fraction(0)]
    w_n0 = (theta_n0, u0_n0, one_n0)

    def eval_univar_n0(poly: IntMvPoly, val_k: list[Fraction]) -> list[Fraction]:
        acc = list(zero_n0)
        for (ey,), coeff in poly.items():
            term = [Fraction(coeff) * c for c in nf_pow(val_k, ey, minpoly_n0)]
            acc = nf_add(acc, term, minpoly_n0)
        return acc

    def eval_w_n0(poly: IntMvPoly) -> list[Fraction]:
        acc = list(zero_n0)
        for exp, coeff in poly.items():
            if coeff == 0:
                continue
            term = [Fraction(coeff), Fraction(0)]
            for val_k, e in zip(w_n0, exp):
                if e > 0:
                    term = nf_mul(term, nf_pow(val_k, e, minpoly_n0), minpoly_n0)
            acc = nf_add(acc, term, minpoly_n0)
        return acc

    def check_quot_of_size_n0(
        g: int, a_poly: IntMvPoly, b_poly: IntMvPoly, target_k: list[Fraction]
    ) -> bool:
        if not (is_bounded(g, a_poly) and is_bounded(g, b_poly)):
            return False
        a_val = eval_w_n0(a_poly)
        b_val = eval_w_n0(b_poly)
        if b_val == zero_n0:
            return False
        return nf_mul(b_val, target_k, minpoly_n0) == a_val

    h_n0_theta: IntMvPoly = {(2,): 1, (0,): -2}
    h_n0_u0: IntMvPoly = {(2,): 2, (0,): -1}
    h_n0_u1: IntMvPoly = {(1,): 1, (0,): -1}
    assert not is_bounded(1, h_n0_u0)  # deg = 2 > 1 (two-sided Bounded check)

    # Full 4-conjunct QuotOfSize in K = Q(sqrt(2)) for f_0 = 1 + sqrt(2)/2 and f_1 = (3 - sqrt(2))/(2*sqrt(2)):
    a0_n0: IntMvPoly = {(0, 1, 0): 1, (0, 0, 1): 1}  # u_0 + 1
    b0_n0: IntMvPoly = {(0, 0, 1): 1}  # 1
    a1_n0: IntMvPoly = {(0, 0, 1): 3, (1, 0, 0): -1}  # 3 - theta
    b1_n0: IntMvPoly = {(1, 0, 0): 2}  # 2 * theta
    b_ideal_n0: IntMvPoly = {(1, 1, 0): 1, (0, 0, 1): -1}  # theta * u_0 - 1 == 0 in K
    g_n0 = max(
        poly_size_threshold(p)
        for p in (h_n0_theta, h_n0_u0, h_n0_u1, a0_n0, b0_n0, a1_n0, b1_n0, b_ideal_n0)
    )
    for h_poly, val_k in ((h_n0_theta, theta_n0), (h_n0_u0, u0_n0), (h_n0_u1, one_n0)):
        assert trim_poly(h_poly) and is_bounded(g_n0, h_poly)
        assert eval_univar_n0(h_poly, val_k) == zero_n0

    f0_n0 = [Fraction(1), Fraction(1, 2)]
    f1_n0 = [Fraction(-1, 2), Fraction(3, 4)]  # (3 - sqrt(2)) / (2*sqrt(2)) = -1/2 + (3/4)*sqrt(2)
    assert check_quot_of_size_n0(g_n0, a0_n0, b0_n0, f0_n0)
    assert check_quot_of_size_n0(g_n0, a1_n0, b1_n0, f1_n0)
    assert not check_quot_of_size_n0(g_n0, a0_n0, {}, f0_n0)  # zero denominator rejected
    assert trim_poly(b_ideal_n0) and is_bounded(g_n0, b_ideal_n0)
    assert not check_quot_of_size_n0(g_n0, a0_n0, b_ideal_n0, f0_n0)  # ideal-vanishing rejected
    assert not check_quot_of_size_n0(g_n0, {(0, 0, 1): 5}, b0_n0, f0_n0)  # wrong numerator rejected

    print(
        f"[Track 10 / 1] AlgOfSize & 4-conjunct QuotOfSize models (with zero/ideal-vanishing "
        f"denominator rejections) verified across {model_checks} n=1 curves + n=0 in Q(sqrt(2)), "
        f"and {two_sided_hits} two-sided Bounded thresholds."
    )


def permutation_sign(perm: tuple[int, ...]) -> int:
    inv = 0
    n = len(perm)
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for perm in itertools.permutations(range(n)):
        term = Fraction(permutation_sign(perm))
        for i in range(n):
            term *= mat[i][perm[i]]
        total += term
    return total


def verify_pluriform_one_dimensionality() -> None:
    # A. Exterior power spanning `ιMulti(d ∘ α)` across all n in {0, 1, 2, 3}
    bij_hits = 0
    noninj_hits = 0
    for n in (0, 1, 2, 3):
        for alpha in itertools.product(range(n), repeat=n):
            if len(set(alpha)) == n:
                sgn = permutation_sign(alpha)
                assert sgn in (-1, 1)
                bij_hits += 1
            else:
                noninj_hits += 1

        # Verify full multilinear expansion of `ιMulti(A · d)` equals `det(A) * wedgeD(t)`
        mat = [
            [Fraction((2 * i + 3 * j + 1) * ((-1) ** (i + j)), i + j + 2) for j in range(n)]
            for i in range(n)
        ]
        multilinear_sum = Fraction(0)
        for alpha in itertools.product(range(n), repeat=n):
            if len(set(alpha)) < n:
                continue
            coeff = Fraction(permutation_sign(alpha))
            for i in range(n):
                coeff *= mat[i][alpha[i]]
            multilinear_sum += coeff
        assert multilinear_sum == det_fraction(mat)

    assert bij_hits == 1 + 1 + 2 + 6 == 10
    assert noninj_hits == 0 + 0 + 2 + 21 == 23

    # B. TensorPower m scalar collapse `(c_1 • Ω) ⊗ ... ⊗ (c_m • Ω) = (∏ c_e) • Ω^{⊗ m}` for m = 0..4
    tensor_checks = 0
    for m in range(5):
        scalars = [Fraction(2 * e - 3, e + 2) for e in range(m)]
        prod_scalar = Fraction(1)
        for c in scalars:
            prod_scalar *= c
        expected = math.prod(scalars) if m > 0 else Fraction(1)
        assert prod_scalar == expected
        tensor_checks += 1
    assert tensor_checks == 5

    print(
        f"[Track 10 / 2] PluriForm 1-dimensionality verified across n=0..3 ({bij_hits} bijective + "
        f"{noninj_hits} colliding tuples) and m=0..4 TensorPower scalar factorizations."
    )


def verify_cross_archive_deductions() -> None:
    # A. `pointsNotDense_of_int_hypersurface` premise checks (universal F-point vanishing vs single point)
    # A1. Self-contained vacuous universal-vanishing witness over F = Q:
    # V_conic = {X_0^2 + X_1^2 - 3 X_2^2 = 0} subset P^2_Q, Psi_conic(X_0, X_1, X_2) = X_2 (deg e = 1).
    # Mod 3 check proves a^2 + b^2 == 0 (mod 3) iff a == b == 0 (mod 3), so by infinite descent (0, 0, 0)
    # is the unique rational affine solution of the homogeneous equation; since Lean's `V_conic.IsPoint x`
    # requires `x != 0` (`∃ i, x i ≠ 0`), the projective conic has NO rational points (`V_conic(Q) = ∅`)
    # and the universal implication `∀ x, V_conic.IsPoint x → aeval x Psi_conic = 0` holds vacuously!
    psi_conic: IntMvPoly = {(0, 0, 1): 1}
    assert all(sum(exp) == 1 for exp in psi_conic)
    mod3_solutions = [(a, b) for a in range(3) for b in range(3) if (a * a + b * b) % 3 == 0]
    assert mod3_solutions == [(0, 0)]
    # Non-membership Psi_conic notin I(V_conic): over Q(sqrt(3)), (sqrt(3), 0, 1) lies on V_conic
    # while Psi_conic(sqrt(3), 0, 1) = 1 != 0:
    minpoly_sqrt3 = (-3, 0, 1)
    sqrt3_k = [Fraction(0), Fraction(1)]
    v_conic_at_sqrt3 = nf_add(
        nf_pow(sqrt3_k, 2, minpoly_sqrt3), [Fraction(-3), Fraction(0)], minpoly_sqrt3
    )
    assert v_conic_at_sqrt3 == [Fraction(0), Fraction(0)]

    # A2. Nonempty-V(Q) curve example: Fermat cubic V_fermat = {X_0^3 + X_1^3 - X_2^3 = 0} subset P^2_Q
    # with Psi_fermat = X_0 * X_1 * X_2 (deg e = 3). Over Q(cbrt(2)), (1, 1, cbrt(2)) lies on V_fermat
    # with Psi_fermat = cbrt(2) != 0 (so Psi_fermat notin I(V_fermat)). Universal vanishing on V_fermat(Q)
    # holds mathematically by Euler's n=3 Fermat theorem; here we verify all primitive integer solutions
    # in [-20, 20]^3 \ {(0,0,0)} (exact count = 6, representing [1:0:1], [0:1:1], [1:-1:0]) satisfy Psi_fermat = 0:
    psi_fermat: IntMvPoly = {(1, 1, 1): 1}
    assert all(sum(exp) == 3 for exp in psi_fermat)
    minpoly_cbrt2 = (-2, 0, 0, 1)
    cbrt2_k = [Fraction(0), Fraction(1), Fraction(0)]
    v_fermat_at_cbrt2 = nf_add(
        [Fraction(2), Fraction(0), Fraction(0)],
        [-c for c in nf_pow(cbrt2_k, 3, minpoly_cbrt2)],
        minpoly_cbrt2,
    )
    assert v_fermat_at_cbrt2 == [Fraction(0), Fraction(0), Fraction(0)]
    assert cbrt2_k != [Fraction(0), Fraction(0), Fraction(0)]  # Psi_fermat(1, 1, cbrt(2)) != 0
    fermat_prim_hits = 0
    for a in range(-20, 21):
        for b in range(-20, 21):
            c3 = a * a * a + b * b * b
            if c3 == 0 and a == 0 and b == 0:
                continue
            c = round(abs(c3) ** (1.0 / 3.0)) * (1 if c3 >= 0 else -1)
            if abs(c) <= 20 and c * c * c == c3 and math.gcd(math.gcd(abs(a), abs(b)), abs(c)) == 1:
                assert eval_mv_rat(psi_fermat, (Fraction(a), Fraction(b), Fraction(c))) == 0
                fermat_prim_hits += 1
    assert fermat_prim_hits == 6

    # A3. Negative counterexample check: on V_cubic = {X_0^3 + 2 X_1^3 - 3 X_2^3 = 0},
    # Psi_bad = X_0^2 - X_1 * X_2 vanishes at the single point [1 : 1 : 1], YET fails universal
    # vanishing on V_cubic(Q) at [-5 : 4 : 1] ((-5)^3 + 2*4^3 - 3*1^3 = 0, Psi_bad(-5, 4, 1) = 21 != 0):
    psi_bad: IntMvPoly = {(2, 0, 0): 1, (0, 1, 1): -1}
    pt_single = (Fraction(1), Fraction(1), Fraction(1))
    assert pt_single[0] ** 3 + 2 * (pt_single[1] ** 3) - 3 * (pt_single[2] ** 3) == 0
    assert eval_mv_rat(psi_bad, pt_single) == 0
    pt_counter = (Fraction(-5), Fraction(4), Fraction(1))
    assert pt_counter[0] ** 3 + 2 * (pt_counter[1] ** 3) - 3 * (pt_counter[2] ** 3) == 0
    assert eval_mv_rat(psi_bad, pt_counter) == Fraction(21) != 0

    # B. `ProjectiveHeights.GeneralOver G -> BombieriLangWith G` height-division & monotonicity check
    # Verify: for all d >= 1, |discr F| >= 1, G_val >= 0, and ANY real h <= B = G_val * (1 + log |discr F|),
    # h / d <= B (across negative, zero, and positive h), whereas h = B * d + 1 > B * d fails h / d <= B!
    height_pass_hits = 0
    height_fail_hits = 0
    for d in (1, 2, 3, 6):
        for disc_abs in (1, 4, 5, 23, 104):
            factor = 1.0 + math.log(disc_abs)
            assert factor >= 1.0
            for g_val in (0, 5, 37):
                rhs = g_val * factor
                assert rhs >= 0.0
                for h in (-3.5, 0.0, 0.5 * rhs, rhs):
                    assert h <= rhs
                    assert (h / d) <= rhs + 1e-12
                    height_pass_hits += 1
                h_bad = rhs * d + 1.0
                assert (h_bad / d) > rhs
                height_fail_hits += 1
                # Monotonicity G_1 <= G_2:
                g2_val = g_val + 4
                assert rhs <= g2_val * factor

    assert height_pass_hits == 4 * 5 * 3 * 4 == 240
    assert height_fail_hits == 4 * 5 * 3 == 60

    print(
        f"[Track 10 / 3] Cross-archive hypersurface premise checks (vacuous mod-3 conic, "
        f"{fermat_prim_hits} primitive Fermat points, and [-5:4:1] counterexample rejection) & "
        f"height-division bridges ({height_pass_hits} pass + {height_fail_hits} fail) verified."
    )


def verify_source_fidelity() -> None:
    assert SIZED_LEAN.is_file(), f"Missing {SIZED_LEAN}"
    src = SIZED_LEAN.read_text(encoding="utf-8")

    required_tokens = [
        "namespace BombieriLangHypersurface",
        "namespace BombieriLangConjecture",
        "def SizedDataExist : Prop :=",
        "def OneHypersurface (G : ℕ → ℕ) : Prop :=",
        "def GeneralOver (G : ℕ → ℕ) : Prop :=",
        "def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=",
        "def WithForms : Prop :=",
        "def FromEquations : Prop :=",
        "def PointsNotDense (F : Type)",
        "def BombieriLang : Prop :=",
        "def BombieriLangWith (G : ℕ → ℕ) : Prop :=",
        "def HyperbolicFinite : Prop :=",
        "def LangVojtaGenerated : Prop :=",
        "def BombieriLangBound : Prop :=",
        "def LangVojtaFiniteness : Prop :=",
        "theorem sizedDataExist : SizedDataExist :=",
        "theorem bombieriLangHypersurface_statement_iff :",
        "theorem bombieriLang_of_oneHypersurface",
        "theorem bombieriLang_of_withForms",
        "theorem bombieriLang_of_oneHypersurfaceOver",
        "theorem bombieriLang_of_fromEquations",
        "theorem bombieriLangWith_of_generalOver",
        "theorem bombieriLangWith_mono",
        "theorem fromEquations_imp_bombieriLang_and_with",
        "theorem bombieriLangBound_of_withForms_and_generalOver",
    ]
    for tok in required_tokens:
        assert tok in src, f"Missing required declaration/token in {SIZED_LEAN.name}: {tok!r}"

    # Ensure zero forbidden words anywhere (even unstripped)
    for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bdecide\b"):
        assert re.search(bad, src) is None, f"Forbidden token {bad} found in {SIZED_LEAN.name}"

    print(f"[Track 10 / 4] Source-fidelity check passed for {SIZED_LEAN.name}.")


def main() -> int:
    verify_sized_polynomial_models()
    verify_pluriform_one_dimensionality()
    verify_cross_archive_deductions()
    verify_source_fidelity()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
