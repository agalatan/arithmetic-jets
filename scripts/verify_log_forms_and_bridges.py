#!/usr/bin/env python3
"""Executable mathematical & source-fidelity verification suite for:
  - `ArithmeticJets/LogFormsDivisorial.lean` (`BombieriLangHeights.LogFormsAreDivisorial`)
  - `ArithmeticJets/AbcAndRidoutBridges.lean` (`AbcInequalityRelative -> AbcInequalityFields`,
    `SharpInequalityAt 1 <-> NaturalInequalityAt <-> RationalAbc.Fits`, and quantitative
    `EffectiveRidout -> EffectiveRoth` Diophantine bridges).

Uses only the Python standard library (`fractions`, `math`, `pathlib`, `re`).
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
LOG_FORMS_LEAN = ROOT / "ArithmeticJets" / "LogFormsDivisorial.lean"
BRIDGES_LEAN = ROOT / "ArithmeticJets" / "AbcAndRidoutBridges.lean"


# ---------------------------------------------------------------------------
# 1. Exact bivariate rational-function DVR arithmetic in Q(T)[W]_{(W)}
#    representing blow-up & boundary/interior valuations of P^1 and P^2.
# ---------------------------------------------------------------------------

def _trim_poly(coeffs: list[Fraction]) -> list[Fraction]:
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return _trim_poly([
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ])


def _poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return _trim_poly([
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ])


def _poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] += ca * cb
    return _trim_poly(out)


def _poly_deriv(a: list[Fraction]) -> list[Fraction]:
    if len(a) <= 1:
        return []
    return _trim_poly([a[i] * i for i in range(1, len(a))])


def _poly_ord_w(a: list[Fraction]) -> int:
    """Discrete valuation ord_W(a) in Q[W]_{(W)} (returns +10**9 for 0)."""
    if not a:
        return 10**9
    for idx, c in enumerate(a):
        if c != 0:
            return idx
    return 10**9


class RatFunc1D:
    """Exact rational function num(W) / den(W) in Q(W)."""

    def __init__(self, num: list[Fraction], den: list[Fraction] | None = None) -> None:
        self.num = _trim_poly(num)
        self.den = _trim_poly(den if den is not None else [Fraction(1)])
        if not self.den:
            raise ZeroDivisionError("zero denominator in RatFunc1D")

    def is_zero(self) -> bool:
        return not self.num

    def ord_w(self) -> int:
        if self.is_zero():
            return 10**9
        return _poly_ord_w(self.num) - _poly_ord_w(self.den)

    def __mul__(self, other: RatFunc1D) -> RatFunc1D:
        return RatFunc1D(_poly_mul(self.num, other.num), _poly_mul(self.den, other.den))

    def __truediv__(self, other: RatFunc1D) -> RatFunc1D:
        if other.is_zero():
            raise ZeroDivisionError("division by zero RatFunc1D")
        return RatFunc1D(_poly_mul(self.num, other.den), _poly_mul(self.den, other.num))

    def __sub__(self, other: RatFunc1D) -> RatFunc1D:
        return RatFunc1D(
            _poly_sub(_poly_mul(self.num, other.den), _poly_mul(other.num, self.den)),
            _poly_mul(self.den, other.den),
        )

    def __add__(self, other: RatFunc1D) -> RatFunc1D:
        return RatFunc1D(
            _poly_add(_poly_mul(self.num, other.den), _poly_mul(other.num, self.den)),
            _poly_mul(self.den, other.den),
        )

    def __pow__(self, exp: int) -> RatFunc1D:
        if exp == 0:
            return RatFunc1D([Fraction(1)])
        if exp < 0:
            return RatFunc1D(self.den, self.num) ** (-exp)
        acc = RatFunc1D([Fraction(1)])
        for _ in range(exp):
            acc = acc * self
        return acc

    def log_deriv(self) -> RatFunc1D:
        """(f'/f)(W) = num'/num - den'/den."""
        if self.is_zero():
            raise ZeroDivisionError("log_deriv of 0")
        t1 = RatFunc1D(_poly_deriv(self.num), self.num)
        t2 = RatFunc1D(_poly_deriv(self.den), self.den)
        return t1 - t2


def verify_log_forms_divisorial_models() -> None:
    # A. n = 0 vacuity: in Q(sqrt(d)), monic minimal polynomial y^2 - d = 0 (or y^2 - y - k = 0)
    # forces every valuation subring containing Q to equal K (so O != top is impossible).
    for d in (2, 3, 5, -1, 101):
        # Test elements y = a + b*sqrt(d) != 0; minpoly over Q is Y^2 - 2a Y + (a^2 - d b^2) = 0.
        for a_num, b_num, den in ((1, 1, 2), (0, 1, 3), (2, 5, 7), (3, -2, 11)):
            a = Fraction(a_num, den)
            b = Fraction(b_num, den)
            c1 = -2 * a
            c0 = a * a - d * b * b
            assert c0 != 0
            # Identity used in `valuationSubring_eq_top_of_isAlgebraic`:
            # y = -(c1 + c0 * y^{-1}); check at norm/trace algebraically:
            # y * (c1 + c0 * y^{-1}) = c1 * y + c0 = -y^2,Wait: y^2 + c1*y + c0 = 0
            # => y = -c1 - c0 * y^{-1}. For every prime p where v_p(y) < 0 (so v_p(y^{-1}) > 0),
            # since Q subset O has v_O(q) = 0 for all q in Q^x, -c1 - c0 * y^{-1} would be in O!
            # Exact Q(sqrt(d)) identity used in `valuationSubring_eq_top_of_isAlgebraic`:
            # y^2 + c1 * y + c0 = 0  and  y = -c1 - c0 * y^{-1}
            y_sq_re = a * a + d * b * b
            y_sq_im = 2 * a * b
            assert y_sq_re + c1 * a + c0 == 0 and y_sq_im + c1 * b == 0
            y_inv_re = a / c0
            y_inv_im = -b / c0
            assert (-c1 - c0 * y_inv_re == a) and (-c0 * y_inv_im == b)

    # B. n = 1 on P^1: K = Q(X), boundary g(X_0, X_1) = X_0 * X_1 * (X_0 - X_1).
    # Chart b = 0: x_0/x_0 = 1, x_1/x_0 = X, G(X) = X * (1 - X).
    # Interior center X = 2 + W (off-boundary: G(2) = -2, ord_W(G) = 0):
    #   u_off = 1 + W, ord_W(u_off) = 0.
    w_var = RatFunc1D([Fraction(0), Fraction(1)])  # W
    one = RatFunc1D([Fraction(1)])
    x_int = RatFunc1D([Fraction(2), Fraction(1)])  # 2 + W
    g_int = x_int * (one - x_int)
    assert g_int.ord_w() == 0  # off-boundary
    u_off_1d = one + w_var
    assert u_off_1d.ord_w() == 0
    jac_u_off_1d = u_off_1d.log_deriv()  # 1 / (1 + W)
    assert not jac_u_off_1d.is_zero() and jac_u_off_1d.ord_w() == 0
    for a_exp in range(-2, 3):
        for b_exp in range(-2, 3):
            w_unit = (x_int ** a_exp) * ((one - x_int) ** b_exp)
            assert w_unit.ord_w() == 0  # UnitOff off-boundary => valuation = 1 (ord_W = 0)
            ratio = w_unit.log_deriv() / jac_u_off_1d
            assert ratio.ord_w() >= 0

    # Boundary centers X = W (on-boundary X = 0), X = 1 + W (on-boundary X = 1),
    # and chart b = 1 at infinity Y = 1/X = W (on-boundary):
    for x_bd in (w_var, one + w_var):
        g_bd = x_bd * (one - x_bd)
        assert g_bd.ord_w() > 0  # on-boundary (O.valuation G < 1)
        u_on_1d = w_var
        jac_u_on_1d = u_on_1d.log_deriv()  # 1 / W, ord_W = -1
        assert not jac_u_on_1d.is_zero() and jac_u_on_1d.ord_w() == -1
        for a_exp in range(-3, 4):
            for b_exp in range(-3, 4):
                if (a_exp, b_exp) == (0, 0):
                    continue
                w_bd = (x_bd ** a_exp) * ((one - x_bd) ** b_exp)
                for m_weight in (0, 1, 2, 3):
                    form_ratio = (w_bd.log_deriv() ** m_weight) / (jac_u_on_1d ** m_weight)
                    assert form_ratio.ord_w() >= 0

    # C. n = 2 Blow-up Exceptional Divisor on P^2:
    # K = Q(X, Y), boundary G(X, Y) = X * Y * (X + Y - 1) on chart b = 0.
    # Exceptional valuation O_exc = Q(T)[W]_{(W)} where X = W, Y = W * T (so T = Y / X is the
    # residual witness z_1 = T with O.valuation(P(T)) = 1 for all P != 0).
    # Specialize T to sample rational parameters t_val in {2/3, -5/7, 11/4} away from the
    # boundary fibers and compute exact 2x2 first-order T-jet Jacobians wrt (d/dX, d/dY).
    # Notice: X = W, Y = W * T  =>  d/dW = d/dX + T d/dY,  d/dT = W d/dY,
    # i.e. d/dX = d/dW - (T/W) d/dT,  d/dY = (1/W) d/dT, with det(change of basis) = 1/W != 0!
    for t_val in (Fraction(2, 3), Fraction(-5, 7), Fraction(11, 4)):
        # Represent f(W, T) up to first order around T = t_val as (f(W, t_val), (df/dT)(W, t_val))
        def make_wt(kind: str) -> tuple[RatFunc1D, RatFunc1D]:
            if kind == "X":  # W
                return (w_var, RatFunc1D([]))
            if kind == "Y":  # W * T
                return (RatFunc1D([Fraction(0), t_val]), w_var)
            if kind == "X+Y-1":  # -1 + (1 + T) * W
                return (RatFunc1D([Fraction(-1), 1 + t_val]), w_var)
            if kind == "T":  # T
                return (RatFunc1D([t_val]), one)
            if kind == "1+W":  # 1 + W
                return (one + w_var, RatFunc1D([]))
            raise ValueError(kind)

        def mul_wt(
            p: tuple[RatFunc1D, RatFunc1D], q: tuple[RatFunc1D, RatFunc1D]
        ) -> tuple[RatFunc1D, RatFunc1D]:
            return (p[0] * q[0], p[0] * q[1] + p[1] * q[0])

        def eq_wt(
            p: tuple[RatFunc1D, RatFunc1D], q: tuple[RatFunc1D, RatFunc1D]
        ) -> bool:
            return (p[0] - q[0]).is_zero() and (p[1] - q[1]).is_zero()

        def pow_wt(p: tuple[RatFunc1D, RatFunc1D], k: int) -> tuple[RatFunc1D, RatFunc1D]:
            if k == 0:
                return (one, RatFunc1D([]))
            if k < 0:
                # First-order T-jet inverse (1/f, -f_T / f^2) raised to -k >= 1
                inv0 = p[0] ** (-1)
                inv = (inv0, (RatFunc1D([Fraction(-1)]) * p[1]) * (inv0 ** 2))
                return pow_wt(inv, -k)
            acc = (one, RatFunc1D([]))
            for _ in range(k):
                acc = mul_wt(acc, p)
            return acc

        def log_jac_2d(
            u1: tuple[RatFunc1D, RatFunc1D], u2: tuple[RatFunc1D, RatFunc1D]
        ) -> RatFunc1D:
            """Exact 2x2 log-Jacobian wrt chart derivations (d/dX, d/dY) at T = t_val."""
            # d_W(u)/u and d_T(u)/u:
            dw1, dt1 = u1[0].log_deriv(), u1[1] / u1[0]
            dw2, dt2 = u2[0].log_deriv(), u2[1] / u2[0]
            # Change of basis (d/dX, d/dY) = (d/dW - (T/W) d/dT, (1/W) d/dT) has det = 1/W:
            t_over_w = RatFunc1D([t_val], [Fraction(0), Fraction(1)])
            inv_w = RatFunc1D([Fraction(1)], [Fraction(0), Fraction(1)])
            dx1, dy1 = dw1 - t_over_w * dt1, inv_w * dt1
            dx2, dy2 = dw2 - t_over_w * dt2, inv_w * dt2
            return dx1 * dy2 - dy1 * dx2

        x_wt = make_wt("X")
        y_wt = make_wt("Y")
        s_wt = make_wt("X+Y-1")
        t_wt = make_wt("T")
        for sample_wt in (x_wt, y_wt, s_wt):
            inv_s = pow_wt(sample_wt, -1)
            assert eq_wt(mul_wt(sample_wt, inv_s), (one, RatFunc1D([])))
            assert eq_wt(pow_wt(sample_wt, -2), mul_wt(inv_s, inv_s))
            assert eq_wt(pow_wt(sample_wt, -3), mul_wt(pow_wt(sample_wt, -2), inv_s))

        # On-boundary blow-up center (0, 0): G = X * Y * (X + Y - 1) has ord_W = 2 > 0
        g_exc = x_wt[0] * y_wt[0] * s_wt[0]
        assert g_exc.ord_w() == 2 > 0
        jac_u_on_2d = log_jac_2d(x_wt, t_wt)  # u_on = (W, T)
        assert not jac_u_on_2d.is_zero()
        for e1 in ((-1, 2, 1), (2, -1, 3), (1, 1, -2), (3, -2, 0)):
            for e2 in ((0, 1, -1), (-2, 1, 2), (1, -3, 1)):
                w1 = mul_wt(mul_wt(pow_wt(x_wt, e1[0]), pow_wt(y_wt, e1[1])), pow_wt(s_wt, e1[2]))
                w2 = mul_wt(mul_wt(pow_wt(x_wt, e2[0]), pow_wt(y_wt, e2[1])), pow_wt(s_wt, e2[2]))
                ratio_2d = log_jac_2d(w1, w2) / jac_u_on_2d
                assert ratio_2d.ord_w() >= 0, f"Negative ord_W on blow-up: {ratio_2d.ord_w()}"

        # Off-boundary shifted blow-up center (2, 2*T) with X = 2 + W, Y = (2 + W)*T?
        # Even simpler: X = 2 + W, Y = 3 + W*T, so X*Y*(X+Y-1) at W=0 is 2*3*4 = 24 != 0!
        x_off = (RatFunc1D([Fraction(2), Fraction(1)]), RatFunc1D([]))
        y_off = (RatFunc1D([Fraction(3), t_val]), w_var)
        s_off = (RatFunc1D([Fraction(4), 1 + t_val]), w_var)
        assert (x_off[0] * y_off[0] * s_off[0]).ord_w() == 0
        u1_off = make_wt("1+W")
        assert u1_off[0].ord_w() == 0 and t_wt[0].ord_w() == 0
        jac_u_off_2d = log_jac_2d(u1_off, t_wt)
        assert not jac_u_off_2d.is_zero()
        for e1, e2 in ((((1, -1, 2), (-2, 3, -1))), (((2, 1, -1), (1, -2, 2)))):
            w1 = mul_wt(
                mul_wt(pow_wt(x_off, e1[0]), pow_wt(y_off, e1[1])), pow_wt(s_off, e1[2])
            )
            w2 = mul_wt(
                mul_wt(pow_wt(x_off, e2[0]), pow_wt(y_off, e2[1])), pow_wt(s_off, e2[2])
            )
            assert (log_jac_2d(w1, w2) / jac_u_off_2d).ord_w() >= 0

    print(
        "[Track 5 / 1] LogFormsAreDivisorial models verified (n=0 vacuity, P^1 interior/boundary, "
        "P^2 blow-up exceptional divisor on & off boundary)."
    )


# ---------------------------------------------------------------------------
# 2. Cross-Archive AbcInequality Hierarchy & Three-Site Wronskian `Fits`
# ---------------------------------------------------------------------------

def _radical(n: int) -> int:
    assert n > 0
    r = 1
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            r *= d
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        r *= m
    return r


def verify_abc_hierarchy_and_degree_one_equivalence() -> None:
    checked = 0
    regimes = {1: 0, 2: 0, 3: 0}
    for u in range(-25, 26):
        if u == 0:
            continue
        for w in range(1, 26):
            if u == w or math.gcd(abs(u), w) != 1:
                continue
            q = Fraction(u, w)
            assert q.numerator == u and q.denominator == w
            # Degree-1 number-field height and radical:
            h_q = math.log(max(abs(u), w))
            rad_q = _radical(abs(u) * abs(u - w) * w)

            # Three-regime reduction in `sharpInequalityAt_one_iff`:
            if u < 0:
                a, b, c = -u, w, -u + w
                regimes[1] += 1
            elif u < w:
                a, b, c = u, w - u, w
                regimes[2] += 1
            else:
                a, b, c = w, u - w, u
                regimes[3] += 1

            assert a > 0 and b > 0 and math.gcd(a, b) == 1 and a + b == c
            assert max(abs(u), w) <= c
            assert a * b * c == abs(u) * abs(u - w) * w
            assert _radical(a * b * c) == rad_q
            assert h_q <= math.log(c) + 1e-15

            # Forward specialization `q_fwd = a / c`:
            q_fwd = Fraction(a, c)
            assert math.isclose(math.log(max(abs(q_fwd.numerator), q_fwd.denominator)), math.log(c))
            assert _radical(
                abs(q_fwd.numerator)
                * abs(q_fwd.numerator - q_fwd.denominator)
                * q_fwd.denominator
            ) == _radical(a * b * c)

            # Three-site Wronskian `RationalAbc.Fits` optimal error identity:
            # divRadical(abc) * radical(abc) == a * b * c
            rad_abc = _radical(a * b * c)
            div_rad = (a * b * c) // rad_abc
            assert div_rad * rad_abc == a * b * c
            eps = 0.25
            k_crit = c / (rad_abc ** (1.0 + eps))
            for k_const, expected in (
                (0.5 * k_crit, False),
                (2.0 * k_crit, True),
                (math.exp(1.7), c <= math.exp(1.7) * (rad_abc ** (1.0 + eps))),
            ):
                nat_holds = c <= k_const * (rad_abc ** (1.0 + eps))
                fits_holds = (div_rad / (2.0 * c)) <= (
                    k_const * a * b * (rad_abc ** eps) / (2.0 * c)
                )
                assert nat_holds is expected and fits_holds is expected
            checked += 1

    assert checked >= 600 and all(v >= 150 for v in regimes.values())

    # Tower exponent dominance checks in `sharpAll_of_sharpFixed`, `inequalityFixed_of_slopeOne`,
    # and `sharpAt_one_of_abcRationals`:
    for d in range(1, 6):
        for n in range(0, 6):
            lhs_exp = (math.factorial(d + 3) ** 160) * ((n + 2) ** 2)
            rhs_exp = (math.factorial(d + 3) ** (80 * (d + 1))) * ((n + 2) ** (d + 1))
            assert lhs_exp <= rhs_exp
    for t in range(0, 10):
        assert (2**13) * (t + 2) < (2**16) * (t + 2)
    for n in range(0, 25):
        assert 12 * n + 90 < (24**2) * ((n + 2) ** 2)

    print(
        f"[Track 5 / 2] AbcInequality hierarchy & d=1 equivalence verified across {checked} "
        f"rationals (regimes={regimes}) and Wronskian Fits."
    )


# ---------------------------------------------------------------------------
# 3. Algebraic Liouville & Quantitative EffectiveRidout -> EffectiveRoth Bridge
# ---------------------------------------------------------------------------

def verify_ridout_to_roth_bridge() -> None:
    polys = [
        # (coeffs [c_0, ..., c_d], approximate real root alpha)
        ([-2, 0, 1], math.sqrt(2.0)),
        ([-2, 0, 0, 1], 2.0 ** (1.0 / 3.0)),
        ([-1, -2, 1, 1], 2.0 * math.cos(2.0 * math.pi / 7.0)),
        ([-2, 2, 0, 0, 1], 0.8351223484813536),  # X^4 + 2 X - 2 = 0 (Eisenstein at 2)
    ]
    cases = 0
    roth_guarded_hits = 0
    for coeffs, alpha in polys:
        # Rational root check on all integer divisor ratios p / q of c_0 and c_d
        c0_abs, cd_abs = abs(coeffs[0]), abs(coeffs[-1])
        p_divs = [d for d in range(1, c0_abs + 1) if c0_abs % d == 0]
        q_divs = [d for d in range(1, cd_abs + 1) if cd_abs % d == 0]
        for p_num in p_divs:
            for q_den in q_divs:
                for sgn in (-1, 1):
                    r_cand = Fraction(sgn * p_num, q_den)
                    assert sum(c * (r_cand**i) for i, c in enumerate(coeffs)) != 0

        # Refine root by 8 Newton steps
        for _ in range(8):
            val = sum(c * (alpha**i) for i, c in enumerate(coeffs))
            der = sum(i * c * (alpha ** (i - 1)) for i, c in enumerate(coeffs) if i >= 1)
            alpha -= val / der
        assert abs(sum(c * (alpha**i) for i, c in enumerate(coeffs))) < 1e-13

        d = len(coeffs) - 1
        norm1 = sum(abs(c) for c in coeffs)
        assert d >= 2 and norm1 >= 2
        # Cauchy root bound `abs_root_le_one_add_coefficientNorm`
        assert abs(alpha) <= 1.0 + norm1

        b_bound = 2.0 + norm1
        lf = 1.0 + math.log(norm1)

        # Test x = 0, small coprime approximations, and non-coprime inflations (g * x', g * y')
        base_pairs = [(0, 1), (1, 1), (3, 2), (7, 5), (17, 12), (99, 70), (-5, 4)]
        for x0, y0 in base_pairs:
            for g in (1, 2, 6, 120, 5000, 10**30, 10**40):
                x = g * x0
                y = g * y0
                assert Fraction(x, y) == Fraction(x0, y0)
                g_xy = math.gcd(abs(x), y)
                xp, yp = x // g_xy, y // g_xy
                dist = abs(alpha - (x0 / y0))
                # Algebraic Liouville bound `liouville_algebraic_bound`:
                liouv_ok = (dist >= 1.0) or (
                    d * (b_bound**d) * (yp**d) * dist >= 1.0 - 1e-11
                )
                assert liouv_ok

                # Verify threshold sufficiency when yp falls in the Liouville complement
                # (`xp == 0` or `log(yp) <= C * lf`) and `log(y) >= C' * lf`:
                for c_rid in (0, 2, 5):
                    c_prime = (d + 1) * (c_rid + 3) if c_rid < 2 else max(2, (d + 1) * c_rid)
                    if (xp == 0 or math.log(yp) <= c_rid * lf) and math.log(y) >= c_prime * lf:
                        roth_guarded_hits += 1
                        for n_idx in (0, 1, 4, 20):
                            rhs = float(y) ** (-2.0 - 1.0 / (n_idx + 1.0))
                            assert 0.0 < rhs < dist, (
                                f"Roth bound failed at f={coeffs}, x={x}, y={y}, c={c_rid}"
                            )
                cases += 1

    assert roth_guarded_hits >= 50, f"Expected >= 50 guarded Roth checks, got {roth_guarded_hits}"
    print(
        f"[Track 5 / 3] Cauchy root bound, algebraic Liouville & EffectiveRidout->EffectiveRoth "
        f"verified across {cases} test cases ({roth_guarded_hits} guarded Roth threshold hits)."
    )


# ---------------------------------------------------------------------------
# 4. Lean Source-Fidelity & Declaration Check
# ---------------------------------------------------------------------------

def verify_lean_source_fidelity() -> None:
    for path in (LOG_FORMS_LEAN, BRIDGES_LEAN):
        if not path.is_file():
            raise FileNotFoundError(f"Missing required Lean module: {path}")

    log_src = LOG_FORMS_LEAN.read_text(encoding="utf-8")
    br_src = BRIDGES_LEAN.read_text(encoding="utf-8")

    required_log_tokens = [
        "namespace BombieriLangHeights",
        "def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=",
        "structure Pair : Type 1 where",
        "def chart (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=",
        "def RegularAt (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (y : P.K) : Prop :=",
        "def UnitOff (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (u : P.K) : Prop :=",
        "noncomputable def logJacobian (u : Fin P.n → P.K) : P.K :=",
        "def IsLogForm (m k : ℕ) (f : P.K) : Prop :=",
        "def IsDivisorialForm (P : Pair) (m k : ℕ) (f : P.K) : Prop :=",
        "def LogFormsAreDivisorial : Prop :=",
        "theorem logFormsAreDivisorial : BombieriLangHeights.LogFormsAreDivisorial :=",
    ]
    for tok in required_log_tokens:
        if tok not in log_src:
            raise AssertionError(f"LogFormsDivisorial.lean missing required signature: {tok}")

    required_bridge_tokens = [
        "namespace AbcInequalityFields",
        "namespace AbcInequalityRelative",
        "namespace AbcInequalityRationals",
        "namespace EffectiveRidout",
        "namespace EffectiveRoth",
        "theorem abcFields_statement_iff :",
        "theorem abcFields_of_abcRelative (h : AbcInequalityRelative.Statement) :",
        "theorem sharpInequalityAt_one_iff (ε C : ℝ) :",
        "theorem sharpAt_one_of_abcRationals (h : AbcInequalityRationals.Statement) (n : ℕ) :",
        "theorem sharpInequalityAt_one_iff_fits (ε C : ℝ) :",
        "theorem rothWith_of_ridoutWith {C : ℕ → ℕ → ℕ}",
        "theorem rothWith_max_two_mul_of_ridoutWith {C : ℕ → ℕ → ℕ}",
        "theorem computable_roth_of_effectiveRidout (h : EffectiveRidout.Statement) :",
    ]
    for tok in required_bridge_tokens:
        if tok not in br_src:
            raise AssertionError(f"AbcAndRidoutBridges.lean missing required signature: {tok}")

    # Ensure zero `sorry` or `axiom` declarations appear in either file
    for path, src in ((LOG_FORMS_LEAN, log_src), (BRIDGES_LEAN, br_src)):
        if re.search(r"\b(sorry|admit|axiom)\b", src):
            raise AssertionError(f"Forbidden token found in {path.name}")

    print(
        "[Track 5 / 4] Source-fidelity check passed for LogFormsDivisorial.lean and "
        "AbcAndRidoutBridges.lean."
    )


def main() -> int:
    verify_log_forms_divisorial_models()
    verify_abc_hierarchy_and_degree_one_equivalence()
    verify_ridout_to_roth_bridge()
    verify_lean_source_fidelity()
    return 0


if __name__ == "__main__":
    sys.exit(main())
