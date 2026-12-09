#!/usr/bin/env python3
"""Executable pure-Python verification suite for Theory Roadmap Pillars #3 and #4.

Exercises every mathematical identity and quantitative bound formalized in:
- `ArithmeticJets/PluricanonicalCapacity.lean` (Roadmap #3: codimension-`s` SNC polydisk
  Carlson–Griffiths radial primitives, multi-puncture unweighted divergence, compact annulus
  Poincaré weight bounds, and adelic Product Formula / `Height.logHeight` `O(1)` comparison);
- `ArithmeticJets/MellinLandau.lean` (Roadmap #4: exact Mellin–LCM ramp transform & von Mangoldt
  `-ζ'(s)/ζ(s)` link, Landau monotonicity on `[1, ∞)`, midpoint log-convexity, off-axis cosine
  domination, sparse subsequence Hölder-strip sampling, and Bohr frequency amplitude recovery).
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math

from verify_certificates import compute_bernoulli_even, compute_zeta3_and_deriv, sieve_primes


def unweighted_pole_radial(r: float) -> float:
    return -math.log(r)


def single_log_radial(r: float) -> float:
    return math.log(1.0 - math.log(r))


def cg_radial(r: float) -> float:
    return 1.0 - 1.0 / (1.0 - math.log(r))


def simpson_integrate(fn, a: float, b: float, n_steps: int = 2000) -> float:
    assert n_steps % 2 == 0
    h = (b - a) / n_steps
    total = fn(a) + fn(b)
    total += 4.0 * sum(fn(a + (2 * i - 1) * h) for i in range(1, n_steps // 2 + 1))
    total += 2.0 * sum(fn(a + 2 * i * h) for i in range(1, n_steps // 2))
    return total * (h / 3.0)


def verify_polydisk_and_adelic_capacity() -> None:
    # 1. Codimension-s SNC polydisk bounds on (0, 1]^s vs boundary face r_j = 1
    test_tuples = [
        (0.5,),
        (0.25, 0.1),
        (1e-6, 0.3, 0.9),
        (0.2, 1.0, 0.4),  # boundary face r_1 = 1 -> product is 0
        (1e-12, 1e-8, 1e-4, 0.5, 0.99),
    ]
    for r_tup in test_tuples:
        prod_cg = math.prod(cg_radial(rj) for rj in r_tup)
        assert 0.0 <= prod_cg < 1.0, f"Polydisk CG bound failed for {r_tup}: {prod_cg}"
        all_lt_one = all(rj < 1.0 for rj in r_tup)
        assert (prod_cg > 0.0) == all_lt_one

    # Compare 1D and s-fold closed form against numerical quadrature in u = -log t
    for r_tup in ((0.1, 0.4, 0.75), (math.exp(-4.0), math.exp(-1.5))):
        quad_prod = 1.0
        for rj in r_tup:
            u_max = -math.log(rj)
            quad_1d = simpson_integrate(lambda u: 1.0 / ((1.0 + u) ** 2), 0.0, u_max, 2000)
            assert abs(quad_1d - cg_radial(rj)) < 1e-9
            quad_prod *= quad_1d
        assert abs(quad_prod - math.prod(cg_radial(rj) for rj in r_tup)) < 1e-9

    # 2. Three logarithmic exponent weights p in {0, 1, 2}:
    # p=0 (dt/t -> -log r), p=1 (dt/(t(1-log t)) -> log(1-log r)), p=2 (CG -> 1 - 1/(1-log r))
    r_ex = math.exp(-3.0)
    assert abs(unweighted_pole_radial(r_ex) - 3.0) < 1e-12
    assert abs(single_log_radial(r_ex) - math.log(4.0)) < 1e-12
    assert abs(cg_radial(r_ex) - 0.75) < 1e-12
    for r_chk in (math.exp(-10.0), math.exp(-3.0), 0.5, 1.0):
        assert (
            0.0
            <= cg_radial(r_chk)
            <= single_log_radial(r_chk)
            <= unweighted_pole_radial(r_chk) + 1e-15
        )

    # Multi-puncture divergence to +inf as r_{j0} -> 0+ with other r_j in (0, 1) fixed
    base_r = [0.05, 0.1, 0.15]
    j0 = 1
    rest_prod = math.prod(single_log_radial(rj) for idx, rj in enumerate(base_r) if idx != j0)
    rest_pole = math.prod(unweighted_pole_radial(rj) for idx, rj in enumerate(base_r) if idx != j0)
    assert rest_pole >= rest_prod > 0.0
    for target_m in (5.0, 25.0, 80.0):
        b_val = max(target_m / rest_prod, 1.0)
        unw_j0 = b_val + math.log1p(math.exp(-b_val))  # log(1 + exp(b_val))
        assert unw_j0 * rest_prod >= target_m
    for target_m in (1.0, 3.0):
        b_val = max(target_m / rest_prod, 1.0)
        rho0 = math.exp(-math.exp(b_val))
        assert 0.0 < rho0 < 1.0
        # Verify filter-tail monotonicity on (0, rho0] for both p=1 and p=0
        for rho in (rho0, 0.5 * rho0, 0.1 * rho0):
            updated = list(base_r)
            updated[j0] = rho
            p1 = math.prod(single_log_radial(rj) for rj in updated)
            p0 = math.prod(unweighted_pole_radial(rj) for rj in updated)
            assert p0 >= p1 >= target_m

    # 3. Compact away-from-boundary annulus Poincare weight sandwich [1/4, 1/2]^s
    r_min, r_max = 0.25, 0.5
    for s_dim in (1, 2, 4):
        sample = [r_min + (r_max - r_min) * (j + 0.3) / s_dim for j in range(s_dim)]
        w_prod = math.prod(1.0 / ((1.0 - math.log(rj)) ** 2) for rj in sample)
        lo = (1.0 / ((1.0 - math.log(r_min)) ** 2)) ** s_dim
        hi = (1.0 / ((1.0 - math.log(r_max)) ** 2)) ** s_dim
        assert lo <= w_prod <= hi <= 1.0

    # 4. Adelic Q Product Formula, projective scale-invariance, and O(1) puncture recovery
    primes = sieve_primes(200)

    def padic_abs(q: Fraction, p: int) -> Fraction:
        if q == 0:
            return Fraction(0)
        num, den = abs(q.numerator), q.denominator
        vp = 0
        while num % p == 0:
            num //= p
            vp += 1
        while den % p == 0:
            den //= p
            vp -= 1
        return Fraction(1, p**vp) if vp >= 0 else Fraction(p ** (-vp), 1)

    c1, c2 = 0.62, 1.75
    base_pts = [
        [Fraction(1), Fraction(2)],
        [Fraction(3, 7), Fraction(-11, 5), Fraction(2, 3)],
        [Fraction(1), Fraction(10**6)],
    ]
    scalars = [Fraction(1), Fraction(-6, 35), Fraction(91, 12)]
    for pt in base_pts:
        # Homogeneous local archimedean model B_arch(x) in [c1, c2] * max_i |x_i|
        # depending only on projective ratios |x_0| / max_i |x_i| in [0, 1]
        def adelic_mul_cap(vec: list[Fraction]) -> float:
            sup_inf = float(max(abs(x) for x in vec))
            ratio = float(abs(vec[0])) / sup_inf
            b_arch = sup_inf * (c1 + (c2 - c1) * (1.0 / (1.0 + ratio)))
            nonarch = Fraction(1)
            for p in primes:
                sup_p = max(padic_abs(x, p) for x in vec)
                nonarch *= sup_p
            return b_arch * float(nonarch)

        def mul_height(vec: list[Fraction]) -> float:
            sup_inf = float(max(abs(x) for x in vec))
            nonarch = Fraction(1)
            for p in primes:
                nonarch *= max(padic_abs(x, p) for x in vec)
            return sup_inf * float(nonarch)

        cap0 = math.log(adelic_mul_cap(pt))
        ht0 = math.log(mul_height(pt))
        assert math.log(c1) - 1e-12 <= cap0 - ht0 <= math.log(c2) + 1e-12
        for sc in scalars:
            scaled = [sc * x for x in pt]
            # Product formula check on sc != 0
            prod_formula = abs(sc) * math.prod(
                (padic_abs(sc, p) for p in primes), start=Fraction(1)
            )
            assert prod_formula == Fraction(1)
            assert abs(math.log(adelic_mul_cap(scaled)) - cap0) < 1e-12
            assert abs(math.log(mul_height(scaled)) - ht0) < 1e-12


def verify_mellin_landau_holder_bohr() -> None:
    # 1. Exact Mellin-LCM ramp integral:
    # int_a^inf (t^2 - a^2) t^(-s - 3) dt = a^(-s) * int_0^1 (1 - u^2) u^(s - 1) du (u = a / t)
    for s_val in (0.5, 1.25, 2.0, 3.5):
        for a_val in (1.0, 2.0, 5.0, 11.0):
            # With u = v^4 (du = 4 v^3 dv): a^(-s) * int_0^1 4 * (1 - v^8) * v^(4s - 1) dv
            quad_val = (a_val ** (-s_val)) * simpson_integrate(
                lambda v, sv=s_val: 4.0 * (1.0 - v**8) * (v ** (4.0 * sv - 1.0)) if v > 0.0 else 0.0,
                0.0,
                1.0,
                2000,
            )
            exact_val = (2.0 / (s_val * (s_val + 2.0))) * (a_val ** (-s_val))
            assert abs(quad_val - exact_val) < 1e-9, (s_val, a_val, quad_val, exact_val)

    # High-precision check at s = 3 against -zeta'(3)/zeta(3)
    getcontext().prec = 50
    b_arr = compute_bernoulli_even(20)
    z3, zp3 = compute_zeta3_and_deriv(b_arr)
    exact_rhs_s3 = float((Decimal(2) / Decimal(15)) * (-zp3 / z3))

    n_cut = 4000
    primes = sieve_primes(n_cut)
    von_mangoldt = [0.0] * (n_cut + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= n_cut:
            von_mangoldt[pk] = lp
            pk *= p
    partial_s3 = sum(
        von_mangoldt[n] * (2.0 / (3.0 * 5.0)) * (n ** (-3.0)) for n in range(1, n_cut + 1)
    )
    # Tail beyond n=4000 is ~ (2/15) * int_4000^inf t^(-3) dt = 1 / (15 * 4000^2) < 5e-9
    assert abs(partial_s3 - exact_rhs_s3) < 1e-8

    # 2. Landau monotonicity on [1, inf), midpoint log-convexity, and off-axis cosine domination
    # Kernel F(t) = (t - 1) * exp(-(t - 1)) on [1, inf); integrate u = t - 1 on [0, 28]
    def mellin_f(sigma: float, tau: float = 0.0) -> float:
        return simpson_integrate(
            lambda u: u
            * math.exp(-u)
            * ((1.0 + u) ** (-sigma))
            * math.cos(tau * math.log(1.0 + u)),
            0.0,
            28.0,
            2000,
        )

    m1 = mellin_f(0.5)
    m_mid = mellin_f(1.5)
    m2 = mellin_f(2.5)
    assert m2 <= m_mid <= m1  # Antitone on [1, inf)
    assert m_mid * m_mid <= m1 * m2 + 1e-12  # Midpoint log-convexity
    for tau in (0.8, 14.13472514, 21.02203964):
        assert abs(mellin_f(1.5, tau)) <= m_mid + 1e-12

    # 3. Sparse subsequence Holder-strip sampling bound along x_k = (A / 2) log k
    # Nonconstant model Z(x) = exp(0.5 * x) * cos(14.13472514 * x) satisfies the local
    # Holder condition |Z(x + h) - Z(x)| <= C * exp(0.5 * x) * sqrt(h) on x >= 0, 0 <= h <= A / 2:
    gamma1 = 14.13472514
    b_exp = 0.5
    for a_pow in (1.0, 2.0, 4.0):
        h_cap = a_pow / 2.0
        # For x >= 0 and 0 <= h <= h_cap:
        # Z(x + h) - Z(x) = exp(b x) * (exp(b h) * (cos(g(x+h)) - cos(g x)) + (exp(b h) - 1) * cos(g x))
        # Using |cos(g(x+h)) - cos(g x)| <= min(2, g * h) <= sqrt(2 * g * h) and
        # (exp(b h) - 1) <= ((exp(b h_cap) - 1) / h_cap) * h <= ((exp(b h_cap) - 1) / sqrt(h_cap)) * sqrt(h):
        lip_const = math.exp(b_exp * h_cap) * math.sqrt(2.0 * gamma1) + (
            math.exp(b_exp * h_cap) - 1.0
        ) / math.sqrt(h_cap)

        def z_fn(x: float) -> float:
            return math.exp(b_exp * x) * math.cos(gamma1 * x)

        # Explicitly verify the restricted local Holder hypothesis on x >= 0, 0 <= h <= A / 2
        for x0 in (0.0, 0.3, 1.7, 4.2):
            for h0 in (0.0, 1e-4, 0.05 * h_cap, 0.5 * h_cap, h_cap):
                assert (
                    abs(z_fn(x0 + h0) - z_fn(x0))
                    <= lip_const * math.exp(b_exp * x0) * math.sqrt(h0) + 1e-12
                )

        for k in range(1, 150):
            xk = 0.5 * a_pow * math.log(k)
            xk1 = 0.5 * a_pow * math.log(k + 1)
            step = xk1 - xk
            assert 0.0 <= step <= 0.5 * a_pow * math.exp(-2.0 * xk / a_pow) + 1e-15
            rhs = lip_const * math.sqrt(0.5 * a_pow) * math.exp((b_exp - 1.0 / a_pow) * xk)
            for frac in (0.25, 0.5, 0.75, 1.0):
                x_test = xk + frac * step
                assert abs(z_fn(x_test) - z_fn(xk)) <= rhs + 1e-12

    # 4. Bohr cosine mean and critical-line amplitude extraction
    omegas = [14.13472514, 21.02203964, 25.01085758, 30.42487613]
    amps = [0.0196, -0.0089, 0.0063, -0.0042]
    t_win = 200.0
    for idx0, w0 in enumerate(omegas):
        # Exact closed-form integral (1/T) * int_{-T}^T W(x) cos(w0 x) dx
        extracted = 0.0
        for ai, wi in zip(amps, omegas):
            bm_diff = 1.0 if wi == w0 else math.sin((wi - w0) * t_win) / ((wi - w0) * t_win)
            bm_sum = math.sin((wi + w0) * t_win) / ((wi + w0) * t_win)
            if wi != w0:
                assert abs(bm_diff) <= 1.0 / (t_win * abs(wi - w0)) + 1e-15
            assert abs(bm_sum) <= 1.0 / (t_win * (wi + w0)) + 1e-15
            extracted += ai * (bm_diff + bm_sum)

        err_bound = (1.0 / t_win) * (
            abs(amps[idx0]) / (2.0 * w0)
            + sum(
                abs(ai) * (1.0 / abs(wi - w0) + 1.0 / (wi + w0))
                for idx, (ai, wi) in enumerate(zip(amps, omegas))
                if idx != idx0
            )
        )
        assert abs(extracted - amps[idx0]) <= err_bound + 1e-15


def main() -> int:
    verify_polydisk_and_adelic_capacity()
    verify_mellin_landau_holder_bohr()
    print(
        "[Roadmap #3 & #4] SNC polydisk/adelic pluricanonical capacity & "
        "Mellin-Landau-Holder-Bohr checks verified"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
