#!/usr/bin/env python3
"""Standalone pure-Python numerical & algebraic certificate verification suite.

Independently reconstructs and verifies from first principles (using only the Python
standard library: `math`, `fractions`, `decimal`) the numerical and algebraic constants
reported in `ArithmeticJetTheory.tex`:

1. De Weger degree-109 Chebyshev witness on `2 + 3^10 * 109 = 23^5` (`5.63773357...e505`).
2. Localized `{3, 23}` cap-`(10, 5)` minimax optimum `11 * 3^9 / 23 = 216513 / 23`.
3. Localized `{3, 23}` infinite-cap minimax optimum `334748833 / 138` and 3-site chord.
4. `ℚ(√101)` unimodular basis oscillation ratio `(1 + 2 e^{-1}) / (1 + ∑ (2k+3)^2 e^{-5k}) > 1.48`.
5. Padé–Chudnovsky exact integer content formula (`m = 1..30`) and `∛2` exponents.
6. Variational near-critical rigidity constant `C_*(2) = sqrt(22 + 10*sqrt(5))`.
7. `2x2` split-block matrix recurrence constant `lambda_mat(2) = 0.48321380` (`0.483213797...`).
8. Ideal-LCM / Chebyshev ERH constants: `W(0)`, `W(log 7)`, `c_RH`, and finite base cases.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def verify_de_weger_degree_109() -> None:
    primes = sieve_primes(500)

    def mahler_m1(j: int) -> int:
        res = 1
        for p in primes:
            if p * p > j:
                break
            e = 0
            pw = p
            while pw * p <= j:
                pw *= p
                e += 1
            res *= p**e
        return res

    a = 2
    b = (3**10) * 109
    c = 23**5
    assert a + b == c == 6_436_343
    h_wron = (3**9) * (23**4)
    assert h_wron == 5_508_110_403
    deg = 109

    a_lam = 29_688_553_591_687_463_969_610_581
    b_lam = 1 << 64
    assert 4 * a_lam > c * b_lam

    w_e = [0] * (deg + 1)
    g_arr = [0] * (deg + 1)
    g_cur = 0
    for j in range(2, deg + 1):
        m_j = mahler_m1(j)
        ej_2 = m_j if j == 2 else 0
        ej_c = m_j * math.comb(c, j)
        w_e[j] = c * ej_2 - 2 * ej_c
        g_cur = math.gcd(g_cur, abs(w_e[j]))
        g_arr[j] = g_cur

    assert g_arr[108] == 109 * h_wron
    assert g_arr[109] == h_wron

    d_common = math.factorial(deg) * (b_lam**deg)
    offset = deg

    def laurent_e_scaled(j: int) -> list[int]:
        poly = [0] * (2 * offset + 1)
        poly[offset] = 1
        for r in range(j):
            c0 = b_lam * (c - r) - 2 * a_lam
            nxt = [0] * (2 * offset + 1)
            for idx in range(offset - r, offset + r + 1):
                v = poly[idx]
                if v:
                    nxt[idx] += v * c0
                    nxt[idx + 1] += v * a_lam
                    nxt[idx - 1] += v * a_lam
            poly = nxt
        scale = mahler_m1(j) * (math.factorial(deg) // math.factorial(j)) * (b_lam ** (deg - j))
        return [v * scale for v in poly]

    l_basis = [None] + [laurent_e_scaled(j) for j in range(1, deg + 1)]

    y0_f = Fraction(1) + Fraction(-c * b_lam, 2 * a_lam)
    y2_f = Fraction(1) + Fraction((2 - c) * b_lam, 2 * a_lam)

    def cheb_all(y_val: Fraction, max_n: int) -> list[Fraction]:
        res = [Fraction(1), y_val]
        for _ in range(2, max_n + 1):
            res.append(2 * y_val * res[-1] - res[-2])
        return res

    t0_all = cheb_all(y0_f, deg)
    t2_all = cheb_all(y2_f, deg)
    w_u_all = [Fraction(0)] * (deg + 1)
    for m_idx in range(1, deg + 1):
        w_u_all[m_idx] = c * t2_all[m_idx] - b * t0_all[m_idx] - a

    k_coeff = [0] * (deg + 1)
    f_laurent = [0] * (2 * offset + 1)
    rem_h = h_wron

    for j in range(deg, 2, -1):
        g_prev = g_arr[j - 1]
        g_curr = g_arr[j]
        mod_step = g_prev // g_curr
        assert rem_h % g_curr == 0
        if mod_step == 1:
            k0 = 0
        else:
            u_w = (w_e[j] // g_curr) % mod_step
            rhs_w = (rem_h // g_curr) % mod_step
            k0 = (rhs_w * pow(u_w, -1, mod_step)) % mod_step

        lead_z_j = l_basis[j][offset + j]  # type: ignore[index]
        step_z = mod_step * lead_z_j
        if j != 53:
            cur_z_j = f_laurent[offset + j] + k0 * lead_z_j
        else:
            higher_w_scaled = sum(
                2 * f_laurent[offset + i] * w_u_all[i] for i in range(54, deg + 1)
            )
            target_frac = (Fraction(d_common * h_wron) - higher_w_scaled) / (2 * w_u_all[53])
            target_z53 = int(round(target_frac))
            cur_z_j = f_laurent[offset + j] + k0 * lead_z_j - target_z53
        t_opt = (-2 * cur_z_j + step_z) // (2 * step_z)
        kj = k0 + t_opt * mod_step

        k_coeff[j] = kj
        rem_h -= kj * w_e[j]
        lj = l_basis[j]
        assert lj is not None
        for idx in range(2 * offset + 1):
            f_laurent[idx] += kj * lj[idx]

    assert rem_h % w_e[2] == 0
    k_coeff[2] = rem_h // w_e[2]
    for idx in range(2 * offset + 1):
        f_laurent[idx] += k_coeff[2] * l_basis[2][idx]  # type: ignore[index]

    assert (855 - k_coeff[2]) % 2 == 0
    k_coeff[1] = (855 - k_coeff[2]) // 2
    for idx in range(2 * offset + 1):
        f_laurent[idx] += k_coeff[1] * l_basis[1][idx]  # type: ignore[index]

    f_at_2 = 2 * k_coeff[1] + k_coeff[2]
    f_at_c = sum(k_coeff[j] * mahler_m1(j) * math.comb(c, j) for j in range(1, deg + 1))
    assert f_at_2 == 855 and f_at_c == -2_518_569
    assert c * f_at_2 - 2 * f_at_c == h_wron

    sum_2_z_num = 2 * sum(abs(f_laurent[offset + j]) for j in range(2, deg + 1))
    assert 563_773 * (10**500) * d_common < sum_2_z_num < 563_774 * (10**500) * d_common
    assert abs(w_u_all[2]) > 15
    assert abs(w_u_all[109]) < Fraction(1, 10**15)

    mantissa = sum_2_z_num / (d_common * (10**505))
    print(f"[1/8] De Weger deg-109 Chebyshev witness verified: {mantissa:.8f}e505 (W = {h_wron})")


def verify_localized_de_weger_bounds() -> None:
    a, c = 2, 23**5
    h_wron = (3**9) * (23**4)

    # 3-node minimax: 19683 / 46
    e_3node = Fraction(h_wron, 2 * c)
    assert e_3node == Fraction(19_683, 46)

    # Cap-(10, 5) witness D_1(x) = (-9x + 3^9 * ((12x) mod 23)) / 23
    e_cap = Fraction(11 * (3**9), 23)
    assert e_cap == Fraction(216_513, 23)

    def d_cap(x: int) -> int:
        num = -9 * x + (3**9) * ((12 * x) % 23)
        assert num % 23 == 0
        return num // 23

    assert d_cap(0) == 0
    assert c * d_cap(a) - a * d_cap(c) == h_wron
    max_cap_err = max(
        abs(Fraction(d_cap(x)) - (Fraction(-9, 23) * x + e_cap)) for x in range(23)
    )
    assert max_cap_err == e_cap
    print(f"[2/8] Localized cap-(10,5) minimax verified: 11 * 3^9 / 23 = {e_cap}")

    # Two-prime {3, 23} infinite-cap witness and 3-site chord certificate
    q14, a13, l4, h8, l2 = 3**14, 3**13, 23**4, 3**8, 23**2
    e_two = Fraction(1, 2) * (Fraction(26 * l4, 3) + Fraction(35 * a13, 23))
    assert e_two == Fraction(334_748_833, 138)
    assert h8 + l2 + q14 + l4 == 5_069_900 < c
    assert 4 * e_two < min((3**7) * (23**3), (3**13) * 23) == 26_609_229

    def d_two(x: int) -> int:
        rho = -13 * (x % 3)
        r23 = (6 * x) % 23
        sigma = 35 if r23 == 12 else r23
        n1 = 13 * x + rho
        n2 = -6 * x + sigma
        assert n1 % 3 == 0 and n2 % 23 == 0
        return l4 * (n1 // 3) + a13 * (n2 // 23)

    assert d_two(0) == 0
    assert c * d_two(a) - a * d_two(c) == h_wron
    x0, x1, x2 = 505_197, 2_965_574, 3_975_966
    assert 0 <= x0 < x1 < x2 <= c
    assert (x0 % h8, x0 % l2) == (0, 2)
    assert (x1 % h8, x1 % l2) == (2, 0)
    assert (x2 % h8, x2 % l2) == (0, 2)
    lam = Fraction(x1 - x0, x2 - x0)
    chord = (1 - lam) * d_two(x0) + lam * d_two(x2)
    assert abs(d_two(x1) - chord) == 2 * e_two
    print(f"[3/8] Two-prime {{3,23}} infinite-cap minimax verified: {e_two}")


def verify_q_sqrt_101_oscillation() -> None:
    num = 1.0 + 2.0 * math.exp(-1.0)
    # Tail for k >= 40 is < 10^-80
    den = 1.0 + sum(((2 * k + 3) ** 2) * math.exp(-5.0 * k) for k in range(1, 45))
    ratio = num / den
    assert ratio > 1.48

    # Count explicit transition-window integers d in [10500, 400000] with odd v_{p_101}(I_r) = 1
    d_max = 400_000
    primes = sieve_primes(int(d_max**0.5) + 20)
    delta_f = [0.0] * (d_max + 2)
    for p in primes:
        if p == 101:
            q, lq, mult = 101, math.log(101), 1
        elif p > 2 and pow(101, (p - 1) // 2, p) == 1:
            q, lq, mult = p, math.log(p), 2
        else:
            q, lq, mult = p * p, 2.0 * math.log(p), 1
        ql = q * q
        while ql <= d_max:
            delta_f[ql] += mult * lq
            ql *= q

    log_s = [0.0] * (d_max + 2)
    acc = 0.0
    for j in range(1, d_max + 2):
        acc += delta_f[j]
        log_s[j] = 0.5 * acc

    lf = [0.0] * (d_max + 2)
    for j in range(1, d_max + 2):
        lf[j] = lf[j - 1] + math.log(j)

    target_offset = math.log(1.9 / math.sqrt(101.0)) - math.log(0.80)
    window_hits = 0
    for d in range(10_500, d_max + 1):
        m_est = max(1, round((log_s[d] + 0.5 * math.log(d) + target_offset) / (2.0 * math.log(d / 2.0))))
        hit = False
        for dm in (m_est - 1, m_est, m_est + 1):
            r = d - dm
            if 10_201 <= r < d:
                log_w_sr = (
                    dm * math.log((d**3) / 4.0)
                    + lf[r]
                    - lf[d]
                    + math.log(0.80)
                    - 0.5 * math.log(r)
                    - log_s[r]
                )
                w_mr = math.sqrt(101.0) * math.exp(log_w_sr)
                if 1.80 <= w_mr <= 2.00:
                    hit = True
                    break
        if hit:
            window_hits += 1

    assert window_hits >= 1500
    print(
        f"[4/8] Q(sqrt(101)) basis ratio verified: {ratio:.8f} > 1.48 "
        f"({window_hits} explicit d in [10500, 400000])"
    )


def verify_pade_content_and_exponents() -> None:
    primes_no_3 = [p for p in sieve_primes(120) if p != 3]

    def vp_fact(n: int, p: int) -> int:
        s = 0
        while n > 0:
            n //= p
            s += n
        return s

    def binom_rat(alpha: Fraction, k: int) -> Fraction:
        res = Fraction(1, 1)
        for i in range(k):
            res = res * (alpha - i) / (i + 1)
        return res

    nu = Fraction(1, 3)
    for m in range(1, 31):
        pow3 = 3 ** vp_fact(m, 3)
        coeffs_a: list[int] = []
        coeffs_b: list[int] = []
        for k in range(m + 1):
            cb = ((-1) ** k) * binom_rat(m - nu, k) * math.comb(2 * m - k, m) * (3**k) * pow3
            ca = ((-1) ** k) * binom_rat(m + nu, k) * math.comb(2 * m - k, m) * (3**k) * pow3
            assert cb.denominator == 1 and ca.denominator == 1
            coeffs_b.append(abs(cb.numerator))
            coeffs_a.append(abs(ca.numerator))
        ga = math.gcd(*coeffs_a)
        gb = math.gcd(*coeffs_b)

        g_formula = 1
        for ell in primes_no_3:
            h_pw = ell
            while h_pw <= 3 * m + 1:
                delta_h = pow(3, -1, h_pw)
                if (m % h_pw) >= max(delta_h, h_pw - delta_h):
                    g_formula *= ell
                h_pw *= ell
        assert ga == gb == g_formula

    t_base = (math.sqrt(128.0) + math.sqrt(125.0)) ** 2

    def kappa(b_val: float) -> tuple[float, float]:
        d_val = math.sqrt(3.0) * math.exp(-b_val)
        q_val = d_val * t_base
        e_val = t_base / (9.0 * d_val)
        return 1.0 + math.log(q_val) / math.log(e_val), q_val

    k0, q0 = kappa(0.0)
    assert q0 < 877.0 and 2.94708 < k0 < 2.94710
    assert (12.0 ** (k0 - 1.0)) / (16.0 * q0 * q0) > 1e-5

    b_star = 1.5 * math.log(3.0) - math.pi / (2.0 * math.sqrt(3.0))
    k_star, _ = kappa(b_star)
    assert 0.741018 < b_star < 0.741020
    assert 2.429709 < k_star < 2.429710
    b_eff = b_star - 1.0 / (3.0 * 3000.0) - 0.2 / (24.0**2)
    assert b_eff > 0.74055
    k_eff, q_eff = kappa(0.74055)
    assert k_eff < 2.430 and q_eff < 500.0
    print(
        f"[5/8] Padé content formula (m=1..30) & exponents verified: "
        f"kappa(0)={k0:.6f}, kappa(b*)={k_star:.7f}"
    )


def verify_variational_constants() -> None:
    def c_star(k_ord: int) -> float:
        u_k = (2.0 + 2.0 * math.sqrt(1.0 + 2.0 * k_ord)) / k_ord
        x_k = math.sqrt(1.0 + u_k)
        return 2.0 * x_k + (8.0 * x_k) / (k_ord * (x_k * x_k - 1.0))

    c2 = c_star(2)
    c2_exact = math.sqrt(22.0 + 10.0 * math.sqrt(5.0))
    c3 = c_star(3)
    c4 = c_star(4)
    c4_exact = 3.0 * math.sqrt(3.0)
    assert abs(c2 - c2_exact) < 1e-14
    assert abs(c4 - c4_exact) < 1e-14
    assert 6.660381 < c2 < 6.660382
    assert 5.73645 < c3 < 5.73646
    for k_ord in range(2, 50):
        assert c_star(k_ord) < 9.0
    print(f"[6/8] Variational rigidity constant verified: C_*(2) = sqrt(22+10*sqrt(5)) = {c2:.8f}")


def verify_matrix_recurrence_constant() -> None:
    def f_mat_a2(s: float) -> float:
        v2 = (2.0 / (3.0 * s)) * (1.0 + (2.0**-0.5) - 2.0 * ((1.0 - 0.5 * s) ** 1.5))
        return v2 / math.sqrt(1.0 + s)

    lo, hi = 2.0 / 3.0, 1.0
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(120):
        m1 = hi - phi * (hi - lo)
        m2 = lo + phi * (hi - lo)
        if f_mat_a2(m1) < f_mat_a2(m2):
            lo = m1
        else:
            hi = m2
    s_opt = 0.5 * (lo + hi)
    lam_mat = f_mat_a2(s_opt)
    lam_minus = math.sqrt(2.0) / 3.0
    assert lam_mat > lam_minus
    assert abs(round(lam_mat, 8) - 0.48321380) < 1e-12
    assert 0.483213797 < lam_mat < 0.483213798
    print(
        f"[7/8] 2x2 matrix recurrence constant verified: "
        f"lambda_mat(2) = {lam_mat:.9f} (rounds to {lam_mat:.8f}) at s* = {s_opt:.6f}"
    )


def compute_bernoulli_even(max_2k: int) -> list[Fraction]:
    b = [Fraction(0)] * (max_2k + 1)
    b[0] = Fraction(1)
    for m in range(1, max_2k + 1):
        acc = Fraction(0)
        for j in range(m):
            acc += math.comb(m + 1, j) * b[j]
        b[m] = -acc / (m + 1)
    return b


def compute_pi_decimal() -> Decimal:
    def atan_inv(inv_x: int) -> Decimal:
        x = Decimal(inv_x)
        x2 = x * x
        term = Decimal(1) / x
        total = term
        k = 1
        while True:
            term = -term / x2
            step = term / Decimal(2 * k + 1)
            if abs(step) < Decimal("1e-52"):
                break
            total += step
            k += 1
        return total

    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


def compute_euler_gamma(b_arr: list[Fraction], n_cut: int = 250) -> Decimal:
    harm = sum((Decimal(1) / Decimal(k) for k in range(1, n_cut)), Decimal(0))
    n_dec = Decimal(n_cut)
    res = harm - n_dec.ln() + Decimal(1) / (Decimal(2) * n_dec)
    for k in range(1, 10):
        b2k = Decimal(b_arr[2 * k].numerator) / Decimal(b_arr[2 * k].denominator)
        res += b2k / (Decimal(2 * k) * (n_dec ** (2 * k)))
    return res


def compute_zeta3_and_deriv(b_arr: list[Fraction], n_cut: int = 220) -> tuple[Decimal, Decimal]:
    n_dec = Decimal(n_cut)
    ln_n = n_dec.ln()
    z3 = sum((Decimal(k) ** (-3) for k in range(1, n_cut)), Decimal(0))
    zp3 = -sum((Decimal(k).ln() * (Decimal(k) ** (-3)) for k in range(1, n_cut)), Decimal(0))

    z3 += (n_dec ** (-2)) / Decimal(2) + (n_dec ** (-3)) / Decimal(2)
    zp3 += (-Decimal(2) * ln_n * (n_dec ** (-2)) - (n_dec ** (-2))) / Decimal(4)
    zp3 -= ln_n * (n_dec ** (-3)) / Decimal(2)

    for k in range(1, 10):
        b2k = (
            Decimal(b_arr[2 * k].numerator)
            / Decimal(b_arr[2 * k].denominator)
            / Decimal(math.factorial(2 * k))
        )
        poch = Decimal(math.factorial(2 * k + 1)) / Decimal(2)
        poch_d = poch * sum(
            (Decimal(1) / Decimal(3 + j) for j in range(2 * k - 1)), Decimal(0)
        )
        n_pow = n_dec ** (-2 - 2 * k)
        z3 += b2k * poch * n_pow
        zp3 += b2k * (poch_d - poch * ln_n) * n_pow
    return z3, zp3


def verify_lcm_erh_constants() -> None:
    getcontext().prec = 55
    b_arr = compute_bernoulli_even(20)
    pi_d = compute_pi_decimal()
    gamma_e = compute_euler_gamma(b_arr)
    z3, zp3 = compute_zeta3_and_deriv(b_arr)
    ratio_z3 = zp3 / z3

    ln2pi = (Decimal(2) * pi_d).ln()
    ln4pi = (Decimal(4) * pi_d).ln()

    c_rh = Decimal(2) * (Decimal(2) + gamma_e - ln4pi)
    abs_w0 = Decimal(5) / Decimal(6) - gamma_e + ratio_z3
    w0 = -abs_w0
    c0 = ln2pi - Decimal(3) / Decimal(2) + gamma_e - ratio_z3

    r2_7 = (
        Decimal(78) * Decimal(2).ln()
        + Decimal(40) * Decimal(3).ln()
        + Decimal(24) * Decimal(5).ln()
    )
    w_log7 = (
        Decimal(14) / Decimal(3)
        - r2_7 / Decimal(49)
        - ln2pi
        + (Decimal(7).ln() + c0) / Decimal(49)
        - (Decimal(24) / Decimal(49)) * (Decimal(48) / Decimal(49)).ln()
    ) / Decimal(7).sqrt()

    assert Decimal("0.09129498") < abs_w0 < Decimal("0.09129500")
    assert w0 < Decimal("-0.0912949")
    assert Decimal("0.04238522") < w_log7 < Decimal("0.04238523")
    assert Decimal("0.09238283") < c_rh < Decimal("0.09238284")
    assert c_rh + ln2pi / Decimal(5).sqrt() < Decimal("0.91431") < Decimal(1)

    # Finite base cases t in {1, 2, 3, 4} for Theorem 6.3(a)
    for t_val in (1, 2, 3, 4):
        lhs = sum(
            (2 * j + 1) * math.log(math.lcm(*range(1, j + 1))) for j in range(1, t_val)
        )
        rhs = (2.0 / 3.0) * (t_val**3) - (t_val**2.5)
        assert lhs > rhs

    print(
        f"[8/8] LCM ERH constants verified: W(0)={float(w0):.8f}, "
        f"W(log 7)={float(w_log7):.8f}, c_RH={float(c_rh):.8f}"
    )


def main() -> int:
    verify_de_weger_degree_109()
    verify_localized_de_weger_bounds()
    verify_q_sqrt_101_oscillation()
    verify_pade_content_and_exponents()
    verify_variational_constants()
    verify_matrix_recurrence_constant()
    verify_lcm_erh_constants()
    print("OK: all 8 numerical and algebraic certificates passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
