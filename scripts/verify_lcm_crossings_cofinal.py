#!/usr/bin/env python3
"""Standalone executable verification for ArithmeticJets/LcmCrossingsCofinal.lean."""

from __future__ import annotations

import math


def von_mangoldt_table(limit: int) -> list[float]:
    lam = [0.0] * (limit + 1)
    is_comp = [False] * (limit + 1)
    for p in range(2, limit + 1):
        if not is_comp[p]:
            for mult in range(2 * p, limit + 1, p):
                is_comp[mult] = True
            lp = math.log(p)
            pk = p
            while pk <= limit:
                lam[pk] = lp
                pk *= p
    return lam


def main() -> None:
    print("=== LcmCrossingsCofinal: C^1 potential, divisor cancellation, & unconditional cofinality ===")
    lam = von_mangoldt_table(12000)

    def psi(x: float) -> float:
        return sum(lam[1 : int(math.floor(x)) + 1])

    def weighted_f(u: float) -> float:
        k = int(math.floor(u))
        u2 = u * u
        return sum(lam[n] * (1.0 - (n * n) / u2) for n in range(1, k + 1))

    def err_e(u: float) -> float:
        return (2.0 / 3.0) * u - weighted_f(u)

    def phi_kernel(n: int, y: float) -> float:
        if y <= n:
            return 0.0
        return math.log(y / n) - 0.5 * (1.0 - (n * n) / (y * y))

    def phi_pot(y: float) -> float:
        k = int(math.floor(y))
        return sum(lam[n] * phi_kernel(n, y) for n in range(1, k + 1))

    def alt_pot_h(y: float) -> float:
        return (2.0 / 3.0) * (y - 1.0) - phi_pot(y)

    def psi_log(y_int: int) -> float:
        return sum(math.log(k) * phi_kernel(k, float(y_int)) for k in range(1, y_int + 1))

    # 1. Chebyshev bound psi(x) < 3*x, F(u) <= 2*u, E(u) >= -(4/3)*u, & slack identity
    for x in [1.0, 1.5, 2.0, 7.389, 10.0, 50.0, 250.0, 1000.0]:
        assert psi(x) < 3.0 * x
        assert weighted_f(x) <= 2.0 * x + 1e-12
        assert err_e(x) >= -(4.0 / 3.0) * x - 1e-12

    s_acc = 0.0
    psi_acc = 0.0
    for b in range(1, 301):
        target = (2.0 / 3.0) * (b**3) - (b**2) * math.sqrt(b)
        slack_b = s_acc - target
        rhs = (b * b) * (math.sqrt(b) - err_e(float(b)))
        assert abs(slack_b - rhs) < 1e-7
        assert slack_b > 0.0
        psi_acc += lam[b]
        s_acc += (2 * b + 1) * psi_acc
    print("  psi_lt_three_mul, weightedF_le_two_mul, & slack_eq_sq_mul_sqrt_sub_errE: OK")

    # 2. C^1 derivative H'(x) = E(x)/x (including integer prime-power nodes!) & divisor identity
    eps = 1e-6
    for x in [2.0, 3.0, 4.0, 5.5, 8.0, 13.25]:
        num_deriv = (alt_pot_h(x + eps) - alt_pot_h(x - eps)) / (2.0 * eps)
        exact_deriv = err_e(x) / x
        assert abs(num_deriv - exact_deriv) < 1e-7

    for y_int in [1, 2, 5, 12, 35, 120]:
        lhs = sum(phi_pot(y_int / m) for m in range(1, y_int + 1))
        rhs = psi_log(y_int)
        assert abs(lhs - rhs) < 1e-10

    for m_int in [1, 2, 10, 40]:
        odd_sum = sum(
            alt_pot_h((2.0 * m_int) / (2 * k - 1)) - alt_pot_h((2.0 * m_int) / (2 * k))
            for k in range(1, m_int + 1)
        )
        harm_tail = sum(1.0 / j for j in range(m_int + 1, 2 * m_int + 1))
        closed = (4.0 / 3.0) * m_int * harm_tail - (psi_log(2 * m_int) - 2.0 * psi_log(m_int))
        assert abs(odd_sum - closed) < 1e-9
    print("  hasDerivAt_altPotH (C^1 at nodes), sum_phiPot_div_eq_psiLog, & oddIntervalSum_eq_closed: OK")

    # 3. Trapezoid bounds & N >= 9 contradiction margin
    for y_int in [10, 25, 100, 2592, 5184]:
        approx = (
            (2.0 / 3.0) * y_int * math.log(y_int)
            - (14.0 / 9.0) * y_int
            + math.log(y_int)
            + 1.5
        )
        assert abs(psi_log(y_int) - approx) <= 0.125 * math.log(y_int) + 1.0

    for n_val in [9, 10, 12, 15]:
        m_val = 32 * n_val * n_val
        harm_tail = sum(1.0 / j for j in range(m_val + 1, 2 * m_val + 1))
        odd_val = (4.0 / 3.0) * m_val * harm_tail - (psi_log(2 * m_val) - 2.0 * psi_log(m_val))
        upper_lin = n_val + 51.0 / 4.0
        lower_fail = (248.0 / 75.0) * n_val + 5.0 / 6.0
        assert odd_val <= upper_lin < lower_fail
    print("  psiLog_approx_bound, oddIntervalSum_upper_linear <= N + 51/4 < (248/75)N + 5/6 (N >= 9): OK")

    # 4. Unconditional crossing scan on [1, 10000]: only crossings are q = 2 and q = 3, all slack > 0
    crossings: list[int] = []
    slacks: dict[int, float] = {}
    psi_prev = 0.0
    s_cur = 0.0
    for n in range(1, 10001):
        psi_cur = psi_prev + lam[n]
        slope_n = n - 1.25 * math.sqrt(n)
        slack_n = s_cur - ((2.0 / 3.0) * (n**3) - (n**2) * math.sqrt(n))
        slacks[n] = slack_n
        assert slack_n > 0.0
        if n > 1 and psi_prev < slope_n < psi_cur:
            assert lam[n] > 0.0
            crossings.append(n)
        s_cur += (2 * n + 1) * psi_cur
        psi_prev = psi_cur
    assert crossings == [2, 3]
    # q = 2 is the strict interior global minimum of slack on [1, 10000], exercising crosses_of_local_min
    assert slacks[2] < slacks[1] and slacks[2] < slacks[3]
    assert min(slacks, key=slacks.__getitem__) == 2
    for n_win in [9, 10, 12]:
        assert any(slacks[b] > 0.0 for b in range(n_win, 64 * n_win * n_win + 1))
    print("  exists_pos_slack_in_Icc & all_pos_slack_iff_crossings_unconditional (crossings={2,3}): OK")
    print("\nAll Track 8 LcmCrossingsCofinal checks passed.")


if __name__ == "__main__":
    main()
